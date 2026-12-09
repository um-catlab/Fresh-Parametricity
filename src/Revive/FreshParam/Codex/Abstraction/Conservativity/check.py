#!/usr/bin/env python3
"""Check the ordinary roadmap and the finite-script PL interpretation in one Rocq tree."""
import argparse
from itertools import groupby
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FRESH = HERE.parents[2]
BASE = "Revive.FreshParam"
MODEL = BASE + ".Codex.ScriptReplay"
SEMANTIC = ("Realizers", "Erase", "Unwind", "TT", "Model", "SemSubst",
            "Fundamental", "LogicModel", "Soundness")


def scoped_imports(text, modules):
    """Use the new realizers for semantics and the original inductives for PL/FPL."""
    # Preserve import/export and left-to-right order when a command mixes scopes.
    def grouped(match):
        mode, names = match.groups()
        parts = groupby(names.split(), lambda name: MODEL if name in modules else BASE)
        mode = (" " + mode) if mode else ""
        return "\n".join(f"From {scope} Require{mode} {' '.join(group)}."
                         for scope, group in parts)

    text = re.sub(r"^From Revive\.FreshParam Require(?: (Import|Export))? ([\w\s]+?)\.",
                  grouped, text, flags=re.MULTILINE)
    text = text.replace("From Revive.FreshParam.gen Require Export UC_syntax.",
                        f"From {MODEL}.gen Require Export UC_syntax.")
    for module in modules:
        text = text.replace(f"{BASE}.{module}.", f"{MODEL}.{module}.")
    return text


def prepare(directory):
    native = directory / "Revive/FreshParam"
    for src in FRESH.rglob("*.v"):
        dest = native / src.relative_to(FRESH)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dest)
    core = directory / "Revive/gen"
    core.mkdir(parents=True, exist_ok=True)
    for stem in ("core", "unscoped"):
        shutil.copyfile(FRESH.parent / "gen" / (stem + ".v"), core / (stem + ".v"))

    model = native / "Codex/ScriptReplay"
    model.mkdir(parents=True, exist_ok=True)
    (model / "gen").mkdir(exist_ok=True)
    for mod in SEMANTIC:
        shutil.copyfile(FRESH / (mod + ".v"), model / (mod + ".v"))
    shutil.copyfile(FRESH / "UC.sig", model / "UC.sig")
    control = FRESH / "Codex/Operational/Control"
    scripted = FRESH / "Codex/Operational/Scripted"
    shutil.copyfile(control / "ControlOps.v.in", model / "ControlOps.v")
    countermodel = (control / "Countermodel.v.in").read_text()
    typed = countermodel[:countermodel.index("Definition carrier")]
    empty = re.search(r"^Lemma empty_stack\b.*?^Qed\.", countermodel,
                      flags=re.MULTILINE | re.DOTALL).group()
    (model / "ControlTyped.v").write_text(typed + empty + "\n")
    for mod in ("Scripted", "Dialogue"):
        shutil.copyfile(scripted / (mod + ".v.in"), model / (mod + ".v"))
    for patch in (control / "control.patch", scripted / "scripted.patch"):
        with patch.open() as patch_input:
            subprocess.run(["patch", "--silent", "-p1"], cwd=model, stdin=patch_input, check=True)
    autosubst = (os.environ.get("AUTOSUBST") or shutil.which("autosubst")
                 or str(Path.home() / ".local/bin/autosubst"))
    if not os.access(autosubst, os.X_OK):
        sys.exit(f"Autosubst generator not found at {autosubst}. Install coq-autosubst-ocaml "
                 "1.1+8.20 (see the README) and set AUTOSUBST to its executable.")
    subprocess.run([autosubst, "UC.sig", "-o", "gen/UC_syntax.v", "-s", "ucoq",
                    "-v", "ge813", "-f", "-no-static"], cwd=model, check=True)
    generated = model / "gen/UC_syntax.v"
    if not generated.exists():
        # The Rocq 9 build of the generator rejects `-s ucoq` but still exits 0.
        sys.exit(f"{autosubst} wrote no gen/UC_syntax.v. The build needs coq-autosubst-ocaml "
                 "1.1+8.20, which accepts `-s ucoq`.")
    gen_text = generated.read_text().replace("Require Import core unscoped.",
                                             "Require Import Revive.gen.core Revive.gen.unscoped.")
    gen_text = re.sub(r"(?m)^Arguments.*$",
                      lambda m: re.sub(r"%([a-zA-Z])", r"%_\1", m.group()), gen_text)
    generated.write_text(gen_text)

    subprocess.run([sys.executable, str(FRESH / "Codex/Logic/Pull/instantiate.py"), str(model)],
                   check=True)
    modules = {src.stem for src in model.glob("*.v")}
    for src in model.glob("*.v"):
        src.write_text(scoped_imports(src.read_text(), modules))

    # Mixed proofs explicitly import both namespaces and must keep those imports.
    for src in HERE.glob("*.v.in"):
        dest = native / "Codex/Abstraction/Conservativity" / src.name.removesuffix(".in")
        shutil.copyfile(src, dest)


def build(directory, targets, kernel_check):
    prepare(directory)
    env = os.environ.copy()
    if shutil.which("rocq") is None:
        sys.exit("rocq is not on PATH. Load the Rocq 9.3 opam switch first (see the README).")
    sources = sorted(str(src.relative_to(directory)) for src in (directory / "Revive").rglob("*.v"))
    subprocess.run(["rocq", "-v"], cwd=directory, env=env, check=True)
    subprocess.run(["rocq", "makefile", "-Q", "Revive", "Revive", "-arg", "-w",
                    "-arg", "-notation-overridden", *sources, "-o", "Makefile"],
                   cwd=directory, env=env, check=True)
    subprocess.run(["make", "-s", "-j" + env.get("JOBS", "2"), *targets],
                   cwd=directory, env=env, check=True)
    if kernel_check:
        modules = [target.removesuffix(".vo").replace("/", ".") for target in targets]
        subprocess.run(["rocq", "check", "-silent", "-Q", "Revive", "Revive", *modules],
                       cwd=directory, env=env, check=True)
        print("Standalone kernel check passed for " + ", ".join(modules), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path, help="retain the sources and objects in this empty directory")
    parser.add_argument("--kernel-check", action="store_true",
                        help="replay the compiled proof and dependencies with rocq check")
    parser.add_argument("targets", nargs="*", help="make targets relative to the build root")
    args = parser.parse_args()
    goals = args.targets or [f"Revive/FreshParam/Codex/Abstraction/Conservativity/{module}.vo"
                             for module in ("Transfer", "Values", "Example")]
    if args.kernel_check and any(not target.endswith(".vo") for target in goals):
        parser.error("--kernel-check requires .vo targets")
    if args.build_dir is not None:
        destination = args.build_dir.resolve()
        if destination == FRESH or FRESH in destination.parents:
            parser.error("use a build directory outside FreshParam")
        destination.mkdir(parents=True, exist_ok=True)
        if any(destination.iterdir()):
            parser.error("--build-dir must be empty; the check starts from source")
        build(destination, goals, args.kernel_check)
    else:
        with tempfile.TemporaryDirectory(prefix="fresh-param-joint.") as directory:
            build(Path(directory), goals, args.kernel_check)
