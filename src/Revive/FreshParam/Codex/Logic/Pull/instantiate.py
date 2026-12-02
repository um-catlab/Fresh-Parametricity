"""Instantiate the existing native syntax and context proofs at the twin allocator.

Emission at PL subterms is the same CBPV erasure in both instances.
The two type-specific lines in OneHit choose its Boolean handle. The
dispatcher chooses a first-class script guard at the same interface.
"""
import argparse
from pathlib import Path

here = Path(__file__).resolve().parent
one_hit = here.parents[1] / "Operational" / "OneHit"


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old!r}")
    return source.replace(old, new, 1)


def instantiate(dest):
    for mod in ("Encoding", "Focus", "Emission", "CaseTypes", "RawTerms", "TypedInterface", "LiteralTransfer"):
        content = (one_hit / f"{mod}.v.in").read_text()
        content = replace_once(content, "From Revive.FreshParam Require Import Once ",
                               "From Revive.FreshParam Require Import CompilerParameters ")
        if mod == "Emission":
            content = replace_once(content, "Focus Routes Realization Search Reflection ", "Focus ")
            content = content[:content.index("Definition at_most_one ")]
        if mod == "CaseTypes":
            content = replace_once(content, "handle to Bool.", "handle to a first-class script guard.")
            content = replace_once(content, "Definition dynV := TU (FTy TBool).",
                                   "Definition dynV := TU (FTy guard).")
            content = content.replace("unfold opt;cbn;", "unfold opt, Dispatcher.option_of;cbn;")
        if mod == "TypedInterface":
            content = replace_once(content, "eapply c_app with (A:=TBool)", "eapply c_app with (A:=guard)")
        if mod == "LiteralTransfer":
            content = replace_once(content,
                "Every typed native observer of a PL equality is sound for executions\n"
                "   with one arbitrary payload opening. Tests with no matches are included.",
                "A typed native context preserves the semantic relation between the two\n"
                "   compiled programs. At ground type their observations agree for every script.")
            content = replace_once(content, "Focus Routes Realization Search Reflection ", "Focus ")
            content = content[:content.index("Theorem literal_single_opening ")]
            content = replace_once(content, "Lemma same_scripts m n", """Definition observation_code o :=
 match o with Replay.yes => UHalt UTru | Replay.no => UHalt UFls | Replay.error => UErr end.
Lemma valid_observation o : term_obs (observation_code o).
Proof. destruct o;unfold term_obs;tauto. Qed.
Lemma same_scripts m n""")
            content = content.replace("(ans o)", "(observation_code o)").replace("(s,ans o)", "(s,observation_code o)").replace("(ans_observed o)", "(valid_observation o)")
            content = replace_once(content,"Import ListNotations.", "From Revive.FreshParam.Codex.Nominal Require Replay.\nImport ListNotations.")
        (dest / f"{mod}.v").write_text(content)
    for file in ["Protocol", "Dispatcher", "Reading", "Methods", "Twin", "TwinMethods", "CompilerParameters",
                 "TwinSpines", "TwinWorld", "TwinHead", "TwinPackets", "TwinClosure", "TwinWire", "TwinSimulation", "Exposure", "TwinReading", "TwinRecognition", "TwinRealization", "TwinAdequacy"]:
        (dest / f"{file}.v").write_text((here / f"{file}.v.in").read_text())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    instantiate(parser.parse_args().destination)
