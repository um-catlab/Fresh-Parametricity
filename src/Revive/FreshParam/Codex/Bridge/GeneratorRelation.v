(* The native generator realizes the abstract generator interface at D =
   the open-sum relation. In particular each value-type instantiation may
   supply its own arbitrary binary relation on X. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Bridge Require Import TTCompat WrapperSubst.
Require Revive.FreshParam.Codex.Bridge.AbstractAlgebra Revive.FreshParam.Codex.Bridge.NativeAlgebra.
Require Revive.FreshParam.Codex.Bridge.AlgebraAdequacy.

Section realizability.
Context `{fplG Σ}.
Lemma value_instance A X δ p :
 tV true (subst_vty (scons X var_vty) var_cty A) δ p ⊣⊢ tV true A (kconsV (tV true X δ) δ) p.
Proof.
 apply (proj1 (ksubst true)).
 - intros [|n] q;cbn; [|reflexivity]. iSplit;iIntros "#H"; [iModIntro;done|done].
 - intros n q; reflexivity.
Qed.
Theorem native_generator δ :
 ⊢ tV true AbstractAlgebra.abstract_generator (kconsV (tV true TOSum δ) δ)
     (NativeAlgebra.native,NativeAlgebra.native).
Proof.
 rewrite -(value_instance AbstractAlgebra.abstract_generator TOSum)
   AlgebraAdequacy.instantiated_generator.
 iPoseProof (proj1 raw_fundamental _ _ _ _ (NativeAlgebra.native_typed [] []) eq_refl) as "#H".
 let close := constr:(Close var_vty var_cty var_vl) in iSpecialize ("H" $! δ close close with "[]").
 { iIntros "!>" ([|i] A Hi);discriminate. }
 iExact "H".
Qed.
End realizability.
Print Assumptions native_generator.
