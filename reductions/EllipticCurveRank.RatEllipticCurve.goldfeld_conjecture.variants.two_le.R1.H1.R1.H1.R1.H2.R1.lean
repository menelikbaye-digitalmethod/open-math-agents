import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1
import Mathlib

open EllipticCurveRank Filter WeierstrassCurve
open scoped Topology Classical

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H2_R1

-- Smith's signed corank distribution, goldfeld:Theorem 1.2 and Lemma 14.1.
def H1 : Prop := ∀ E : RatEllipticCurve, Tendsto (fun H : ℕ ↦
  ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ 2 ≤ (let W := E.quadraticTwist d
        Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
          (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x}))}.ncard : ℝ) / H)
    atTop (𝓝 0)

-- Inject positive fundamental discriminants in this residue class into signed squarefree parameters.
def H2 : Prop := ∀ (P : ℤ → Prop) [DecidablePred P] (H : ℕ),
  ((Finset.Icc 1 H).filter fun a : ℕ ↦ a % 4 = 0 ∧ Squarefree (a / 4) ∧ (a / 4) % 4 ≠ 1 ∧ P ((a / 4 : ℕ) : ℤ)).card ≤
    {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ P d}.ncard

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1.H2 := by
  intro hstat hcount E
  let c (d : ℤ) := let W := E.quadraticTwist d
    Module.finrank ℤ W.Point + Nat.log 2 (Nat.card {x : W.tateShafarevich //
      (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x})
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hstat E)
  · exact Eventually.of_forall fun H ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · apply Eventually.of_forall
    intro H
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg H)
    have hsub : {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ 2 ≤ E.twistRank d} ⊆
        {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ 2 ≤ c d} := fun d h ↦
      ⟨h.1, h.2.1, h.2.2.trans (show E.twistRank d ≤ c d from Nat.le_add_right _ _)⟩
    exact_mod_cast (hcount (fun d ↦ 2 ≤ E.twistRank d) H).trans (Set.ncard_le_ncard hsub
      ((Set.finite_Icc (-(H:ℤ)) H).subset (fun _ h ↦ abs_le.mp h.1.2)))

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H2_R1
