import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3
import Mathlib

-- Credit: @theopavlove

/-! Separate the nonzero entire continuation over the rationals from the
conditional bound on the corrected rank in analytic orders at least two.
Finiteness and nonnegativity of the analytic order are consequences of the
first statement, not part of the arithmetic input. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1

open WeierstrassCurve

/-- The rational modularity input: a nonzero entire continuation. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
  ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L ∧ ∃ z : ℂ, L z ≠ 0

/-- The arithmetic bound, assuming the finite central order is at least two. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) ≤ a + 1

private theorem finite_order {L : ℂ → ℂ} (hL : ∀ z, AnalyticAt ℂ L z)
    (hnonzero : ∃ z : ℂ, L z ≠ 0) : ∃ a : ℕ, meromorphicOrderAt L 1 = a := by
  have ha : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    obtain ⟨z, hz⟩ := hnonzero
    have hA : AnalyticOnNhd ℂ L Set.univ := fun x _ ↦ hL x
    have hZ : AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ := fun _ _ ↦ analyticAt_const
    exact hz (congrFun (hA.eq_of_eventuallyEq hZ (analyticOrderAt_eq_top.mp htop)) z)
  refine ⟨analyticOrderNatAt L 1, ?_⟩
  rw [(hL 1).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt ha]
  simp

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro h1 h2 E hE hhigh
  obtain ⟨L, hL, hnz⟩ := h1 E
  obtain ⟨a, ha⟩ := finite_order hL.1 hnz
  have hmer := hL.hasMeromorphicContinuation
  have h₂ : 2 ≤ a := by
    by_contra! h
    have hsmall : a = 0 ∨ a = 1 := by omega
    exact hhigh ⟨L, hmer, hsmall.imp (fun h₀ ↦ by simpa [h₀] using ha)
      (fun h₁ ↦ by simpa [h₁] using ha)⟩
  exact ⟨L, a, hmer, ha, h2 E L a hmer ha h₂⟩

/-- With such a continuation available, the arithmetic branch is also necessary.
Changing the continuation at its isolated exceptional points cannot remove it. -/
theorem bound_iff (h1 : H1) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H1 ↔ H2 := by
  refine ⟨?_, main h1⟩
  intro h E hE L a hL ha ha₂
  have hhigh : ¬ ∃ F : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E F ∧
      (meromorphicOrderAt F 1 = 0 ∨ meromorphicOrderAt F 1 = 1) := by
    rintro ⟨F, hF, hs⟩
    rw [← meromorphicOrderAt_congr (hL.unique hF 1), ha] at hs
    rcases hs with h₀ | h₁ <;> norm_cast at * <;> omega
  obtain ⟨F, b, hF, hb, hbound⟩ := h E hhigh
  have he : (a : WithTop ℤ) = (b : WithTop ℤ) := ha.symm.trans
    ((meromorphicOrderAt_congr (hL.unique hF 1)).trans hb)
  norm_cast at he
  simpa only [he] using hbound

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1
