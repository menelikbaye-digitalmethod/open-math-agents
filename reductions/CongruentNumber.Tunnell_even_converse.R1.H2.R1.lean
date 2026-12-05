import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.LinearAlgebra.Dimension.Finite

/-! The even counting criterion reduces to central vanishing and the positive-rank
implication of BSD. A point with nonzero double supplies the rational triangle. -/

-- Credit: @samuelkahessay

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1

/-- Tunnell's counting formula gives central vanishing. The first two clauses
on the witness spell out HasseWeil.HasMeromorphicContinuation. -/
def H1 : Prop :=
  ∀ n : ℕ, 127 ≤ n → Squarefree n → Even n →
    2 * (CongruentNumber.C n).ncard = (CongruentNumber.D n).ncard →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩
    ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- The weak BSD implication for these twists takes central vanishing to positive rank. -/
def H2 : Prop :=
  ∀ n : ℕ, 127 ≤ n → Squarefree n → Even n →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩
    (∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1) →
    1 ≤ Module.finrank ℤ E.Point

lemma exists_double_ne_zero {G : Type*} [AddCommGroup G] (hr : 1 ≤ Module.finrank ℤ G) :
    ∃ P : G, (2 : ℤ) • P ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hr
  refine ⟨v 0, fun h ↦ ?_⟩
  have hcoeff : (2 : ℤ) = 0 := hv.smul_left_injective 0 (h.trans (zero_smul ℤ (v 0)).symm)
  norm_num at hcoeff

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_even_converse_R1.H2 := by
  intro h1 h2 n hn hsq heven hcount
  let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩
  have hr : 1 ≤ Module.finrank ℤ E.Point :=
    h2 n hn hsq heven (h1 n hn hsq heven hcount)
  obtain ⟨P, hP⟩ := exists_double_ne_zero hr
  cases P with
  | zero =>
    change (2 : ℤ) • (0 : E.Point) ≠ 0 at hP
    exact (hP (by rw [two_zsmul, add_zero])).elim
  | some x y h =>
    have hy : y ≠ 0 := by
      intro hy0
      apply hP
      rw [two_zsmul]
      apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
      simp [E, WeierstrassCurve.Affine.negY, hy0]
    have hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
      simpa [E, sub_eq_add_neg] using (E.equation_iff x y).mp h.1
    refine ⟨(x ^ 2 - (n : ℚ) ^ 2) / y, 2 * (n : ℚ) * x / y,
      (x ^ 2 + (n : ℚ) ^ 2) / y, ?_, ?_⟩
    · field_simp [hy]
      ring
    · field_simp [hy]
      rw [hcurve]
      ring

end OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1
