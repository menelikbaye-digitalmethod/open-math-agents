import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2
import Mathlib

/-! A bounded two-power descent for the rational analytic rank-zero step.
The two inputs are separation by division on rational points and a uniform
bound on their finite descent quotients. The group argument permits rational
two-power torsion and needs no finite-generation instance. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2

open WeierstrassCurve

/-- A point divisible over the rationals by every power of two is torsion.
This is a height-descent input independent of the L-function. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (P : E.Point),
    (∀ n : ℕ, ∃ Q : E.Point, (2 ^ n : ℕ) • Q = P) → IsOfFinAddOrder P

/-- A uniform bound on the sizes of the two-power descent quotients. An
embedding into a finite set expresses both finiteness and the bound. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (¬ ∃ (d : ℕ) (v : VariableChange ℚ), Squarefree d ∧
      E = v • (⟨0, 0, 0, -(d : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∃ B : ℕ, ∀ n : ℕ,
      Nonempty ((E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range) ↪ Fin B)

private lemma factorial_smul_mem {A : Type*} [AddCommGroup A] (S : AddSubgroup A)
    (B : ℕ) (e : (A ⧸ S) ↪ Fin B) (P : A) : B.factorial • P ∈ S := by
  classical
  let : Fintype (A ⧸ S) := Fintype.ofInjective e e.injective
  have hcard : Fintype.card (A ⧸ S) ≤ B := by
    simpa using Fintype.card_le_of_injective e e.injective
  obtain ⟨k, hk⟩ := Nat.dvd_factorial Fintype.card_pos hcard
  have hz : (QuotientAddGroup.mk' S) (B.factorial • P) = 0 := by
    rw [map_nsmul, hk, Nat.mul_comm, mul_smul, card_nsmul_eq_zero, nsmul_zero]
  exact (QuotientAddGroup.eq_zero_iff _).mp hz

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2.H1 := by
  intro hsep hbound E _ L hfamily hL hord P
  obtain ⟨B, hB⟩ := hbound E L hfamily hL hord
  have hdiv (n : ℕ) : ∃ Q : E.Point, (2 ^ n : ℕ) • Q = B.factorial • P := by
    obtain ⟨e⟩ := hB n
    exact factorial_smul_mem (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range B e P
  obtain ⟨m, hm, hP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hsep E _ hdiv)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨m * B.factorial, Nat.mul_pos hm (Nat.factorial_pos B), by rwa [mul_smul]⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2
