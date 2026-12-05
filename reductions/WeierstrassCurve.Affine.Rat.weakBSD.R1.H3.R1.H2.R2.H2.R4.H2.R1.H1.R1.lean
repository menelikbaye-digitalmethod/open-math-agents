import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1

-- Deuring's character and the Euler factors of the quartic twist.
def H1 : Prop := ∀ (A : ℤ), A ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
    ∃ m : ℕ, 0 < m ∧ 4 ∣ m ∧
      ∃ χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ,
        let q := Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (∀ u : GaussianIntˣ, χ (q u.val) * GaussianInt.toComplex u.val = 1) ∧
        (∀ k : ℤ, IsUnit (q (k : GaussianInt)) →
          χ (q (k : GaussianInt)) = if k % 4 = 1 then 1 else -1) ∧
        let b := fun n : ℕ ↦
          (∑' z : GaussianInt, if z.norm = (n : ℤ) then χ (q z) * GaussianInt.toComplex z else 0) / 4
        ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → b (p^k) = (E.LFunction (p^k) : ℂ)

-- A norm sum divided by the unit count is the coefficient of an ideal series.
-- Unique factorization of ideals gives multiplicativity at coprime norms.
def H2 : Prop := ∀ (m : ℕ), 0 < m → 4 ∣ m →
  ∀ χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ,
    let q := Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
    (∀ u : GaussianIntˣ, χ (q u.val) * GaussianInt.toComplex u.val = 1)  →
    let b := fun n : ℕ ↦
          (∑' z : GaussianInt, if z.norm = (n : ℤ) then χ (q z) * GaussianInt.toComplex z else 0) / 4
    b 1 = 1 ∧ (∀ a b' : ℕ, a.Coprime b' → b (a*b') = b a * b b')

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1.H1 := by
  intro he hm A hA
  obtain ⟨m, hpos, h4, χ, hu, hz, hp⟩ := he A hA
  obtain ⟨hone, hmul⟩ := hm m hpos h4 χ hu
  exact ⟨m, hpos, h4, χ, hu, hz, hone, hmul, hp⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1
