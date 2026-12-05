import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4
import Mathlib

/-! Separate the arithmetic of the Gaussian Hecke character of the quartic
twist from Hecke's cuspidal theta theorem. Summing over Gaussian elements and
dividing by four is equivalent to summing over principal ideals: the finite
character cancels the unit action on the weight-one coefficient. The
restriction to rational integers cancels the quadratic character of ℚ(i)
in the nebentypus. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1

open scoped BigOperators

/-- The arithmetic comparison with a Gaussian character, including the bad
Euler factors. Multiplicativity and the normalization of the norm-sums are
formulated independently of the existence of a modular form. -/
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
        b 1 = 1 ∧ (∀ a b' : ℕ, a.Coprime b' → b (a*b') = b a * b b') ∧
        ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → b (p^k) = (E.LFunction (p^k) : ℂ)

/-- Weight-two Gaussian theta theorem for a character of infinity type one
with trivial resulting nebentypus. A modulus containing the conductor with
no new prime factors gives the same series; extra factors are allowed here
because deletion of Euler factors preserves cuspidality at a higher level. -/
def H2 : Prop := ∀ (m : ℕ), 0 < m → 4 ∣ m →
    ∀ χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ,
      let q := Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
      (∀ u : GaussianIntˣ, χ (q u.val) * GaussianInt.toComplex u.val = 1) →
      (∀ k : ℤ, IsUnit (q (k : GaussianInt)) →
        χ (q (k : GaussianInt)) = if k % 4 = 1 then 1 else -1) →
      ∃ N : ℕ, 0 < N ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
          ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
            (∑' z : GaussianInt, if z.norm = (n : ℤ) then χ (q z) * GaussianInt.toComplex z else 0) / 4

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4.H2 := by
  intro arithmetic theta A hA
  obtain ⟨m, hm, h4, χ, hunit, hint, hone, hmult, hpow⟩ := arithmetic A hA
  obtain ⟨N, hN, f, hcoeff⟩ := theta m hm h4 χ hunit hint
  refine ⟨N, hN, f, (hcoeff 1).trans hone, ?_, ?_⟩
  · intro a b hab
    rw [hcoeff, hcoeff, hcoeff]
    exact hmult a b hab
  · intro p hp k hk
    exact (hcoeff _).trans (hpow p hp k hk)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1
