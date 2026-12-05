import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- The degree polynomial on the lattice spanned by the identity and Frobenius.
-- Silverman, The Arithmetic of Elliptic Curves, III.6 and V.1.
-- For separable combinations, degree counts geometric points of the kernel.
open WeierstrassCurve
open scoped Classical

def H1 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic],
    ∃ (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (t : ℤ),
      (∀ x, σ x = x ^ Nat.card F) ∧
      (∀ m n : ℤ, 0 ≤ m ^ 2 - t * m * n + (Nat.card F : ℤ) * n ^ 2) ∧
      ∀ m n : ℤ, (m : F) ≠ 0 →
        m ^ 2 - t * m * n + (Nat.card F : ℤ) * n ^ 2 =
        (Nat.card {P : (W.baseChange (AlgebraicClosure F)).toAffine.Point //
          m • P = n • (Affine.Point.map (W' := W) σ P)} : ℤ)

-- The points fixed by the field Frobenius descend to the base field.
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic]
    (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F),
    (∀ x, σ x = x ^ Nat.card F) →
    Nat.card {P : (W.baseChange (AlgebraicClosure F)).toAffine.Point //
      P = Affine.Point.map (W' := W) σ P} = Nat.card W.toAffine.Point

-- Discriminant bound for an integral binary quadratic form with leading coefficient one.
def H3 : Prop :=
  ∀ (q : ℕ) (t : ℤ), (∀ m n : ℤ, 0 ≤ m^2 - t*m*n + (q : ℤ)*n^2) →
    |(t : ℝ)| ≤ 2 * Real.sqrt (q : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hd hf hb F _ _ W _
  obtain ⟨σ, t, hσ, hpos, hk⟩ := hd F W
  have h := hk 1 1 (by simp)
  simp only [one_zsmul, one_pow, mul_one, hf F W σ hσ] at h
  have ht : (Nat.card F : ℤ) + 1 - Nat.card W.toAffine.Point = t := by omega
  have hr : (Nat.card F : ℝ) + 1 - Nat.card W.toAffine.Point = t := by exact_mod_cast ht
  rw [hr]
  exact hb _ _ hpos

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
