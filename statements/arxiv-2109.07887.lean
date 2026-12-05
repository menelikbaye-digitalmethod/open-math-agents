import Mathlib.Analysis.InnerProductSpace.Basic

/-!
Arapura and Wang, Perverse sheaves on varieties with large fundamental groups,
Lemma 4.1. The assertion is pointwise, so V models a real tangent space, J its
complex structure, and R the Riemannian curvature tensor with its Kähler
symmetries. The two curvature signs are expressed using their numerators.
-/

namespace OMA.S_arxiv_2109_07887

abbrev Curvature (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ

theorem main : ∀ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : V →ₗ[ℝ] V) (R : Curvature V)
    (complex : ∀ x, J (J x) = -x)
    (skew₁ : ∀ x y z w, R x y z w = -R y x z w)
    (skew₂ : ∀ x y z w, R x y z w = -R x y w z)
    (bianchi : ∀ x y z w, R x y z w + R y z x w + R z x y w = 0)
    (kähler₁ : ∀ x y z w, R (J x) (J y) z w = R x y z w)
    (kähler₂ : ∀ x y z w, R x y (J z) (J w) = R x y z w),
    ((∀ x y, x ≠ 0 → (¬ ∃ a : ℝ, y = a • x) → R x y x y ≤ 0) →
      ∀ x y, x ≠ 0 → y ≠ 0 → R x (J x) y (J y) ≤ 0) ∧
    ((∀ x y, x ≠ 0 → (¬ ∃ a : ℝ, y = a • x) → R x y x y < 0) →
      ∀ x y, x ≠ 0 → y ≠ 0 → R x (J x) y (J y) < 0) := by
  sorry

end OMA.S_arxiv_2109_07887
