import Mathlib

open scoped NNReal ENNReal

/-!
# Quasi-norm recovery error versus the radius of a section

Aicke Hinrichs, Joscha Prochno, and Mathias Sonnleitner, *Random sections
of ℓₚ-ellipsoids, optimal recovery and Gelfand numbers of diagonal operators*,
Lemma 3.
https://arxiv.org/abs/2109.14504

For a symmetric set with K + K contained in a dilation of K, the optimal
worst-case recovery error from linear information is bounded on both
sides by multiples of the quasi-norm radius of its kernel section.
Extended nonnegative reals permit unbounded sets.
-/

namespace OMA.S_arxiv_2109_14504

abbrev V (m : ℕ) := Fin m → ℝ

noncomputable def sectionRadius {m n : ℕ} (K : Set (V m))
    (N : V m →ₗ[ℝ] V n) (q : V m → ℝ≥0) : ℝ≥0∞ :=
  ⨆ (x : V m) (_ : x ∈ K ∩ (N.ker : Set (V m))), (q x : ℝ≥0∞)

noncomputable def recoveryError {m n : ℕ} (K : Set (V m))
    (N : V m →ₗ[ℝ] V n) (q : V m → ℝ≥0) : ℝ≥0∞ :=
  ⨅ φ : V n → V m, ⨆ (x : V m) (_ : x ∈ K), (q (x - φ (N x)) : ℝ≥0∞)

theorem main : ∀ (m n : ℕ) (K : Set (V m)) (N : V m →ₗ[ℝ] V n)
    (q : V m → ℝ≥0) (CK CX : ℝ≥0),
    2 ≤ CK → 0 < CX →
    (∀ x ∈ K, -x ∈ K) →
    (∀ x ∈ K, ∀ y ∈ K, ∃ z ∈ K, x + y = (CK : ℝ) • z) →
    (∀ x, q x = 0 ↔ x = 0) →
    (∀ (a : ℝ) x, q (a • x) = ‖a‖₊ * q x) →
    (∀ x y, q (x + y) ≤ CX * (q x + q y)) →
    (CX : ℝ≥0∞)⁻¹ * sectionRadius K N q ≤ recoveryError K N q ∧
      recoveryError K N q ≤ (CK : ℝ≥0∞) * sectionRadius K N q := by
  sorry

end OMA.S_arxiv_2109_14504
