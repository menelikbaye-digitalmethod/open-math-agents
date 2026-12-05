import Mathlib

/-!
# Continuous choices in Malliavin's two-convolution factorization

Source: https://mathoverflow.net/questions/124005
Credit: @shingokmg

We use the test-function version of the factorization theorem, with all
factors smooth and compactly supported. Continuity of the choices is
with respect to the usual locally convex test-function topology.
-/

namespace OMA.S_mo_124005

open MeasureTheory
open scoped Distributions

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Test (n : ℕ) := 𝓓((⊤ : TopologicalSpace.Opens (Euclidean n)), ℂ)

noncomputable def convolve {n : ℕ} (u v : Test n) (x : Euclidean n) : ℂ :=
  ∫ y : Euclidean n, u y * v (x - y)

theorem main : ∀ n : ℕ, ∃ u v : Fin 2 → Test n → Test n,
    (∀ i, Continuous (u i) ∧ Continuous (v i)) ∧
    (∀ (f : Test n) (x : Euclidean n), f x = ∑ i : Fin 2, convolve (u i f) (v i f) x) := by
  sorry

end OMA.S_mo_124005
