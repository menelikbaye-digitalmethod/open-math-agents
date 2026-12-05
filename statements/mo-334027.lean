import Mathlib

/-! # Traces of manifold-valued Sobolev maps
https://mathoverflow.net/questions/334027

We test the asserted inclusion on the compact Euclidean interval, with p = 1
and target an open submanifold of the Euclidean line (induced metric).
We use the one-dimensional integral representation of W^{1,1}: the canonical
continuous representative is a constant plus the indefinite integral of an
L¹ derivative. Its trace is its pair of endpoint values; for counting measure
on the boundary, a.e. membership is membership at both endpoints.
-/
namespace OMA.S_mo_334027
open MeasureTheory Set

noncomputable def rep (c : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ := c + ∫ t in (0 : ℝ)..x, v t

theorem main : ∀ (N : Set ℝ), IsOpen N → ∀ (c : ℝ) (v : ℝ → ℝ),
    IntegrableOn v (Icc 0 1) →
    (∀ᵐ x ∂volume.restrict (Icc 0 1), rep c v x ∈ N) →
    rep c v 0 ∈ N ∧ rep c v 1 ∈ N := by sorry
end OMA.S_mo_334027
