import Mathlib

/-!
# Quadratic refinements on a graded direct sum

Álvaro Muñiz-Brea, *Lagrangian cobordisms and K-theory of symplectic bielliptic
surfaces*, Lemma B.2.
https://arxiv.org/abs/2403.17098

A symmetric bilinear pairing into an abelian group is the polarization of
a map on the graded direct sum when each graded piece has such a map.
The explicit refinement sums the individual maps and adds the pairing
of each pair of components in increasing degree order.
-/

namespace OMA.S_arxiv_2403_17098

open scoped DirectSum

variable (V : ℤ → Type*) [∀ i, AddCommGroup (V i)] {W : Type*} [AddCommGroup W]

def partialRefinement
    (B : (⨁ i, V i) →+ (⨁ i, V i) →+ W) (H : ∀ i, V i → W)
    (s : Finset ℤ) (x : ⨁ i, V i) : W :=
  (∑ i ∈ s, H i (x i)) +
    ∑ i ∈ s, ∑ j ∈ s,
      if i < j then B (DirectSum.of V i (x i)) (DirectSum.of V j (x j)) else 0

noncomputable def refinement
    (B : (⨁ i, V i) →+ (⨁ i, V i) →+ W) (H : ∀ i, V i → W)
    (x : ⨁ i, V i) : W := by
  classical
  exact partialRefinement V B H x.support x

theorem main : ∀ (B : (⨁ i, V i) →+ (⨁ i, V i) →+ W) (H : ∀ i, V i → W),
    (∀ x y, B x y = B y x) →
    (∀ i (a b : V i), H i (a + b) =
      H i a + H i b + B (DirectSum.of V i a) (DirectSum.of V i b)) →
    ∀ x y, refinement V B H (x + y) =
      refinement V B H x + refinement V B H y + B x y := by
  sorry

end OMA.S_arxiv_2403_17098
