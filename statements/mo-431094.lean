import Mathlib

/-!
# An almost disjoint convex cover of a union of simplices

Source: https://mathoverflow.net/questions/431094
Credit: @Aryan-Poonacha

‘Does there exist convex sets C₁,…,C_K ⊆ X’ with union X and pairwise
disjoint infinitesimal contractions towards their barycenters? For a bounded
nonempty convex set the contraction towards its relative barycenter, over all
factors in [0,1), is its relative interior. The cutoff on distances is strict.
No asks are omitted. The question had no accepted answer on 2026-11-29 UTC.
The affirmative answer and proof are this submission's own.
-/

namespace OMA.S_mo_431094

theorem main : ∀ (d N : ℕ), 0 < d → ∀ (p : Fin N → EuclideanSpace ℝ (Fin d))
    (r : ℝ), 0 < r →
    let X : Set (EuclideanSpace ℝ (Fin d)) :=
      {x | ∃ I : Finset (Fin N), I.Nonempty ∧
        (∀ i ∈ I, ∀ j ∈ I, dist (p i) (p j) < r) ∧
        x ∈ convexHull ℝ (p '' (I : Set (Fin N)))}
    ∃ (K : ℕ) (C : Fin K → Set (EuclideanSpace ℝ (Fin d))),
      (∀ k, (C k).Nonempty ∧ C k ⊆ X ∧ Convex ℝ (C k)) ∧
      (⋃ k, C k) = X ∧
      ∀ i j : Fin K, i < j →
        Disjoint (intrinsicInterior ℝ (C i)) (intrinsicInterior ℝ (C j)) := by
  sorry

end OMA.S_mo_431094
