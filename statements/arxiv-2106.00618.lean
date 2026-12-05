import Mathlib

/-!
# Disjoint representatives for countable families of free ultrafilters

István Juhász, Saharon Shelah, Lajos Soukup, and Zoltán Szentmiklóssy,
*Large strongly anti-Urysohn spaces exist*, Proposition 2.5.
https://arxiv.org/abs/2106.00618

A countable family in the Stone–Čech remainder of the natural numbers is discrete
exactly when the ultrafilters in the family admit pairwise disjoint member sets.
We use the ultrafilter model of the compactification, in which the remainder
consists of all ultrafilters except the principal ultrafilters at natural numbers.
-/

namespace OMA.S_arxiv_2106_00618

abbrev FreeUltrafilter := {u : Ultrafilter ℕ // ∀ n : ℕ, u ≠ pure n}

theorem main : ∀ (S : Set FreeUltrafilter) (hS : S.Countable),
    (∃ A : S → Set ℕ, (∀ u : S, A u ∈ u.val.val) ∧
      Pairwise (fun u v => Disjoint (A u) (A v))) ↔
    DiscreteTopology S := by
  sorry

end OMA.S_arxiv_2106_00618
