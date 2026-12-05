import Mathlib

/-!
# A sum over binary tuples of bounded weight

Simen Westbye Moe, *On Stable Rationality of Polytopes*, Lemma 5.6.
https://arxiv.org/abs/2311.01144

A binary tuple is represented by the subset of positions at which it equals one.
The lemma sums half the number of zero positions, rounded down, over all subsets
of weight at most two less than the tuple length.
-/

namespace OMA.S_arxiv_2311_01144

theorem main : ∀ n : ℕ, 2 ≤ n →
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun s => s.card ≤ n - 2),
      (n - s.card) / 2) = 2 ^ (n - 2) * (n - 1) := by
  sorry

end OMA.S_arxiv_2311_01144
