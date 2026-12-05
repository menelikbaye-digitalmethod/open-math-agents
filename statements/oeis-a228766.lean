import Mathlib

/-!
# A228766: Number of undirected circular permutations i_1,...,i_{n-1} of 1,...,n-1 with i_1 + i_2, i_2 + i_3, ..., i_{n-2} + i_{n-1}, i_{n-1} + i_1 pairwise distinct modulo n.

Source: https://oeis.org/A228766
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A228766 (Zhi-Wei Sun, Sep 03 2013), first sentence:
Conjecture: a(n) > 0 for all n > 3.

Conventions:
* The sequence has offset 3 (data 0, 1, 1, 1, 1, 12, 21, 74, 309, 1376, 5016, 27198, ...).
* Write n = m + 2 with m >= 2. A circular permutation i_1, ..., i_{n-1} of 1, ..., n-1 is given by
  a permutation s of `Fin (m + 1)` via i_{k+1} = s(k) + 1; the successor of the last index is the
  first one (the addition `k + 1` in `Fin (m + 1)` wraps around). The sums i_k + i_{k+1} are
  pairwise distinct modulo n when the map sending k to the sum modulo n is injective. a(n) > 0
  says that such a circular permutation exists.
* Only the first sentence of the conjecture (about this sequence) is formalized.
-/

namespace OMA.S_oeis_a228766

/-- The conjecture recorded in A228766. -/
theorem main : ∀ m : ℕ, 2 ≤ m → ∃ s : Equiv.Perm (Fin (m + 1)), Function.Injective
    (fun k : Fin (m + 1) => ((s k).val + 1 + ((s (k + 1)).val + 1)) % (m + 2)) := by
  sorry

end OMA.S_oeis_a228766
