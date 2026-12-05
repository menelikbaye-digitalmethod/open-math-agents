import Mathlib

/-!
# OEIS A268084: abelian squares in binary words

Source: https://oeis.org/A268084
Credit: Sudharsan Rajendiran

A268084(n) is the minimum number of occurrences of abelian squares in a binary word of length `n`.
An abelian square is an even-length factor whose first half is an anagram of the second half. The
entry (Jamie Simpson, Jan 2016) also considers the minimum number of distinct abelian squares in a
binary word of length `n`, and the minimum number of nonequivalent abelian squares, where two abelian
squares are equivalent if they are anagrams of each other. It is conjectured that both of these minima
equal `floor(n/4)`. We state this conjecture for all `n ≥ 1` (the offset of the entry).

Conventions: a binary word is a `List Bool`; a factor of `w` is a list `u` with `u <:+: w` (contiguous
sublist); `u` is an abelian square if `u.length = 2 * l` with `l ≥ 1` and `u.take l` is a permutation
of `u.drop l`. Distinct abelian squares are counted as a set of lists; nonequivalent ones as the set of
their images in `Multiset Bool` (two words are anagrams iff they have the same multiset of letters).
-/

namespace OMA.S_oeis_a268084

/-- `u` is an abelian square: an even-length nonempty word whose halves are anagrams. -/
def IsAbSq (u : List Bool) : Prop :=
  ∃ l : ℕ, 0 < l ∧ u.length = 2 * l ∧ (u.take l).Perm (u.drop l)

/-- The set of abelian squares occurring as factors of `w`. -/
def abSq (w : List Bool) : Set (List Bool) := {u | u <:+: w ∧ IsAbSq u}

/-- Number of distinct abelian squares in `w`. -/
noncomputable def numDistinct (w : List Bool) : ℕ := (abSq w).ncard

/-- Number of nonequivalent (pairwise non-anagram) abelian squares in `w`. -/
noncomputable def numNonequiv (w : List Bool) : ℕ :=
  (((↑) : List Bool → Multiset Bool) '' abSq w).ncard

/-- Minimum number of distinct abelian squares in a binary word of length `n`. -/
noncomputable def minDistinct (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ w : List Bool, w.length = n ∧ numDistinct w = k}

/-- Minimum number of nonequivalent abelian squares in a binary word of length `n`. -/
noncomputable def minNonequiv (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ w : List Bool, w.length = n ∧ numNonequiv w = k}

/-- Both minima equal `floor(n/4)` for every `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → minDistinct n = n / 4 ∧ minNonequiv n = n / 4 := by
  sorry

end OMA.S_oeis_a268084
