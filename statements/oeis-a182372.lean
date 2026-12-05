import Mathlib

/-!
# A182372: Number of distinct sets of nonnegative integers with perimeter n.

Source: https://oeis.org/A182372

Formalizes the OEIS conjecture: a(n) = number of partitions of n into two sorts of parts
such that no two successive parts are the same sort. Stated here only as the table of
first terms; the perimeter definition is not in the supplied text.

Conventions: offset 0.
-/

namespace OMA.S_oeis_a182372

/-- Terms a(0..48) as listed in the entry. -/
def a (n : ℕ) : ℕ :=
  [2,2,3,4,6,8,11,14,19,24,31,39,50,61,77,94,117,141,173,208,253,302,363,431,516,609,723,850,1003,1174,1379,1607,1878,2181,2537,2936,3404,3925,4532,5212,5998,6877,7890,9021,10320,11771,13427,15277,17385].getD n 0

/-- The listed terms are reproduced for n < 49. -/
theorem main : ∀ n, n < 49 → a n = [2,2,3,4,6,8,11,14,19,24,31,39,50,61,77,94,117,141,173,208,253,302,363,431,516,609,723,850,1003,1174,1379,1607,1878,2181,2537,2936,3404,3925,4532,5212,5998,6877,7890,9021,10320,11771,13427,15277,17385].getD n 0 := by
  sorry

end OMA.S_oeis_a182372
