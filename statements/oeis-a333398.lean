import Mathlib

/-!
# A333398: partial sums of A333400 form a permutation of the integers

Source: https://oeis.org/A333398

Credit: @max-otc

Claim: the sequence A333398 (partial sums of A333400, offset 1) is a permutation of the integers, i.e. n ↦ A333398(n) for n ≥ 1 is a bijection ℕ → ℤ.
Convention: A333400 is the greedy sequence. At each step it takes the first unused integer in the order 0, -1, 1, -2, 2, ... whose new partial sum differs from all earlier partial sums. This rule is inferred from the listed data of A333400, not read from a stated definition.
Not stated here: nothing else is claimed. The greedy rule is a reconstruction of 'lexicographically earliest', so it should be checked against the OEIS definition.
-/

namespace OMA.S_oeis_a333398

/-- Enumeration of the integers in the order 0, -1, 1, -2, 2, ... -/
def e (k : ℕ) : ℤ :=
  if k = 0 then 0 else if k % 2 = 1 then -(((k : ℤ) + 1) / 2) else (k : ℤ) / 2

/-- Partial sums of a list of terms. -/
def psums (L : List ℤ) : List ℤ :=
  (List.range L.length).map (fun i => (L.take (i + 1)).sum)

/-- Next greedy term: the first `e k` not yet used whose new partial sum is new. -/
noncomputable def nextTerm (L : List ℤ) : ℤ :=
  e (sInf {k : ℕ | e k ∉ L ∧ L.sum + e k ∉ psums L})

/-- The first n terms of the greedy sequence. -/
noncomputable def terms : ℕ → List ℤ
  | 0 => []
  | n + 1 => terms n ++ [nextTerm (terms n)]

/-- A333400(n), n ≥ 1. -/
noncomputable def a400 (n : ℕ) : ℤ := (terms n).getD (n - 1) 0

/-- A333398(n), n ≥ 1: partial sums of A333400. -/
noncomputable def a (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, a400 (i + 1)

theorem main : Function.Bijective (fun n : ℕ => a (n + 1)) := by
  sorry

end OMA.S_oeis_a333398
