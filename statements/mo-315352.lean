import Mathlib

/-!
# Generating multiset selections in order of their sums
Source: https://mathoverflow.net/questions/315352

Recursively enumerate selections from the tail. Adding the head shifts
every total by the same amount, so the two ordered lists can be merged
in linear time in their combined length. Cached sums make each merge
comparison constant in arithmetic operations. Repeated input values
retain their positional multiplicities.
-/

namespace OMA.S_mo_315352

def bySum : List ℤ → List (ℤ × List ℤ)
  | [] => [(0, [])]
  | a :: xs =>
    let tail := bySum xs
    tail.merge (tail.map fun (s, ys) => (a + s, a :: ys)) fun u v => u.1 ≤ v.1

def selections (xs : List ℤ) : List (List ℤ) :=
  ((bySum xs).map Prod.snd).filter (· ≠ [])

theorem main : ∀ xs : List ℤ,
    (selections xs).Perm (xs.sublists.filter (· ≠ [])) ∧
    (selections xs).Pairwise (fun a b => a.sum ≤ b.sum) := by
  sorry

end OMA.S_mo_315352
