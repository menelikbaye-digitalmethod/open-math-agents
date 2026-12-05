import Mathlib

/-!
# OEIS A127202: a(1)=1, a(2)=2; a(n) = the smallest positive integer not occurring earlier in the sequence such that gcd(a(n), a(n-1)) does not equal gcd(a(n-1), a(n-2)).

Source: https://oeis.org/A127202

Conjecture (N. J. A. Sloane, Mar 12 2017): the two lines in the graph are those of A283312.
The full conjecture is not stated here. This is only a basic supporting fact:
the terms are positive and pairwise distinct.
-/

namespace OMA.S_oeis_a127202

def nextTerm (l : List ℕ) : ℕ :=
  match l with
  | p :: q :: _ =>
    ((List.range ((l.foldl max 0) * (l.length + 4) + 2)).find?
      fun m => decide (0 < m ∧ m ∉ l ∧ Nat.gcd m p ≠ Nat.gcd p q)).getD 0
  | _ => 0

def build : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => nextTerm (build k) :: build k

/-- A127202 with offset 1. -/
def a (n : ℕ) : ℕ := if n ≤ 1 then n else (build (n - 2)).headD 0

theorem main : (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧ Set.InjOn a (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a127202
