import Mathlib

/-!
# OEIS A109907: greatest prime of the form k*(a(n)-k)-1

Source: https://oeis.org/A109907

Credit: @max-otc

Starting with a(0) = 7, a(n+1) is the greatest prime of the form k*(a(n)-k)-1 with 1 ≤ k ≤ a(n)-1.
If no such prime exists the sequence ends. It is modelled as an Option-valued sequence, with none meaning the sequence has ended.
Conjecture: the sequence is infinite, i.e. it never ends.
Convention: offset 0, and k ranges over 1..a(n)-1 so that the product is positive.
-/

namespace OMA.S_oeis_a109907

/-- The set of primes of the form k*(m-k)-1 with 1 ≤ k ≤ m-1. -/
def cands (m : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 (m - 1)).image (fun k => k * (m - k) - 1)).filter Nat.Prime

/-- The next term: the greatest candidate prime, or none if there is no candidate. -/
def step (m : ℕ) : Option ℕ :=
  if (cands m).Nonempty then some ((cands m).sup id) else none

/-- The sequence, starting at 7, with none once it has ended. -/
def seq : ℕ → Option ℕ
  | 0 => some 7
  | n + 1 => (seq n).bind step

theorem main : ∀ n, seq n ≠ none := by
  sorry

end OMA.S_oeis_a109907
