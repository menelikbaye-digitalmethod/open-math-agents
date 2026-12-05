import Mathlib

/-!
# OEIS A330288: a(4)=10 is the only even term

Source: https://oeis.org/A330288

Credit: @max-otc

Claim: for n ≥ 1, a(n) is even if and only if n = 4.
Conventions: offset 1. The list starts as 1..n. Each step takes the smallest odd value o and the smallest even value e. It deletes all copies of both and appends o*(count of o) + e*(count of e), which is the sum 'with multiplicity'. This reading reproduces a(4)=10 and a(5)=15. Each step shortens the list, so n steps are enough, and a stuck list is left unchanged. a(n) is the maximum of the final list.
Not stated here: the growth remark a(n) ~ 5n (a separate, vague claim by another author).
-/

namespace OMA.S_oeis_a330288

/-- One step of the process on a list (as a multiset). -/
def step (l : List ℕ) : List ℕ :=
  match (l.filter (fun x => x % 2 == 1)).min?, (l.filter (fun x => x % 2 == 0)).min? with
  | some o, some e =>
      (l.filter (fun x => x ≠ o ∧ x ≠ e)) ++ [o * l.count o + e * l.count e]
  | _, _ => l

/-- a(n): run the process on 1..n (n steps suffice), then take the largest element. -/
def a (n : ℕ) : ℕ := ((step^[n]) (List.range' 1 n)).foldr max 0

theorem main : ∀ n : ℕ, 1 ≤ n → (a n % 2 = 0 ↔ n = 4) := by
  sorry

end OMA.S_oeis_a330288
