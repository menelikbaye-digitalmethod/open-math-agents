import Mathlib

/-!
Mats Granvik asks whether unrepresentability by xy + yz + zx forces a zero,
and whether there are finitely many zeros. The author's program, displayed
values, and OEIS A389526 specify the first column and the odd-column range.
The recurrence follows the one in the A389524 statement by @blakestone-x.

Source: https://mathoverflow.net/questions/501319 (CC BY-SA 4.0).
-/

namespace OMA.S_mo_501319

def triangle (n k : ℕ) : ℤ :=
  if k = 0 then 0 else
  if k = 1 then (if n = 1 then 1 else 0) else
  if k ≤ n then
    1 + (∑ i : Fin (k - 1), triangle (n - (i.val + 1)) (k - 1)) -
      (∑ i : Fin (n - 1), triangle (i.val + 1) k)
  else 0
termination_by n
decreasing_by
  all_goals have := i.isLt
  all_goals omega

def oddColumnSum (n : ℕ) : ℤ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % 2 = 1), triangle n k

def represented (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = x*y + y*z + z*x

theorem main :
    (¬ ∀ n : ℕ, 0 < n → ¬ represented n → oddColumnSum n = 0) ∧
    {n : ℕ | 0 < n ∧ oddColumnSum n = 0}.Finite := by
  sorry

end OMA.S_mo_501319
