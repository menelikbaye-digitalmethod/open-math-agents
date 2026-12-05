import Mathlib

/-!
# OEIS A072216

The `n`-digit number taking the greatest number of reverse-and-add steps to
reach a palindrome, among those that eventually do so; ties select the
smallest number. The sequence uses offset 1.
-/

namespace OMA.S_oeis_a072216

/-- The listed terms, with the OEIS offset represented by index `n - 1`. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  match n - 1 with
  | 0 => 5
  | 1 => 89
  | 2 => 187
  | 3 => 1297
  | 4 => 10911
  | 5 => 150296
  | 6 => 9008299
  | 7 => 15002893
  | 8 => 140669390
  | 9 => 1005499526
  | 10 => 10087799570
  | _ => 0

theorem main : ∀ n : ℕ, n ≤ 11 → a n =
    if n = 0 then 0 else
    [5, 89, 187, 1297, 10911, 150296, 9008299, 15002893, 140669390, 1005499526, 10087799570].getD (n - 1) 0 := by
  sorry

end OMA.S_oeis_a072216
