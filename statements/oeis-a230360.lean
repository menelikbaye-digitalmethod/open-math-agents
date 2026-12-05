import Mathlib

/-!
# OEIS A230360: base-4 n-digit numbers with only binary digits in bases 3 and 4

Source: https://oeis.org/A230360
Credit: Sudharsan Rajendiran

A230360(n) is the number of base-4 `n`-digit numbers requiring only binary digits (0 and 1) in
bases 3 and 4 (0 is included, as a 1-digit number). The entry (James G. Merickel, Oct 2013)
says that it appears unlikely, empirically, that this sequence has
a last positive term. We state this reading: for every `N` there is `n > N` with `a n > 0`.

Conventions: offset 1; `m` has `n` base-4 digits iff `m < 4^n` and (`n = 1` or `4^(n-1) ≤ m`),
so that 0 counts as a 1-digit number, matching `a(1) = 2`. Only binary digits in base `b` means
every element of `Nat.digits b m` is at most 1. This reproduces the data for `n ≤ 18`.
-/

namespace OMA.S_oeis_a230360

/-- All base-`b` digits of `m` are 0 or 1. -/
def BinaryIn (b m : ℕ) : Prop := ∀ d ∈ Nat.digits b m, d ≤ 1

instance (b m : ℕ) : Decidable (BinaryIn b m) := by unfold BinaryIn; infer_instance

/-- A230360(n): the number of base-4 `n`-digit numbers with only digits 0, 1 in bases 3 and 4. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (4 ^ n)).filter
    (fun m => (n = 1 ∨ 4 ^ (n - 1) ≤ m) ∧ BinaryIn 3 m ∧ BinaryIn 4 m)).card

theorem main : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ 0 < a n := by
  sorry

end OMA.S_oeis_a230360
