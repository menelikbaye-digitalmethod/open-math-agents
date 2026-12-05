import Mathlib

/-!
# OEIS A393217: perfect powers m^k sharing no digit with k^m

Source: https://oeis.org/A393217
Credit: Sudharsan Rajendiran

A393217 lists, in increasing order, the perfect powers `m^k` with `m, k > 1` such that no
(decimal) digit of `m^k` is present in `k^m`. It starts 8, 9, 49, 64, 81, 128, 343, ...; for
instance 64 is a term via `4^3` (digits of 64 avoid those of `3^4 = 81`), even though `2^6` does not
work. The OEIS entry conjectures that for `n > 20`, `a(n)` is of the form `10^k` or `m^10`.

Conventions: a number `x` is a term if there exist `m, k > 1` with `x = m^k` and the sets of
base-10 digits of `m^k` and of `k^m` disjoint. With offset 1, `a(n) = Nat.nth IsTerm (n - 1)` and the
claim is stated for all `n > 20`. (Should the set of terms be finite, `Nat.nth` returns 0 past its end,
and `0 = 0^10`, so those indices are vacuous.)
-/

namespace OMA.S_oeis_a393217

/-- `x` is a term of A393217: `x = m^k` with `m, k > 1` and no digit of `m^k` occurs in `k^m`. -/
def IsTerm (x : ℕ) : Prop :=
  ∃ m k : ℕ, 1 < m ∧ 1 < k ∧ x = m ^ k ∧
    Disjoint (Nat.digits 10 (m ^ k)).toFinset (Nat.digits 10 (k ^ m)).toFinset

/-- A393217(n) for `n ≥ 1`: the `n`-th term in increasing order. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsTerm (n - 1)

theorem main :
    ∀ n : ℕ, 20 < n → (∃ k : ℕ, a n = 10 ^ k) ∨ ∃ m : ℕ, a n = m ^ 10 := by
  sorry

end OMA.S_oeis_a393217
