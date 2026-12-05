import Mathlib

/-!
# A228096: odd-digit numbers with no prime permutation of digits

Source: https://oeis.org/A228096
Credit: @max-otc

Claim: every term of A061810 (multiples of 3 with all odd digits) other than 3 is a term of A228096,
and a(n) ~ A061810(n) as n → ∞ (ratio tends to 1).
Conventions: both sequences have offset 1, with a n = Nat.nth P (n - 1); n ≥ 1 is the index.
Permutations of the decimal digits are taken as list permutations (all digits are odd, so no leading zeros).
-/

namespace OMA.S_oeis_a228096

/-- Membership in A228096: positive, all digits odd, no digit permutation is prime. -/
def P (n : ℕ) : Prop :=
  0 < n ∧ (∀ d ∈ Nat.digits 10 n, Odd d) ∧
    ∀ l : List ℕ, l.Perm (Nat.digits 10 n) → ¬ Nat.Prime (Nat.ofDigits 10 l)

/-- Membership in A061810: positive multiples of 3 with all digits odd. -/
def Q (n : ℕ) : Prop :=
  0 < n ∧ 3 ∣ n ∧ ∀ d ∈ Nat.digits 10 n, Odd d

/-- A228096 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

/-- A061810 with offset 1. -/
noncomputable def b (n : ℕ) : ℕ := Nat.nth Q (n - 1)

theorem main :
    (∀ m, Q m → m ≠ 3 → P m) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n => (a n : ℝ)) (fun n => (b n : ℝ)) := by
  sorry

end OMA.S_oeis_a228096
