import Mathlib

/-!
# OEIS A265433: conjecture on n with a(n) = 0

Source: https://oeis.org/A265433
Credit: @max-otc

Claim: for n > 4 with n not divisible by 3, if a(n) = 0 then A137269(n) > 0, and the primes counted
by A137269(n) (primes with digit sum n and maximal digit product among primes with digit sum n)
have only digits 2, 3 or 4.
Conventions: a(n) is indexed from n = 1. Numbers with digit sum n and positive digit product are below 10^n,
so all maxima are taken over the range below 10^n.
Interpretation: 'due to primes with only digits 2,3,4' is read as: such primes exist and every one of them has all digits in {2,3,4}.
-/

namespace OMA.S_oeis_a265433

/-- Digit sum in base 10. -/
def dsum (m : ℕ) : ℕ := (Nat.digits 10 m).sum

/-- Digit product in base 10. -/
def dprod (m : ℕ) : ℕ := (Nat.digits 10 m).prod

/-- Maximal digit product among all numbers with digit sum n. -/
def M (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter (fun m => dsum m = n)).sup dprod

/-- Maximal digit product among primes with digit sum n. -/
def Mp (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter (fun m => m.Prime ∧ dsum m = n)).sup dprod

/-- The primes counted by A137269(n). -/
def S (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter (fun m => m.Prime ∧ dsum m = n ∧ dprod m = Mp n)

/-- A265433: primes with digit sum n whose digit product is maximal among all numbers with digit sum n. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter (fun m => m.Prime ∧ dsum m = n ∧ dprod m = M n)).card

theorem main : ∀ n : ℕ, 4 < n → n % 3 ≠ 0 → a n = 0 →
    (S n).Nonempty ∧ ∀ p ∈ S n, ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 4 := by
  sorry

end OMA.S_oeis_a265433
