import Mathlib

/-!
# OEIS A207820: cousin-prime conjecture

Source: https://oeis.org/A207820
Credit: @max-otc

Claim: for n ≥ 3, a(n) is the lesser of a pair of cousin primes, i.e. a(n) and a(n)+4 are both prime.
Conventions: A = A025584 is the primes p with p-2 not prime, enumerated increasingly by Nat.nth (0-indexed here, so A(m) in OEIS indexing is Nat.nth P (m-1)).
a(n) is the least A(m) such that no element of A lies strictly between A(m)*n and A(m+1)*n; n starts at 1.
-/

namespace OMA.S_oeis_a207820

/-- Membership in A025584: p is prime and p-2 is not prime (natural subtraction is harmless here). -/
def P (p : ℕ) : Prop := Nat.Prime p ∧ ¬ Nat.Prime (p - 2)

/-- A207820: the least A(m) such that the open interval (A(m)*n, A(m+1)*n) contains no element of A. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {x | ∃ m : ℕ, x = Nat.nth P m ∧
    ∀ q : ℕ, P q → ¬ (x * n < q ∧ q < Nat.nth P (m + 1) * n)}

theorem main : ∀ n : ℕ, 3 ≤ n → Nat.Prime (a n) ∧ Nat.Prime (a n + 4) := by
  sorry

end OMA.S_oeis_a207820
