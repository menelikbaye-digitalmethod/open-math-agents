import Mathlib

/-!
# OEIS A210476: cousin-prime conjecture

Source: https://oeis.org/A210476

Credit: @max-otc

Let p_(4,3)(m) be the m-th prime congruent to 3 mod 4. Then a(n) (offset 2) is the smallest such prime p_(4,3)(m) for which the open interval (p_(4,3)(m)*n, p_(4,3)(m+1)*n) contains exactly one prime congruent to 3 mod 4.
Conjecture: for every n ≥ 2 except n = 7, a(n) is prime and a(n)+4 is prime (a(7) = 191 is the exception).
Conventions: the interval is open. The sequence is defined with sInf, and the statement covers all n ≥ 2 with n ≠ 7.
-/

namespace OMA.S_oeis_a210476

/-- Primes congruent to 3 mod 4. -/
def P3 (k : ℕ) : Prop := k.Prime ∧ k % 4 = 3

instance : DecidablePred P3 := fun k => inferInstanceAs (Decidable (k.Prime ∧ k % 4 = 3))

/-- The next prime congruent to 3 mod 4 strictly after q. -/
noncomputable def nextP3 (q : ℕ) : ℕ := sInf {r : ℕ | q < r ∧ P3 r}

/-- A210476: the smallest prime q ≡ 3 (mod 4) such that the open interval
(q*n, nextP3 q * n) contains exactly one prime ≡ 3 (mod 4). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {q : ℕ | P3 q ∧
    ((Finset.Ioo (q * n) (nextP3 q * n)).filter P3).card = 1}

/-- For n ≥ 2, n ≠ 7, a(n) and a(n)+4 are both prime. -/
theorem main : ∀ n : ℕ, 2 ≤ n → n ≠ 7 → (a n).Prime ∧ (a n + 4).Prime := by
  sorry

end OMA.S_oeis_a210476
