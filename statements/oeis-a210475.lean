import Mathlib

/-!
# OEIS A210475: conjecture on cousin primes

Source: https://oeis.org/A210475
Credit: @max-otc

Claim: for n ≥ 12, every a(n) is the lesser of a pair of cousin primes, i.e. a(n) and a(n)+4 are both prime.
Conventions: offset 2. a(n) is the least prime p ≡ 1 (mod 4) such that the open interval (p*n, q*n) contains exactly one prime ≡ 1 (mod 4), where q is the next prime ≡ 1 (mod 4) after p.
If no such p existed, sInf would give 0, but the sequence is expected to be defined for every n ≥ 2.
-/

namespace OMA.S_oeis_a210475

/-- The next prime congruent to 1 mod 4 strictly after p. -/
noncomputable def nextP (p : ℕ) : ℕ := sInf {q : ℕ | q.Prime ∧ q % 4 = 1 ∧ p < q}

/-- Number of primes congruent to 1 mod 4 in the open interval (p*n, nextP p * n). -/
noncomputable def cnt (p n : ℕ) : ℕ :=
  ((Finset.Ioo (p * n) (nextP p * n)).filter (fun r => r.Prime ∧ r % 4 = 1)).card

/-- A210475: the least prime p ≡ 1 mod 4 whose interval (p*n, nextP p * n) contains exactly one prime ≡ 1 mod 4. -/
noncomputable def a (n : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ p % 4 = 1 ∧ cnt p n = 1}

theorem main : ∀ n : ℕ, 12 ≤ n → (a n).Prime ∧ (a n + 4).Prime := by
  sorry

end OMA.S_oeis_a210475
