import Mathlib

/-!
# OEIS A347259: first zeros of the sequence

Source: https://oeis.org/A347259

Credit: @max-otc

a(n) is the least prime that can be written in exactly n ways as s+2*p with s a semiprime and p a prime, or 0 if no such prime exists. Offset is 0.
A way is determined by the prime p (then s = P - 2p). Semiprime means Ω(s) = 2.
Conjecture (Kalogeropoulos): the first zeros are a(41), a(666), a(1277), a(2701), ...
Stated as: for n ≤ 2701, a n = 0 iff n is one of 41, 666, 1277, 2701.
Not stated here: the '...' (further zeros beyond 2701).
-/

namespace OMA.S_oeis_a347259

/-- Number of ways to write the prime P as s + 2*q with s semiprime, q prime. -/
def ways (P : ℕ) : ℕ :=
  ((Finset.range P).filter (fun q => q.Prime ∧ 2 * q < P ∧
    ArithmeticFunction.cardFactors (P - 2 * q) = 2)).card

/-- A347259: least prime with exactly n ways, or 0 if none (sInf of empty set is 0). -/
noncomputable def a (n : ℕ) : ℕ := sInf {P : ℕ | P.Prime ∧ ways P = n}

theorem main : ∀ n : ℕ, n ≤ 2701 → (a n = 0 ↔ n = 41 ∨ n = 666 ∨ n = 1277 ∨ n = 2701) := by
  sorry

end OMA.S_oeis_a347259
