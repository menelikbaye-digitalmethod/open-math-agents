import Mathlib

/-!
# A recursion with a number-theoretic function

Source: https://mathoverflow.net/questions/323194
Credit: @JeremyDevs

Question (MathOverflow 323194, 2019). For a positive integer `Q`, let `s(Q) := Q ∑_{p ∣ Q} 1/p`,
where the sum extends over all prime divisors of `Q`; also let `s(0) = 0`. (So `s(1) = 0` and
`s(p^α) = p^{α-1}`.) Ultimately, a Collatz-type question: is it true that for any `Q_0 ≥ 0`, the
sequence recursively defined by `Q_n = s(Q_{n-1})` eventually stabilizes at `0`? (Verified for
all `Q_0 ≤ 10^7`.)

`main` states the affirmative answer to this final question.

Conventions:
* `s Q = ∑ p ∈ Q.primeFactors, Q / p` (exact divisions), which gives `s 0 = 0`.
* Since `s 0 = 0`, "eventually stabilizes at `0`" means that some iterate is `0`.
-/

namespace OMA.S_mo_323194

/-- `s(Q) = Q ∑_{p ∣ Q} 1/p`. -/
def s (Q : ℕ) : ℕ := ∑ p ∈ Q.primeFactors, Q / p

/-- Every orbit of `s` reaches `0`. -/
theorem main : ∀ Q0 : ℕ, ∃ n : ℕ, s^[n] Q0 = 0 := by
  sorry

end OMA.S_mo_323194
