import Mathlib

/-!
# Gaussian primes in small boxes

Source: https://mathoverflow.net/questions/278309 (CC BY-SA)
Credit: @journeyseeker29-dotcom

Baker, Harman and Pintz proved that `[n, n + C n^0.525]` contains a prime for large `n`. The question
asks for the analogue in the Gaussian integers: the slowest growing `F` such that for large `n`
the box `[n, n + F(n)] × [n, n + F(n)]` contains a Gaussian prime ("Main Question", the case
`m = n`), i.e. there are `a, b ∈ [n, n + F(n)]` with `a² + b²` prime.

Reading choices:
* The question asks to *determine* the slowest `F` and names no conjectured value. A fixed power
  saving (some `θ < 1`) follows from Coleman's unconditional results on Gaussian primes in small balls
  (Coleman; cited in "Gaussian primes in almost all narrow sectors", Acta Arith.), so it is not the
  open part. We state the open core of "slowest `F`": *every* power saving works, i.e. for each
  `ε > 0` boxes of side `n^ε` eventually contain such a point (heuristically `F(n)` of size
  `(log n)^2` suffices; arbitrarily small powers are beyond the known results).
* For `a, b ≥ n ≥ 1`, `a + b i` is a Gaussian prime iff `a² + b²` is a rational prime, so we state
  the condition with `Nat.Prime (a ^ 2 + b ^ 2)`, exactly as the question's Main Question does.
* "For any sufficiently large `n`" is `∃ N₀, ∀ n ≥ N₀`; the box is closed, `n^ε` is the real power.
-/

namespace OMA.S_mo_278309

/-- MathOverflow 278309 (arbitrary power saving): for every `ε > 0`, every large box
`[n, n + n^ε]²` contains a point `(a, b)` with `a² + b²` prime. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ a b : ℕ, n ≤ a ∧ (a : ℝ) ≤ n + (n : ℝ) ^ ε ∧ n ≤ b ∧ (b : ℝ) ≤ n + (n : ℝ) ^ ε ∧
        (a ^ 2 + b ^ 2).Prime := by
  sorry

end OMA.S_mo_278309
