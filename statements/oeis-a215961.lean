import Mathlib

/-!
# A215961: Number of primes of the form 1 + b^8192 for 1 < b < 10^n.

Source: https://oeis.org/A215961 (OEIS Foundation, CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

`a(n)` counts the integers `b` with `1 < b < 10^n` for which `1 + b^8192` is prime
(a generalized Fermat prime). The entry records:

  Primes 1 + b^8192 are a form of generalized Fermat primes. It is conjectured that a(n) is asymptotic to 0.00103368*li(10^n).

What is stated here is that conjecture: `a(n)` is asymptotic to `c * li(10^n)` as `n` tends to
infinity, for a constant `c` that agrees with the quoted decimal value `0.00103368`.

Reading of the source.
* Asymptotic means that the ratio of the two sides tends to 1 (`Asymptotics.IsEquivalent` along
  `n -> infinity`).
* The entry gives the constant as a decimal with 8 places. An exact equality with that decimal is
  not what is meant (the constant comes from a Bateman-Horn type product and is not a terminating
  decimal), so the statement asks for some real `c` within one unit in the last quoted place of
  `0.00103368`, which covers both rounding and truncation of the true value.
* `li` is the logarithmic integral. The offset version `Li(x) = integral of dt / log t from 2 to x`
  is used here; it differs from `li(x)` by the constant `li(2)`, and since `Li(10^n)` tends to
  infinity this does not change the asymptotic statement.
* The count is over natural numbers `b` in the open interval `(1, 10^n)`, as in the title. The
  offset of the sequence plays no role in an asymptotic statement.
-/

namespace OMA.S_oeis_a215961

/-- The offset logarithmic integral `Li(x) = ∫_2^x dt / log t`. -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- A215961(n): the number of `b` with `1 < b < 10^n` such that `1 + b^8192` is prime. -/
def a (n : ℕ) : ℕ := ((Finset.Ioo 1 (10 ^ n)).filter fun b => (1 + b ^ 8192).Prime).card

/-- The conjecture of the entry: `a(n) ~ c * li(10^n)` with `c` equal to `0.00103368` to the quoted
precision. -/
theorem main : ∃ c : ℝ, |c - 0.00103368| ≤ 1 / 10 ^ 8 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => c * Li ((10 : ℝ) ^ n)) := by
  sorry

end OMA.S_oeis_a215961
