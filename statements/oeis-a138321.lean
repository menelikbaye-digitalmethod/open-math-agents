import Mathlib

/-!
# A138321: Denominators of the difference between the squarefree totient analogs of the harmonic numbers and the harmonic numbers: F_n - H_n.

Source: https://oeis.org/A138321 (OEIS Foundation, CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

Here `F_n = sum_(k=1..n) mu(k)^2 / phi(k)` (formula of the entry: a(n) = denominator((Sum_{k=1..n} mu(k)^2/phi(k)) - H_n)), `mu` the Moebius
function, `phi` Euler's totient, and `H_n` is the `n`-th harmonic number. The entry records:

  F_n - H_n approaches a constant, 'kappa', conjectured to be equivalent to the difference of
  B_3 - gamma, where B_3 is Mertens's 3rd constant and gamma is Euler's constant.

What is stated here is that conjecture: `F_n - H_n` converges to `B_3 - gamma`.

Reading of the source.
* `mu(k)^2` is 1 when `k` is squarefree and 0 otherwise, so `F_n` is the sum of `1 / phi(k)` over
  the squarefree `k <= n`; it is written in that form.
* Mertens's third constant is `B_3 = lim (log n - sum_(p <= n, p prime) log p / p)`
  (1.3325822757..., OEIS A083343, cited by the entry). Rather than assume here that this limit
  exists, the statement is: for every real `B3` that is the limit of that expression, `F_n - H_n`
  tends to `B3 - gamma`. `gamma` is Mathlib's `Real.eulerMascheroniConstant`.
* The same sentence appears in the sibling entries A138316, A138317 and A138321 (numerators and
  denominators of `F_n`, and denominators of `F_n - H_n`); each carries this conjecture.
* Control: at `n = 10^6` one finds `F_n - H_n = 0.755358...`, and `B_3 - gamma = 0.755366...`.
-/

namespace OMA.S_oeis_a138321

/-- `F_n = ∑_{k=1..n} μ(k)² / φ(k)`: the sum of `1 / φ(k)` over squarefree `k ≤ n`. -/
noncomputable def F (n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 n).filter Squarefree, 1 / (Nat.totient k : ℝ)

/-- The harmonic number `H_n`. -/
noncomputable def H (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ)

/-- `log n - ∑_{p ≤ n} log p / p`, whose limit is Mertens's third constant `B_3`. -/
noncomputable def mertens3 (n : ℕ) : ℝ :=
  Real.log n - ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p

/-- The conjecture of the entry: `F_n - H_n → B_3 - γ`. -/
theorem main : ∀ B3 : ℝ, Filter.Tendsto mertens3 Filter.atTop (nhds B3) →
    Filter.Tendsto (fun n : ℕ => F n - H n) Filter.atTop
      (nhds (B3 - Real.eulerMascheroniConstant)) := by
  sorry

end OMA.S_oeis_a138321
