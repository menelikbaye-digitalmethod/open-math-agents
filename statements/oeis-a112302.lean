import Mathlib

/-!
# A112302: Meijer's Lerch-transcendent recurrence converges to the Somos constant

Source: https://oeis.org/A112302
Credit: @marcusbuffett

A112302 is the decimal expansion of the quadratic recurrence constant
`sqrt(1 * sqrt(2 * sqrt(3 * sqrt(4 * ...)))) = Π_{n ≥ 1} n^(1/2^n)
= exp(Σ_{n ≥ 1} log(n) / 2^n)`.

Conjecture (Johannes W. Meijer, Jun 27 2016): with `Phi(z, p, q)` the Lerch transcendent,
define `LP(n) = (1/n) Σ_{k=0}^{n-1} Phi(1/2, n-k, 1) LP(k)` with `LP(0) = 1`; then
`lim_{n → ∞} LP(n) = A112302`.

Here `Phi(1/2, s, 1) = Σ_{j ≥ 0} (1/2)^j / (j+1)^s`. The statement records that the recurrence
has a solution and asserts the limit for every sequence satisfying it.
-/

namespace OMA.S_oeis_a112302

open Filter Topology

/-- The Lerch transcendent `Phi(1/2, s, 1) = Σ_{j ≥ 0} (1/2)^j / (j+1)^s`. -/
noncomputable def lerch (s : ℕ) : ℝ :=
  ∑' j : ℕ, (1 / 2 : ℝ) ^ j / ((j : ℝ) + 1) ^ s

/-- The constant of A112302, `Π_{n ≥ 1} n^(1/2^n) = exp(Σ_{n ≥ 1} log(n) / 2^n)`. -/
noncomputable def somos : ℝ :=
  Real.exp (∑' j : ℕ, Real.log ((j : ℝ) + 1) / (2 : ℝ) ^ (j + 1))

/-- `LP(0) = 1` and `LP(n) = (1/n) Σ_{k=0}^{n-1} Phi(1/2, n-k, 1) LP(k)` for `n ≥ 1`. -/
def IsLP (LP : ℕ → ℝ) : Prop :=
  LP 0 = 1 ∧ ∀ n : ℕ, 0 < n →
    LP n = (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, lerch (n - k) * LP k

theorem main :
    (∃ LP : ℕ → ℝ, IsLP LP) ∧ ∀ LP : ℕ → ℝ, IsLP LP → Tendsto LP atTop (𝓝 somos) := by
  sorry

end OMA.S_oeis_a112302
