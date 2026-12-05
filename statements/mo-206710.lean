import Mathlib

/-!
# What is the concentration of measure for Gaussian random variables which are independent, but are transformed?

Source: https://mathoverflow.net/questions/206710
Credit: @pankajarm

What is stated: the first part of the question. `X` is an `n × m` matrix of independent standard
Gaussian random variables on a probability space `(Ω, P)` (every entry has law `N(0, 1)` and the
family of all `n * m` entries is independent), `v` is a vector of `ℝ^m` with Euclidean norm at
most `ε`. The asker wants a bound `P(‖X v‖₂ ≥ δ) ≤ f(δ, ε, m, n)` that does not go through the
operator norm of `X`. The statement gives such an `f`, with Gaussian decay in `δ / ε`:
`P(‖X v‖₂ ≥ δ) ≤ 2 n exp(-δ² / (2 n ε²))` for all `δ > 0`.
Reading choices: the Euclidean norms are written out as square roots of sums of squares; the
probability is `P.real` (a real number) of the event `δ ≤ ‖X v‖₂`; `(X v)_i = ∑ j, X i j * v j`.
The question's side condition `m > n` plays no role in this part and is not assumed, so the bound
holds for every shape; for `n = 0` both sides are `0`. No measurability hypothesis is needed
because an entry with law `N(0, 1)` is automatically almost everywhere measurable. The bound does
not depend on `m`.
Asks left out: the second part (concentration of `Xᵀ X` around `n I` in operator norm), and the
sharp chi-square form of the tail (the exact law of `‖X v‖₂² / ‖v‖₂²` is chi-square with `n`
degrees of freedom, which would remove the factor `n` in the exponent).
How it is settled: proved in the proof file; every row `(X v)_i` is sub-Gaussian with variance
proxy `ε²` (sum of independent scaled Gaussians), the Chernoff bound controls both tails of each
row at level `δ / √n`, and a union bound over the `n` rows finishes.
-/

namespace OMA.S_mo_206710

open MeasureTheory ProbabilityTheory

theorem main : ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n m : ℕ) (X : Fin n → Fin m → Ω → ℝ),
    (∀ i j, P.map (X i j) = gaussianReal 0 1) →
    iIndepFun (fun p : Fin n × Fin m => X p.1 p.2) P →
    ∀ (v : Fin m → ℝ) (ε δ : ℝ), 0 < ε → 0 < δ →
      Real.sqrt (∑ j, v j ^ 2) ≤ ε →
      P.real {ω | δ ≤ Real.sqrt (∑ i, (∑ j, X i j ω * v j) ^ 2)} ≤
        2 * n * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by sorry

end OMA.S_mo_206710
