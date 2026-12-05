import Mathlib

/-! # What can be said about a function given its asymptotic expansion?
https://mathoverflow.net/questions/157115
-/
namespace OMA.S_mo_157115
open Filter Asymptotics
open scoped BigOperators

/-- Coefficients in powers of `1/z`, with denominator `2 * n!`, not `(2*n)!`. -/
noncomputable def coefficient (k : ℕ) : ℝ :=
  (-1 : ℝ)^k * ((bernoulli (2 * (k + 1)) : ℝ) / (2 * ((k + 1).factorial : ℝ)))

/-- A reconstruction by a locally finite series. The `k`th summand is turned
on between `T(k)` and `T(k)+1`, where `T(k)` is the maximum of `k+1`
and `2^k |a(k)|`. Thus terms with index greater than `⌊z⌋₊` vanish. -/
noncomputable def reconstruct (a : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌊z⌋₊ + 1),
    (max 0 (min 1 (z - max ((k : ℝ) + 1) (2^k * |a k|)))) * a k * (z⁻¹)^k

/-- The general series prescription realizes every prescribed inverse-power
expansion, in particular the specified Bernoulli series on the positive axis. -/
theorem main :
    (∀ (a : ℕ → ℝ) (N : ℕ),
      (fun z => reconstruct a z - ∑ k ∈ Finset.range (N + 1), a k * (z⁻¹)^k)
        =o[atTop] (fun z => (z⁻¹)^N)) ∧
    (∀ N : ℕ,
      (fun z => reconstruct coefficient z - ∑ k ∈ Finset.range (N + 1),
        ((bernoulli (2 * (k + 1)) : ℝ) / (2 * ((k + 1).factorial : ℝ))) * ((-z)^k)⁻¹)
        =o[atTop] (fun z => (z⁻¹)^N)) := by sorry
end OMA.S_mo_157115
