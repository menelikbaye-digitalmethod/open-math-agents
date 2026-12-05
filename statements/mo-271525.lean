import Mathlib
/-! # Computing distribution of non-identical coin flips
https://mathoverflow.net/questions/271525 -/
namespace OMA.S_mo_271525
open Polynomial
noncomputable def tree (p : ℕ → ℝ) (s : ℕ) : ℕ → ℝ[X]
| 0 => C (p s) * X + C (1-p s)
| h+1 => tree p s h * tree p (s+2^h) h
/-- Work in the fast convolution model: a merge of two degree-2^h polynomials costs at most A * 2^h * (h+1) operations (FFT convolution, including padding). -/
def work (A : ℕ) : ℕ → ℕ
| 0 => A
| h+1 => 2 * work A h + A * 2^h * (h+1)
theorem main : ∀ (n : ℕ) (p : ℕ → ℝ) (_ : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (A : ℕ),
 (∀ k, (tree p 0 n).coeff k = ∑ t ∈ (Finset.range (2^n)).powerset, if k = t.card then (∏ i ∈ t, p i) * ∏ i ∈ Finset.range (2^n) \ t, (1-p i) else 0) ∧ work A n ≤ A * 2^n * (n+1)^2 := by sorry
end OMA.S_mo_271525
