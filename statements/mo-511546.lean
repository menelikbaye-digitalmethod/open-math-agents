import Mathlib
/-! # A question on Schauder bases
https://mathoverflow.net/questions/511546
We realize the example in the real Banach space c₀, using the coordinate description of its sup norm. A bounded linear functional which is ≥ 1 in absolute value on unit vectors in arbitrarily late tails rules out shrinking, even on the subsequence's closed span. -/
namespace OMA.S_mo_511546
open Filter Topology
abbrev Seq := ℕ → ℝ
def C0 (x : Seq) := Tendsto x atTop (𝓝 0)
def P (e : ℕ → Seq) (a : Seq) : ℕ → Seq
| 0 => 0
| n+1 => P e a n + a n • e n
def Conv (p : ℕ → Seq) (x : Seq) := ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ j, |p n j - x j| < ε
theorem main : ∃ e : ℕ → Seq, (∀ n, C0 (e n)) ∧ (∀ x, C0 x → ∃! a, Conv (P e a) x) ∧ ∀ f : ℕ → ℕ, StrictMono f → (∃ a : Seq, (∃ M : ℝ, ∀ n j, |P (e ∘ f) a n j| ≤ M) ∧ ¬ ∃ x, C0 x ∧ Conv (P (e ∘ f) a) x) ∧ (∃ L : Seq →ₗ[ℝ] ℝ, (∀ x : Seq, C0 x → ∀ M : ℝ, (∀ j, |x j| ≤ M) → |L x| ≤ M) ∧ ∀ N, ∃ n ≥ N, (∀ j, |e (f n) j| ≤ 1) ∧ 1 ≤ |L (e (f n))|) := by sorry
end OMA.S_mo_511546
