import Mathlib
/-!
# Large deviation principle for product of iid bounded symmetric random variables
Source: https://mathoverflow.net/questions/444765
Credit: @Aryan-Poonacha
(1) If $k$ is fixed an $n \to \infty$, is there a large deviation principle for $Z_{n,k}$ with explicit rate function $I(x)$ ?
On 2026-11-29 the question had no accepted answer. The fixed-k formula
and proof here are this submission's own. The source mentions the
single-mean entropy and gives a crude bound. The two questions with
growing k are left out.
Counts of positive signs give the joint law of the k independent means.
The weight is exp of minus the rate. Its positive superlevel sets are
compact. The two eventual inequalities give the speed-n LDP bounds.
-/
namespace OMA.S_mo_444765
open Filter
open scoped BigOperators

noncomputable def mean (n : ℕ) (m : Fin (n + 1)) : ℝ :=
  2 * (m.val : ℝ) / (n : ℝ) - 1

noncomputable def mass (n : ℕ) (m : Fin (n + 1)) : ℝ :=
  (n.choose m.val : ℝ) / (2 : ℝ) ^ n

noncomputable def prob (n k : ℕ) (A : Set ℝ) : ℝ := by
  classical
  exact ∑ m : Fin k → Fin (n + 1),
    if (∏ i : Fin k, mean n (m i)) ∈ A then ∏ i : Fin k, mass n (m i) else 0

noncomputable def J (t : ℝ) : ℝ :=
  Real.log 2 - Real.binEntropy ((1+t)/2)

noncomputable def weight (k : ℕ) (x : ℝ) : ℝ :=
  if |x| ≤ 1 then Real.exp (-(k : ℝ) * J (|x| ^ (1 / (k : ℝ)))) else 0

theorem main : ∀ (k : ℕ), 0 < k →
    (∀ c : ℝ, 0 < c → IsCompact {x | c ≤ weight k x}) ∧
    (∀ G : Set ℝ, IsOpen G → ∀ x ∈ G, ∀ r : ℝ, 0 < r → r < weight k x →
      ∀ᶠ n : ℕ in atTop, r ^ n ≤ prob n k G) ∧
    (∀ F : Set ℝ, IsClosed F → ∀ a b : ℝ, 0 ≤ a → a < b →
      (∀ x ∈ F, weight k x ≤ a) → ∀ᶠ n : ℕ in atTop, prob n k F ≤ b ^ n) := by
  sorry
end OMA.S_mo_444765
