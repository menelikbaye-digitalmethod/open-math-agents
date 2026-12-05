import Mathlib
/-! # Problem with an integral equation taken from a paper
https://mathoverflow.net/questions/273017

Counterexample to the stated dependence of the constant: scalar continuous
solutions on [0,1], with both Stieltjes integrators the identity (so these
integrals are ordinary time integrals), zero regulator, lower barrier 1,
initial value 1, p=3/2, α=1, f the identity and g(0)=0. The endpoint
partition witnesses violation of the proposed augmented variation bound.
Also record the iteration once uniform one-step constants are given.
-/
namespace OMA.S_mo_273017

theorem main :
    (∀ C : ℝ, ∃ (g x : ℝ → ℝ) (H : ℝ), 0 < H ∧ g 0 = 0 ∧
      (∀ u v, |g u-g v| ≤ H*|u-v|) ∧ Continuous x ∧ x 0 = 1 ∧
      (∀ t ≥ 0, 1 ≤ x t ∧ x t = x 0 + (∫ s in (0:ℝ)..t, x s) + (∫ s in (0:ℝ)..t, g (x s))) ∧
      C < |x 0| + |x 1-x 0|) ∧
    (∀ (A B : ℝ) (m : ℕ) (U W : ℕ → ℝ), 0 ≤ A → 0 ≤ B → (∀ k, 0 ≤ U k) →
      (∀ k < m, U (k+1) ≤ U k + W k) → (∀ k < m, W k ≤ A+B*U k) →
      1+U m ≤ (1+A+B)^m * (1+U 0)) := by sorry
end OMA.S_mo_273017
