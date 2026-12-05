import Mathlib

/-! MathOverflow 448880. The term k=0 in the renewal equation is b(n)
because u(0)=1. The criterion on the right only involves the input b. -/
namespace OMA.S_mo_448880

open Filter Asymptotics
open scoped BigOperators Asymptotics

def convolution (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 n, a k * b (n-k)

theorem main : ∀ b u : ℕ → ℝ, Monotone b → (∀ n, 0 ≤ b n) → u 0 = 1 →
    (∀ n, 0 < n → u n = b n + convolution u b n) →
    ((u ~[atTop] b) ↔ (convolution b b =o[atTop] b)) := by sorry

end OMA.S_mo_448880
