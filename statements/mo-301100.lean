import Mathlib
/-! # What is the regularized sum of the primes spaced with zeros?
https://mathoverflow.net/questions/301100

Without a specified summation method there is no canonical finite value. We show divergence and quantify the ambiguity even among linear summation methods agreeing with ordinary convergence. -/
namespace OMA.S_mo_301100
open Filter

def primes (k : ℕ) : ℝ := if k.Prime then k else 0

def sums (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, f i

/-- Graph of a single-valued linear generalized sum on a vector space of series, extending ordinary summation. -/
def RegularLinear (R : (ℕ → ℝ) → ℝ → Prop) : Prop :=
  (∀ f x y, R f x → R f y → x = y) ∧
  (∀ f x, Tendsto (sums f) atTop (nhds x) → R f x) ∧
  (∀ f g x y, R f x → R g y → R (f + g) (x + y)) ∧
  (∀ (c : ℝ) f x, R f x → R (c • f) (c * x))

theorem main : Tendsto (sums primes) atTop atTop ∧
    ∀ v : ℝ, ∃ R, RegularLinear R ∧ R primes v := by sorry
end OMA.S_mo_301100
