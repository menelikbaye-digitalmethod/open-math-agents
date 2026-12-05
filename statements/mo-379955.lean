import Mathlib
/-! # On the orbit of a Fréchet Lie group action
https://mathoverflow.net/questions/379955

Counterexample formulation: a Banach additive Lie group acts on the countable
product of real lines by translations through the continuous linear coordinate
maps `L n`. In the product Fréchet topology smoothness and differentiation of
curves are componentwise. The orbit map at zero is linear, hence is its own
differential.
-/
namespace OMA.S_mo_379955
open scoped ContDiff
theorem main : ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (_ : CompleteSpace G)
    (L : ℕ → G →L[ℝ] ℝ) (a : ℝ → ℕ → ℝ),
    (∀ n, ContDiff ℝ ∞ (fun t => a t n)) ∧ a 0 = 0 ∧
    (∀ t, ∃ g : G, ∀ n, a t n = L n g) ∧
    ¬ ∃ v : G, ∀ n, deriv (fun t => a t n) 0 = L n v := by sorry
end OMA.S_mo_379955
