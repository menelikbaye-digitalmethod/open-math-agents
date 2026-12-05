import Mathlib
/-! # A criterion for orbits of complex reductive group to be closed
https://mathoverflow.net/questions/237722

We test the proposed universal implication on split complex tori with diagonal
algebraic representations. Rows of `a` are characters; the compact Lie algebra
is parametrized as `-i*x`, so the complexified exponential ray is `ray x`.
The sum is the squared standard Hermitian norm. -/
namespace OMA.S_mo_237722
open Filter Topology
noncomputable def ray {r : ℕ} (x : Fin r → ℝ) (t : ℝ) (j : Fin r) : ℂˣ :=
  Units.mk0 (Real.exp (t*x j) : ℂ) (by exact_mod_cast (Real.exp_ne_zero _))
def act {r n : ℕ} (a : Fin n → Fin r → ℤ) (g : Fin r → ℂˣ) (v : Fin n → ℂ) (i : Fin n) : ℂ :=
  ((∏ j, g j ^ a i j : ℂˣ) : ℂ) * v i
 theorem main : ∀ (r n : ℕ), 0 < r → 0 < n → ∀ (a : Fin n → Fin r → ℤ) (v : Fin n → ℂ),
  (∃ x : Fin r → ℝ, Tendsto (fun t => ∑ i, ‖act a (ray x t) v i‖ ^ 2) atTop atTop) →
  IsClosed (Set.range (fun g => act a g v)) := by sorry
end OMA.S_mo_237722
