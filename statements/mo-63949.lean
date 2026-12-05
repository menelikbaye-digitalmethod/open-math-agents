import Mathlib

/-!
# Degenerate distance Hessians on the real line

The real line is a complete Riemannian manifold. If p<x, its distance
function d_p(z)=|z−p| is locally affine near x, so its second derivative
(and hence its one-dimensional Hessian) is zero. This gives a concrete
one-distance counterexample to the nondegeneracy question, on the open set
p<x. We formalize the first and second derivatives in the standard coordinate.

Source: https://mathoverflow.net/questions/63949
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_63949

theorem main : ∀ p x : ℝ, p < x →
    deriv (fun z : ℝ => |z-p|) x = 1 ∧
    deriv (deriv (fun z : ℝ => |z-p|)) x = 0 := by sorry

end OMA.S_mo_63949