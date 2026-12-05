import Mathlib
/-! # A question related to Ros's two-piece property
https://mathoverflow.net/questions/446857 -/
namespace OMA.S_mo_446857
abbrev V := Fin 3 → ℝ
abbrev A := Fin 4 → ℝ
def lift (p : V) : A := ![p 0,p 1,p 2,0]
def dot (x y : V) := x 0*y 0 + x 1*y 1 + x 2*y 2
def dot4 (x y : A) := x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3
/-- Regular embedded parametrization with zero trace of the second fundamental form. -/
def MinimalPatch (f u v a b c : ℝ → ℝ → V) : Prop :=
  ContDiff ℝ ⊤ (Function.uncurry f) ∧ Topology.IsEmbedding (Function.uncurry f) ∧
  ∀ s t, HasDerivAt (fun x => f x t) (u s t) s ∧ HasDerivAt (f s) (v s t) t ∧
    HasDerivAt (fun x => u x t) (a s t) s ∧ HasDerivAt (u s) (b s t) t ∧ HasDerivAt (v s) (c s t) t ∧
    dot (u s t) (v s t) ^ 2 < dot (u s t) (u s t) * dot (v s t) (v s t) ∧
    ∀ n : V, dot n (u s t) = 0 → dot n (v s t) = 0 →
      dot (v s t) (v s t) * dot n (a s t) - 2 * dot (u s t) (v s t) * dot n (b s t) + dot (u s t) (u s t) * dot n (c s t) = 0
/-- Use the coordinate copy of three-space in four-space. The hyperplane normal to N meets the surface orthogonally and elsewhere tangentially. Its trace in the coordinate three-space is a literal two-plane. -/
theorem main : ∃ f u v a b c, MinimalPatch f u v a b c ∧ ∃ (N : A) (s t r w : ℝ), N ≠ 0 ∧ lift (f s t) ≠ lift (f r w) ∧ dot4 N (lift (f s t)) = 0 ∧ dot4 N (lift (f r w)) = 0 ∧ N ∈ Submodule.span ℝ {lift (u s t), lift (v s t)} ∧ dot4 N (lift (u r w)) = 0 ∧ dot4 N (lift (v r w)) = 0 := by sorry
end OMA.S_mo_446857
