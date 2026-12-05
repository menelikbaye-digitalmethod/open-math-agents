import Mathlib
/-! # Difference between action of group element and Lie algebra element in smooth representation
https://mathoverflow.net/questions/59974

Restrict to the exponential nilradical: `p x t` denotes exp(t x). Its exponential is onto. `D x v` is the orbit derivative in the original locally convex topology. Real scalars suffice also on the underlying real space of a complex representation, since both generating sets are closed under multiplication by i. Applying the result to the inverse character twist treats Whittaker functionals.
-/
namespace OMA.S_mo_59974
open Filter Topology
theorem main : ∀ {N X V : Type*} [Group N] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
    (ρ : Representation ℝ N V) (p : X → Multiplicative ℝ →* N)
    (hexp : ∀ n, ∃ x t, p x t = n) (D : X → V → V)
    (hd : ∀ x v, Tendsto (fun t : ℝ => t⁻¹ • (ρ (p x (Multiplicative.ofAdd t)) v - v)) (𝓝[≠] 0) (𝓝 (D x v))),
    (Submodule.span ℝ {w | ∃ x v, D x v = w}).topologicalClosure =
    (Submodule.span ℝ {w | ∃ n v, ρ n v - v = w}).topologicalClosure := by sorry
end OMA.S_mo_59974
