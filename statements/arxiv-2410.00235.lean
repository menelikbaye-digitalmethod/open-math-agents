import Mathlib

/-!
# The image of a power of a self-adjoint endomorphism of a symplectic space

Source: https://arxiv.org/abs/2410.00235, Lemma 3.4 (Daniele Rosso and Neil Saunders,
"Exotic Spaltenstein Varieties")

Let V be a complex vector space of dimension 2n carrying a nondegenerate alternating
(symplectic) bilinear form, and let x be an endomorphism of V that is self-adjoint for the
form, i.e. ⟨x v, w⟩ = ⟨v, x w⟩ for all v, w (the set called S in the paper). Then for every
j ≥ 0 the image of x^j is the perpendicular space of the kernel of x^j.

Modelling notes: the form is a `LinearMap.BilinForm ℂ V` assumed `Nondegenerate` and `IsAlt`;
the perpendicular space of a subspace W is `B.orthogonal W`, the set of all m with
B w m = 0 for every w in W (left and right perpendiculars agree for an alternating form).
This is an auxiliary lemma proved in the paper; no conjecture or open question of the paper
is stated here.
-/

namespace OMA.S_arxiv_2410_00235

theorem main : ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hV : Module.finrank ℂ V = 2 * n)
    (B : LinearMap.BilinForm ℂ V) (hB : B.Nondegenerate) (halt : B.IsAlt)
    (x : Module.End ℂ V) (hx : ∀ v w : V, B (x v) w = B v (x w)) (j : ℕ),
    LinearMap.range (x ^ j) = B.orthogonal (LinearMap.ker (x ^ j)) := by
  sorry

end OMA.S_arxiv_2410_00235
