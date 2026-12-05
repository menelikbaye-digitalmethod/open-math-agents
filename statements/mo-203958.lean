import Mathlib

/-!
# SubGROUPs of Banach spaces, when are they dense in a vector subspace?

Source: https://mathoverflow.net/questions/203958
Credit: @faddat

The question recalls that a closed subgroup J of a finite-dimensional real Banach space B is a
vector subspace iff for all bounded linear functionals sigma of B, sigma(J) is either zero or R,
and asks: Is the same true for infinite-dimensional real Banach spaces? ... Explicitly, the
question (posed in terms of subgroups, rather than the equivalent form in terms of closed
subgroups) is,

  Suppose H is a subgroup of the real Banach space B, and for every sigma in B^*, either
  sigma(H) is zero or a dense subgroup of R. Then the closure of H is a real vector space.

This explicit claim is formalised as asked (the asker adds: But I suspect it is not true).

Formalisation choices.
* A real Banach space is a complete real normed space `B`; `H` is an additive subgroup of `B`.
* `B →L[ℝ] ℝ` is the continuous dual `B^*`. For `σ` in it, `σ(H)` is zero means `σ h = 0` for all
  `h ∈ H`, and `σ(H)` is a dense subgroup of `ℝ` means that the image `σ '' H` (automatically a
  subgroup of `ℝ`) is dense in `ℝ`.
* The closure of `H` is a real vector space means that the topological closure of `H` in `B` is
  the underlying set of a linear subspace (`Submodule ℝ B`) of `B`.
* `B` ranges over `Type` (the lowest universe); the claim is false already there.

(The claim is false. In `B = L^2(0,1]` let `H` be the subgroup of almost everywhere
integer-valued functions. Every nonzero continuous functional is `f ↦ ∫ f g` for some nonzero
`g`, and takes arbitrarily small nonzero values on indicator functions of sets `E ∩ (0,t]`, so
its image of `H` is dense; but the constant `1/2` is at distance at least `1/2` from `H` while
the constant `1` lies in `H`, so the closure of `H` is not a linear subspace.)
-/

namespace OMA.S_mo_203958

/-- A subgroup whose functional images are all zero or dense has a linear subspace as closure. -/
theorem main : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (H : AddSubgroup B),
    (∀ σ : B →L[ℝ] ℝ, (∀ h ∈ H, σ h = 0) ∨ Dense (σ '' (H : Set B))) →
    ∃ V : Submodule ℝ B, (V : Set B) = closure (H : Set B) := by
  sorry

end OMA.S_mo_203958
