import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.CharP.Defs

/-!
# About the representation theory of $SL_2$ in positive characteristic

Source: https://mathoverflow.net/questions/268475
Credit: @yhay81

Let `k` be an algebraically closed field of positive characteristic, `G = SL_2(k)` acting on
`V = k^2`, and `S^r V` the `r`-th symmetric power. The question asks whether
`Hom^G(S^p V, S^q V) ≠ 0` holds if and only if `p = q`. The first comment says no: in
characteristic `2`, `S^2 V` has a trivial one-dimensional quotient, so with `p = 2, q = 0`
(where `S^0 V = k` is the trivial representation) there is a nonzero `G`-map.

Stated here: that counterexample. For an algebraically closed field `k` of characteristic
`2`, there is a nonzero `k`-linear map `φ : S^2 V → k` with `φ (g • f) = φ f` for all
`g ∈ SL_2(k)` and `f ∈ S^2 V`.

How `S^2 V` is modelled: an element `f = α e₀² + β e₀e₁ + γ e₁²` is the coefficient vector
`![α, β, γ]`. Reading `e₀, e₁` as the coordinate functions on the dual space, `f` is the
quadratic function `quad f x = α x₀² + β x₀ x₁ + γ x₁²` of `x ∈ k^2`, and since `k` is
infinite this function determines `f`. As `g e_j = ∑ i, g i j • e_i`, the element `g • f` is the
vector `f'` with `quad f' x = quad f (gᵀ x)` for all `x`; the theorem says `φ f' = φ f` for
every such `f'`.

Not stated here: the comment's generalisation to `p = char k`, `q = p - 2`, and the later
comments about socles and quotients of `S^r V`.
-/

namespace OMA.S_mo_268475

/-- The quadratic function `α x₀² + β x₀ x₁ + γ x₁²` of the element `α e₀² + β e₀e₁ + γ e₁²`
of `S^2 V`, given by its coefficient vector `f = ![α, β, γ]`. -/
def quad {k : Type} [Field k] (f : Fin 3 → k) (x : Fin 2 → k) : k :=
  f 0 * x 0 ^ 2 + f 1 * x 0 * x 1 + f 2 * x 1 ^ 2

/-- In characteristic `2`, `S^2 V` has a nonzero `SL_2(k)`-invariant linear functional, so
`Hom^G(S^2 V, S^0 V) ≠ 0`. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
      ∃ φ : (Fin 3 → k) →ₗ[k] k, φ ≠ 0 ∧
        ∀ (g : Matrix.SpecialLinearGroup (Fin 2) k) (f f' : Fin 3 → k),
          (∀ x : Fin 2 → k,
            quad f' x = quad f ((g : Matrix (Fin 2) (Fin 2) k).transpose.mulVec x)) →
            φ f' = φ f := by
  sorry

end OMA.S_mo_268475
