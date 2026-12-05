import Mathlib

/-! # A question regarding the "math tea" argument
Source: https://mathoverflow.net/questions/381162

External formulation with a fixed satisfaction relation. In every structure for
a countable first-order language containing an injective copy of all the external
reals, some member of that copy is not uniquely definable without parameters.
Moreover, a countable structure cannot contain such a copy. This distinguishes
external definability and countability from a model's internal assertions.
No set-theoretic axioms on the structure are needed for these conclusions.
-/
namespace OMA.S_mo_381162

universe u v w

/-- A parameter-free formula with one free variable uniquely defines `x`
in the given structure. -/
def DefinesElement (L : FirstOrder.Language.{u, v}) {M : Type w} [L.Structure M]
    (φ : L.Formula (Fin 1)) (x : M) : Prop :=
  ∀ y : M, φ.Realize (fun _ => y) ↔ y = x

theorem main :
    (∀ (L : FirstOrder.Language.{u, v})
      [Countable (Σ n, L.Functions n)]
      [Countable (Σ n, L.Relations n)]
      (M : Type w) [L.Structure M] (reals : ℝ → M),
      Function.Injective reals →
      ∃ r : ℝ, ∀ φ : L.Formula (Fin 1), ¬ DefinesElement L φ (reals r)) ∧
    (∀ (M : Type w) [Countable M] (reals : ℝ → M),
      ¬ Function.Injective reals) := by
  sorry

end OMA.S_mo_381162
