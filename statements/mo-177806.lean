import Mathlib

/-!
# Complemented copies of the space of bounded countably supported functions

Source: https://mathoverflow.net/questions/177806
Credit: Sudharsan Rajendiran

Let `X` be a set of cardinality `ℵ₁` and let `ℓ∞ᶜ(X)` be the Banach space of bounded scalar
functions on `X` with countable support, with the sup norm. The asker asks (Q2) whether every
subspace of `ℓ∞ᶜ(X)` isomorphic to `ℓ∞ᶜ(X)` contains a subspace still isomorphic to `ℓ∞ᶜ(X)`
that is complemented in `ℓ∞ᶜ(X)`, and writes that they are almost sure that Q2 holds. We state
Q2 in that direction.

Conventions: scalars are real. `ℓ∞ᶜ(X)` is the submodule of `lp (fun _ : X => ℝ) ⊤` of
functions with countable support (with the induced sup norm). Isomorphic means linearly
homeomorphic (`≃L[ℝ]`). Complemented means `Submodule.ClosedComplemented`, i.e. the range of a
continuous linear projection.
-/

namespace OMA.S_mo_177806

/-- The space `ℓ∞ᶜ(X)` of bounded real functions on `X` with countable support. -/
def ellInftyC (X : Type) : Submodule ℝ (lp (fun _ : X => ℝ) (⊤ : ENNReal)) where
  carrier := {f | (Function.support (f : X → ℝ)).Countable}
  zero_mem' := by
    show (Function.support ((0 : lp (fun _ : X => ℝ) (⊤ : ENNReal)) : X → ℝ)).Countable
    rw [lp.coeFn_zero, Function.support_zero]
    exact Set.countable_empty
  add_mem' := by
    intro f g hf hg
    show (Function.support ((f + g : lp (fun _ : X => ℝ) (⊤ : ENNReal)) : X → ℝ)).Countable
    rw [lp.coeFn_add]
    exact (hf.union hg).mono (Function.support_add _ _)
  smul_mem' := by
    intro c f hf
    show (Function.support ((c • f : lp (fun _ : X => ℝ) (⊤ : ENNReal)) : X → ℝ)).Countable
    rw [lp.coeFn_smul]
    exact hf.mono (Function.support_const_smul_subset c _)

theorem main :
    ∀ (X : Type), Cardinal.mk X = Cardinal.aleph 1 →
      ∀ Y : Submodule ℝ (ellInftyC X), Nonempty (Y ≃L[ℝ] ellInftyC X) →
        ∃ Z : Submodule ℝ (ellInftyC X), Z ≤ Y ∧ Nonempty (Z ≃L[ℝ] ellInftyC X) ∧
          Z.ClosedComplemented := by
  sorry

end OMA.S_mo_177806
