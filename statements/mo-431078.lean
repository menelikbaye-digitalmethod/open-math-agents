import Mathlib

/-!
# Is each typical map on the n-cube strongly rigid?

Source: https://mathoverflow.net/questions/431078

A function `f : X → Y` is strongly rigid if every continuous self-map `h : X → X` with
`f ∘ h = f` is the identity of `X`.

Problem: let `C_sr(Iⁿ)` be the set of strongly rigid continuous functions `Iⁿ → ℝ` on the
cube `Iⁿ = [0,1]ⁿ`. Is `C_sr(Iⁿ)` comeager in the Banach space `C(Iⁿ)` with the sup norm?

This statement records the affirmative answer for every dimension `n`. The cube is
`Fin n → unitInterval` with the product topology. `C(Iⁿ, ℝ)` carries Mathlib's sup-norm
topology (the cube is compact). Comeager means the set belongs to the `residual` filter.
-/

namespace OMA.S_mo_431078

/-- `f` is strongly rigid: the only continuous `h` with `f ∘ h = f` is the identity. -/
def IsStronglyRigid {X Y : Type} [TopologicalSpace X] (f : X → Y) : Prop :=
  ∀ h : C(X, X), f ∘ h = f → ∀ x : X, h x = x

theorem main : ∀ n : ℕ,
    {f : C(Fin n → unitInterval, ℝ) | IsStronglyRigid (⇑f)} ∈
      residual (C(Fin n → unitInterval, ℝ)) := by
  sorry

end OMA.S_mo_431078
