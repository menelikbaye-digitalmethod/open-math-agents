import Mathlib

/-!
# Chromatic number of the Erdős-Hajnal graph at a real-valued measurable cardinal

Source: https://mathoverflow.net/questions/499925
Credit: @danfoinfo-sketch

The Erdős-Hajnal graph `EH(κ)` has as vertices all functions `f : κ → ω`, and `f ⊥ g` when there
is `α < κ` with `f(β) ≠ g(β)` for all `α ≤ β < κ`. The question asks for a proof of Todorcevic's
claim (Corollary 8.10 of the cited paper, derived from Proposition 8.9) that if `κ` is real-valued
measurable then the chromatic number of `EH(κ)` is `ℵ₀`. `main` states that claim.

Conventions:
* `κ` is represented by a well-ordered type `X` whose order type is the initial ordinal of `#X`
  (so `X` is order-isomorphic to the ordinals below `κ = #X`).
* `κ` is real-valued measurable when it is uncountable and carries a `κ`-additive probability
  measure defined on all subsets and vanishing on singletons: `μ : Set κ → ℝ`, `μ ≥ 0`,
  `μ univ = 1`, `μ {x} = 0`, and for every family of fewer than `κ` pairwise disjoint sets the
  values `μ` of the sets sum (as an unconditional sum) to `μ` of the union.
* "Chromatic number `ℵ₀`" is: there is a proper colouring with colours in `ℕ`, and no proper
  colouring with finitely many colours (`chromaticNumber = ⊤` in `ℕ∞`).
-/

namespace OMA.S_mo_499925

/-- `κ = #X` is real-valued measurable (`X` any type of cardinality `κ`). -/
def IsRealValuedMeasurable (X : Type) : Prop :=
  Cardinal.aleph0 < Cardinal.mk X ∧
    ∃ μ : Set X → ℝ,
      (∀ s, 0 ≤ μ s) ∧ μ Set.univ = 1 ∧ (∀ x, μ {x} = 0) ∧
      ∀ (ι : Type) (s : ι → Set X), Cardinal.mk ι < Cardinal.mk X →
        Pairwise (Function.onFun Disjoint s) → HasSum (fun i => μ (s i)) (μ (⋃ i, s i))

/-- The Erdős-Hajnal graph on a well-ordered type `X`: `f ⊥ g` iff `f` and `g` differ at every
`β ≥ α` for some `α`. -/
def EH (X : Type) [LinearOrder X] : SimpleGraph (X → ℕ) where
  Adj f g := ∃ α : X, ∀ β, α ≤ β → f β ≠ g β
  symm := by
    constructor
    rintro f g ⟨α, h⟩
    exact ⟨α, fun β hβ e => h β hβ e.symm⟩
  loopless := by
    constructor
    rintro f ⟨α, h⟩
    exact h α le_rfl rfl

/-- Todorcevic: if `κ` is real-valued measurable, the chromatic number of `EH(κ)` is `ℵ₀`. Here `κ`
is represented by a well-ordered type `X` of order type `κ` (the initial ordinal of `#X`). -/
theorem main :
    ∀ (X : Type) [LinearOrder X] [WellFoundedLT X],
      Ordinal.type (α := X) (· < ·) = (Cardinal.mk X).ord → IsRealValuedMeasurable X →
        Nonempty ((EH X).Coloring ℕ) ∧ (EH X).chromaticNumber = ⊤ := by
  sorry

end OMA.S_mo_499925
