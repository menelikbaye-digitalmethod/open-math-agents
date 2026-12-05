import Mathlib

/-!
# Preserving Jonsson cardinals

Source: https://mathoverflow.net/questions/191071
Credit: @bry789123-star

The post recalls that a cardinal `κ` is Jonsson if every algebra (in a countable language)
of size `κ` has a proper subalgebra also of size `κ`, and states as known that `ℵ₀` is
ZFC-provably not a Jonsson cardinal. That fact about `ℵ₀` is what is stated here. An algebra in
a countable language is modelled as a countable family of finitary operations on the carrier.
The post's actual question (characterising forcings that preserve Jonsson cardinals) is not
what is stated here.
-/

namespace OMA.S_mo_191071

/-- `κ` is a Jonsson cardinal: every algebra of size `κ` in a countable language (a countable
family of finitary operations `f i` of arity `ar i`) has a proper subalgebra of size `κ`. -/
def IsJonsson (κ : Cardinal.{0}) : Prop :=
  ∀ (α : Type) (I : Type) [Countable I] (ar : I → ℕ) (f : ∀ i, (Fin (ar i) → α) → α),
    Cardinal.mk α = κ →
    ∃ S : Set α, S ≠ Set.univ ∧
      (∀ i (x : Fin (ar i) → α), (∀ j, x j ∈ S) → f i x ∈ S) ∧
      Cardinal.mk S = κ

theorem main : ¬ IsJonsson Cardinal.aleph0 := by
  sorry

end OMA.S_mo_191071
