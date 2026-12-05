import Mathlib

/-!
# Analytic properties of periodic groups

Source: https://mathoverflow.net/questions/489923

A group is periodic, or of finite exponent, if there is `n ≥ 1` with `g ^ n = 1` for every element
`g`; free Burnside groups and Tarski monsters are infinite finitely generated examples. A
countable group `G` has the Haagerup property (is a-T-menable) if it admits a proper conditionally
negative definite function, equivalently a proper affine isometric action on a real Hilbert space.
Amenable groups have the Haagerup property, and infinite groups with Kazhdan's property (T) do
not.

The question asks two things: is there a finitely generated periodic group with the Haagerup
property, and is there a Tarski monster without property (T)? Both are open. Formalized here:
the first question, for infinite groups (a finite group trivially has the Haagerup property).
`main` states the answer yes: some infinite finitely generated group of finite exponent has the
Haagerup property. A disproof shows that no infinite finitely generated group of finite exponent
has the Haagerup property.

Formalization: a function `ψ : G → ℝ` is conditionally negative definite if `ψ 1 = 0`,
`ψ g⁻¹ = ψ g` for all `g`, and `∑ i, ∑ j, c i * c j * ψ ((g i)⁻¹ * g j) ≤ 0` for every finite
family `g i` of elements of `G` and real coefficients `c i` with `∑ i, c i = 0`. It is proper if
each of its sublevel sets `{g | ψ g ≤ R}` is finite. For countable groups, in particular for
finitely generated ones, having such a function is the Haagerup property. The groups range over
`Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_489923

def IsCondNegDef {G : Type*} [Group G] (ψ : G → ℝ) : Prop :=
  ψ 1 = 0 ∧ (∀ g, ψ g⁻¹ = ψ g) ∧
    ∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℝ), ∑ i, c i = 0 →
      ∑ i, ∑ j, c i * c j * ψ ((g i)⁻¹ * g j) ≤ 0

def HasHaagerupProperty (G : Type*) [Group G] : Prop :=
  ∃ ψ : G → ℝ, IsCondNegDef ψ ∧ ∀ R : ℝ, {g : G | ψ g ≤ R}.Finite

theorem main : ∃ (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧
    (∃ n : ℕ, 0 < n ∧ ∀ g : G, g ^ n = 1) ∧ HasHaagerupProperty G := by
  sorry

end OMA.S_mo_489923
