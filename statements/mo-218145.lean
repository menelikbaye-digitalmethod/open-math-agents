import Mathlib

/-!
# Do one-relator groups satisfy the Haagerup property?

Source: https://mathoverflow.net/questions/218145

The question asks whether every one-relator group has the Haagerup property
(is a-T-menable). The only answer reports that this is not solved in general.
This statement records the affirmative claim.

Conventions:
* A one-relator group is a group `⟨x₁, …, xₙ | r⟩`, that is, the quotient of the free
  group on `n` generators by the normal closure of a single element `r`.
* For countable discrete groups, the Haagerup property is equivalent to the existence of a
  proper conditionally negative definite function `ψ : G → ℝ` (Cherix, Cowling, Jolissaint,
  Julg, Valette, *Groups with the Haagerup property*, Theorem 2.1.1). Here `ψ` is
  conditionally negative definite if `ψ 1 = 0`, `ψ g⁻¹ = ψ g`, and
  `∑ᵢ ∑ⱼ cᵢ cⱼ ψ(gᵢ⁻¹ gⱼ) ≤ 0` whenever `∑ᵢ cᵢ = 0`; it is proper if every sublevel set
  `{g | ψ g ≤ R}` is finite.
-/

namespace OMA.S_mo_218145

/-- `ψ` is a conditionally negative definite function on `G`. -/
def IsCondNegDef {G : Type} [Group G] (ψ : G → ℝ) : Prop :=
  ψ 1 = 0 ∧ (∀ g : G, ψ g⁻¹ = ψ g) ∧
    ∀ (m : ℕ) (g : Fin m → G) (c : Fin m → ℝ), ∑ i, c i = 0 →
      ∑ i, ∑ j, c i * c j * ψ ((g i)⁻¹ * g j) ≤ 0

/-- `G` has the Haagerup property: it carries a proper conditionally negative definite
function. -/
def HasHaagerupProperty (G : Type) [Group G] : Prop :=
  ∃ ψ : G → ℝ, IsCondNegDef ψ ∧ ∀ R : ℝ, {g : G | ψ g ≤ R}.Finite

theorem main : ∀ (n : ℕ) (r : FreeGroup (Fin n)),
    HasHaagerupProperty (FreeGroup (Fin n) ⧸ Subgroup.normalClosure ({r} : Set (FreeGroup (Fin n)))) := by
  sorry

end OMA.S_mo_218145
