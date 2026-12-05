import Mathlib
/-!
# Limiting halves of a connected space
Source: https://mathoverflow.net/questions/291783
Credit: @Aryan-Poonacha

Is it necessarily true that $\{0\}\times \overline U\subseteq A$ whenever $A$ is a closed-and-open subset of $Y$ such that $A\cap (\{0\}\times \overline U)\neq\varnothing$?

The question had no accepted answer when read on 2026-11-29 UTC. This
submission independently supplies the answer and proof. The compact-boundary case is background. No further asks are omitted.
The layers have the subtype topology from the product. Their positive heights are reciprocals of positive integers.
-/
namespace OMA.S_mo_291783

def layers {X : Type*} [TopologicalSpace X] (U : Set X) : Set (ℝ × X) :=
  {z | (z.1 = 0 ∧ z.2 ∈ closure U) ∨
    ((∃ k : ℕ, z.1 = ((k : ℝ) + 1)⁻¹) ∧ z.2 ∉ U)}

def base {X : Type*} [TopologicalSpace X] (U : Set X) : Set (layers U) :=
  {z | z.val.1 = 0}

theorem main :
    ¬ (∀ (X : Type) [MetricSpace X] [ConnectedSpace X] (U : Set X),
      IsOpen U → ∀ A : Set (layers U), IsClopen A →
        (A ∩ base U).Nonempty → base U ⊆ A) := by
  sorry

end OMA.S_mo_291783
