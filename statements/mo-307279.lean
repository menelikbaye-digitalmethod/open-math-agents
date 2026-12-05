import Mathlib

/-!
# Averaging projects onto invariants

Source: https://mathoverflow.net/questions/307279

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For a finite group representation over ℂ, averaging is a linear
projection onto the invariant vectors. This is the vector-space part of
the Reynolds-operator construction relevant to quotient singularities;
the sheaf and invariant-ring module structures are not formalized here.
-/
namespace OMA.S_mo_307279

theorem main : ∀ {G V : Type*} [Group G] [Fintype G]
    [Invertible (Fintype.card G : ℂ)] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V),
    ∃ P : V →ₗ[ℂ] V, (∀ v, P v ∈ ρ.invariants) ∧
      (∀ v, v ∈ ρ.invariants → P v = v) := by
  sorry
end OMA.S_mo_307279