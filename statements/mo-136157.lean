import Mathlib

/-!
# Invariant subspaces and cyclic orbit spans

Source: https://mathoverflow.net/questions/136157
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This checks the orbit criterion used in the reformulation of the
invariant-subspace problem. Every nonzero vector has a dense linear
orbit span exactly when every closed invariant subspace is zero
or the whole space.
-/

namespace OMA.S_mo_136157

noncomputable def orbitSpan {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (v : H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun n : ℕ => (T : H → H)^[n] v)

theorem main : ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (T : H →L[ℂ] H),
    (∀ P : Submodule ℂ H, IsClosed (P : Set H) →
      (∀ x ∈ P, T x ∈ P) → P = ⊥ ∨ P = ⊤) ↔
    (∀ v : H, v ≠ 0 → (orbitSpan T v).topologicalClosure = ⊤) := by
  sorry

end OMA.S_mo_136157
