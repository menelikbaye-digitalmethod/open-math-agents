import Mathlib

/-!
# One generator for left ideals in the semisimple case

Source: https://mathoverflow.net/questions/458564
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question asks about two generators for left ideals of simple
left Noetherian rings. For rings that are semisimple as left modules
over themselves, every left ideal has a single idempotent generator.
-/

namespace OMA.S_mo_458564

theorem main : ∀ (R : Type*) [Ring R] [IsSemisimpleRing R] (I : Ideal R),
    ∃ e : R, e*e = e ∧ I = Ideal.span {e} := by
  sorry

end OMA.S_mo_458564
