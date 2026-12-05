import Mathlib

/-!
# Galois groups determined by squarefree discriminants in fixed degree

Source: https://mathoverflow.net/questions/308193
Credit: @romechenko

A number field of squarefree absolute discriminant has full symmetric
Galois group in its normal closure. Thus its discriminant determines
the group among fields of the same degree. Such discriminants exist
arbitrarily far out in every degree at least two, by squarefree
discriminant constructions of Kedlaya and of Bhargava–Shankar–Wang.
-/

namespace OMA.S_mo_308193

abbrev Closure (K : Type*) [Field K] [NumberField K] :=
  ↥(IntermediateField.normalClosure ℚ K (AlgebraicClosure K))

theorem main :
    (∀ (K : Type) [Field K] [NumberField K],
      Squarefree (NumberField.discr K).natAbs →
        Nonempty (((Closure K) ≃ₐ[ℚ] (Closure K)) ≃*
          Equiv.Perm (Fin (Module.finrank ℚ K)))) ∧
    (∀ n B : ℕ, 2 ≤ n →
      ∃ (K : Type) (hK : Field K), letI := hK
        ∃ hN : NumberField K, letI := hN
          Module.finrank ℚ K = n ∧ Squarefree (NumberField.discr K).natAbs ∧
            B < (NumberField.discr K).natAbs) := by
  sorry

end OMA.S_mo_308193
