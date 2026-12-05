import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Basic

/-!
Source: https://mathoverflow.net/questions/327847/automorphism-group-of-poset-of-number-fields
Natural proposed description for the first question: every order
automorphism is induced by an automorphism of the fixed algebraic closure.
The question restricted to Galois number fields is not stated here.
-/
namespace OMA.S_mo_327847

abbrev Qbar := AlgebraicClosure ℚ
abbrev NumberFields := {K : IntermediateField ℚ Qbar // FiniteDimensional ℚ K}

theorem main :
    ∀ φ : NumberFields ≃o NumberFields,
      ∃ σ : Qbar ≃ₐ[ℚ] Qbar,
        ∀ K : NumberFields, (φ K).val = K.val.map σ.toAlgHom := by
  sorry

end OMA.S_mo_327847
