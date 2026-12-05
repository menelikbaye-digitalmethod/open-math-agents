import Mathlib
/-! # Galois action on posets of number fields and p-adic fields
https://mathoverflow.net/questions/296109 -/
namespace OMA.S_mo_296109
abbrev Vertex (K L : Type) [Field K] [Field L] [Algebra K L] :=
  {E : IntermediateField K L // FiniteDimensional K E}
noncomputable def act {K L : Type} [Field K] [Field L] [Algebra K L]
    (g : L ≃ₐ[K] L) (E : Vertex K L) : Vertex K L :=
  ⟨E.val.map g.toAlgHom, by
    letI := E.property
    exact (IntermediateField.equivMap E.val g.toAlgHom).toLinearEquiv.finiteDimensional⟩
def Face {V : Type} [PartialOrder V] (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x
open Classical in
theorem main : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsAlgClosure K L],
    ∃ v : Vertex K L, v.val = ⊥ ∧ (∀ g : L ≃ₐ[K] L, act g v = v) ∧
      ∀ s : Finset (Vertex K L), Face s → Face (insert v s) ∧
        ∀ g : L ≃ₐ[K] L, (insert v s).image (act g) = insert v (s.image (act g)) := by sorry
end OMA.S_mo_296109
