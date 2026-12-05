import Mathlib

/-! Source: https://mathoverflow.net/questions/489883 -/

namespace OMA.S_mo_489883

open CategoryTheory CategoryTheory.Limits

/-- Endomorphisms of arbitrary powers and copowers in additive categories have row and column descriptions with composition determined by the universal maps. -/
theorem main : ∀ {C : Type*} [Category C] [Preadditive C] {ι : Type*} (M : C)
  [HasProduct (fun _ : ι => M)] [HasCoproduct (fun _ : ι => M)],
  let P := ∏ᶜ (fun _ : ι => M)
  let S := ∐ (fun _ : ι => M)
  ∃ (rows : (P ⟶ P) ≃+ (ι → (P ⟶ M))) (cols : (S ⟶ S) ≃+ (ι → (M ⟶ S))),
    (∀ a i, rows a i = a ≫ Pi.π (fun _ : ι => M) i) ∧
    (∀ a i, cols a i = Sigma.ι (fun _ : ι => M) i ≫ a) ∧
    (∀ a b i, rows (a ≫ b) i = Pi.lift (rows a) ≫ rows b i) ∧
    (∀ a b i, cols (a ≫ b) i = cols a i ≫ Sigma.desc (cols b)) := by sorry

end OMA.S_mo_489883
