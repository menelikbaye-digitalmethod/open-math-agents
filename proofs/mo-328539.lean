import OMAStatements.S_mo_328539
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_328539
theorem OMA.solution : type_of% @OMA.S_mo_328539.main := by
  intro M
  let i := chains.map (inc M)
  let r := chains.map (ev M)
  have h : i ≫ r = 𝟙 _ := by
    dsimp only [i,r]
    rw [← Functor.map_comp]
    have he : inc M ≫ ev M = 𝟙 M := by ext x; rfl
    rw [he]; exact chains.map_id M
  let q := cokernel.π i
  have iq : i ≫ q = 0 := cokernel.condition i
  let s := cokernel.desc i (𝟙 _ - r ≫ i) (by simp [Preadditive.comp_sub, ← Category.assoc, h])
  have qs : q ≫ s = 𝟙 _ - r ≫ i := cokernel.π_desc ..
  have sr : s ≫ r = 0 := by
    apply (cancel_epi q).1
    rw [← Category.assoc, qs, Preadditive.sub_comp, Category.assoc, h]; simp
  have sq : s ≫ q = 𝟙 _ := by
    apply (cancel_epi q).1
    rw [← Category.assoc, qs, Preadditive.sub_comp, Category.assoc, iq]; simp
  refine ⟨⟨biprod.lift r q, biprod.desc i s, ?_, ?_⟩, biprod.lift_fst .., biprod.lift_snd ..⟩
  · rw [biprod.lift_desc, qs]; abel
  · apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [Category.assoc, h, iq, sr, sq] <;> rfl
