import OMAStatements.S_mo_339755
import Mathlib
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_339755.main := by
  intro V _ _ _ A B K T C D a p ap hs b _ g ag ht k h q z hu
  let f : ShortComplex.mk a p ap ⟶ ShortComplex.mk (a ≫ b) g ag := ShortComplex.homMk (𝟙 A) b k (by simp) (by exact h.symm)
  have hn := hs.extClass_naturality ht f
  simp [f] at hn
  rw [hn]
  exact hu.extClass_comp_assoc ht.extClass
