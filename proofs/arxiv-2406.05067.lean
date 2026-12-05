import OMAStatements.S_arxiv_2406_05067
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_05067.main := by
  intro L _ _ e f T s r hs hr h1 h2
  have hb : (⁅(⟨OMA.S_arxiv_2406_05067.mode e f s, h1⟩ : T),
      (⟨OMA.S_arxiv_2406_05067.mode e f r, h2⟩ : T)⁆ : T) = 0 := by
    apply Subtype.ext
    simp only [LieSubalgebra.coe_bracket, OMA.S_arxiv_2406_05067.mode, hs.neg_one_pow,
      hr.neg_one_pow, LieAlgebra.ExtendScalars.bracket_tmul, lie_self, TensorProduct.tmul_zero]
    rfl
  letI : LieRing (UniversalEnvelopingAlgebra ℂ T) := LieRing.ofAssociativeRing
  have key := (UniversalEnvelopingAlgebra.ι ℂ (L := T)).map_lie
    (⟨OMA.S_arxiv_2406_05067.mode e f s, h1⟩ : T) (⟨OMA.S_arxiv_2406_05067.mode e f r, h2⟩ : T)
  rw [hb, map_zero] at key
  exact key.symm
