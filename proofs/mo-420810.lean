import OMAStatements.S_mo_420810
import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
 theorem OMA.solution : type_of% @OMA.S_mo_420810.main := by
  intro X K instK F instF μ hμ
  constructor
  · intro Z hZ
    have hm : μ Z = ⊤ := hμ _ (F.map_isZero hZ)
    exact ⟨hm, hm ▸ top_ne_bot⟩
  · intro a
    classical
    let ν : X.Modules → EReal := fun E => if IsZero E then a else μ E
    refine ⟨ν, ?_, ?_, ?_⟩
    · intro Z hZ
      exact if_pos hZ
    · intro E hE
      exact if_neg hE
    · intro E hE ht
      change (if IsZero E then a else μ E) = ⊤
      rw [if_neg hE]
      exact hμ E ht
