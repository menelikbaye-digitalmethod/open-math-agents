import OMAStatements.S_mo_499555
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_499555.main := by
  intro C D _ _ t ht F
  refine ⟨Functor.final_fromPUnit_of_isTerminal ht, ⟨IsColimit.mk (fun s => s.ι.app t) ?_ ?_⟩⟩
  · intro s j
    exact s.w (ht.from j)
  · intro s m hm
    have ht_id : ht.from t = 𝟙 t := ht.hom_ext _ _
    have hmt := hm t
    change F.map (ht.from t) ≫ m = s.ι.app t at hmt
    rw [ht_id, F.map_id] at hmt
    exact (Category.id_comp m).symm.trans hmt
