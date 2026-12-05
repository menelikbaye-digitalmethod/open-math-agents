import OMAStatements.S_mo_85848

open OMA.S_mo_85848

theorem OMA.solution : type_of% @OMA.S_mo_85848.main := by
  rintro p d _ V _ _ _ hd ⟨W, _, _, join, x, hx⟩
  let T := tailIntersection W
  have B (i : Fin (d+1)) : T i ≤ W i := iInf₂_le i le_rfl
  -- Each proper inclusion of consecutive tails raises the dimension by at least one.
  have R (k) (h : k ≤ d) : k ≤ Module.finrank (ZMod p) (T k) := by
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      let i : Fin d := ⟨k, h⟩
      apply (ih (by omega)).trans_lt
      apply Submodule.finrank_lt_finrank_of_lt
      apply lt_of_le_not_ge (le_iInf₂ fun j hj => iInf₂_le j (by omega : k ≤ j.val))
      exact fun e => hx _ (sup_le le_rfl (e.trans (B i.castSucc)) ((join i).ge trivial))
  -- The final tail lies in the last hyperplane, which omits x.
  have := (R d le_rfl).trans_lt (Submodule.finrank_lt fun e => hx _ (B (Fin.last d) (e.ge trivial)))
  omega
