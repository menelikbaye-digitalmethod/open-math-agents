import FormalConjectures.Wikipedia.RamseyNumbers

open RamseyNumbers SimpleGraph

theorem OMA.solution : type_of% @RamseyNumbers.ramsey_number_three_three := by
  rw [classicalRamsey_eq_sInf]
  refine IsLeast.csInf_eq ⟨fun G ⟨hG, hC⟩ => ?_, fun n hn => ?_⟩
  · classical
    have low (H : SimpleGraph (Fin 6)) (h : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 3) :
        H.degree 0 < 3 := by
      by_contra! hd
      exact hc.mono hd _ ⟨by simpa [H.isClique_compl] using H.isIndepSet_neighborSet_of_triangleFree h 0, rfl⟩
    have := low G hG hC
    have hd := low Gᶜ hC (by simpa using hG)
    rw [G.degree_compl, Fintype.card_fin] at hd
    omega
  · by_contra! hlt
    exact Nat.le_induction (P := fun k _ => IsGraphRamsey k 3 3) hn (fun m _ => .succ m 3 3) 5 (by omega) (cycleGraph 5)
      (by unfold CliqueFree; decide)
