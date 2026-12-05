import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R4

open OMA.R_Erdos1052_erdos_1052_R5 OMA.R_Erdos1052_erdos_1052_R5_H2_R4 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R4.H1 := fun C => by
  classical
  have hF : (⋃ k ∈ Set.Iic (C + 3), {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}).Finite :=
    (Set.finite_Iic _).biUnion fun k _ => finite_card_primeFactors k
  refine ⟨hF.toFinset.sup (padicValNat 2), fun n hn hA q hq _ =>
    hA.not_ge <| Finset.le_sup (f := padicValNat 2) <| hF.mem_toFinset.2 ?_⟩
  have := two_adic_budget hn hq
  have := Finset.card_erase_of_mem hq
  have := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  exact Set.mem_biUnion (Set.mem_Iic.2 (by omega)) ⟨hn, rfl⟩
