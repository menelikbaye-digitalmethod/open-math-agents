import OMAStatements.S_mo_368931

open OMA.S_mo_368931

theorem OMA.solution : type_of% @OMA.S_mo_368931.main := by
  classical
  intro n m k d
  have expansion : (rowPoly m) ^ n = ∑ G : Fin n → Finset (Fin m),
      AddMonoidAlgebra.single (∑ i, rowWeight (G i)) 1 := by
    calc
      _ = ∏ _ : Fin n, (∑ S : Finset (Fin m),
            AddMonoidAlgebra.single (rowWeight S) (1 : ℕ)) := by simp [rowPoly]
      _ = _ := by rw [Fintype.prod_sum]; simp [AddMonoidAlgebra.prod_single]
  let f (v : Profile m) (c : ℕ) := if hasCounts k d v then c else 0
  have z (v : Profile m) : f v 0 = 0 := by simp [f]
  have add (v : Profile m) (a b : ℕ) : f v (a+b) = f v a + f v b := by
    by_cases h : hasCounts k d v <;> simp [f, h]
  rw [expansion, extractCount, AddMonoidAlgebra.coeff_sum]
  change _ = Finsupp.sum _ f
  rw [← Finsupp.sum_finsetSum_index z add, Finset.card_filter]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (z _)]
  simp [f, hasCounts, edgeCount, leafCount, rowWeight, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  congr
