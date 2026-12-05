import OMAStatements.S_arxiv_2002_09916

open OMA.S_arxiv_2002_09916

private abbrev single (c : Costs) : Lot := ⟨c, 0, .uniform (0,0), .uniform (1,0)⟩

private def prefixMachine : Turing.FinTM2 :=
  { Turing.idComputer Bool with
    m := fun _ =>
      ([false, false, false, false, false, true, false, true, false] : List Bool).reverse.foldr
        (fun b k => Turing.TM2.Stmt.push () (fun _ => b) k) Turing.TM2.Stmt.halt }

private noncomputable def computation : Turing.TM2ComputableInPolyTime encCosts encLot single where
  tm := prefixMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun c := {
    steps := 1
    evals_in_steps := by rfl
    steps_le_m := by simp }

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_09916.main := by
  classical
  refine ⟨single, ⟨computation⟩, fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨s, a, ha, hcost⟩
    let buy (i : Item c) (j : Supplier c) : NNReal := if j = a i then 1 else 0
    have rowSum (i : Item c) : ∑ j, buy i j = 1 := by
      rw [Finset.sum_eq_single (a i)]
      · simp [buy]
      · intro j _ hj
        simp [buy, hj]
      · simp
    have rowCost (i : Item c) : ∑ j, val (c.price i j) * buy i j = val (c.price i (a i)) := by
      rw [Finset.sum_eq_single (a i)]
      · simp [buy]
      · intro j _ hj
        simp [buy, hj]
      · simp
    refine ⟨fun _ => s, fun _ => buy,
      fun _ _ => 0, ?_, ?_, fun _ => rfl, ?_⟩
    · intro t i j hj
      have hne : j ≠ a i := fun h => hj (h.symm ▸ ha i)
      exact if_neg hne
    · intro t i
      fin_cases t
      simp [single, Table.get, val] <;> exact rowSum i
    · change (∑ t : Fin 1, ((∑ j ∈ s, val (c.setup j)) +
        ∑ i : Item c, ((∑ j : Supplier c, val (c.price i j) * buy i j) +
          val (0,0) * 0))) ≤ val c.budget
      simpa only [Fin.sum_univ_one, mul_zero, add_zero, rowCost] using hcost
  · rintro ⟨s, x, stock, hs, hflow, hlast, hcost⟩
    have mass (i : Item c) : ∑ j, x 0 i j = 1 := by
      have h := hflow 0 i
      change (∑ u ∈ Finset.Iic (0 : Fin 1), ∑ j, x u i j) =
        (∑ _u ∈ Finset.Iic (0 : Fin 1), val (1,0)) + stock 0 i at h
      have hI : Finset.Iic (0 : Fin 1) = {0} := by decide
      simp [hI, val, show stock 0 i = 0 from hlast i] at h
      exact h
    have hn : (s 0).Nonempty := by
      by_contra hempty
      have h := mass 0
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hz (j : Supplier c) : x 0 0 j = 0 := hs 0 0 j (by rw [hempty]; simp)
      simp only [hz, Finset.sum_const_zero, zero_ne_one] at h
    have hmin (i : Item c) := Finset.exists_min_image (s 0) (fun j => val (c.price i j)) hn
    choose a ha hmin using hmin
    refine ⟨s 0, a, ha, ?_⟩
    have hitem (i : Item c) : val (c.price i (a i)) ≤ ∑ j, val (c.price i j) * x 0 i j := by
      calc
        val (c.price i (a i)) = ∑ j, val (c.price i (a i)) * x 0 i j := by
          rw [← Finset.mul_sum, mass, mul_one]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hj : j ∈ s 0
          · exact mul_le_mul_of_nonneg_right (hmin i j hj) zero_le
          · simp [hs 0 i j hj]
    have hbudget : (∑ j ∈ s 0, val (c.setup j)) +
         (∑ i, ∑ j, val (c.price i j) * x 0 i j) ≤ val c.budget := by
      change (∑ t : Fin 1, ((∑ j ∈ s t, val (c.setup j)) + ∑ i : Item c,
        ((∑ j, val (c.price i j) * x t i j) + val (0,0) * stock t i))) ≤ val c.budget at hcost
      simpa [Fin.sum_univ_one, val] using hcost
    exact le_trans (add_le_add_right (Finset.sum_le_sum fun i _ => hitem i) _) hbudget
