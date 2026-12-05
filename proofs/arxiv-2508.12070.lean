import OMAStatements.S_arxiv_2508_12070

open OMA.S_arxiv_2508_12070

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_12070.main := by
  rintro V _ family p ⟨H, hH, ⟨col⟩⟩
  let c : V → Fin (p + 1) := fun v => if h : (col v).val < p then ⟨(col v).val, by omega⟩ else ⟨p, Nat.lt_succ_self p⟩
  let M₀ : SimpleGraph V := { Adj := fun x y => H.Adj x y ∧ c x = c y, symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩, loopless := ⟨fun _ h => H.irrefl h.1⟩ }
  have hc_eq : ∀ {x y}, H.Adj x y → c x = c y → (c x).val = p ∧ p ≤ (col x).val ∧ p ≤ (col y).val := fun {x y} hxy hcxy => by
    have hval := congrArg Fin.val hcxy; dsimp only [c] at hval ⊢
    by_cases hx : (col x).val < p <;> by_cases hy : (col y).val < p
    · rw [dif_pos hx, dif_pos hy] at hval; exact False.elim (col.valid hxy (Fin.ext hval))
    · rw [dif_pos hx, dif_neg hy] at hval; dsimp only at hval; omega
    · rw [dif_neg hx, dif_pos hy] at hval; dsimp only at hval; omega
    · rw [dif_neg hx]; exact ⟨rfl, by omega, by omega⟩
  obtain ⟨M, hMle, hMmin⟩ := exists_minimal_le_of_wellFoundedLT (AdmitsDecomposition family p) M₀ ⟨H, hH, c, fun _ _ hxy hcxy => ⟨(hc_eq hxy hcxy).1, hxy, hcxy⟩⟩
  refine ⟨M, hMmin, ⟨SimpleGraph.Coloring.mk (fun v => if (col v).val = p then (0 : Fin 2) else 1) fun {x y} hxy => ?_⟩⟩
  rcases hMle hxy with ⟨hHxy, hcxy⟩; rcases hc_eq hHxy hcxy with ⟨_, hpx, hpy⟩
  have hne : (col x).val ≠ (col y).val := fun h => col.valid hHxy (Fin.ext h)
  have := (col x).isLt; have := (col y).isLt; split_ifs <;> first | decide | omega
