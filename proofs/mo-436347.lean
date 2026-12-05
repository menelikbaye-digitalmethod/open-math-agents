import OMAStatements.S_mo_436347

open OMA.S_mo_436347 Finset

theorem OMA.solution : type_of% @OMA.S_mo_436347.main := by
  intro k a
  refine ⟨a.testBit, fun _ _ => rfl, ?_⟩
  intro h
  let T (n : ℕ) (w : ℕ × ℕ) : Prop := w = (n, a)
  have hp : PrimrecPred (fun p : ℕ × (ℕ × ℕ) => T p.1 p.2) :=
    Primrec.eq.comp Primrec.snd (Primrec.fst.pair (Primrec.const a))
  have ht : IsTest T := by
    obtain ⟨d, hd⟩ := hp
    have hc : ComputablePred (fun p : ℕ × (ℕ × ℕ) => T p.1 p.2) := ⟨d, Primrec.to_comp hd⟩
    refine ⟨hc.to_re, ?_⟩
    intro n s hs
    have hsub : s ⊆ {(n, a)} := fun w hw => mem_singleton.mpr (hs w hw)
    calc
      (∑ w ∈ s, (1 / 2 : ℝ)^w.1) ≤ ∑ w ∈ ({(n,a)} : Finset (ℕ × ℕ)), (1 / 2 : ℝ)^w.1 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (1 / 2 : ℝ)^n := sum_singleton _ _
  obtain ⟨n, hn⟩ := h T ht
  exact hn (n,a) rfl (fun _ _ => rfl)
