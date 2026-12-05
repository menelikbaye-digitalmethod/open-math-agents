import OMAStatements.S_arxiv_2201_09452

open OMA.S_arxiv_2201_09452

private theorem exists_run_start {n : ℕ} (w : Equiv.Perm (Fin n)) (j : Fin n) :
    ∃ i, i ≤ j ∧ RunStart w i ∧ w j ≤ w i := by
  classical
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases h : RunStart w j
    · exact ⟨j, le_rfl, h, le_rfl⟩
    · unfold RunStart at h
      push Not at h
      obtain ⟨i, hij, hv⟩ := h
      have hi : i < j := by
        change i.val < j.val
        omega
      obtain ⟨r, hr, hs, hv'⟩ := ih i hi
      exact ⟨r, hr.trans hi.le, hs, hv.trans hv'⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_09452.main := by
  intro n w
  classical
  have mem (i j : Fin n) : i ∈ rotheColumn w (w j) ↔ i < j ∧ w j < w i := by
    simp [rotheColumn]
  constructor
  · intro fw j hnonempty
    obtain ⟨x, hx⟩ := hnonempty
    obtain ⟨r, hrx, hr, hwr⟩ := exists_run_start w x
    have hj : ¬ RunStart w j := by
      intro hs
      exact ((mem x j).mp hx).2.not_ge
        (hwr.trans (fw r j (hrx.trans_lt ((mem x j).mp hx).1) hr hs).le)
    unfold RunStart at hj
    push Not at hj
    obtain ⟨i, hij, hwi⟩ := hj
    have hlt : i < j := by
      change i.val < j.val
      omega
    have hi : i ∈ rotheColumn w (w j) :=
      (mem i j).mpr ⟨hlt, lt_of_le_of_ne hwi (fun h => (ne_of_gt hlt) (w.injective h))⟩
    refine ⟨i, ⟨hi, ?_⟩, hij⟩
    intro k hk
    have hkj := ((mem k j).mp hk).1
    change k.val ≤ i.val
    change k.val < j.val at hkj
    omega
  · intro h i j hij _ hj
    by_contra! hji
    have hwlt : w j < w i :=
      lt_of_le_of_ne hji (fun h => (ne_of_gt hij) (w.injective h))
    obtain ⟨k, hk, hkpos⟩ := h j ⟨i, (mem i j).mpr ⟨hij, hwlt⟩⟩
    exact ((mem k j).mp hk.1).2.not_gt (hj k hkpos)
