import OMAStatements.S_arxiv_2302_08394

open OMA.S_arxiv_2302_08394 MvPolynomial

private def T1 : RootedTree 8 := ⟨![0, 0, 1, 2, 3, 2, 0, 6, 6], by decide⟩
private def T2 : RootedTree 8 := ⟨![0, 0, 1, 2, 3, 3, 1, 0, 7], by decide⟩
private def L1 : List (Finset (Fin 9)) := [∅, {0}, {0, 1}, {0, 6}, {0, 1, 2}, {0, 1, 6}, {0, 1, 2, 3}, {0, 1, 2, 6}, {0, 1, 2, 3, 6}]
private def L2 : List (Finset (Fin 9)) := [∅, {0}, {0, 7}, {0, 1}, {0, 1, 2}, {0, 1, 7}, {0, 1, 2, 7}, {0, 1, 2, 3}, {0, 1, 2, 3, 7}]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_08394.main := by
  refine ⟨8, T1, T2, ?_, ?_⟩
  · rintro ⟨σ, h0, hσ⟩
    exact (by decide : ∀ a b c d : Fin 9, T2.Adj 0 a → T2.Adj a b → T2.Adj b c → T2.Adj b d →
      b ≠ 0 → a ≠ c → a ≠ d → c ≠ d → False) (σ 1) (σ 2) (σ 3) (σ 5)
      (h0 ▸ (hσ 0 1).1 (by decide)) ((hσ 1 2).1 (by decide))
      ((hσ 2 3).1 (by decide)) ((hσ 2 5).1 (by decide))
      (fun h => (by decide : (2 : Fin 9) ≠ 0) (σ.injective (h.trans h0.symm)))
      (fun h => (by decide : (1 : Fin 9) ≠ 3) (σ.injective h))
      (fun h => (by decide : (1 : Fin 9) ≠ 5) (σ.injective h))
      (fun h => (by decide : (3 : Fin 9) ≠ 5) (σ.injective h))
  · have h1 : Finset.univ.filter T1.IsAdmissible = L1.toFinset := by decide
    have h2 : Finset.univ.filter T2.IsAdmissible = L2.toFinset := by decide
    have he : L1.map (fun s => (s.card, T1.boundaryCard s)) = L2.map (fun s => (s.card, T2.boundaryCard s)) := by decide
    have pf (T : RootedTree 8) (L : List (Finset (Fin 9))) (hf : Finset.univ.filter T.IsAdmissible = L.toFinset) (hn : L.Nodup) :
        T.A = ((L.map fun s => (s.card, T.boundaryCard s)).map fun p => X 0 ^ p.1 * X 1 ^ p.2).sum := by
      rw [RootedTree.A, hf, List.sum_toFinset _ hn, List.map_map]; rfl
    rw [pf T1 L1 h1 (by decide), pf T2 L2 h2 (by decide), he]
