import OMAStatements.S_arxiv_2605_24933

open OMA.S_arxiv_2605_24933
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_24933.main := by
  classical
  intro V _ _ G
  let singletonCover : PathCover G :=
    { count := Fintype.card V
      length := fun _ => 0
      vertices := (Equiv.sigmaUnique (Fin (Fintype.card V)) (fun _ => Fin 1)).trans
        (Fintype.equivFin V).symm
      step := fun _ j => Fin.elim0 j }
  have hcard (C : PathCover G) : (∑ i, C.length i) + C.count = Fintype.card V := by
    have h := Fintype.card_congr C.vertices
    simpa [Finset.sum_add_distrib] using h
  let P : Set ℕ := {p | ∃ C : PathCover G, p = C.count}
  let E : Set ℕ := {e | ∃ C : PathCover G, e = ∑ i, C.length i}
  have hP : P.Nonempty := ⟨singletonCover.count, singletonCover, rfl⟩
  obtain ⟨best, hbest⟩ := Nat.sInf_mem hP
  have hE : E.Nonempty := ⟨∑ i, best.length i, best, rfl⟩
  have hbounded : BddAbove E := by
    refine ⟨Fintype.card V, ?_⟩
    rintro _ ⟨C, rfl⟩
    have h := hcard C
    omega
  change sSup E = Fintype.card V - sInf P
  apply le_antisymm
  · apply csSup_le hE
    rintro _ ⟨C, rfl⟩
    have h := hcard C
    have hle : sInf P ≤ C.count := Nat.sInf_le ⟨C, rfl⟩
    omega
  · apply le_csSup hbounded
    refine ⟨best, ?_⟩
    have h := hcard best
    change sInf P = best.count at hbest
    omega
