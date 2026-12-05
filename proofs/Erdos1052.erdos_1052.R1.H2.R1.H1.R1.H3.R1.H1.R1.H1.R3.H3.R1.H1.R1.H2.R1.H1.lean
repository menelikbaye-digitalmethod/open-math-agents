import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1_H2_R1

/-! Pruning an entire path leaves at most one new terminal. The path cover is from futurum-dev PR 52476 and the pruning argument extends note 276180. -/
open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1_H2_R1.H1 := by
  classical
  intro P M f k W D msub rise unique width pre edges skip localBound
  let I := (range (k+1)).image f
  let Q := P \ I
  let T := P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)
  let U := Q.filter (fun p => ∀ c ∈ Q, ¬c ∣ p+1)
  let Z := P.filter (fun p => f k ∣ p+1)
  have qsub : Q ⊆ P := sdiff_subset
  have zcard : Z.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    exact unique _ (pre k le_rfl) p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
      (mem_filter.mp hp).2 (mem_filter.mp hq).2
  have coverU : U ⊆ T ∪ Z := by
    intro p hp
    obtain ⟨qp,root⟩ := mem_filter.mp hp
    by_cases old : p∈T
    · exact mem_union_left _ old
    have pred : ∃ c∈P, c∣p+1 := by
      by_contra! no
      exact old (mem_filter.mpr ⟨qsub qp,no⟩)
    obtain ⟨c,hc,dv⟩ := pred
    have hit : c∈I := by by_contra miss; exact root _ (mem_sdiff.mpr ⟨hc,miss⟩) dv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
    have le := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases last : i=k
    · exact mem_union_right _ (mem_filter.mpr ⟨qsub qp,last ▸ dv⟩)
    have eq := unique _ hc p (qsub qp) _ (pre (i+1) (by omega)) dv (edges i (by omega))
    exact False.elim ((mem_sdiff.mp qp).2 (mem_image.mpr ⟨i+1,mem_range.mpr (by omega),eq.symm⟩))
  have uw : U.card ≤ W+1 := (card_le_card coverU).trans
    ((card_union_le T Z).trans (Nat.add_le_add width zcard))
  obtain ⟨g,l,valid,cover⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1.cover_paths Q (fun c p => c∣p+1)
    (fun c hc p hp => rise c (qsub hc) p (qsub hp))
    (fun c hc p hp q hq => unique c (qsub hc) p (qsub hp) q (qsub hq))
  let marks (s : ℕ) := ((range (l s+1)).image (g s)) ∩ M
  have bounds (s : ℕ) (hs : s∈U) : (marks s).card ≤ D := by
    obtain ⟨_,mem,ed⟩ := valid s hs
    apply localBound (g s) (l s) (fun i hi => qsub (mem i hi)) ed
    intro i hi j hj eq
    exact (mem_sdiff.mp (mem j hj)).2 (mem_image.mpr ⟨i,mem_range.mpr (by omega),eq⟩)
  have all : M ⊆ {f 0} ∪ U.biUnion marks := by
    intro p hp
    by_cases hit : p∈I
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
      cases i with
      | zero => exact mem_union_left _ (mem_singleton_self _)
      | succ j => exact False.elim (skip j (by have := mem_range.mp hi; omega) hp)
    · obtain ⟨s,hs,h⟩ := mem_biUnion.mp (cover (mem_sdiff.mpr ⟨msub hp,hit⟩))
      exact mem_union_right _ (mem_biUnion.mpr ⟨s,hs,mem_inter.mpr ⟨h,hp⟩⟩)
  calc M.card ≤ ({f 0} ∪ U.biUnion marks).card := card_le_card all
       _ ≤ ({f 0}:Finset ℕ).card+(U.biUnion marks).card := card_union_le .. 
       _ ≤ 1+∑ s∈U,(marks s).card := by
          rw [card_singleton]
          exact Nat.add_le_add_left card_biUnion_le 1
       _ ≤ 1+∑ _s∈U,D := Nat.add_le_add_left (sum_le_sum bounds) 1
       _ ≤ 1+(W+1)*D := by simpa using Nat.add_le_add_left (Nat.mul_le_mul_right D uw) 1
