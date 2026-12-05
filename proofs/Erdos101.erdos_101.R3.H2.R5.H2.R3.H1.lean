import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R3
/-! Three colors for pairs of secants. Problem and plan by @bennybuoy. -/

-- Problem and degree-two coloring argument by @bennybuoy (#80589).
open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3.H1 := by
  classical
  intro S E
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro two cap
    have sub (L : AffineSubspace ℝ ℝ²) :
        S.filter (fun x => L ∈ E x) ⊆ (insert a S).filter (fun x => L ∈ E x) :=
      filter_subset_filter _ (subset_insert a S)
    obtain ⟨c,hc⟩ := ih (fun x hx => two x (mem_insert_of_mem hx))
      (fun L => (card_le_card (sub L)).trans (cap L))
    let bad := (E a).biUnion (fun L => S.filter (fun x => L ∈ E x))
    have one (L) (hL : L ∈ E a) : (S.filter (fun x => L ∈ E x)).card ≤ 1 := by
      have h := cap L
      rw [filter_insert, if_pos hL,card_insert_of_notMem (fun h => ha (mem_filter.mp h).1)] at h
      omega
    have sz : bad.card ≤ 2 := calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _L ∈ E a, 1 := sum_le_sum one
      _ = 2 := by simpa using two a (mem_insert_self ..)
    obtain ⟨k,hk⟩ : ∃ k : Fin 3, k ∉ bad.image c := by
      by_contra! h
      have le := card_le_card (show (univ : Finset (Fin 3)) ⊆ bad.image c from fun x _ => h x)
      have im := card_image_le (s := bad) (f := c)
      simp at le
      omega
    have sep (x) (hx : x ∈ S) (eq : k = c x) : Disjoint (E a) (E x) := by
      apply disjoint_left.mpr
      intro L hl hr
      apply hk
      exact mem_image.mpr ⟨x,mem_biUnion.mpr ⟨L,hl,mem_filter.mpr ⟨hx,hr⟩⟩,eq.symm⟩
    refine ⟨fun x => if x = a then k else c x, ?_⟩
    intro x hx y hy ne eq
    by_cases xa : x = a
    · subst x
      exact sep y (mem_of_mem_insert_of_ne hy ne.symm) (by simpa [ne.symm] using eq)
    by_cases ya : y = a
    · subst y
      exact (sep x (mem_of_mem_insert_of_ne hx xa) (by simpa [xa] using eq.symm)).symm
    exact hc x (mem_of_mem_insert_of_ne hx xa) y (mem_of_mem_insert_of_ne hy ya) ne
      (by simpa [xa,ya] using eq)
