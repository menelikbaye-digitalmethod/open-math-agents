import OMAStatements.S_mo_363421

open OMA.S_mo_363421
open scoped BigOperators Classical

private theorem compatible_mono {n : ℕ} {u v : Finset (MarkedCycle n)}
    (h : u ⊆ v) (hv : Compatible v) : Compatible u :=
  ⟨fun c hc => hv.1 c (h hc), fun c hc d hd hne => hv.2 c (h hc) d (h hd) hne⟩

private theorem create_mul_apply {n : ℕ} (c : MarkedCycle n) (M : CycleMatrix n)
    (u v : Finset (MarkedCycle n)) :
    (create c * M) u v = if Compatible u ∧ c ∈ u then M (u.erase c) v else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : Compatible u ∧ c ∈ u
  · rw [if_pos h]
    simp [create, h.1, h.2, eq_comm (a := u.erase c)]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun w _ => ?_
    have hw : ¬ (Compatible u ∧ c ∈ u ∧ u.erase c = w) :=
      fun hw => h ⟨hw.1, hw.2.1⟩
    simp [create, hw]

private theorem create_sq {n : ℕ} (c : MarkedCycle n) : create c ^ 2 = 0 := by
  ext u v
  rw [pow_two, create_mul_apply]
  by_cases h : Compatible u ∧ c ∈ u
  · rw [if_pos h]
    simp [create]
  · simp [h]

private theorem create_commute {n : ℕ} (c d : MarkedCycle n) :
    Commute (create c) (create d) := by
  classical
  by_cases hcd : c = d
  · subst d
    exact Commute.refl _
  · change create c * create d = create d * create c
    ext u v
    rw [create_mul_apply, create_mul_apply]
    by_cases h : Compatible u
    · have h₁ := compatible_mono (Finset.erase_subset c u) h
      have h₂ := compatible_mono (Finset.erase_subset d u) h
      have herase : (u.erase c).erase d = (u.erase d).erase c := by
        ext a
        simp only [Finset.mem_erase, and_left_comm]
      by_cases hc : c ∈ u <;> by_cases hd : d ∈ u <;>
        simp [create, h, h₁, h₂, hc, hd, hcd, Ne.symm hcd, herase]
    · simp [h]

private theorem exp_create {n : ℕ} (c : MarkedCycle n) :
    NormedSpace.exp (create c) = 1 + create c := by
  have hp (k : ℕ) (hk : k ∉ Finset.range 2) :
      ((k.factorial : ℚ)⁻¹) • (create c) ^ k = 0 := by
    have hk' : 2 ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk'
    simp [pow_add, create_sq]
  simp only [NormedSpace.exp_eq_tsum_rat]
  rw [tsum_eq_sum hp]
  simp [Finset.sum_range_succ]

private theorem exp_apply_subset {n : ℕ} (s u : Finset (MarkedCycle n)) :
    NormedSpace.exp (∑ c ∈ s, create c) u ∅ =
      if Compatible u ∧ u ⊆ s then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty =>
    rw [Finset.sum_empty, NormedSpace.exp_zero]
    by_cases h : u = ∅
    · subst u
      simp [Compatible]
    · simp [h]
  | insert c s hcs ih =>
    rw [Finset.sum_insert hcs, Matrix.exp_add_of_commute _ _
      (Commute.sum_right _ _ _ (fun d _ => create_commute c d)),
      exp_create, add_mul, one_mul, Matrix.add_apply, create_mul_apply, ih, ih]
    by_cases h : Compatible u
    · have he := compatible_mono (Finset.erase_subset c u) h
      by_cases hc : c ∈ u
      · have hnot : ¬ u ⊆ s := fun hs => hcs (hs hc)
        have hiff : u.erase c ⊆ s ↔ u ⊆ insert c s := by
          constructor
          · intro hs d hd
            by_cases hdc : d = c
            · subst d
              exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hs (Finset.mem_erase.mpr ⟨hdc, hd⟩))
          · intro hs d hd
            obtain ⟨hdc, hdu⟩ := Finset.mem_erase.mp hd
            exact (Finset.mem_insert.mp (hs hdu)).resolve_left hdc
        simp [h, hc, he, hnot, hiff]
      · have hiff : u ⊆ s ↔ u ⊆ insert c s := by
          exact ⟨fun hs => hs.trans (Finset.subset_insert _ _), fun hs d hd =>
            (Finset.mem_insert.mp (hs hd)).resolve_left (fun hdc => hc (hdc ▸ hd))⟩
        simp [h, hc, hiff]
    · simp [h]

private theorem inl_mem_marked {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    Sum.inl i ∈ markedCycles p ↔ i ∉ p.support := by
  simp [markedCycles]

private theorem inr_mem_marked {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    Sum.inr q ∈ markedCycles p ↔ q ∈ p.cycleFactorsFinset := by
  simp [markedCycles]

private theorem marked_compatible {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Compatible (markedCycles p) := by
  constructor
  · intro c hc
    cases c with
    | inl i => trivial
    | inr q =>
      exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp ((inr_mem_marked p q).mp hc)).1
  · intro c hc d hd hcd
    cases c with
    | inl i =>
      cases d with
      | inl j =>
        have hij : i ≠ j := fun h => hcd (congrArg Sum.inl h)
        simpa [labels] using hij
      | inr q =>
        have hi := (inl_mem_marked p i).mp hc
        have hq := Equiv.Perm.mem_cycleFactorsFinset_support_le ((inr_mem_marked p q).mp hd)
        simpa [labels] using (fun h : i ∈ q.support => hi (hq h))
    | inr q =>
      cases d with
      | inl i =>
        have hi := (inl_mem_marked p i).mp hd
        have hq := Equiv.Perm.mem_cycleFactorsFinset_support_le ((inr_mem_marked p q).mp hc)
        simpa [labels, disjoint_comm] using (fun h : i ∈ q.support => hi (hq h))
      | inr r =>
        have hqr : q ≠ r := fun h => hcd (congrArg Sum.inr h)
        exact Equiv.Perm.disjoint_iff_disjoint_support.mp
          (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint p
            ((inr_mem_marked p q).mp hc) ((inr_mem_marked p r).mp hd) hqr)

private theorem complete_family {n : ℕ} (u : Finset (MarkedCycle n))
    (hu : Compatible u) (hfull : u.biUnion labels = Finset.univ) :
    ∃ p : Equiv.Perm (Fin n), markedCycles p = u := by
  let s := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun q => Sum.inr q ∈ u)
  have hs (q : Equiv.Perm (Fin n)) : q ∈ s ↔ Sum.inr q ∈ u := by simp [s]
  have hdisj : (s : Set (Equiv.Perm (Fin n))).Pairwise Equiv.Perm.Disjoint := by
    intro q hq r hr hqr
    exact Equiv.Perm.disjoint_iff_disjoint_support.mpr
      (hu.2 _ ((hs q).mp hq) _ ((hs r).mp hr) (fun h => hqr (Sum.inr.inj h)))
  let p := s.noncommProd id (hdisj.mono' fun _ _ => Equiv.Perm.Disjoint.commute)
  have hp : p.cycleFactorsFinset = s :=
    Equiv.Perm.cycleFactorsFinset_eq_finset.mpr ⟨fun q hq => hu.1 _ ((hs q).mp hq), hdisj, rfl⟩
  refine ⟨p, ?_⟩
  ext c
  cases c with
  | inl i =>
    rw [inl_mem_marked]
    constructor
    · intro hi
      have hi' : i ∈ u.biUnion labels := hfull ▸ Finset.mem_univ i
      obtain ⟨c, hc, hci⟩ := Finset.mem_biUnion.mp hi'
      cases c with
      | inl j =>
        have hij : i = j := by simpa [labels] using hci
        simpa [hij] using hc
      | inr q =>
        have hq : q ∈ p.cycleFactorsFinset := hp.symm ▸ (hs q).mpr hc
        exact (hi (Equiv.Perm.mem_cycleFactorsFinset_support_le hq hci)).elim
    · intro hi hip
      obtain ⟨q, hq, hqi⟩ := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hip
      have hqu := (hs q).mp (hp ▸ hq)
      have hd := hu.2 (Sum.inl i) hi (Sum.inr q) hqu (by simp)
      have hni : ¬ i ∈ labels (Sum.inr q) := Finset.disjoint_left.mp hd (by simp [labels])
      exact hni hqi
  | inr q => rw [inr_mem_marked, hp, hs]

theorem OMA.solution : type_of% @OMA.S_mo_363421.main := by
  intro n
  have h (u : Finset (MarkedCycle n)) :
      cycleExp n u ∅ = if Compatible u then 1 else 0 := by
    simpa [cycleExp] using exp_apply_subset (Finset.univ : Finset (MarkedCycle n)) u
  refine ⟨?_, h, ?_, complete_family, ?_⟩
  · exact Commute.isNilpotent_sum (fun c _ => ⟨2, create_sq c⟩)
      (fun c d _ _ => create_commute c d)
  · intro p q hpq
    apply Equiv.Perm.cycleFactorsFinset_injective
    ext r
    rw [← inr_mem_marked, ← inr_mem_marked, hpq]
  · intro p
    refine ⟨?_, by rw [h, if_pos (marked_compatible p)]⟩
    apply Finset.eq_univ_of_forall
    intro i
    by_cases hi : i ∈ p.support
    · obtain ⟨q, hq, hqi⟩ := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hi
      exact Finset.mem_biUnion.mpr ⟨Sum.inr q, (inr_mem_marked p q).mpr hq, hqi⟩
    · exact Finset.mem_biUnion.mpr
        ⟨Sum.inl i, (inl_mem_marked p i).mpr hi, Finset.mem_singleton_self i⟩
