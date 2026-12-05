import OMAStatements.S_opg_friendly_partitions

namespace OMA.R_opg_friendly_partitions_R1

open OMA.S_opg_friendly_partitions

private lemma card_compl_pos_of_card_lt {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (hlt : A.card < Fintype.card V) : Aᶜ.Nonempty := by
  rw [← Finset.card_pos, Finset.card_compl]
  omega

private lemma friendly_at_of_same_ge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hreg : G.IsRegularOfDegree r)
    (A : Finset V) (v : V)
    (h : r ≤ 2 * ((G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A))).card) :
    ((G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A))).card ≥
      ((G.neighborFinset v).filter (fun w => ¬ (w ∈ A ↔ v ∈ A))).card := by
  have hsum := Finset.card_filter_add_card_filter_not (p := fun w => (w ∈ A ↔ v ∈ A)) (s := G.neighborFinset v)
  have hdeg : (G.neighborFinset v).card = r := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg v
  omega

private lemma friendly_at_outside_of_all_in {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hreg : G.IsRegularOfDegree r)
    (A : Finset V) (hclosed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A) (w : V) (hw : w ∉ A) :
    ((G.neighborFinset w).filter (fun u => (u ∈ A ↔ w ∈ A))).card ≥
      ((G.neighborFinset w).filter (fun u => ¬ (u ∈ A ↔ w ∈ A))).card := by
  apply friendly_at_of_same_ge G r hreg A w
  have hdiff0 : ((G.neighborFinset w).filter (fun u => ¬ (u ∈ A ↔ w ∈ A))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hnot
    rw [SimpleGraph.mem_neighborFinset] at hu
    have huA : u ∈ A := by
      by_contra huN
      exact hnot (by simp [hw, huN])
    exact hw (hclosed u huA w hu.symm)
  have hsum := Finset.card_filter_add_card_filter_not (p := fun u => (u ∈ A ↔ w ∈ A)) (s := G.neighborFinset w)
  have hdeg : (G.neighborFinset w).card = r := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg w
  omega

private lemma r0_case : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 2 ≤ Fintype.card V → G.IsRegularOfDegree 0 →
    ∃ A : Finset V, IsFriendlyPartition G A := by
  intro V _ _ G _ hV hreg
  have hnon : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hnon
  refine ⟨{v₀}, Finset.singleton_nonempty v₀, ?_, ?_⟩
  · exact card_compl_pos_of_card_lt {v₀} (by simp; omega)
  · intro v
    exact friendly_at_of_same_ge G 0 hreg {v₀} v (by omega)

private lemma r1_case : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V → G.IsRegularOfDegree 1 →
    ∃ A : Finset V, IsFriendlyPartition G A := by
  intro V _ _ G _ hV hreg
  have hnon : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hnon
  have hdeg0 : (G.neighborFinset v₀).card = 1 := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg v₀
  obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp hdeg0
  have hadj : G.Adj v₀ v₁ := by
    rw [← SimpleGraph.mem_neighborFinset, hv₁_eq]
    exact Finset.mem_singleton_self v₁
  have hne : v₀ ≠ v₁ := hadj.ne
  let A : Finset V := {v₀, v₁}
  have hclosed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A := by
    intro x hx y hxy
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · right
      have hy : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
      rw [hv₁_eq, Finset.mem_singleton] at hy
      exact hy
    · left
      have hdeg1 : (G.neighborFinset x).card = 1 := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg x
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdeg1
      have hv0_mem : v₀ ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
      have hy_mem : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
      rw [hz_eq, Finset.mem_singleton] at hv0_mem hy_mem
      exact hy_mem.trans hv0_mem.symm
  refine ⟨A, ⟨v₀, by simp [A]⟩, ?_, ?_⟩
  · exact card_compl_pos_of_card_lt A (by dsimp only [A]; have := Finset.card_le_two (a := v₀) (b := v₁); omega)
  · intro v
    by_cases hv : v ∈ A
    · apply friendly_at_of_same_ge G 1 hreg A v
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · have : v₁ ∈ (G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A)) := by
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨hadj, by simp [A]⟩
        have hpos := Finset.card_pos.mpr ⟨v₁, this⟩
        omega
      · have : v₀ ∈ (G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A)) := by
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨hadj.symm, by simp [A]⟩
        have hpos := Finset.card_pos.mpr ⟨v₀, this⟩
        omega
    · exact friendly_at_outside_of_all_in G 1 hreg A hclosed v hv

private lemma r2_case : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 6 ≤ Fintype.card V → G.IsRegularOfDegree 2 →
    ∃ A : Finset V, IsFriendlyPartition G A := by
  intro V _ _ G _ hV hreg
  have hnon : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hnon
  have hdeg0 : (G.neighborFinset v₀).card = 2 := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg v₀
  obtain ⟨v₁, v₂, h12, hv0_eq⟩ := Finset.card_eq_two.mp hdeg0
  have hadj01 : G.Adj v₀ v₁ := by
    rw [← SimpleGraph.mem_neighborFinset, hv0_eq]; simp
  have hadj02 : G.Adj v₀ v₂ := by
    rw [← SimpleGraph.mem_neighborFinset, hv0_eq]; simp
  have h01 : v₀ ≠ v₁ := hadj01.ne
  have h02 : v₀ ≠ v₂ := hadj02.ne
  by_cases hadj12 : G.Adj v₁ v₂
  · let A : Finset V := {v₀, v₁, v₂}
    have hclosed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A := by
      intro x hx y hxy
      have hy : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
      have hdegx : (G.neighborFinset x).card = 2 := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg x
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [hv0_eq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp [A]
      · have hsub : {v₀, v₂} ⊆ G.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl; exact hadj01.symm; exact hadj12
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair h02, hdegx])
        rw [← heq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp [A]
      · have hsub : {v₀, v₁} ⊆ G.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl; exact hadj02.symm; exact hadj12.symm
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair h01, hdegx])
        rw [← heq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp [A]
    refine ⟨A, ⟨v₀, by simp [A]⟩, ?_, ?_⟩
    · have hcard : A.card ≤ 3 := by
        calc A.card ≤ ({v₁, v₂} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := by have := Finset.card_le_two (a := v₁) (b := v₂); omega
      exact card_compl_pos_of_card_lt A (by omega)
    · intro v
      by_cases hv : v ∈ A
      · apply friendly_at_of_same_ge G 2 hreg A v
        have hsub : G.neighborFinset v ⊆ (G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A)) := by
          intro w hw
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          refine ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hw, ?_⟩
          have hwA := hclosed v hv w ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
          simp [hv, hwA]
        have hle := Finset.card_le_card hsub
        have hdegv : (G.neighborFinset v).card = 2 := by
          simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg v
        omega
      · exact friendly_at_outside_of_all_in G 2 hreg A hclosed v hv
  · by_cases hw_ex : ∃ w : V, w ∉ ({v₀, v₁, v₂} : Finset V) ∧ G.Adj w v₁ ∧ G.Adj w v₂
    · obtain ⟨w, hw_not, hw1, hw2⟩ := hw_ex
      have hw0 : w ≠ v₀ := fun h => hw_not (by simp [h])
      let A : Finset V := {v₀, v₁, v₂, w}
      have hclosed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A := by
        intro x hx y hxy
        have hy : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
        have hdegx : (G.neighborFinset x).card = 2 := by
          simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg x
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [hv0_eq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> simp [A]
        · have hsub : {v₀, w} ⊆ G.neighborFinset x := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [SimpleGraph.mem_neighborFinset]
            rcases hz with rfl | rfl; exact hadj01.symm; exact hw1.symm
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hw0.symm, hdegx])
          rw [← heq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> simp [A]
        · have hsub : {v₀, w} ⊆ G.neighborFinset x := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [SimpleGraph.mem_neighborFinset]
            rcases hz with rfl | rfl; exact hadj02.symm; exact hw2.symm
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hw0.symm, hdegx])
          rw [← heq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> simp [A]
        · have hsub : {v₁, v₂} ⊆ G.neighborFinset x := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [SimpleGraph.mem_neighborFinset]
            rcases hz with rfl | rfl; exact hw1; exact hw2
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair h12, hdegx])
          rw [← heq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> simp [A]
      refine ⟨A, ⟨v₀, by simp [A]⟩, ?_, ?_⟩
      · have hcard : A.card ≤ 4 := by
          calc A.card ≤ ({v₁, v₂, w} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ (({v₂, w} : Finset V).card + 1) + 1 := by
              have := Finset.card_insert_le v₁ ({v₂, w} : Finset V); omega
            _ ≤ 4 := by have := Finset.card_le_two (a := v₂) (b := w); omega
        exact card_compl_pos_of_card_lt A (by omega)
      · intro v
        by_cases hv : v ∈ A
        · apply friendly_at_of_same_ge G 2 hreg A v
          have hsub : G.neighborFinset v ⊆ (G.neighborFinset v).filter (fun u => (u ∈ A ↔ v ∈ A)) := by
            intro u hu
            rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
            refine ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hu, ?_⟩
            have huA := hclosed v hv u ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)
            simp [hv, huA]
          have hle := Finset.card_le_card hsub
          have hdegv : (G.neighborFinset v).card = 2 := by
            simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg v
          omega
        · exact friendly_at_outside_of_all_in G 2 hreg A hclosed v hv
    · let A : Finset V := {v₀, v₁, v₂}
      refine ⟨A, ⟨v₀, by simp [A]⟩, ?_, ?_⟩
      · have hcard : A.card ≤ 3 := by
          calc A.card ≤ ({v₁, v₂} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := by have := Finset.card_le_two (a := v₁) (b := v₂); omega
        exact card_compl_pos_of_card_lt A (by omega)
      · intro v
        apply friendly_at_of_same_ge G 2 hreg A v
        by_cases hv : v ∈ A
        · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · have hsub : {v₁, v₂} ⊆ (G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A)) := by
              intro z hz; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact ⟨hadj01, by simp [A]⟩
              · exact ⟨hadj02, by simp [A]⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_pair h12] at this
            omega
          · have hmem : v₀ ∈ (G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A)) := by
              rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
              exact ⟨hadj01.symm, by simp [A]⟩
            have hpos := Finset.card_pos.mpr ⟨v₀, hmem⟩
            omega
          · have hmem : v₀ ∈ (G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A)) := by
              rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
              exact ⟨hadj02.symm, by simp [A]⟩
            have hpos := Finset.card_pos.mpr ⟨v₀, hmem⟩
            omega
        · have hnot_adj0 : ¬ G.Adj v v₀ := by
            intro hadj
            have hv_mem : v ∈ G.neighborFinset v₀ := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
            rw [hv0_eq] at hv_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
            rcases hv_mem with rfl | rfl <;> exact hv (by simp [A])
          have hnot_both : ¬ (G.Adj v v₁ ∧ G.Adj v v₂) := fun h => hw_ex ⟨v, hv, h.1, h.2⟩
          have hdiff_le : ((G.neighborFinset v).filter (fun w => ¬ (w ∈ A ↔ v ∈ A))).card ≤ 1 := by
            have hsub : (G.neighborFinset v).filter (fun w => ¬ (w ∈ A ↔ v ∈ A)) ⊆
                if G.Adj v v₁ then {v₁} else {v₂} := by
              intro w hw
              rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
              have hwA : w ∈ A := by
                by_contra hwN
                exact hw.2 (by simp [hv, hwN])
              simp only [A, Finset.mem_insert, Finset.mem_singleton] at hwA
              rcases hwA with rfl | rfl | rfl
              · exact absurd hw.1 hnot_adj0
              · rw [if_pos hw.1]; exact Finset.mem_singleton_self w
              · have hn1 : ¬ G.Adj v v₁ := fun h1 => hnot_both ⟨h1, hw.1⟩
                rw [if_neg hn1]; exact Finset.mem_singleton_self w
            have hle := Finset.card_le_card hsub
            split_ifs at hle <;> simpa using hle
          have hsum := Finset.card_filter_add_card_filter_not (p := fun w => (w ∈ A ↔ v ∈ A)) (s := G.neighborFinset v)
          have hdegv : (G.neighborFinset v).card = 2 := by
            simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg v
          omega

def H1 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree 3 →
    ∃ A : Finset V, IsFriendlyPartition G A

def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree r →
    ∃ A : Finset V, IsFriendlyPartition G A

theorem main : H1 → H2 → type_of% @OMA.S_opg_friendly_partitions.main := by
  intro h1 h2 r
  by_cases hr0 : r = 0
  · subst hr0; exact ⟨2, r0_case⟩
  · by_cases hr1 : r = 1
    · subst hr1; exact ⟨4, r1_case⟩
    · by_cases hr2 : r = 2
      · subst hr2; exact ⟨6, r2_case⟩
      · by_cases hr3 : r = 3
        · subst hr3; exact h1
        · exact h2 r (by omega)

end OMA.R_opg_friendly_partitions_R1
