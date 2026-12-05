import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R5.H2.R5.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R5.H2.R1
-- Credit: @futurum-dev

/-! Greedy selection by strong induction on |I|: pick i in I; the indices equal to i or whose set meets
B i number at most a b (each of the at most a points of B i lies in at most b sets); remove them,
recurse, and add i to the family found. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1.H1 := by
  classical
  intro α β I B a b ha hb hBa hdeg
  have main : ∀ n : ℕ, ∀ I : Finset α, I.card = n → (∀ i ∈ I, (B i).card ≤ a) →
      (∀ (x : β) (J : Finset α), J ⊆ I → (∀ i ∈ J, x ∈ B i) → J.card ≤ b) →
      ∃ S ⊆ I, I.card ≤ a * b * S.card ∧ (S : Set α).PairwiseDisjoint B := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro I hn hBa hdeg
      rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact ⟨∅, by simp, by simp, by simp⟩
      have hNI : I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i)) ⊆ I := Finset.filter_subset _ _
      have hiN : i ∈ I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i)) :=
        Finset.mem_filter.mpr ⟨hi, Or.inl rfl⟩
      have hNcard : (I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i))).card ≤ a * b := by
        rcases (B i).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
        · have hsub : I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i)) ⊆ {i} := by
            intro j hj
            rcases (Finset.mem_filter.mp hj).2 with h | h
            · simp [h]
            · exact absurd (by rw [he]; exact Finset.disjoint_empty_right _) h
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton]; exact Nat.mul_pos ha hb)
        · have hsub : I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i)) ⊆
              (B i).biUnion (fun x => I.filter (fun j => x ∈ B j)) := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rw [Finset.mem_biUnion]
            rcases hj.2 with h | h
            · exact ⟨x0, hx0, Finset.mem_filter.mpr ⟨hj.1, h ▸ hx0⟩⟩
            · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp h
              exact ⟨x, hx2, Finset.mem_filter.mpr ⟨hj.1, hx1⟩⟩
          calc (I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i))).card
              ≤ ((B i).biUnion (fun x => I.filter (fun j => x ∈ B j))).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ x ∈ B i, (I.filter (fun j => x ∈ B j)).card := Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ B i, b := Finset.sum_le_sum (fun x _ =>
                hdeg x _ (Finset.filter_subset _ _) (fun j hj => (Finset.mem_filter.mp hj).2))
            _ = (B i).card * b := by simp
            _ ≤ a * b := Nat.mul_le_mul_right _ (hBa i hi)
      have hlt : (I \ I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i))).card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hNI ⟨i, hiN⟩)
      obtain ⟨S, hS, hcard, hdisj⟩ := ih _ hlt
        (I \ I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i))) rfl
        (fun j hj => hBa j (Finset.mem_sdiff.mp hj).1)
        (fun x J hJ hx => hdeg x J (hJ.trans Finset.sdiff_subset) hx)
      have hiS : i ∉ S := fun h => (Finset.mem_sdiff.mp (hS h)).2 hiN
      refine ⟨insert i S, Finset.insert_subset hi (hS.trans Finset.sdiff_subset), ?_, ?_⟩
      · have hsplit := Finset.card_sdiff_add_card_eq_card hNI
        rw [Finset.card_insert_of_notMem hiS, Nat.mul_succ]
        omega
      · rw [Finset.coe_insert]
        refine Set.PairwiseDisjoint.insert hdisj (fun s hs _ => ?_)
        by_contra hnd
        exact (Finset.mem_sdiff.mp (hS hs)).2 (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp (hS hs)).1, Or.inr (fun h => hnd h.symm)⟩)
  exact main I.card I rfl hBa hdeg
