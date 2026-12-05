import FormalConjectures.ErdosProblems.«963»

-- Reduction Erdos963.erdos_963.variants.positive.R2
-- Credit: @sntntHb (thanks to @loris-olsem and @perturbedmuffin for task-board notes on positive signed sums)

namespace OMA.R_Erdos963_erdos_963_variants_positive_R2

open Finset

def H1 : Prop :=
  ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) → 32 ≤ A.card → A.card ≤ 63 →
    ∃ B ⊆ A, 5 ≤ B.card ∧ AddDissociated (B : Set ℝ)

def H2 : Prop :=
  ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) → 64 ≤ A.card →
    ∃ B ⊆ A, Nat.log 2 A.card ≤ B.card ∧ AddDissociated (B : Set ℝ)

lemma two_mul_card_lt_three_pow {A B : Finset ℝ} (hpos : ∀ a ∈ A, 0 < a)
    (hBA : B ⊆ A) (hdiss : AddDissociated (B : Set ℝ))
    (hmax : ∀ C ⊆ A, AddDissociated (C : Set ℝ) → B ⊂ C → False) :
    2 * A.card + 1 ≤ 3 ^ B.card := by
  classical
  let T : Finset (B → ℝ) := Fintype.piFinset fun _ : B => ({-1, 0, 1} : Finset ℝ)
  have hTcard : T.card = 3 ^ B.card := by
    rw [Fintype.card_piFinset, prod_const]
    have h3 : ({-1, 0, 1} : Finset ℝ).card = 3 := by norm_num
    simp [h3]
  let Spos : Finset (B → ℝ) := T.filter fun ε => 0 < ∑ b : B, ε b * (b : ℝ)
  let Sneg : Finset (B → ℝ) := T.filter fun ε => ∑ b : B, ε b * (b : ℝ) < 0
  have hzero_mem : (fun _ : B => (0 : ℝ)) ∈ T := Fintype.mem_piFinset.2 fun _ => by simp
  have hdisj1 : Disjoint Spos Sneg := disjoint_filter.2 fun _ _ h1 h2 => by linarith
  have hnot_pos : (fun _ : B => (0 : ℝ)) ∉ Spos := fun h => by
    have := (mem_filter.1 h).2; simp at this
  have hnot_neg : (fun _ : B => (0 : ℝ)) ∉ Sneg := fun h => by
    have := (mem_filter.1 h).2; simp at this
  have hsubT : insert (fun _ : B => (0 : ℝ)) (Spos ∪ Sneg) ⊆ T :=
    insert_subset hzero_mem (union_subset (filter_subset _ _) (filter_subset _ _))
  have hneg_card : Spos.card ≤ Sneg.card := by
    refine card_le_card_of_injOn (fun ε b => -ε b) (fun ε hε => ?_) (fun ε₁ _ ε₂ _ h => ?_)
    · obtain ⟨hεT, hε0⟩ := mem_filter.1 (mem_coe.1 hε)
      refine mem_coe.2 (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun b => ?_, ?_⟩)
      · rcases mem_insert.1 (Fintype.mem_piFinset.1 hεT b) with h | h
        · simp [h]
        · rcases mem_insert.1 h with h | h
          · simp [h]
          · simp [mem_singleton.1 h]
      · have : (∑ b : B, -ε b * (b : ℝ)) = -(∑ b : B, ε b * (b : ℝ)) := by
          simp [neg_mul, sum_neg_distrib]
        linarith
    · funext b; exact neg_inj.1 (congrFun h b)
  have hsum_le : 1 + (Spos.card + Sneg.card) ≤ T.card := by
    have hnot_u : (fun _ : B => (0 : ℝ)) ∉ Spos ∪ Sneg :=
      mem_union.not.2 (not_or.2 ⟨hnot_pos, hnot_neg⟩)
    calc 1 + (Spos.card + Sneg.card)
        = (insert (fun _ : B => (0 : ℝ)) (Spos ∪ Sneg)).card := by
            rw [card_insert_of_notMem hnot_u, card_union_of_disjoint hdisj1, add_comm 1]
      _ ≤ T.card := card_le_card hsubT
  have hA_sub : A ⊆ Spos.image (fun ε => ∑ b : B, ε b * (b : ℝ)) := by
    intro a ha
    have hapos : 0 < a := hpos a ha
    have hex : ∃ ε ∈ T, ∑ b : B, ε b * (b : ℝ) = a := by
      by_cases haB : a ∈ B
      · refine ⟨fun b => if (b : ℝ) = a then 1 else 0, Fintype.mem_piFinset.2 fun b => ?_, ?_⟩
        · split_ifs <;> simp
        · simp only [ite_mul, one_mul, zero_mul]
          rw [sum_coe_sort B (fun x => if x = a then x else 0), sum_ite_eq', if_pos haB]
      · have hnd : ¬ AddDissociated ((insert a B : Finset ℝ) : Set ℝ) := fun h =>
          hmax (insert a B) (insert_subset ha hBA) h (ssubset_insert haB)
        obtain ⟨t, u, ht, hu, htu, hne, hsum⟩ := not_addDissociated_iff_exists_disjoint.1 hnd
        rw [coe_subset] at ht hu
        have hdiff : ∀ {x y : Finset ℝ}, x ⊆ insert a B → y ⊆ insert a B →
            Disjoint x y → ∑ z ∈ x, z = ∑ z ∈ y, z → a ∈ x →
            ∃ ε ∈ T, ∑ b : B, ε b * (b : ℝ) = a := by
          intro x y hx hy hxy hxy_sum hax
          have hx' : x.erase a ⊆ B := subset_insert_iff.1 hx
          have hy' : y ⊆ B := (subset_insert_iff_of_notMem (disjoint_left.1 hxy hax)).1 hy
          refine ⟨fun b => (if (b : ℝ) ∈ y then 1 else 0) - (if (b : ℝ) ∈ x.erase a then 1 else 0),
            Fintype.mem_piFinset.2 fun b => by split_ifs <;> simp, ?_⟩
          simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib]
          rw [sum_coe_sort B (fun z => if z ∈ y then z else 0),
              sum_coe_sort B (fun z => if z ∈ x.erase a then z else 0),
              sum_ite_mem, sum_ite_mem, inter_eq_right.2 hy', inter_eq_right.2 hx',
              ← hxy_sum, ← add_sum_erase x _ hax, add_sub_cancel_right]
        by_cases hat : a ∈ t
        · exact hdiff ht hu htu hsum hat
        · by_cases hau : a ∈ u
          · exact hdiff hu ht htu.symm hsum.symm hau
          · have htB := (subset_insert_iff_of_notMem hat).1 ht
            have huB := (subset_insert_iff_of_notMem hau).1 hu
            exact absurd (hdiss (coe_subset.2 htB) (coe_subset.2 huB) hsum) hne
    obtain ⟨ε, hεT, hεsum⟩ := hex
    exact mem_image.2 ⟨ε, mem_filter.2 ⟨hεT, hεsum.symm ▸ hapos⟩, hεsum⟩
  have hA_le : A.card ≤ Spos.card := (card_le_card hA_sub).trans card_image_le
  omega

theorem main : H1 → H2 → type_of% @Erdos963.erdos_963.variants.positive := by
  classical
  intro h1 h2 A hpos
  by_cases h64 : 64 ≤ A.card
  · exact h2 A hpos h64
  by_cases h32 : 32 ≤ A.card
  · obtain ⟨B, hBA, h5, hdiss⟩ := h1 A hpos h32 (by omega)
    have hlog : Nat.log 2 A.card = 5 := by
      apply le_antisymm
      · exact Nat.log_lt_of_lt_pow (by omega) (by omega : A.card < 2 ^ 6) |> Nat.lt_succ_iff.1
      · exact Nat.le_log_of_pow_le (by norm_num) h32
    exact ⟨B, hBA, hlog ▸ h5, hdiss⟩
  · obtain ⟨B, hB⟩ := (A.powerset.filter fun B : Finset ℝ => AddDissociated (B : Set ℝ)).exists_maximal
      ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
    simp only [mem_filter, mem_powerset] at hB
    have hbound : 2 * A.card + 1 ≤ 3 ^ B.card :=
      two_mul_card_lt_three_pow hpos hB.1.1 hB.1.2 fun C hCA hCd hBC =>
        hB.not_gt ⟨hCA, hCd⟩ hBC
    refine ⟨B, hB.1.1, ?_, hB.1.2⟩
    by_cases h0 : A.card ≤ 1
    · have : Nat.log 2 A.card = 0 := Nat.log_eq_zero_iff.2 (by omega)
      omega
    by_cases h3 : A.card ≤ 3
    · have hlog : Nat.log 2 A.card = 1 :=
        le_antisymm (Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) (by omega : A.card < 2 ^ 2)))
          (Nat.le_log_of_pow_le (by norm_num) (by omega))
      have : 1 ≤ B.card := by by_contra!; interval_cases B.card; omega
      omega
    by_cases h7 : A.card ≤ 7
    · have hlog : Nat.log 2 A.card = 2 :=
        le_antisymm (Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) (by omega : A.card < 2 ^ 3)))
          (Nat.le_log_of_pow_le (by norm_num) (by omega))
      have : 2 ≤ B.card := by by_contra!; interval_cases B.card <;> omega
      omega
    by_cases h15 : A.card ≤ 15
    · have hlog : Nat.log 2 A.card = 3 :=
        le_antisymm (Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) (by omega : A.card < 2 ^ 4)))
          (Nat.le_log_of_pow_le (by norm_num) (by omega))
      have : 3 ≤ B.card := by by_contra!; interval_cases B.card <;> omega
      omega
    · have hlog : Nat.log 2 A.card = 4 :=
        le_antisymm (Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) (by omega : A.card < 2 ^ 5)))
          (Nat.le_log_of_pow_le (by norm_num) (by omega))
      have : 4 ≤ B.card := by by_contra!; interval_cases B.card <;> omega
      omega

end OMA.R_Erdos963_erdos_963_variants_positive_R2
