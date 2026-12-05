import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2
-- Credit: @Oceanswave
/-! By induction on `r`, pick a nonzero `v ∈ W`, split `ι` into kernels containing `v` (at most `b`, contributing `≤ |ι|^r` each) and kernels not containing `v` (strictly lowering `finrank`). -/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2.H2 := by
  classical
  intro ι E _ _ _ _ K count h0 hstep b hb hcap r
  have htriv : ∀ m (W : Submodule ℝ E), count m W ≤ Fintype.card ι ^ m := by
    intro m
    induction m with
    | zero =>
      intro W
      rw [h0, pow_zero]
      split_ifs <;> omega
    | succ m ih =>
      intro W
      rw [hstep, pow_succ, mul_comm]
      calc ∑ i : ι, count m (W ⊓ K i)
          ≤ ∑ _i : ι, Fintype.card ι ^ m := Finset.sum_le_sum fun i _ => ih (W ⊓ K i)
        _ = Fintype.card ι * Fintype.card ι ^ m := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hbot : ∀ m, count m ⊥ = 0 := by
    intro m
    induction m with
    | zero => rw [h0, if_pos rfl]
    | succ m ih =>
      rw [hstep]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [bot_inf_eq, ih]
  induction r with
  | zero =>
    intro W hW
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hW)
    rw [hWbot, hbot 0]
    simp
  | succ r ih =>
    intro W hW
    by_cases hWbot : W = ⊥
    · rw [hWbot, hbot (r + 1), Nat.cast_zero, mul_zero]
      positivity
    · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
      let S : Finset ι := Finset.univ.filter (fun i => v ∈ K i)
      let T : Finset ι := Finset.univ.filter (fun i => v ∉ K i)
      have hsplit : ∑ i : ι, (count r (W ⊓ K i) : ℝ) =
          ∑ i ∈ S, (count r (W ⊓ K i) : ℝ) + ∑ i ∈ T, (count r (W ⊓ K i) : ℝ) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => v ∈ K i)
          (fun i => (count r (W ⊓ K i) : ℝ))).symm
      have hS_card : (S.card : ℝ) ≤ b := hcap v hv0
      have hS_bound : ∑ i ∈ S, (count r (W ⊓ K i) : ℝ) ≤ b * (Fintype.card ι : ℝ) ^ r := by
        have h1 : ∑ i ∈ S, (count r (W ⊓ K i) : ℝ) ≤
            (S.card : ℝ) * (Fintype.card ι : ℝ) ^ r := by
          calc ∑ i ∈ S, (count r (W ⊓ K i) : ℝ)
              ≤ ∑ _i ∈ S, (Fintype.card ι : ℝ) ^ r :=
                  Finset.sum_le_sum fun i _ => by exact_mod_cast htriv r (W ⊓ K i)
            _ = (S.card : ℝ) * (Fintype.card ι : ℝ) ^ r := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        exact h1.trans (mul_le_mul_of_nonneg_right hS_card (by positivity))
      have hT_elem : ∀ i ∈ T,
          (Fintype.card ι : ℝ) * (count r (W ⊓ K i) : ℝ) ≤
            (r : ℝ) * b * (Fintype.card ι : ℝ) ^ r := by
        intro i hi
        have hvnot : v ∉ K i := (Finset.mem_filter.mp hi).2
        have hlt : W ⊓ K i < W := lt_of_le_of_ne inf_le_left fun hEq => by
          have hvinf : v ∈ W ⊓ K i := by rwa [hEq]
          exact hvnot (Submodule.mem_inf.mp hvinf).2
        have hfin : Module.finrank ℝ ↥(W ⊓ K i) < Module.finrank ℝ W :=
          Submodule.finrank_lt_finrank_of_lt hlt
        exact ih (W ⊓ K i) (by omega)
      have hT_card : (T.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
        have hle : T.card ≤ (Finset.univ : Finset ι).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_univ] at hle
        exact_mod_cast hle
      have hT_bound : (Fintype.card ι : ℝ) * ∑ i ∈ T, (count r (W ⊓ K i) : ℝ) ≤
          (r : ℝ) * b * (Fintype.card ι : ℝ) ^ (r + 1) := by
        calc (Fintype.card ι : ℝ) * ∑ i ∈ T, (count r (W ⊓ K i) : ℝ)
            = ∑ i ∈ T, (Fintype.card ι : ℝ) * (count r (W ⊓ K i) : ℝ) := Finset.mul_sum _ _ _
          _ ≤ ∑ _i ∈ T, (r : ℝ) * b * (Fintype.card ι : ℝ) ^ r := Finset.sum_le_sum hT_elem
          _ = (T.card : ℝ) * ((r : ℝ) * b * (Fintype.card ι : ℝ) ^ r) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Fintype.card ι : ℝ) * ((r : ℝ) * b * (Fintype.card ι : ℝ) ^ r) :=
                mul_le_mul_of_nonneg_right hT_card (by positivity)
          _ = (r : ℝ) * b * (Fintype.card ι : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
      have hS_mul : (Fintype.card ι : ℝ) * ∑ i ∈ S, (count r (W ⊓ K i) : ℝ) ≤
          b * (Fintype.card ι : ℝ) ^ (r + 1) := by
        calc (Fintype.card ι : ℝ) * ∑ i ∈ S, (count r (W ⊓ K i) : ℝ)
            ≤ (Fintype.card ι : ℝ) * (b * (Fintype.card ι : ℝ) ^ r) :=
                mul_le_mul_of_nonneg_left hS_bound (Nat.cast_nonneg _)
          _ = b * (Fintype.card ι : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
      have hstepR : (count (r + 1) W : ℝ) = ∑ i : ι, (count r (W ⊓ K i) : ℝ) := by
        rw [hstep, Nat.cast_sum]
      rw [hstepR, hsplit, mul_add]
      have hrhs : ((r + 1 : ℕ) : ℝ) * b * (Fintype.card ι : ℝ) ^ (r + 1) =
          b * (Fintype.card ι : ℝ) ^ (r + 1) +
            (r : ℝ) * b * (Fintype.card ι : ℝ) ^ (r + 1) := by
        push_cast
        ring
      linarith
