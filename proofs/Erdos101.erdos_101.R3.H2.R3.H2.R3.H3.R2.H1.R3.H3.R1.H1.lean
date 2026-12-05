import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H3.R1
-- Credit: @7fff-zip
-- H1 := ∀ (A B' : Finset ℝ²) (W : ℝ² → Finset ℝ²) (c C n : ℕ),     0 < n →     (∀ u ∈ A, W u ⊆ B' ∧ (W u).card = 4) →     B'.card ^ 2 ≤ C * n →     12 * n ≤ c * A.card →     ∃ a ∈ B', 2304 * n ≤ c ^ 2 * C * (A.filter (fun u => a ∈ W u)).card ^ 2

/-! Double counting: the incidences b ∈ W u with u ∈ A and b ∈ B' number 4 * #A, so an anchor of
maximal degree k has 4 * #A ≤ #B' * k. Squaring and combining with #B'^2 ≤ C n and
12 n ≤ c #A gives 2304 n^2 ≤ c^2 C n k^2; cancel n. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H1 := by
  intro A B' W c C n hn hW hB hA
  classical
  have hApos : 0 < A.card := by
    rcases Nat.eq_zero_or_pos A.card with h | h
    · rw [h, Nat.mul_zero] at hA
      omega
    · exact h
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hApos
  have hB'ne : B'.Nonempty := by
    have h4 : (W u0).card = 4 := (hW u0 hu0).2
    obtain ⟨x, hx⟩ : (W u0).Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨x, (hW u0 hu0).1 hx⟩
  obtain ⟨a, haB, hmax⟩ :=
    Finset.exists_max_image B' (fun b => (A.filter (fun u => b ∈ W u)).card) hB'ne
  refine ⟨a, haB, ?_⟩
  set k := (A.filter (fun u => a ∈ W u)).card with hk
  -- double counting of the incidences `b ∈ W u` with `b ∈ B'`, `u ∈ A`
  have hdc : ∑ b ∈ B', (A.filter (fun u => b ∈ W u)).card = ∑ u ∈ A, (W u).card := by
    calc ∑ b ∈ B', (A.filter (fun u => b ∈ W u)).card
        = ∑ b ∈ B', ∑ u ∈ A, (if b ∈ W u then 1 else 0) := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.card_filter]
      _ = ∑ u ∈ A, ∑ b ∈ B', (if b ∈ W u then 1 else 0) := Finset.sum_comm
      _ = ∑ u ∈ A, (W u).card := by
          refine Finset.sum_congr rfl (fun u hu => ?_)
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (hW u hu).1]
  have hsum : ∑ u ∈ A, (W u).card = 4 * A.card := by
    rw [Finset.sum_congr rfl (fun u hu => (hW u hu).2), Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]
  have hle : ∑ b ∈ B', (A.filter (fun u => b ∈ W u)).card ≤ B'.card * k := by
    calc ∑ b ∈ B', (A.filter (fun u => b ∈ W u)).card ≤ ∑ _b ∈ B', k :=
          Finset.sum_le_sum (fun b hb => hmax b hb)
      _ = B'.card * k := by rw [Finset.sum_const, smul_eq_mul]
  have h1 : 4 * A.card ≤ B'.card * k := by
    rw [hdc, hsum] at hle
    exact hle
  have e1 : (4 * A.card) ^ 2 ≤ (B'.card * k) ^ 2 := Nat.pow_le_pow_left h1 2
  have e2 : (12 * n) ^ 2 ≤ (c * A.card) ^ 2 := Nat.pow_le_pow_left hA 2
  have e4 : B'.card ^ 2 * k ^ 2 ≤ C * n * k ^ 2 := Nat.mul_le_mul_right _ hB
  have key : n * (2304 * n) ≤ n * (c ^ 2 * C * k ^ 2) := by
    calc n * (2304 * n) = 16 * (12 * n) ^ 2 := by ring
      _ ≤ 16 * (c * A.card) ^ 2 := Nat.mul_le_mul_left _ e2
      _ = c ^ 2 * (4 * A.card) ^ 2 := by ring
      _ ≤ c ^ 2 * (B'.card * k) ^ 2 := Nat.mul_le_mul_left _ e1
      _ = c ^ 2 * (B'.card ^ 2 * k ^ 2) := by ring
      _ ≤ c ^ 2 * (C * n * k ^ 2) := Nat.mul_le_mul_left _ e4
      _ = n * (c ^ 2 * C * k ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left key hn
