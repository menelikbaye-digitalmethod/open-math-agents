import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H2_R2

theorem OMAabel (f : ℕ → ℝ) (a b : ℝ) (hb : 0 ≤ b) (hab : a < b) (hf : ∀ n, 0 ≤ f n)
    (h : ∀ L : ℕ, ∃ X ≥ L, ∑ n ∈ Finset.range X, f n / ((n : ℝ) + 1) ≤
      a * ∑ n ∈ Finset.range X, (1 : ℝ) / (n + 1)) :
    ∀ L : ℕ, ∃ N ≥ L, ∑ n ∈ Finset.range N, f n ≤ b * N := by
  intro L
  by_contra hcon
  push Not at hcon
  have hS0 : ∀ N : ℕ, 0 ≤ ∑ n ∈ Finset.range N, f n :=
    fun N => Finset.sum_nonneg (fun n _ => hf n)
  have key : ∀ k : ℕ,
      b * ((∑ n ∈ Finset.range (L + 1 + k), (1 : ℝ) / (n + 1)) -
        ∑ n ∈ Finset.range (L + 1), (1 : ℝ) / (n + 1)) ≤
      (∑ n ∈ Finset.range (L + 1 + k), f n / ((n : ℝ) + 1)) -
        (∑ n ∈ Finset.range (L + 1 + k), f n) / ((L + 1 + k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, sub_self, mul_zero]
      rw [sub_nonneg, Finset.sum_div]
      apply Finset.sum_le_sum
      intro n hn
      have hn' : (n : ℝ) + 1 ≤ ((L + 1 : ℕ) : ℝ) := by
        exact_mod_cast Finset.mem_range.mp hn
      exact div_le_div_of_nonneg_left (hf n) (by positivity) hn'
    | succ k ih =>
      have hx : (0 : ℝ) < ((L + 1 + k : ℕ) : ℝ) := by positivity
      have hSX := hcon (L + 1 + k) (by omega)
      have hidx : L + 1 + (k + 1) = (L + 1 + k) + 1 := by omega
      rw [hidx, Finset.sum_range_succ (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) (L + 1 + k),
        Finset.sum_range_succ (fun n : ℕ => f n / ((n : ℝ) + 1)) (L + 1 + k),
        Finset.sum_range_succ f (L + 1 + k)]
      have hcast : ((L + 1 + k + 1 : ℕ) : ℝ) = ((L + 1 + k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      generalize ((L + 1 + k : ℕ) : ℝ) = x at *
      generalize (∑ n ∈ Finset.range (L + 1 + k), f n) = s at *
      generalize (∑ n ∈ Finset.range (L + 1 + k), f n / ((n : ℝ) + 1)) = t at *
      generalize (∑ n ∈ Finset.range (L + 1 + k), (1 : ℝ) / (n + 1)) = h0 at *
      generalize (∑ n ∈ Finset.range (L + 1), (1 : ℝ) / (n + 1)) = hl at *
      generalize f (L + 1 + k) = fx at *
      have hx1 : (0 : ℝ) < x + 1 := by linarith
      have h6 : b / (x + 1) ≤ s / x - s / (x + 1) := by
        rw [le_sub_iff_add_le, ← add_div, div_le_div_iff₀ hx1 hx]
        nlinarith
      have h7 : t + fx / (x + 1) - (s + fx) / (x + 1) = t - s / (x + 1) := by
        field_simp
        ring
      have h8 : b * (h0 + 1 / (x + 1) - hl) = b * (h0 - hl) + b / (x + 1) := by
        field_simp
        ring
      rw [h7, h8]
      linarith
  have htend := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend
    (b * (∑ n ∈ Finset.range (L + 1), (1 : ℝ) / (n + 1)) / (b - a) + 1))
  obtain ⟨X, hXge, hX⟩ := h (max M (L + 1))
  have hk : L + 1 + (X - (L + 1)) = X := by
    have := le_of_max_le_right hXge
    omega
  have k1 := key (X - (L + 1))
  rw [hk] at k1
  have h7 := hM X (le_of_max_le_left hXge)
  have hdiv : 0 ≤ (∑ n ∈ Finset.range X, f n) / ((X : ℕ) : ℝ) :=
    div_nonneg (hS0 X) (Nat.cast_nonneg X)
  have hba : 0 < b - a := sub_pos.mpr hab
  have h8 := mul_le_mul_of_nonneg_left h7 hba.le
  have h9 : (b - a) * (b * (∑ n ∈ Finset.range (L + 1), (1 : ℝ) / (n + 1)) / (b - a) + 1) =
      b * (∑ n ∈ Finset.range (L + 1), (1 : ℝ) / (n + 1)) + (b - a) := by
    field_simp
  rw [h9] at h8
  simp only [] at h8 k1 hX
  nlinarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H2_R2.H1 := by
  intro f a b hb hab hf h
  exact OMAabel f a b hb hab hf h
