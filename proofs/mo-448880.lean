import OMAStatements.S_mo_448880

open OMA.S_mo_448880 Asymptotics Filter
open scoped BigOperators Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_448880.main := by
  intro b u hmono hb hu0 hrec
  have hu (n : ℕ) : 0 ≤ u n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hu0]
      · rw [hrec n hn]
        exact add_nonneg (hb _) (Finset.sum_nonneg fun k hk =>
          mul_nonneg (ih k (Finset.mem_Ico.mp hk).2) (hb _))
  have hconv (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (n : ℕ) : 0 ≤ convolution a b n :=
    Finset.sum_nonneg fun k _ => mul_nonneg (ha _) (hb _)
  have hbu (n : ℕ) (hn : 0 < n) : b n ≤ u n := by
    rw [hrec n hn]
    exact le_add_of_nonneg_right (hconv u hu n)
  have hdom (n : ℕ) (hn : 0 < n) : convolution b b n ≤ u n - b n := by
    rw [hrec n hn, add_sub_cancel_left]
    exact Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_right (hbu k (Finset.mem_Ico.mp hk).1) (hb _)
  constructor
  · intro h
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [h.isLittleO.bound hε, eventually_ge_atTop 1] with n he hn
    simpa [Real.norm_eq_abs, abs_of_nonneg (hconv b hb n)] using
      (hdom n hn).trans ((le_abs_self _).trans he)
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h.bound (show (0:ℝ) < 1/2 by norm_num))
    have hzero (n : ℕ) (hn : 0 < n) (hbn : b n = 0) : u n = 0 := by
      rw [hrec n hn, hbn, zero_add]
      apply Finset.sum_eq_zero
      intro k _
      have hz : b (n-k) = 0 := le_antisymm ((hmono (Nat.sub_le _ _)).trans hbn.le) (hb _)
      simp [hz]
    have finiteBound (m : ℕ) : ∃ C : ℝ, 2 ≤ C ∧ ∀ k, 0 < k → k ≤ m → u k ≤ C*b k := by
      induction m with
      | zero => exact ⟨2,le_rfl,fun k hk hle => by omega⟩
      | succ m ih =>
        obtain ⟨C,hC,hf⟩ := ih
        let D := max C (u (m+1)/b (m+1))
        refine ⟨D,hC.trans (le_max_left ..),?_⟩
        intro k hk hle
        by_cases hm : k ≤ m
        · exact (hf _ hk hm).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (hb _))
        · have he : k = m+1 := by omega
          subst k
          rcases (hb (m+1)).eq_or_lt with he | he
          · rw [← he, hzero _ (by omega) he.symm, mul_zero]
          · exact (div_le_iff₀ he).mp (le_max_right ..)
    obtain ⟨C,hC,hf⟩ := finiteBound N
    have hCp : 0 < C := by linarith
    have scale (n : ℕ) (hprev : ∀ k, 0 < k → k < n → u k ≤ C*b k) :
        convolution u b n ≤ C * convolution b b n := by
      unfold convolution
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk1,hkn⟩ := Finset.mem_Ico.mp hk
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hprev k hk1 hkn) (hb _)
    have hglobal (n : ℕ) (hn : 0 < n) : u n ≤ C*b n := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases small : n ≤ N
        · exact hf _ hn small
        · have hs := scale n (fun k hk hkn => ih k hkn hk)
          have hh := hN n (by omega)
          simp only [Real.norm_eq_abs, abs_of_nonneg (hb n), abs_of_nonneg (hconv b hb n)] at hh
          rw [hrec n hn]
          nlinarith [mul_le_mul_of_nonneg_left hh hCp.le,
            mul_nonneg (sub_nonneg.mpr hC) (hb n)]
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [h.bound (div_pos hε hCp), eventually_ge_atTop 1] with n he hn
    have hs := scale n (fun k hk _ => hglobal k hk)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hb n), abs_of_nonneg (hconv b hb n)] at he
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hbu _ hn)),
      abs_of_nonneg (hb n)]
    rw [hrec n hn, add_sub_cancel_left]
    calc
      convolution u b n ≤ C * convolution b b n := hs
      _ ≤ C * (ε / C * b n) := mul_le_mul_of_nonneg_left he hCp.le
      _ = ε * b n := by field_simp
