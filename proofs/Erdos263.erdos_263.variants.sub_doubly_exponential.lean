import FormalConjectures.ErdosProblems.«263»

/-! Greedy Ahmes series approximation of a rational near the tail of `∑ 1 / a n`. -/

open Filter Topology

theorem OMA.solution : type_of% @Erdos263.erdos_263.variants.sub_doubly_exponential := by
  rintro a ha' ha'' ha''' ⟨hpos, -, hirr⟩
  let A (n : ℕ) : ℝ := a n
  have hA1 (n : ℕ) : 1 ≤ A n := Nat.one_le_cast.2 (hpos n)
  have hA0 (n : ℕ) : 0 < A n := by linarith [hA1 n]
  let t (n : ℕ) : ℝ := ∑' k, 1 / A (k + n)
  have ht_step (n : ℕ) : t n = 1 / A n + t (n + 1) := by
    have hs := (summable_nat_add_iff n).2 ha''
    simpa [t, add_assoc, add_comm 1] using hs.tsum_eq_zero_add
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha'''.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  have hgrow (n : ℕ) (hn : N ≤ n) : 4 / A n ^ 2 ≤ 1 / A (n + 1) := by
    have h := (div_le_iff₀ (pow_pos (hA0 n) 2)).1 (hN n hn)
    rw [div_le_div_iff₀ (pow_pos (hA0 n) 2) (hA0 _)]
    linarith
  let S : ℝ := ∑ k ∈ Finset.range N, 1 / A k
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show S + t N < S + t N + 1 / A N by linarith [one_div_pos.2 (hA0 N)])
  let r : ℝ := q
  let bf (n : ℕ) (x : ℝ) : ℕ := if n < N then a n else ⌈1 / (x - t (n + 1))⌉₊
  let R : ℕ → ℝ := Nat.rec r fun k x => x - 1 / (bf k x : ℝ)
  let b (n : ℕ) : ℕ := bf n (R n)
  let e (n : ℕ) : ℝ := R n - t n
  have hpartial (n : ℕ) : ∑ k ∈ Finset.range n, 1 / (b k : ℝ) = r - R n := by
    induction n with
    | zero => simp [R]
    | succ n ih => rw [Finset.sum_range_succ, ih]; change _ = r - (R n - 1 / (b n : ℝ)); ring
  have hbefore (n : ℕ) (hn : n ≤ N) : R n = r - ∑ k ∈ Finset.range n, 1 / A k := by
    induction n with
    | zero => simp [R]
    | succ n ih =>
      have hbn : bf n (R n) = a n := if_pos (by omega)
      change R n - 1 / (bf n (R n) : ℝ) = _
      rw [hbn, ih (by omega), Finset.sum_range_succ]; ring
  have hceil {D : ℝ} (hD : 0 < D) : 0 ≤ D - 1 / (⌈1 / D⌉₊ : ℝ) ∧ D - 1 / (⌈1 / D⌉₊ : ℝ) ≤ D ^ 2 := by
    have h1 : 1 / D ≤ (⌈1 / D⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / D⌉₊ : ℝ) < 1 / D + 1 := Nat.ceil_lt_add_one (by positivity)
    have hc : (0 : ℝ) < ⌈1 / D⌉₊ := lt_of_lt_of_le (by positivity) h1
    have h1' : 1 ≤ (⌈1 / D⌉₊ : ℝ) * D := by rwa [div_le_iff₀ hD] at h1
    have h2' : (⌈1 / D⌉₊ : ℝ) * D < 1 + D := by
      have := mul_lt_mul_of_pos_right h2 hD; field_simp at this; linarith
    constructor
    · rw [sub_nonneg, div_le_iff₀ hc]; linarith
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hc]
      have h3 : D ≤ D * ((⌈1 / D⌉₊ : ℝ) * D) := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left h1' hD.le
      have h4 : (D - D ^ 2) * (⌈1 / D⌉₊ : ℝ) = (⌈1 / D⌉₊ : ℝ) * D - D * ((⌈1 / D⌉₊ : ℝ) * D) := by ring
      linarith
  have hinv (m : ℕ) : 0 ≤ e (N + m) ∧ e (N + m) ≤ 1 / A (N + m) ∧
      (1 ≤ m → e (N + m) ≤ 4 / A (N + m - 1) ^ 2) := by
    induction m with
    | zero =>
      have hRN : R N = r - S := hbefore N le_rfl
      refine ⟨by simp only [e, hRN, add_zero]; linarith, by simp only [e, hRN, add_zero]; linarith, by omega⟩
    | succ m ih =>
      obtain ⟨he, hle, -⟩ := ih
      set n := N + m
      have hD : R n - t (n + 1) = e n + 1 / A n := by simp [e, ht_step n]; ring
      have hDpos : 0 < R n - t (n + 1) := by linarith [one_div_pos.2 (hA0 n)]
      have hbn : bf n (R n) = ⌈1 / (R n - t (n + 1))⌉₊ := if_neg (by omega)
      have he' : e (n + 1) = (R n - t (n + 1)) - 1 / (bf n (R n) : ℝ) := by
        change (R n - 1 / (bf n (R n) : ℝ)) - t (n + 1) = _; ring
      obtain ⟨c1, c2⟩ := hceil hDpos
      rw [← hbn, ← he'] at c1 c2
      have hsq : (R n - t (n + 1)) ^ 2 ≤ 4 / A n ^ 2 := by
        have h2 : R n - t (n + 1) ≤ 2 / A n := by linarith [show 2 / A n = 1 / A n + 1 / A n by ring]
        simpa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ hDpos.le h2 2
      have hkey := hgrow n (by omega)
      rw [show N + (m + 1) = n + 1 by omega]
      exact ⟨c1, by linarith, fun _ => by rw [show n + 1 - 1 = n by omega]; linarith⟩
  have hbpos (n : ℕ) : b n > 0 := by
    by_cases hn : n < N
    · simpa [b, bf, hn] using hpos n
    · obtain ⟨m, rfl⟩ : ∃ m, n = N + m := ⟨n - N, by omega⟩
      have hD : 0 < R (N + m) - t (N + m + 1) := by
        have := (hinv m).1; dsimp [e] at this; rw [ht_step] at this; linarith [one_div_pos.2 (hA0 (N + m))]
      simpa [b, bf, hn] using Nat.ceil_pos.2 (one_div_pos.2 hD)
  have hAe : Tendsto (fun m => A (N + m + 1) * e (N + m + 1)) atTop (𝓝 0) := by
    have hup : Tendsto (fun m => 4 * (A (N + m + 1) / A (N + m) ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp, add_comm] using (ha'''.comp (tendsto_add_atTop_nat N)).const_mul 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun m => mul_nonneg (hA0 _).le (by simpa [add_assoc] using (hinv (m + 1)).1)) fun m => ?_
    have h3 := (hinv (m + 1)).2.2 (by omega)
    rw [← add_assoc, show N + m + 1 - 1 = N + m by omega] at h3
    calc A (N + m + 1) * e (N + m + 1) ≤ A (N + m + 1) * (4 / A (N + m) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (hA0 _).le
      _ = 4 * (A (N + m + 1) / A (N + m) ^ 2) := by ring
  have hratio : Tendsto (fun n => (a n : ℝ) / (b n : ℝ)) atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat (N + 1)]
    have hAtop : Tendsto (fun m => A (m + (N + 1))) atTop atTop :=
      (tendsto_atTop_mono (g := A) (fun n => Nat.cast_le.2 (ha'.le_apply (x := n))) tendsto_natCast_atTop_atTop).comp
        (tendsto_add_atTop_nat (N + 1))
    have hlow : Tendsto (fun m => A (m + (N + 1)) / (A (m + (N + 1)) + 1)) atTop (𝓝 1) := by
      have h2 := tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_atTop_add_const_right _ 1 hAtop).inv_tendsto_atTop
      rw [sub_zero] at h2
      exact h2.congr fun m => by simp only [Pi.inv_apply]; have := hA0 (m + (N + 1)); field_simp; ring
    have hupp : Tendsto (fun m => 1 + A (m + (N + 1)) * e (m + (N + 1))) atTop (𝓝 1) := by
      simpa [show ∀ m, N + m + 1 = m + (N + 1) by omega] using tendsto_const_nhds (x := (1 : ℝ)).add hAe
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp (fun m => ?_) fun m => ?_
    · set n := m + (N + 1)
      have he := (hinv (m + 1)).1; rw [show N + (m + 1) = n by omega] at he
      have hD : R n - t (n + 1) = e n + 1 / A n := by simp [e, ht_step n]; ring
      have hDpos : 0 < R n - t (n + 1) := by linarith [one_div_pos.2 (hA0 n)]
      have hbn : (b n : ℝ) = ⌈1 / (R n - t (n + 1))⌉₊ := by simp [b, bf, show ¬ n < N by omega]
      have hinvD : 1 / (R n - t (n + 1)) ≤ A n := by
        rw [div_le_iff₀ hDpos]
        have := mul_le_mul_of_nonneg_left (show 1 / A n ≤ R n - t (n + 1) by linarith) (hA0 n).le
        rw [mul_one_div_cancel (hA0 n).ne'] at this; linarith
      have hblt : (b n : ℝ) < A n + 1 := by rw [hbn]; linarith [Nat.ceil_lt_add_one (show 0 ≤ 1 / (R n - t (n + 1)) by positivity)]
      have hbp : (0 : ℝ) < b n := by exact_mod_cast hbpos n
      rw [div_le_div_iff₀ (by linarith [hA0 n]) hbp]
      exact mul_le_mul_of_nonneg_left hblt.le (hA0 n).le
    · set n := m + (N + 1)
      have he := (hinv (m + 1)).1; rw [show N + (m + 1) = n by omega] at he
      have hD : R n - t (n + 1) = e n + 1 / A n := by simp [e, ht_step n]; ring
      have hDpos : 0 < R n - t (n + 1) := by linarith [one_div_pos.2 (hA0 n)]
      have hbn : (b n : ℝ) = ⌈1 / (R n - t (n + 1))⌉₊ := by simp [b, bf, show ¬ n < N by omega]
      have hbge : 1 ≤ (R n - t (n + 1)) * (b n : ℝ) := by
        rw [mul_comm, ← div_le_iff₀ hDpos, hbn]; exact Nat.le_ceil _
      have hbp : (0 : ℝ) < b n := by exact_mod_cast hbpos n
      rw [div_le_iff₀ hbp]
      have hAD : A n * (R n - t (n + 1)) = 1 + A n * e n := by
        rw [hD, mul_add, mul_one_div_cancel (hA0 n).ne', add_comm]
      calc A n = A n * 1 := (mul_one _).symm
        _ ≤ A n * ((R n - t (n + 1)) * b n) := mul_le_mul_of_nonneg_left hbge (hA0 n).le
        _ = (1 + A n * e n) * b n := by rw [← mul_assoc, hAD]
  have hR_lim : Tendsto R atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat (N + 1)]
    have he0 : Tendsto (fun m => e (m + (N + 1))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hAe.congr fun m => by rw [show N + m + 1 = m + (N + 1) by omega])
        (fun m => by simpa [show N + (m + 1) = m + (N + 1) by omega] using (hinv (m + 1)).1)
        (fun m => by
          have h1 := hA1 (m + (N + 1))
          have h0 : 0 ≤ e (m + (N + 1)) := by simpa [show N + (m + 1) = m + (N + 1) by omega] using (hinv (m + 1)).1
          exact le_mul_of_one_le_left h0 h1)
    have ht0 : Tendsto (fun m => t (m + (N + 1))) atTop (𝓝 0) :=
      (tendsto_sum_nat_add fun k => 1 / A k).comp (tendsto_add_atTop_nat (N + 1))
    simpa [e] using he0.add ht0
  have hsum : HasSum (fun n => 1 / (b n : ℝ)) r := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun _ => by positivity]
    simpa only [hpartial, sub_zero] using (tendsto_const_nhds (x := r)).sub hR_lim
  have := hirr b ⟨hbpos, hratio⟩
  rw [hsum.tsum_eq] at this
  exact q.not_irrational this
