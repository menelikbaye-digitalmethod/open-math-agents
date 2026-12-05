import OMAStatements.S_oeis_a227631
import Mathlib

open OMA.S_oeis_a227631 Filter Topology

lemma hH_succ (m : ℕ) : H (m+1) = H m + 1 / ((m:ℚ) + 1) := by
  unfold H; rw [Finset.sum_range_succ]

lemma hH_mono : Monotone H := by
  apply monotone_nat_of_le_succ
  intro n
  rw [hH_succ]
  have : (0:ℚ) ≤ 1 / ((n:ℚ) + 1) := by positivity
  linarith

lemma hH_harm (m : ℕ) : H m = harmonic m := by
  unfold H harmonic
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast; rw [one_div]

lemma hH_one : H 1 = 1 := by
  simp [H]

lemma hH_unb (x : ℚ) : ∃ k, x < H k := by
  have h1 : Tendsto (fun n : ℕ => Real.log ((n+1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨k, hk⟩ := (h1.eventually_gt_atTop (x:ℝ)).exists
  refine ⟨k, ?_⟩
  have h2 := log_add_one_le_harmonic k
  have h3 : (x:ℝ) < ((harmonic k : ℚ) : ℝ) := lt_of_lt_of_le hk h2
  rw [hH_harm]
  exact_mod_cast h3

lemma hH_int (x : ℚ) (hx : 1 ≤ x) : ∃ m, 0 < m ∧ H m ≤ x ∧ x < H (m+1) := by
  classical
  have h := hH_unb x
  have hs := Nat.find_spec h
  have h2 : 2 ≤ Nat.find h := by
    by_contra hc
    have : Nat.find h ≤ 1 := by omega
    have := hH_mono this
    rw [hH_one] at this
    linarith
  refine ⟨Nat.find h - 1, by omega, ?_, ?_⟩
  · have := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
    exact not_lt.mp this
  · have e : Nat.find h - 1 + 1 = Nat.find h := by omega
    rw [e]; exact hs

lemma hsp_mem (m : ℕ) :
    splitter m ∈ {d : ℕ | 0 < d ∧ ∃ c : ℤ, H m ≤ (c : ℚ) / d ∧ (c : ℚ) / d < H (m + 1)} := by
  apply Nat.sInf_mem
  refine ⟨m+1, Nat.succ_pos m, ⌈H m * ((m+1 : ℕ):ℚ)⌉, ?_, ?_⟩
  · have hd : (0:ℚ) < ((m+1:ℕ):ℚ) := by positivity
    rw [le_div_iff₀ hd]
    exact Int.le_ceil _
  · have hd : (0:ℚ) < ((m+1:ℕ):ℚ) := by positivity
    rw [div_lt_iff₀ hd, hH_succ]
    have := Int.ceil_lt_add_one (H m * ((m+1 : ℕ):ℚ))
    have e : (H m + 1 / ((m:ℚ) + 1)) * ((m+1 : ℕ):ℚ) = H m * ((m+1 : ℕ):ℚ) + 1 := by
      push_cast; field_simp
    rw [e]; exact this

lemma hrow_inf (n : ℕ) (hn : 0 < n) : (row n).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨q, hq⟩ := exists_nat_gt (H (max N (n*n) + 1))
  have hq1 : 1 ≤ q := by
    have h0 : H 1 ≤ H (max N (n*n) + 1) := hH_mono (by omega)
    rw [hH_one] at h0
    have : (1:ℚ) < q := lt_of_le_of_lt h0 hq
    exact_mod_cast this.le
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  set c : ℕ := q * n + 1 with hc
  have hx : (c:ℚ) / n = q + 1 / n := by
    rw [hc]; push_cast; field_simp
  have hx1 : (1:ℚ) ≤ (c:ℚ)/n := by
    rw [hx]
    have : (1:ℚ) ≤ q := by exact_mod_cast hq1
    have : (0:ℚ) ≤ 1 / n := by positivity
    linarith
  obtain ⟨m, hm0, hm1, hm2⟩ := hH_int _ hx1
  have hmM : max N (n*n) < m := by
    by_contra hcon
    have h0 : H (m+1) ≤ H (max N (n*n) + 1) := hH_mono (by omega)
    have : (0:ℚ) ≤ 1 / n := by positivity
    rw [hx] at hm2
    linarith
  refine ⟨m, ⟨hm0, ?_⟩, lt_of_le_of_lt (le_max_left _ _) hmM⟩
  have hmem : n ∈ {d : ℕ | 0 < d ∧ ∃ c : ℤ, H m ≤ (c : ℚ) / d ∧ (c : ℚ) / d < H (m + 1)} := by
    refine ⟨hn, (c:ℤ), ?_, ?_⟩
    · rw [Int.cast_natCast]; exact hm1
    · rw [Int.cast_natCast]; exact hm2
  have hle : splitter m ≤ n := Nat.sInf_le hmem
  obtain ⟨hd, a, ha1, ha2⟩ := hsp_mem m
  rcases lt_or_eq_of_le hle with hlt | heq
  swap
  · exact heq
  exfalso
  set d := splitter m with hddef
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  have hne : a * (n:ℤ) - (c:ℤ) * d ≠ 0 := by
    intro h0
    have h1 : (n:ℤ) ∣ (c:ℤ) * d := ⟨a, by rw [mul_comm (n:ℤ)]; omega⟩
    have h2 : n ∣ c * d := by exact_mod_cast h1
    have h3 : Nat.Coprime n c := by
      rw [hc, add_comm, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right n
    have h4 : n ∣ d := h3.dvd_of_dvd_mul_left h2
    have := Nat.le_of_dvd hd h4
    omega
  have habs : (1:ℚ) ≤ |(a:ℚ) * n - (c:ℚ) * d| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  have hdiff : |(a:ℚ)/d - (c:ℚ)/n| < 1 / ((m:ℚ)+1) := by
    rw [hH_succ] at hm2 ha2
    rw [abs_lt]
    constructor <;> linarith
  have heq2 : (a:ℚ)/d - (c:ℚ)/n = ((a:ℚ) * n - (c:ℚ) * d) / ((d:ℚ) * n) := by
    field_simp
  rw [heq2, abs_div, abs_of_pos (mul_pos hdq hnq), div_lt_div_iff₀ (mul_pos hdq hnq) (by positivity)] at hdiff
  have h5 : (d:ℚ) * n ≤ (m:ℚ) + 1 := by
    have : d * n ≤ m + 1 := by
      have h6 : d * n ≤ n * n := Nat.mul_le_mul_right n hlt.le
      have h7 : n * n ≤ m := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hmM)
      omega
    exact_mod_cast this
  have h8 : 1 * ((m:ℚ)+1) ≤ |(a:ℚ) * n - (c:ℚ) * d| * ((m:ℚ)+1) :=
    mul_le_mul_of_nonneg_right habs (by positivity)
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a227631.main := by
  refine ⟨hrow_inf, ?_, ?_⟩
  · intro m hm
    refine ⟨splitter m, ⟨(hsp_mem m).1, hm, rfl⟩, ?_⟩
    rintro n ⟨_, _, h⟩
    exact h.symm
  · have hex : ∀ k : ℕ, ∃ m, 0 < m ∧ H m ≤ (k:ℚ)+1 ∧ (k:ℚ)+1 < H (m+1) := by
      intro k
      apply hH_int
      have : (0:ℚ) ≤ k := Nat.cast_nonneg k
      linarith
    choose f hf0 hf1 hf2 using hex
    have hf : StrictMono f := by
      intro i j hij
      by_contra hcon
      have h0 : H (f j) ≤ H (f i) := hH_mono (not_lt.mp hcon)
      have h1 : H (f j + 1) ≤ H (f i + 1) := hH_mono (by omega)
      have h2 : (i:ℚ) + 1 ≤ j := by exact_mod_cast hij
      have h3 := hf2 j
      have h4 := hf1 i
      have h5 := hf2 i
      have h6 := hf1 j
      have h7 : f j < f i := by
        rcases lt_or_eq_of_le (not_lt.mp hcon) with h | h
        · exact h
        · exfalso
          rw [h] at h3 h6
          rw [hH_succ] at h3
          have : 1 / ((f i:ℚ)+1) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (0:ℚ) ≤ f i := Nat.cast_nonneg _
            linarith
          rw [hH_succ] at h5
          have h8 : 1 / ((f i:ℚ)+1) < 1 := by
            rw [div_lt_one (by positivity)]
            have : (0:ℚ) < f i := by exact_mod_cast hf0 i
            linarith
          linarith
      have h9 : H (f j + 1) ≤ H (f i) := hH_mono (by omega)
      linarith
    have hrange : Set.range f = setOf (fun m => m ∈ row 1) := by
      ext m
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨hf0 k, ?_⟩
        have hmem : 1 ∈ {d : ℕ | 0 < d ∧ ∃ c : ℤ, H (f k) ≤ (c : ℚ) / d ∧ (c : ℚ) / d < H (f k + 1)} := by
          refine ⟨one_pos, (k:ℤ)+1, ?_, ?_⟩
          · simpa using hf1 k
          · simpa using hf2 k
        have hle : splitter (f k) ≤ 1 := Nat.sInf_le hmem
        have := (hsp_mem (f k)).1
        omega
      · rintro ⟨hm, hs⟩
        obtain ⟨_, c, hc1, hc2⟩ := hsp_mem m
        rw [hs, Nat.cast_one, div_one] at hc1 hc2
        have h1 : (1:ℚ) ≤ H m := by
          rw [← hH_one]; exact hH_mono hm
        have hc : (1:ℤ) ≤ c := by exact_mod_cast le_trans h1 hc1
        obtain ⟨k, hk⟩ : ∃ k : ℕ, c = (k:ℤ)+1 := ⟨(c-1).toNat, by omega⟩
        have hkq : (c:ℚ) = (k:ℚ)+1 := by rw [hk]; push_cast; ring
        rw [hkq] at hc1 hc2
        refine ⟨k, ?_⟩
        rcases lt_trichotomy (f k) m with h | h | h
        · have : H (f k + 1) ≤ H m := hH_mono (by omega)
          have := hf2 k
          linarith
        · exact h
        · have : H (m + 1) ≤ H (f k) := hH_mono (by omega)
          have := hf1 k
          linarith
    have hinf : (setOf (fun m => m ∈ row 1)).Infinite := hrow_inf 1 one_pos
    have hnth : Nat.nth (fun m => m ∈ row 1) = f := by
      apply ((Nat.nth_strictMono hinf).range_inj hf).mp
      rw [hrange]
      exact Nat.range_nth_of_infinite hinf
    rw [hnth]
    have hftop : Tendsto f atTop atTop := hf.tendsto_atTop
    have h0 : Tendsto (fun k : ℕ => (H (f k) : ℝ) - ((k:ℝ)+1)) atTop (𝓝 0) := by
      have hg : Tendsto (fun k : ℕ => -(1 / ((k:ℝ)+1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hg tendsto_const_nhds ?_ ?_
      · intro k
        have h2 := hf2 k
        rw [hH_succ] at h2
        have h3 : (k:ℚ) ≤ f k := by exact_mod_cast hf.id_le k
        have h4 : 1 / ((f k:ℚ)+1) ≤ 1 / ((k:ℚ)+1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h5 : -(1 / ((k:ℚ)+1)) ≤ H (f k) - ((k:ℚ)+1) := by linarith
        have h6 := (Rat.cast_le (K := ℝ)).mpr h5
        push_cast at h6
        exact h6
      · intro k
        have h5 : H (f k) - ((k:ℚ)+1) ≤ 0 := by linarith [hf1 k]
        have h6 := (Rat.cast_le (K := ℝ)).mpr h5
        push_cast at h6
        exact h6
    have h1 : Tendsto (fun k : ℕ => (H (f k) : ℝ) - Real.log (f k)) atTop
        (𝓝 Real.eulerMascheroniConstant) := by
      have := Real.tendsto_harmonic_sub_log.comp hftop
      refine this.congr (fun k => ?_)
      simp [hH_harm]
    have h2 : Tendsto (fun k : ℕ => Real.log (f k) - ((k:ℝ)+1)) atTop
        (𝓝 (0 - Real.eulerMascheroniConstant)) := by
      refine (h0.sub h1).congr (fun k => ?_)
      ring
    have h3 : Tendsto (fun k : ℕ => Real.log (f (k+1)) - Real.log (f k)) atTop (𝓝 1) := by
      have := ((h2.comp (tendsto_add_atTop_nat 1)).sub h2).add_const 1
      rw [sub_self, zero_add] at this
      refine this.congr (fun k => ?_)
      simp only [Function.comp]
      push_cast
      ring
    have h4 := (Real.continuous_exp.tendsto 1).comp h3
    refine h4.congr (fun k => ?_)
    have p1 : (0:ℝ) < f (k+1) := by exact_mod_cast hf0 (k+1)
    have p2 : (0:ℝ) < f k := by exact_mod_cast hf0 k
    simp only [Function.comp]
    rw [Real.exp_sub, Real.exp_log p1, Real.exp_log p2]
