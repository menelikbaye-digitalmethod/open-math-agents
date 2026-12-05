import OMAStatements.S_oeis_a244250
import Mathlib

open OMA.S_oeis_a244250

theorem OMA.a244250_tri (k n : ℕ) : k * (k + 1) / 2 ≤ n ↔ k * (k + 1) ≤ 2 * n := by
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
  rw [ht]
  omega

theorem OMA.a244250_hd (i c : ℕ) (hi : 1 ≤ i) : i * (i + 1) ≤ 2 * (i * c) ↔ i * i < 2 * (i * c) := by
  constructor
  · intro h
    nlinarith
  · intro h
    have h1 : i < 2 * c := Nat.lt_of_mul_lt_mul_left (a := i) (by linarith)
    have h2 := Nat.mul_le_mul_left i (show i + 1 ≤ 2 * c from h1)
    linarith

/-- For `k (k+1)/2 ≤ n`: `k ∣ n - k (k+1)/2` iff `k ∣ n` (`k` odd) or `k ∣ n - k/2` (`k` even). -/
theorem OMA.a244250_dv (k n : ℕ) (h : k * (k + 1) / 2 ≤ n) :
    k ∣ n - k * (k + 1) / 2 ↔ if k % 2 = 1 then k ∣ n else k ∣ n - k / 2 := by
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' k
  · have e : 2 * r * (2 * r + 1) / 2 = 2 * r * r + r := by
      rw [show 2 * r * (2 * r + 1) = 2 * (2 * r * r + r) from by ring]
      omega
    rw [e] at h ⊢
    rw [if_neg (by omega), show 2 * r / 2 = r from by omega,
      show n - (2 * r * r + r) = n - r - 2 * r * r from by omega]
    exact Nat.dvd_sub_iff_left (by omega) (dvd_mul_right _ _)
  · have e : (2 * r + 1) * (2 * r + 1 + 1) / 2 = (2 * r + 1) * (r + 1) := by
      rw [show (2 * r + 1) * (2 * r + 1 + 1) = 2 * ((2 * r + 1) * (r + 1)) from by ring]
      omega
    rw [e] at h ⊢
    rw [if_pos (by omega)]
    exact Nat.dvd_sub_iff_left h (dvd_mul_right _ _)

theorem OMA.a244250_P (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n)).filter (fun i => i % 2 = 1 ∧ i ∣ n) =
      n.divisors.filter (fun e => e % 2 = 1 ∧ e * e < 2 * n) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a244250_tri]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, h2⟩, h3, ⟨c, rfl⟩⟩
    exact ⟨⟨Dvd.intro c rfl, by omega⟩, h3, (OMA.a244250_hd i c h1).mp h2⟩
  · rintro ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩
    have h1 : 1 ≤ i := by omega
    have hc : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h
        omega
      · exact h
    exact ⟨⟨⟨h1, Nat.le_mul_of_pos_right i hc⟩, (OMA.a244250_hd i c h1).mpr h4⟩, h3, Dvd.intro c rfl⟩

theorem OMA.a244250_N (j : ℕ) (hj : 1 ≤ j) :
    (((Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j)).filter
      (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2))).card =
      (j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j)).card := by
  apply Finset.card_nbij' (fun i => i / 2) (fun h => 2 * h)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a244250_tri] at hi ⊢
    obtain ⟨⟨⟨h1, _⟩, h2⟩, h3, h4⟩ := hi
    obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
    have hh : 1 ≤ h := by omega
    rw [show 2 * h / 2 = h by omega] at h4 ⊢
    have hle : h ≤ j := by nlinarith
    obtain ⟨t, ht⟩ := h4
    have hj' : j = h * (2 * t + 1) := by
      have : j = (j - h) + h := by omega
      rw [this, ht]
      ring
    refine ⟨⟨Dvd.intro _ hj'.symm, by omega⟩, ?_, by nlinarith⟩
    rintro ⟨s, hs⟩
    have : h * (2 * t + 1) = h * (2 * s) := by rw [← hj', hs]; ring
    have := Nat.eq_of_mul_eq_mul_left hh this
    omega
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a244250_tri] at hh ⊢
    obtain ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩ := hh
    have hh1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with h' | h'
      · subst h'; simp at h0
      · exact h'
    have hc : 2 * h < c := by
      have : h * (2 * h) < h * c := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' c
    · exfalso
      apply h3
      exact ⟨t, by rw [ht]; ring⟩
    · refine ⟨⟨⟨by omega, by nlinarith⟩, by nlinarith⟩, by omega, ?_⟩
      rw [show 2 * h / 2 = h by omega]
      refine ⟨t, ?_⟩
      rw [ht]
      have : h * (2 * t + 1) = 2 * h * t + h := by ring
      omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter] at hi
    show 2 * (i / 2) = i
    omega
  · intro h _
    show 2 * h / 2 = h
    omega

theorem OMA.a244250_E (j : ℕ) :
    (j.divisors.filter (fun h => 2 * h ∣ j ∧ 2 * h * h < j)).card =
      (j.divisors.filter (fun e => e % 2 = 0 ∧ e * e < 2 * j)).card := by
  apply Finset.card_nbij' (fun h => 2 * h) (fun e => e / 2)
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hh ⊢
    obtain ⟨⟨_, h0⟩, h3, h4⟩ := hh
    exact ⟨⟨h3, h0⟩, by omega, by nlinarith⟩
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at he ⊢
    obtain ⟨⟨h1, h0⟩, h3, h4⟩ := he
    obtain ⟨h, rfl⟩ : ∃ h, e = 2 * h := ⟨e / 2, by omega⟩
    rw [show 2 * h / 2 = h by omega]
    exact ⟨⟨dvd_trans (Dvd.intro_left 2 rfl) h1, h0⟩, h1, by nlinarith⟩
  · intro h _
    show 2 * h / 2 = h
    omega
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter] at he
    show 2 * (e / 2) = e
    omega

theorem OMA.a244250_md (j : ℕ) :
    A067742 j = (j.divisors.filter (fun d => j ≤ 2 * (d * d) ∧ d * d < 2 * j)).card := by
  unfold A067742
  congr 1
  apply Finset.filter_congr
  intro d _
  rw [Real.sqrt_le_left (by positivity), Real.lt_sqrt (by positivity), div_le_iff₀ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast (by linarith : (j : ℝ) ≤ 2 * ((d : ℝ) * d)), by exact_mod_cast (by linarith : (d : ℝ) * d < 2 * j)⟩
  · rintro ⟨h1, h2⟩
    have h1' : (j : ℝ) ≤ 2 * ((d : ℝ) * d) := by exact_mod_cast h1
    have h2' : (d : ℝ) * d < 2 * j := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩

/-- The signed count over the legs is the number of middle divisors. -/
theorem OMA.a244250_core (j : ℕ) (hn : 1 ≤ j) :
    ∑ k ∈ (Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j),
      (-1 : ℤ) ^ (k + 1) * (if k ∣ j - k * (k + 1) / 2 then 1 else 0) =
    ((j.divisors.filter (fun d => j ≤ 2 * (d * d) ∧ d * d < 2 * j)).card : ℤ) := by
  have ht : ∀ k ∈ (Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j),
      (-1 : ℤ) ^ (k + 1) * (if k ∣ j - k * (k + 1) / 2 then 1 else 0) =
        (if k % 2 = 1 ∧ k ∣ j then (1 : ℤ) else 0) - (if k % 2 = 0 ∧ k ∣ j - k / 2 then 1 else 0) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hv := OMA.a244250_dv k j hk.2
    by_cases h1 : k % 2 = 1
    · have c0 : ¬ (k % 2 = 0 ∧ k ∣ j - k / 2) := fun h => by omega
      rw [if_pos h1] at hv
      rw [if_congr hv rfl rfl, Even.neg_one_pow (by rw [Nat.even_add_one, Nat.not_even_iff]; exact h1),
        if_neg c0, sub_zero, one_mul]
      by_cases hd : k ∣ j
      · have c1 : k % 2 = 1 ∧ k ∣ j := ⟨h1, hd⟩
        rw [if_pos hd, if_pos c1]
      · have c1 : ¬ (k % 2 = 1 ∧ k ∣ j) := fun h => hd h.2
        rw [if_neg hd, if_neg c1]
    · have h0 : k % 2 = 0 := by omega
      have c1 : ¬ (k % 2 = 1 ∧ k ∣ j) := fun h => h1 h.1
      rw [if_neg h1] at hv
      rw [if_congr hv rfl rfl, Odd.neg_one_pow (by rw [Nat.odd_add_one, Nat.not_odd_iff]; exact h0),
        if_neg c1, zero_sub]
      by_cases hd : k ∣ j - k / 2
      · have c0 : k % 2 = 0 ∧ k ∣ j - k / 2 := ⟨h0, hd⟩
        rw [if_pos hd, if_pos c0]
        norm_num
      · have c0 : ¬ (k % 2 = 0 ∧ k ∣ j - k / 2) := fun h => hd h.2
        rw [if_neg hd, if_neg c0]
        norm_num
  rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
    OMA.a244250_P j hn, OMA.a244250_N j hn]
  have hS := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => e * e < 2 * j))
    (fun e => 2 * e * e < j)
  have hS2 := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => e * e < 2 * j))
    (fun e => e % 2 = 0)
  have hT := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => 2 * e * e < j))
    (fun e => 2 * e ∣ j)
  rw [Finset.filter_filter, Finset.filter_filter] at hS hS2 hT
  have e1 : j.divisors.filter (fun e => e * e < 2 * j ∧ 2 * e * e < j) =
      j.divisors.filter (fun e => 2 * e * e < j) :=
    Finset.filter_congr (fun e _ => ⟨fun h => h.2, fun h => ⟨by nlinarith, h⟩⟩)
  have e2 : j.divisors.filter (fun e => e * e < 2 * j ∧ ¬ (2 * e * e < j)) =
      j.divisors.filter (fun d => j ≤ 2 * (d * d) ∧ d * d < 2 * j) :=
    Finset.filter_congr (fun e _ => ⟨fun h => ⟨by nlinarith [h.2], h.1⟩, fun h => ⟨h.2, by nlinarith [h.1]⟩⟩)
  have e3 : j.divisors.filter (fun e => e * e < 2 * j ∧ e % 2 = 0) =
      j.divisors.filter (fun e => e % 2 = 0 ∧ e * e < 2 * j) :=
    Finset.filter_congr (fun e _ => and_comm)
  have e4 : j.divisors.filter (fun e => e * e < 2 * j ∧ ¬ (e % 2 = 0)) =
      j.divisors.filter (fun e => e % 2 = 1 ∧ e * e < 2 * j) :=
    Finset.filter_congr (fun e _ => ⟨fun h => ⟨by omega, h.1⟩, fun h => ⟨h.2, by omega⟩⟩)
  have e5 : j.divisors.filter (fun e => 2 * e * e < j ∧ 2 * e ∣ j) =
      j.divisors.filter (fun h => 2 * h ∣ j ∧ 2 * h * h < j) :=
    Finset.filter_congr (fun e _ => and_comm)
  have e6 : j.divisors.filter (fun e => 2 * e * e < j ∧ ¬ (2 * e ∣ j)) =
      j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j) :=
    Finset.filter_congr (fun e _ => and_comm)
  rw [e1, e2] at hS
  rw [e3, e4] at hS2
  rw [e5, e6] at hT
  have hE := OMA.a244250_E j
  push_cast
  omega

theorem OMA.a244250_r (n k : ℕ) : k ≤ A003056 n ↔ k * (k + 1) / 2 ≤ n := by
  unfold A003056
  have mono : ∀ a b : ℕ, a ≤ b → a * (a + 1) / 2 ≤ b * (b + 1) / 2 := fun a b h =>
    Nat.div_le_div_right (Nat.mul_le_mul h (by omega))
  constructor
  · intro h
    have h0 : Nat.findGreatest (fun k => k * (k + 1) / 2 ≤ n) n *
        (Nat.findGreatest (fun k => k * (k + 1) / 2 ≤ n) n + 1) / 2 ≤ n :=
      Nat.findGreatest_spec (P := fun k => k * (k + 1) / 2 ≤ n) (Nat.zero_le n) (by simp)
    exact le_trans (mono _ _ h) h0
  · intro h
    have hk := (OMA.a244250_tri k n).mp h
    exact Nat.le_findGreatest (by nlinarith) h

theorem OMA.a244250_mono (n k : ℕ) (hk : 1 ≤ k) : A235791 n (k + 1) ≤ A235791 n k := by
  unfold A235791
  apply Int.ceil_le_ceil
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have h : ((n : ℚ) + 1) / ((k + 1 : ℕ) : ℚ) ≤ ((n : ℚ) + 1) / (k : ℚ) :=
    div_le_div_of_nonneg_left (by positivity) hk' (by push_cast; linarith)
  push_cast at h ⊢
  linarith

/-- The total length of the first `m` legs. -/
theorem OMA.a244250_len (n m : ℕ) :
    ((∑ i ∈ Finset.range m, A237591 n (i + 1) : ℕ) : ℤ) = A235791 n 1 - A235791 n (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, ih]
    unfold A237591
    rw [Int.toNat_of_nonneg (by have := OMA.a244250_mono n (m + 1) (by omega); omega)]
    ring

theorem OMA.a244250_flen (c : ℕ → ℕ) (x : ℕ → ℤ) (m : ℕ) :
    ((List.range m).flatMap (fun i => List.replicate (c (i + 1)) (x (i + 1)))).length =
      ∑ i ∈ Finset.range m, c (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]
    simp

theorem OMA.solution : type_of% @OMA.S_oeis_a244250.main := by
  intro n hn
  have hr1 : 1 ≤ A003056 n := (OMA.a244250_r n 1).mpr (by omega)
  have hrl := (OMA.a244250_tri _ n).mp ((OMA.a244250_r n (A003056 n)).mp le_rfl)
  have hru : 2 * n < (A003056 n + 1) * (A003056 n + 1 + 1) := by
    by_contra hc
    have := (OMA.a244250_r n (A003056 n + 1)).mpr ((OMA.a244250_tri _ n).mpr (by omega))
    omega
  obtain ⟨r, hr⟩ : ∃ r, A003056 n = r + 1 := ⟨A003056 n - 1, by omega⟩
  rw [hr] at hrl hru
  have hlq : ((r : ℚ) + 1) * ((r : ℚ) + 1 + 1) ≤ 2 * n := by exact_mod_cast hrl
  have hru' : 2 * n + 2 ≤ (r + 1 + 1) * (r + 1 + 1 + 1) := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (r + 1 + 1)
    omega
  have huq : 2 * (n : ℚ) + 2 ≤ ((r : ℚ) + 1 + 1) * ((r : ℚ) + 1 + 1 + 1) := by exact_mod_cast hru'
  -- the tails at 1, at the last leg and beyond it
  have t1 : A235791 n 1 = n := by
    unfold A235791
    rw [show ((n : ℚ) + 1) / ((1 : ℕ) : ℚ) - (((1 : ℕ) : ℚ) + 1) / 2 = ((n : ℤ) : ℚ) from by
      push_cast
      ring, Int.ceil_intCast]
  have t0 : A235791 n (r + 1 + 1) = 0 := by
    unfold A235791
    rw [Int.ceil_eq_iff]
    push_cast
    have hp : (0 : ℚ) < (r : ℚ) + 1 + 1 := by positivity
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]
      nlinarith
    · rw [sub_nonpos, div_le_iff₀ hp]
      nlinarith
  have tr : 1 ≤ A235791 n (r + 1) := by
    unfold A235791
    rw [Int.one_le_ceil_iff]
    push_cast
    have hp : (0 : ℚ) < (r : ℚ) + 1 := by positivity
    rw [sub_pos, lt_div_iff₀ hp]
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c, A237591 n (r + 1) = c + 1 := ⟨A237591 n (r + 1) - 1, by
    unfold A237591
    omega⟩
  have hlen := OMA.a244250_len n (r + 1)
  rw [Finset.sum_range_succ, t1, t0, hc, sub_zero] at hlen
  have hl : ∑ i ∈ Finset.range r, A237591 n (i + 1) + (c + 1) = n := by exact_mod_cast hlen
  unfold T row
  rw [hr, List.range_succ, List.flatMap_append, List.getD_append_right _ _ _ _ (by
    rw [OMA.a244250_flen (fun k => A237591 n k) (fun k => A249223 n k) r]
    omega)]
  rw [OMA.a244250_flen (fun k => A237591 n k) (fun k => A249223 n k) r]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hc, List.getD_replicate _ (by omega)]
  -- the width of the last leg
  have hI : Finset.Icc 1 (r + 1) = (Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n) := by
    ext k
    rw [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc, ← hr, OMA.a244250_r]
    constructor
    · rintro ⟨h1, h2⟩
      have := (OMA.a244250_tri k n).mp h2
      exact ⟨⟨h1, by nlinarith⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
  unfold A249223
  rw [hI, OMA.a244250_md, ← OMA.a244250_core n hn]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_filter] at hk
  unfold A237048
  by_cases hd : k ∣ n - k * (k + 1) / 2
  · rw [if_pos ⟨hk.2, hd⟩, if_pos hd]
    push_cast
    ring
  · rw [if_neg (fun h => hd h.2), if_neg hd]
    push_cast
    ring
