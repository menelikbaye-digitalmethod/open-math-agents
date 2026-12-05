import OMAStatements.S_oeis_a320051
import Mathlib

open OMA.S_oeis_a320051

theorem OMA.a320051_row (j : ℕ) :
    srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧ 2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  have h1 := Nat.sqrt_le' (8 * j + 1)
  have h2 := Nat.lt_succ_sqrt' (8 * j + 1)
  generalize Nat.sqrt (8 * j + 1) = s at h1 h2
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at h2
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, r = (s - 1) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have a1 : 2 * r + 1 ≤ s := by omega
  have a2 : s + 1 ≤ 2 * r + 3 := by omega
  have b1 := Nat.mul_le_mul a1 a1
  have b2 := Nat.mul_le_mul a2 a2
  simp only [Nat.succ_eq_add_one] at h2
  constructor <;> nlinarith

theorem OMA.a320051_le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := OMA.a320051_row j
  constructor
  · intro h
    have := Nat.mul_le_mul h (Nat.succ_le_succ h)
    simp only [Nat.succ_eq_add_one] at this
    linarith
  · intro h
    by_contra hc
    have hc' : srsRowLen j + 1 ≤ i := by omega
    have := Nat.mul_le_mul hc' (Nat.succ_le_succ hc')
    simp only [Nat.succ_eq_add_one] at this
    linarith

/-- For a divisor `i` of `j`: `i (i + 1) ≤ 2 j` iff `i² < 2 j`. -/
theorem OMA.a320051_hd (i c : ℕ) (hi : 1 ≤ i) : i * (i + 1) ≤ 2 * (i * c) ↔ i * i < 2 * (i * c) := by
  constructor
  · intro h
    nlinarith
  · intro h
    have h1 : i < 2 * c := Nat.lt_of_mul_lt_mul_left (a := i) (by linarith)
    have h2 := Nat.mul_le_mul_left i (show i + 1 ≤ 2 * c from h1)
    linarith

theorem OMA.a320051_width (j : ℕ) :
    srsDiagWidth j =
      (((Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 1 ∧ i ∣ j)).card : ℤ) -
        (((Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2))).card : ℤ) := by
  unfold srsDiagWidth srsLegWidth
  have h : ∀ i : ℕ, (if i % 2 = 1 then a237048 j i else -a237048 j i) =
      (if i % 2 = 1 ∧ i ∣ j then (1 : ℤ) else 0) - (if i % 2 = 0 ∧ i ∣ (j - i / 2) then 1 else 0) := by
    intro i
    unfold a237048
    by_cases h1 : i % 2 = 1
    · have h0 : ¬ (i % 2 = 0) := by omega
      simp [h1, h0]
    · have h0 : i % 2 = 0 := by omega
      simp [h1, h0]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]

theorem OMA.a320051_P (j : ℕ) (hj : 1 ≤ j) :
    (Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 1 ∧ i ∣ j) =
      j.divisors.filter (fun e => e % 2 = 1 ∧ e * e < 2 * j) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a320051_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, ⟨c, rfl⟩⟩
    exact ⟨⟨Dvd.intro c rfl, by omega⟩, h3, (OMA.a320051_hd i c h1).mp h2⟩
  · rintro ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩
    have h1 : 1 ≤ i := by omega
    exact ⟨⟨h1, (OMA.a320051_hd i c h1).mpr h4⟩, h3, Dvd.intro c rfl⟩

theorem OMA.a320051_N (j : ℕ) (hj : 1 ≤ j) :
    ((Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2))).card =
      (j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j)).card := by
  apply Finset.card_nbij' (fun i => i / 2) (fun h => 2 * h)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a320051_le] at hi ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hi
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
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a320051_le] at hh ⊢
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
    · refine ⟨⟨by omega, by nlinarith⟩, by omega, ?_⟩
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

theorem OMA.a320051_E (j : ℕ) (hj : 1 ≤ j) :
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

theorem OMA.a320051_main (j : ℕ) (hj : 1 ≤ j) : srsDiagWidth j = (numMiddleDivisors j : ℤ) := by
  rw [OMA.a320051_width, OMA.a320051_P j hj, OMA.a320051_N j hj]
  unfold numMiddleDivisors
  have hS := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => e * e < 2 * j))
    (fun e => 2 * e * e < j)
  have hS2 := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => e * e < 2 * j))
    (fun e => e % 2 = 0)
  have hT := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => 2 * e * e < j))
    (fun e => 2 * e ∣ j)
  rw [Finset.filter_filter, Finset.filter_filter] at hS hS2 hT
  have e1 : j.divisors.filter (fun e => e * e < 2 * j ∧ 2 * e * e < j) =
      j.divisors.filter (fun e => 2 * e * e < j) := by
    apply Finset.filter_congr
    intro e _
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by nlinarith, h⟩
  have e2 : j.divisors.filter (fun e => e * e < 2 * j ∧ ¬ (2 * e * e < j)) =
      j.divisors.filter (fun d => j ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * j) := by
    apply Finset.filter_congr
    intro e _
    rw [pow_two]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by nlinarith⟩
  have e3 : j.divisors.filter (fun e => e * e < 2 * j ∧ e % 2 = 0) =
      j.divisors.filter (fun e => e % 2 = 0 ∧ e * e < 2 * j) :=
    Finset.filter_congr (fun e _ => and_comm)
  have e4 : j.divisors.filter (fun e => e * e < 2 * j ∧ ¬ (e % 2 = 0)) =
      j.divisors.filter (fun e => e % 2 = 1 ∧ e * e < 2 * j) := by
    apply Finset.filter_congr
    intro e _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by omega⟩
  have e5 : j.divisors.filter (fun e => 2 * e * e < j ∧ 2 * e ∣ j) =
      j.divisors.filter (fun h => 2 * h ∣ j ∧ 2 * h * h < j) :=
    Finset.filter_congr (fun e _ => and_comm)
  have e6 : j.divisors.filter (fun e => 2 * e * e < j ∧ ¬ (2 * e ∣ j)) =
      j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j) :=
    Finset.filter_congr (fun e _ => and_comm)
  rw [e1, e2] at hS
  rw [e3, e4] at hS2
  rw [e5, e6] at hT
  have hE := OMA.a320051_E j hj
  omega

theorem OMA.a320051_sum (k a : ℕ) :
    ∑ i ∈ Finset.range k, (a + i) = k * a + ∑ i ∈ Finset.range k, i := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem OMA.a320051_odd (j : ℕ) (hj : 1 ≤ j) :
    (Finset.Icc 1 j).filter (fun k => k % 2 = 1 ∧ ∃ a ∈ Finset.Icc 1 j, ∑ i ∈ Finset.range k, (a + i) = j) =
      (Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 1 ∧ i ∣ j) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, OMA.a320051_le, OMA.a320051_sum]
  constructor
  · rintro ⟨⟨hk1, hkj⟩, hodd, a, ⟨ha1, haj⟩, hs⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have hG := Finset.sum_range_id_mul_two (2 * m + 1)
    have hG' : ∑ i ∈ Finset.range (2 * m + 1), i = (2 * m + 1) * m := by
      have : (∑ i ∈ Finset.range (2 * m + 1), i) * 2 = ((2 * m + 1) * m) * 2 := by
        rw [hG, show 2 * m + 1 - 1 = 2 * m by omega]
        ring
      omega
    rw [hG'] at hs
    refine ⟨⟨hk1, by nlinarith⟩, hodd, a + m, ?_⟩
    rw [← hs]
    ring
  · rintro ⟨⟨hk1, hkr⟩, hodd, ⟨c, rfl⟩⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have hG := Finset.sum_range_id_mul_two (2 * m + 1)
    have hG' : ∑ i ∈ Finset.range (2 * m + 1), i = (2 * m + 1) * m := by
      have : (∑ i ∈ Finset.range (2 * m + 1), i) * 2 = ((2 * m + 1) * m) * 2 := by
        rw [hG, show 2 * m + 1 - 1 = 2 * m by omega]
        ring
      omega
    have hc : m + 1 ≤ c := by
      have h1 : (2 * m + 1) * (2 * m + 1 + 1) ≤ (2 * m + 1) * (2 * c) := by linarith
      have := Nat.le_of_mul_le_mul_left h1 (by omega)
      omega
    refine ⟨⟨hk1, by nlinarith⟩, hodd, c - m, ⟨by omega, by nlinarith [Nat.sub_le c m]⟩, ?_⟩
    rw [hG']
    obtain ⟨d, rfl⟩ : ∃ d, c = m + d := ⟨c - m, by omega⟩
    rw [Nat.add_sub_cancel_left]
    ring

theorem OMA.a320051_even (j : ℕ) (hj : 1 ≤ j) :
    (Finset.Icc 1 j).filter (fun k => k % 2 = 0 ∧ ∃ a ∈ Finset.Icc 1 j, ∑ i ∈ Finset.range k, (a + i) = j) =
      (Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2)) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, OMA.a320051_le, OMA.a320051_sum]
  constructor
  · rintro ⟨⟨hk1, hkj⟩, hev, a, ⟨ha1, haj⟩, hs⟩
    obtain ⟨g, rfl⟩ : ∃ g, k = 2 * g + 2 := ⟨k / 2 - 1, by omega⟩
    have hG := Finset.sum_range_id_mul_two (2 * g + 2)
    have hG' : ∑ i ∈ Finset.range (2 * g + 2), i = (g + 1) * (2 * g + 1) := by
      have : (∑ i ∈ Finset.range (2 * g + 2), i) * 2 = ((g + 1) * (2 * g + 1)) * 2 := by
        rw [hG, show 2 * g + 2 - 1 = 2 * g + 1 by omega]
        ring
      omega
    rw [hG'] at hs
    refine ⟨⟨hk1, by nlinarith⟩, hev, a + g, ?_⟩
    rw [show (2 * g + 2) / 2 = g + 1 by omega]
    have e : j = (2 * g + 2) * (a + g) + (g + 1) := by
      rw [← hs]
      ring
    omega
  · rintro ⟨⟨hk1, hkr⟩, hev, ⟨t, ht⟩⟩
    obtain ⟨g, rfl⟩ : ∃ g, k = 2 * g + 2 := ⟨k / 2 - 1, by omega⟩
    rw [show (2 * g + 2) / 2 = g + 1 by omega] at ht
    have hG := Finset.sum_range_id_mul_two (2 * g + 2)
    have hG' : ∑ i ∈ Finset.range (2 * g + 2), i = (g + 1) * (2 * g + 1) := by
      have : (∑ i ∈ Finset.range (2 * g + 2), i) * 2 = ((g + 1) * (2 * g + 1)) * 2 := by
        rw [hG, show 2 * g + 2 - 1 = 2 * g + 1 by omega]
        ring
      omega
    have hjg : g + 1 ≤ j := by nlinarith
    have e : j = (2 * g + 2) * t + (g + 1) := by omega
    have ht1 : g + 1 ≤ t := by
      by_contra hc
      have hc' : t ≤ g := by omega
      have := Nat.mul_le_mul_left (2 * g + 2) hc'
      nlinarith
    refine ⟨⟨hk1, by nlinarith⟩, hev, t - g, ⟨by omega, by nlinarith [Nat.sub_le t g]⟩, ?_⟩
    rw [hG', e]
    obtain ⟨d, rfl⟩ : ∃ d, t = g + d := ⟨t - g, by omega⟩
    rw [Nat.add_sub_cancel_left]
    ring

theorem OMA.a320051_consec (j : ℕ) (hj : 1 ≤ j) :
    (numConsecPartitionsOdd j : ℤ) - (numConsecPartitionsEven j : ℤ) = (numMiddleDivisors j : ℤ) := by
  unfold numConsecPartitionsOdd numConsecPartitionsEven
  rw [OMA.a320051_odd j hj, OMA.a320051_even j hj, ← OMA.a320051_width, OMA.a320051_main j hj]

theorem OMA.solution : type_of% @OMA.S_oeis_a320051.main := by
  intro n k hn
  have h1 : (fun j => 1 ≤ j ∧ numMiddleDivisors j = k) =
      (fun j => 1 ≤ j ∧ (numConsecPartitionsOdd j : ℤ) - (numConsecPartitionsEven j : ℤ) = (k : ℤ)) := by
    funext j
    apply propext
    constructor
    · rintro ⟨a1, a2⟩
      exact ⟨a1, by rw [OMA.a320051_consec j a1, a2]⟩
    · rintro ⟨a1, a2⟩
      rw [OMA.a320051_consec j a1] at a2
      exact ⟨a1, by exact_mod_cast a2⟩
  have h2 : (fun j => 1 ≤ j ∧ numMiddleDivisors j = k) =
      (fun j => 1 ≤ j ∧ srsDiagWidth j = (k : ℤ)) := by
    funext j
    apply propext
    constructor
    · rintro ⟨a1, a2⟩
      exact ⟨a1, by rw [OMA.a320051_main j a1, a2]⟩
    · rintro ⟨a1, a2⟩
      rw [OMA.a320051_main j a1] at a2
      exact ⟨a1, by exact_mod_cast a2⟩
  unfold T T_consec T_diag
  rw [← h1, ← h2]
  exact ⟨rfl, rfl⟩
