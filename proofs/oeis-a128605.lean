import OMAStatements.S_oeis_a128605
import Mathlib

open OMA.S_oeis_a128605

theorem OMA.a128605_row (j : ℕ) :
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

theorem OMA.a128605_le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := OMA.a128605_row j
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
theorem OMA.a128605_hd (i c : ℕ) (hi : 1 ≤ i) : i * (i + 1) ≤ 2 * (i * c) ↔ i * i < 2 * (i * c) := by
  constructor
  · intro h
    nlinarith
  · intro h
    have h1 : i < 2 * c := Nat.lt_of_mul_lt_mul_left (a := i) (by linarith)
    have h2 := Nat.mul_le_mul_left i (show i + 1 ≤ 2 * c from h1)
    linarith

theorem OMA.a128605_width (j : ℕ) :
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

theorem OMA.a128605_P (j : ℕ) (hj : 1 ≤ j) :
    (Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 1 ∧ i ∣ j) =
      j.divisors.filter (fun e => e % 2 = 1 ∧ e * e < 2 * j) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a128605_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, ⟨c, rfl⟩⟩
    exact ⟨⟨Dvd.intro c rfl, by omega⟩, h3, (OMA.a128605_hd i c h1).mp h2⟩
  · rintro ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩
    have h1 : 1 ≤ i := by omega
    exact ⟨⟨h1, (OMA.a128605_hd i c h1).mpr h4⟩, h3, Dvd.intro c rfl⟩

theorem OMA.a128605_N (j : ℕ) (hj : 1 ≤ j) :
    ((Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2))).card =
      (j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j)).card := by
  apply Finset.card_nbij' (fun i => i / 2) (fun h => 2 * h)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a128605_le] at hi ⊢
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
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a128605_le] at hh ⊢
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

theorem OMA.a128605_E (j : ℕ) (hj : 1 ≤ j) :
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

theorem OMA.a128605_main (j : ℕ) (hj : 1 ≤ j) : srsDiagWidth j = (numMiddleDivisors j : ℤ) := by
  rw [OMA.a128605_width, OMA.a128605_P j hj, OMA.a128605_N j hj]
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
  have hE := OMA.a128605_E j hj
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a128605.main := by
  intro n
  unfold a a_diag
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [OMA.a128605_main k h1, h2]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [OMA.a128605_main k h1] at h2
    exact_mod_cast h2
