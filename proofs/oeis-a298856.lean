import OMAStatements.S_oeis_a298856
import Mathlib

open OMA.S_oeis_a298856

theorem OMA.a298856_tri (k n : ℕ) : k * (k + 1) / 2 ≤ n ↔ k * (k + 1) ≤ 2 * n := by
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
  rw [ht]
  omega

theorem OMA.a298856_hd (i c : ℕ) (hi : 1 ≤ i) : i * (i + 1) ≤ 2 * (i * c) ↔ i * i < 2 * (i * c) := by
  constructor
  · intro h
    nlinarith
  · intro h
    have h1 : i < 2 * c := Nat.lt_of_mul_lt_mul_left (a := i) (by linarith)
    have h2 := Nat.mul_le_mul_left i (show i + 1 ≤ 2 * c from h1)
    linarith

/-- For `k (k+1)/2 ≤ n`: `k ∣ n - k (k+1)/2` iff `k ∣ n` (`k` odd) or `k ∣ n - k/2` (`k` even). -/
theorem OMA.a298856_dv (k n : ℕ) (h : k * (k + 1) / 2 ≤ n) :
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

theorem OMA.a298856_P (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n)).filter (fun i => i % 2 = 1 ∧ i ∣ n) =
      n.divisors.filter (fun e => e % 2 = 1 ∧ e * e < 2 * n) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a298856_tri]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, h2⟩, h3, ⟨c, rfl⟩⟩
    exact ⟨⟨Dvd.intro c rfl, by omega⟩, h3, (OMA.a298856_hd i c h1).mp h2⟩
  · rintro ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩
    have h1 : 1 ≤ i := by omega
    have hc : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h
        omega
      · exact h
    exact ⟨⟨⟨h1, Nat.le_mul_of_pos_right i hc⟩, (OMA.a298856_hd i c h1).mpr h4⟩, h3, Dvd.intro c rfl⟩

theorem OMA.a298856_N (j : ℕ) (hj : 1 ≤ j) :
    (((Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j)).filter
      (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2))).card =
      (j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j)).card := by
  apply Finset.card_nbij' (fun i => i / 2) (fun h => 2 * h)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a298856_tri] at hi ⊢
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
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a298856_tri] at hh ⊢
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

theorem OMA.a298856_E (j : ℕ) :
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

/-- The signed count over the legs is the number of middle divisors. -/
theorem OMA.a298856_core (j : ℕ) (hn : 1 ≤ j) :
    ∑ k ∈ (Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j),
      (-1 : ℤ) ^ (k + 1) * (if k ∣ j - k * (k + 1) / 2 then 1 else 0) =
    ((j.divisors.filter (fun d => j ≤ 2 * (d * d) ∧ d * d < 2 * j)).card : ℤ) := by
  have ht : ∀ k ∈ (Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j),
      (-1 : ℤ) ^ (k + 1) * (if k ∣ j - k * (k + 1) / 2 then 1 else 0) =
        (if k % 2 = 1 ∧ k ∣ j then (1 : ℤ) else 0) - (if k % 2 = 0 ∧ k ∣ j - k / 2 then 1 else 0) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hv := OMA.a298856_dv k j hk.2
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
    OMA.a298856_P j hn, OMA.a298856_N j hn]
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
  have hE := OMA.a298856_E j
  push_cast
  omega

theorem OMA.a298856_diff (m : ℕ) : a240542 (m + 1) - a240542 m =
    (((m + 1).divisors.filter (fun d => m + 1 ≤ 2 * (d * d) ∧ d * d < 2 * (m + 1))).card : ℤ) := by
  have h0 : a235791 m (m + 1) = 0 := by
    unfold a235791
    have := (OMA.a298856_tri (m + 1) m).not.mpr (by nlinarith)
    rw [if_neg (by omega), if_neg this]
  have he : ∑ k ∈ Finset.Icc 1 m, (if k % 2 = 1 then (1 : ℤ) else -1) * (a235791 m k : ℤ) =
      ∑ k ∈ Finset.Icc 1 (m + 1), (if k % 2 = 1 then (1 : ℤ) else -1) * (a235791 m k : ℤ) := by
    rw [Finset.sum_Icc_succ_top (by omega), h0, Nat.cast_zero, mul_zero, add_zero]
  unfold a240542
  rw [he, ← OMA.a298856_core (m + 1) (by omega), Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hs : (-1 : ℤ) ^ (k + 1) = if k % 2 = 1 then 1 else -1 := by
    split_ifs with h
    · exact Even.neg_one_pow (by rw [Nat.even_add_one, Nat.not_even_iff]; exact h)
    · exact Odd.neg_one_pow (by rw [Nat.odd_add_one, Nat.not_odd_iff]; omega)
  rw [hs, ← mul_sub]
  unfold a235791
  rw [if_neg (show k ≠ 0 by omega), if_neg (show k ≠ 0 by omega)]
  by_cases c : k * (k + 1) / 2 ≤ m
  · rw [if_pos c, if_pos (show k * (k + 1) / 2 ≤ m + 1 by omega),
      show m + 1 - k * (k + 1) / 2 = m - k * (k + 1) / 2 + 1 from by omega, Nat.succ_div]
    split_ifs <;> first | omega | (push_cast; ring)
  · rw [if_neg c]
    by_cases c' : k * (k + 1) / 2 ≤ m + 1
    · rw [if_pos c', if_pos c', show m + 1 - k * (k + 1) / 2 = 0 from by omega]
      simp
    · rw [if_neg c', if_neg c']
      simp

theorem OMA.solution : type_of% @OMA.S_oeis_a298856.main := by
  intro j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  generalize hjm : m + 1 = j at hj
  have hd : a240542 j - a240542 (j - 1) =
      ((j.divisors.filter (fun d => j ≤ 2 * (d * d) ∧ d * d < 2 * j)).card : ℤ) := by
    subst hjm
    exact OMA.a298856_diff m
  have hne : (j.divisors.filter (fun d => d * d ≤ j)).Nonempty :=
    ⟨1, by rw [Finset.mem_filter, Nat.mem_divisors]; exact ⟨⟨one_dvd _, by omega⟩, by omega⟩⟩
  obtain ⟨A, hAm, hA⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [Finset.mem_filter, Nat.mem_divisors] at hAm
  obtain ⟨⟨hA1, _⟩, hA2⟩ := hAm
  have hA3 : ∀ d, d ∣ j → d * d ≤ j → d ≤ A := fun d h1 h2 => by
    have := Finset.le_sup (f := id) (s := j.divisors.filter (fun d => d * d ≤ j)) (b := d) (by
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨h1, by omega⟩, h2⟩)
    rw [hA] at this
    exact this
  have hApos : 1 ≤ A := hA3 1 (one_dvd _) (by omega)
  obtain ⟨B, hB⟩ := hA1
  have hBd : j / A = B := by rw [hB]; exact Nat.mul_div_cancel_left B hApos
  have hmid : (a240542 j = a240542 (j - 1)) ↔
      ∀ d, d ∣ j → ¬ (j ≤ 2 * (d * d) ∧ d * d < 2 * j) := by
    rw [← sub_eq_zero, hd, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · exact fun h d hd' => h (Nat.mem_divisors.mpr ⟨hd', by omega⟩)
    · exact fun h d hd' => h d (Nat.mem_divisors.mp hd').1
  unfold IsA298856 IsTriangular a033677 a033676
  rw [hmid, if_neg (by omega)]
  change (1 ≤ j ∧ (∃ t, j = t * (t + 1) / 2) ∧ _) ↔
    2 * (j.divisors.filter (fun d => d * d ≤ j)).sup id = j / (j.divisors.filter (fun d => d * d ≤ j)).sup id - 1
  rw [hA, id, hBd]
  constructor
  · rintro ⟨_, ⟨t, ht⟩, hno⟩
    obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' t
    · rw [show 2 * s * (2 * s + 1) = 2 * (s * (2 * s + 1)) from by ring,
        Nat.mul_div_cancel_left _ (by norm_num)] at ht
      have hs1 : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with h | h
        · subst h
          omega
        · exact h
      have hsA : s ≤ A := hA3 s ⟨2 * s + 1, ht⟩ (by nlinarith)
      have hAs : A ≤ s := by
        by_contra hc
        exact hno A ⟨B, hB⟩ ⟨by nlinarith, by nlinarith⟩
      have hAe : A = s := le_antisymm hAs hsA
      subst hAe
      have : B = 2 * A + 1 := Nat.eq_of_mul_eq_mul_left hs1 (by rw [← hB, ht])
      omega
    · rw [show (2 * s + 1) * (2 * s + 1 + 1) = 2 * ((2 * s + 1) * (s + 1)) from by ring,
        Nat.mul_div_cancel_left _ (by norm_num)] at ht
      exact absurd ⟨by nlinarith, by nlinarith⟩ (hno (s + 1) ⟨2 * s + 1, by rw [ht]; ring⟩)
  · intro h
    have hB2 : B = 2 * A + 1 := by
      rcases Nat.eq_zero_or_pos B with h0 | h0
      · subst h0
        omega
      · omega
    subst hB2
    refine ⟨hj, ⟨2 * A, ?_⟩, ?_⟩
    · rw [show 2 * A * (2 * A + 1) = 2 * (A * (2 * A + 1)) from by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
      exact hB
    · rintro d ⟨e, he⟩ ⟨h1, h2⟩
      rcases Nat.lt_or_ge A d with hlt | hle
      · have hdd : j < d * d := by
          by_contra hc
          have := hA3 d ⟨e, he⟩ (by omega)
          omega
        have hde : e < d := by
          by_contra hc
          have := Nat.mul_le_mul_left d (show d ≤ e by omega)
          omega
        have hee : e * e ≤ j := by
          have := Nat.mul_le_mul_right e (show e ≤ d by omega)
          omega
        have heA := hA3 e ⟨d, by rw [he]; ring⟩ hee
        have := Nat.mul_le_mul_left d heA
        nlinarith
      · have := Nat.mul_le_mul hle hle
        nlinarith
