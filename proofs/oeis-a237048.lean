import OMAStatements.S_oeis_a237048
import Mathlib

open OMA.S_oeis_a237048

theorem OMA.a237048_tri (k n : ℕ) : k * (k + 1) / 2 ≤ n ↔ k * (k + 1) ≤ 2 * n := by
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
  rw [ht]
  omega

theorem OMA.a237048_hd (i c : ℕ) (hi : 1 ≤ i) : i * (i + 1) ≤ 2 * (i * c) ↔ i * i < 2 * (i * c) := by
  constructor
  · intro h
    nlinarith
  · intro h
    have h1 : i < 2 * c := Nat.lt_of_mul_lt_mul_left (a := i) (by linarith)
    have h2 := Nat.mul_le_mul_left i (show i + 1 ≤ 2 * c from h1)
    linarith

/-- For `k (k+1)/2 ≤ n`: `k ∣ n - k (k+1)/2` iff `k ∣ n` (`k` odd) or `k ∣ n - k/2` (`k` even). -/
theorem OMA.a237048_dv (k n : ℕ) (h : k * (k + 1) / 2 ≤ n) :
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

theorem OMA.a237048_P (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n)).filter (fun i => i % 2 = 1 ∧ i ∣ n) =
      n.divisors.filter (fun e => e % 2 = 1 ∧ e * e < 2 * n) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a237048_tri]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, h2⟩, h3, ⟨c, rfl⟩⟩
    exact ⟨⟨Dvd.intro c rfl, by omega⟩, h3, (OMA.a237048_hd i c h1).mp h2⟩
  · rintro ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩
    have h1 : 1 ≤ i := by omega
    have hc : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h
        omega
      · exact h
    exact ⟨⟨⟨h1, Nat.le_mul_of_pos_right i hc⟩, (OMA.a237048_hd i c h1).mpr h4⟩, h3, Dvd.intro c rfl⟩

theorem OMA.a237048_N (j : ℕ) (hj : 1 ≤ j) :
    (((Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j)).filter
      (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2))).card =
      (j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j)).card := by
  apply Finset.card_nbij' (fun i => i / 2) (fun h => 2 * h)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a237048_tri] at hi ⊢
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
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a237048_tri] at hh ⊢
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

theorem OMA.a237048_E (j : ℕ) :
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

theorem OMA.a237048_md (j : ℕ) :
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
theorem OMA.a237048_core (j : ℕ) (hn : 1 ≤ j) :
    ∑ k ∈ (Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j),
      (-1 : ℤ) ^ (k + 1) * (if k ∣ j - k * (k + 1) / 2 then 1 else 0) =
    ((j.divisors.filter (fun d => j ≤ 2 * (d * d) ∧ d * d < 2 * j)).card : ℤ) := by
  have ht : ∀ k ∈ (Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j),
      (-1 : ℤ) ^ (k + 1) * (if k ∣ j - k * (k + 1) / 2 then 1 else 0) =
        (if k % 2 = 1 ∧ k ∣ j then (1 : ℤ) else 0) - (if k % 2 = 0 ∧ k ∣ j - k / 2 then 1 else 0) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hv := OMA.a237048_dv k j hk.2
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
    OMA.a237048_P j hn, OMA.a237048_N j hn]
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
  have hE := OMA.a237048_E j
  push_cast
  omega

theorem OMA.a237048_r (n k : ℕ) : k ≤ A003056 n ↔ k * (k + 1) / 2 ≤ n := by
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
    have hk := (OMA.a237048_tri k n).mp h
    exact Nat.le_findGreatest (by nlinarith) h

theorem OMA.a237048_sf (s k : ℕ) :
    ∑ i ∈ Finset.range k, (s + 1 + i) = k * s + k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 from by ring,
      Nat.add_mul_div_right _ _ (by norm_num)]
    ring

theorem OMA.a237048_pos (n s j : ℕ) (hm : (s, j) ∈ reps n) : ∃ t, s = t + 1 := by
  unfold reps at hm
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hm
  exact ⟨s - 1, by omega⟩

/-- Representations as `k` consecutive positive integers. -/
theorem OMA.a237048_rep (n k s : ℕ) :
    (s + 1, k) ∈ reps n ↔ 1 ≤ k ∧ k * s + k * (k + 1) / 2 = n := by
  unfold reps
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, OMA.a237048_sf]
  constructor
  · rintro ⟨⟨_, h1, _⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hk := Nat.le_mul_of_pos_left s h1
    have ht : k ≤ k * (k + 1) / 2 := by
      have := (OMA.a237048_tri k (k * (k + 1) / 2)).mp le_rfl
      nlinarith
    exact ⟨⟨⟨by omega, by omega⟩, h1, by omega⟩, h2⟩

theorem OMA.a237048_T (n k : ℕ) (hk : 1 ≤ k) :
    T n k = ((reps n).filter (fun p => p.2 = k)).card := by
  unfold T
  by_cases h : k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k + 1) / 2
  · obtain ⟨h1, q, hq⟩ := h
    rw [if_pos ⟨h1, q, hq⟩]
    symm
    rw [Finset.card_eq_one]
    refine ⟨(q + 1, k), ?_⟩
    ext ⟨s, j⟩
    simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hm, rfl⟩
      obtain ⟨s, rfl⟩ := OMA.a237048_pos n s j hm
      have := ((OMA.a237048_rep n j s).mp hm).2
      have h2 : j * s = j * q := by omega
      exact ⟨by rw [Nat.eq_of_mul_eq_mul_left hk h2], rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨(OMA.a237048_rep n j q).mpr ⟨hk, by omega⟩, rfl⟩
  · rw [if_neg h]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨s, j⟩ hm hjk
    have hjk' : j = k := hjk
    subst hjk'
    obtain ⟨s, rfl⟩ := OMA.a237048_pos n s j hm
    have := ((OMA.a237048_rep n j s).mp hm).2
    exact h ⟨by omega, s, by omega⟩

/-- Sums of `T` over the legs with a property are counts of representations. -/
theorem OMA.a237048_sum (n : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ k ∈ (Finset.Icc 1 (A003056 n)).filter Q, T n k = ((reps n).filter (fun p => Q p.2)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.2)
    (t := (Finset.Icc 1 (A003056 n)).filter Q)]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [OMA.a237048_T n k hk.1.1, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · exact fun h => ⟨by rw [h]; exact hk.2, h⟩
    · exact fun h => h.2
  · rintro ⟨s, j⟩ hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    obtain ⟨s, rfl⟩ := OMA.a237048_pos n s j hp.1
    have h := (OMA.a237048_rep n j s).mp hp.1
    show j ∈ ((Finset.Icc 1 (A003056 n)).filter Q : Set ℕ)
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, OMA.a237048_r]
    exact ⟨⟨h.1, by omega⟩, hp.2⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a237048.main := by
  intro n hn
  refine ⟨?_, ?_, OMA.a237048_sum n Even, fun k hk => OMA.a237048_T n k (Finset.mem_Icc.mp hk).1⟩
  · have hI : Finset.Icc 1 (A003056 n) = (Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n) := by
      ext k
      rw [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc, OMA.a237048_r]
      constructor
      · rintro ⟨h1, h2⟩
        have := (OMA.a237048_tri k n).mp h2
        exact ⟨⟨h1, by nlinarith⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [hI, OMA.a237048_md, ← OMA.a237048_core n hn]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    unfold T
    rw [Nat.add_sub_cancel, pow_succ, pow_succ]
    by_cases hd : c + 1 ∣ n - (c + 1) * (c + 1 + 1) / 2
    · rw [if_pos ⟨hk.2, hd⟩, if_pos hd]
      push_cast
      ring
    · rw [if_neg (fun h => hd h.2), if_neg hd]
      push_cast
      ring
  · rw [OMA.a237048_sum n Odd]
    unfold A082647
    congr 1
    apply Finset.filter_congr
    rintro ⟨s, j⟩ hp
    obtain ⟨s, rfl⟩ := OMA.a237048_pos n s j hp
    have h := (OMA.a237048_rep n j s).mp hp
    have hv := OMA.a237048_dv j n (by omega)
    have hdv : j ∣ n - j * (j + 1) / 2 := ⟨s, by omega⟩
    show Odd j ↔ j ∣ n
    rw [Nat.odd_iff]
    by_cases h1 : j % 2 = 1
    · rw [if_pos h1] at hv
      exact ⟨fun _ => hv.mp hdv, fun _ => h1⟩
    · rw [if_neg h1] at hv
      obtain ⟨u, hu⟩ := hv.mp hdv
      refine ⟨fun h' => absurd h' h1, fun h' => ?_⟩
      obtain ⟨w, hw⟩ := h'
      exfalso
      have hj2 : j / 2 + j * u = j * w := by
        have := (OMA.a237048_tri j n).mp (by omega)
        have hjn : j ≤ n := by nlinarith [h.1]
        omega
      have h3 : j ∣ j / 2 := (Nat.dvd_add_left (Dvd.intro u rfl)).mp ⟨w, hj2⟩
      have := Nat.le_of_dvd (by omega) h3
      omega
