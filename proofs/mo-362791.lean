import OMAStatements.S_mo_362791
import Mathlib

namespace P362791
open Finset ArithmeticFunction

lemma mob (x : ℕ) : ∑ d ∈ x.divisors, (moebius d : ℤ) = if x = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

lemma cntdvd (A B d : ℕ) (hAB : A ≤ B) :
    (((Ioc A B).filter (fun a => d ∣ a)).card : ℤ) = ((B / d : ℕ) : ℤ) - ((A / d : ℕ) : ℤ) := by
  have h1 : (Ioc A B).filter (fun a => d ∣ a) =
      ((Ioc 0 B).filter (fun a => d ∣ a)) \ ((Ioc 0 A).filter (fun a => d ∣ a)) := by
    ext a
    simp only [mem_filter, mem_Ioc, mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨by omega, h2⟩, h3⟩, fun h => by omega⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨⟨?_, h2⟩, h3⟩
      by_contra hc
      exact h4 ⟨⟨h1, by omega⟩, h3⟩
  have h2 : ((Ioc 0 A).filter (fun a => d ∣ a)) ⊆ ((Ioc 0 B).filter (fun a => d ∣ a)) := by
    intro a
    simp only [mem_filter, mem_Ioc]
    rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, h3⟩
  rw [h1, card_sdiff_of_subset h2, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div]
  have := Nat.div_le_div_right (c := d) hAB
  omega

lemma cnt (s A B : ℕ) (hs : 0 < s) (hAB : A ≤ B) :
    (((Ioc A B).filter (fun a => s.Coprime a)).card : ℤ) =
      ∑ d ∈ s.divisors, (moebius d : ℤ) * (((B / d : ℕ) : ℤ) - ((A / d : ℕ) : ℤ)) := by
  rw [card_filter, Nat.cast_sum]
  have key : ∀ a ∈ Ioc A B, (((if s.Coprime a then 1 else 0 : ℕ)) : ℤ) =
      ∑ d ∈ s.divisors, if d ∣ a then (moebius d : ℤ) else 0 := by
    intro a ha
    have h : ∑ d ∈ s.divisors, (if d ∣ a then (moebius d : ℤ) else 0) =
        ∑ d ∈ (Nat.gcd s a).divisors, (moebius d : ℤ) := by
      rw [← sum_filter]
      congr 1
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have : Nat.gcd s a ≠ 0 := by
        intro h0
        exact hs.ne' (Nat.eq_zero_of_gcd_eq_zero_left h0)
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, this⟩, fun h => ⟨⟨h.1.1, hs.ne'⟩, h.1.2⟩⟩
    rw [h, mob]
    simp [Nat.Coprime]
  rw [sum_congr rfl key, sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter, sum_const, ← cntdvd A B d hAB, nsmul_eq_mul, mul_comm]

lemma swap (f : ℕ → ℕ) (J : ℕ) :
    ∑ s ∈ Ioc 0 J, ∑ d ∈ s.divisors, f d = ∑ d ∈ Ioc 0 J, (J / d) * f d := by
  have h : ∀ s ∈ Ioc 0 J, ∑ d ∈ s.divisors, f d = ∑ d ∈ Ioc 0 J, if d ∣ s then f d else 0 := by
    intro s hs
    rw [← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Ioc] at hs ⊢
    constructor
    · rintro ⟨h1, h2⟩
      have := Nat.le_of_dvd hs.1 h1
      exact ⟨⟨Nat.pos_of_dvd_of_pos h1 hs.1, by omega⟩, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by omega⟩
  rw [sum_congr rfl h, sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, smul_eq_mul]

lemma tri (J : ℕ) : 2 * ∑ s ∈ Ioc 0 J, s = J * (J + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), mul_add, ih]
    ring

lemma tri2 (J h : ℕ) (hle : h ≤ J) : 2 * ∑ d ∈ Ioc 0 h, (J - d) + h * (h + 1) = 2 * h * J := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), mul_add]
    have := ih (by omega)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e : h + 1 + t - (h + 1) = t := by omega
    rw [e]
    nlinarith

lemma termC (J d : ℕ) (hd : 0 < d) (hdJ : d ≤ J) :
    (J / d) * d.totient ≤ d.totient + (if d ≤ J / 2 then J - d else 0) := by
  have hφ : d.totient ≤ d := Nat.totient_le d
  split_ifs with h
  · have hq : 1 ≤ J / d := (Nat.one_le_div_iff hd).mpr hdJ
    obtain ⟨q, hq'⟩ := Nat.exists_eq_add_of_le hq
    have h1 := Nat.div_mul_le_self J d
    rw [hq'] at h1 ⊢
    have h2 := Nat.mul_le_mul_left q hφ
    have h3 : (1 + q) * d = d + q * d := by ring
    have h4 : (1 + q) * d.totient = d.totient + q * d.totient := by ring
    omega
  · have : J / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]
    omega

lemma totC (J : ℕ) : J * J ≤ 8 * ∑ d ∈ Ioc 0 J, d.totient := by
  have h1 : ∑ s ∈ Ioc 0 J, s = ∑ d ∈ Ioc 0 J, (J / d) * d.totient := by
    rw [← swap]
    exact sum_congr rfl (fun s _ => (Nat.sum_totient s).symm)
  have h2 : ∑ d ∈ Ioc 0 J, (J / d) * d.totient ≤
      ∑ d ∈ Ioc 0 J, (d.totient + (if d ≤ J / 2 then J - d else 0)) := by
    apply sum_le_sum
    intro d hd
    rw [mem_Ioc] at hd
    exact termC J d hd.1 hd.2
  have h3 : ∑ d ∈ Ioc 0 J, (if d ≤ J / 2 then J - d else 0) = ∑ d ∈ Ioc 0 (J / 2), (J - d) := by
    rw [← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, mem_Ioc]
    omega
  rw [sum_add_distrib, h3] at h2
  have h4 := tri J
  have h5 := tri2 J (J / 2) (by omega)
  have h6 : J = 2 * (J / 2) ∨ J = 2 * (J / 2) + 1 := by omega
  generalize J / 2 = h at *
  rcases h6 with h6 | h6 <;> subst h6 <;> nlinarith

open OMA.S_mo_362791

lemma row_eq (n s : ℕ) (hs : 0 < s) : rowCount n s =
    ((Ioc (n * s / (n + 1)) ((n + 1) * s / (n + 2))).filter (fun a => s.Coprime a)).card := by
  unfold rowCount numerators
  congr 1
  ext a
  simp only [mem_filter, mem_range, mem_Ioc, inBand]
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.le_div_iff_mul_le (by omega)]
  constructor
  · rintro ⟨⟨ha, hc⟩, h1, h2⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha.le
    have e : a + t - a = t := by omega
    rw [e] at h1 h2
    exact ⟨⟨by nlinarith, by nlinarith⟩, hc⟩
  · rintro ⟨⟨h1, h2⟩, hc⟩
    have ha : a < s := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha.le
    have e : a + t - a = t := by omega
    rw [e]
    exact ⟨⟨ha, hc⟩, by nlinarith, by nlinarith⟩

lemma tot_cnt (s : ℕ) (hs : 0 < s) : ((s.totient : ℕ) : ℤ) =
    ∑ d ∈ s.divisors, (moebius d : ℤ) * (((s / d : ℕ) : ℤ) - ((0 / d : ℕ) : ℤ)) := by
  rw [← cnt s 0 s hs (Nat.zero_le _), ← Nat.filter_coprime_Ico_eq_totient s 1]
  congr 3
  ext a
  simp only [mem_Ioc, mem_Ico]
  omega

lemma fl (x y z : ℕ) (hy : 0 < y) (hz : 0 < z) :
    ((x / y / z : ℕ) : ℝ) ≤ (x : ℝ) / ((y : ℝ) * z) ∧ (x : ℝ) / ((y : ℝ) * z) - 1 < ((x / y / z : ℕ) : ℝ) := by
  rw [Nat.div_div_eq_div_mul]
  have hyz : 0 < y * z := Nat.mul_pos hy hz
  have hyz' : (0 : ℝ) < (y : ℝ) * z := by exact_mod_cast hyz
  constructor
  · have := Nat.cast_div_le (α := ℝ) (m := x) (n := y * z)
    simpa using this
  · have h := Nat.lt_mul_div_succ x hyz
    have h' : (x : ℝ) < ((y : ℝ) * z) * (((x / (y * z) : ℕ) : ℝ) + 1) := by exact_mod_cast h
    rw [sub_lt_iff_lt_add, div_lt_iff₀' hyz']
    exact h'

lemma row_bound (n s : ℕ) (hs : 0 < s) :
    |(rowCount n s : ℝ) - (s.totient : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))| ≤ 2 * (s.divisors.card : ℝ) := by
  have hAB : n * s / (n + 1) ≤ (n + 1) * s / (n + 2) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have := Nat.div_mul_le_self (n * s) (n + 1)
    nlinarith
  have h1 := cnt s _ _ hs hAB
  rw [← row_eq n s hs] at h1
  have h2 := tot_cnt s hs
  have h1' : (rowCount n s : ℝ) = ∑ d ∈ s.divisors, ((moebius d : ℤ) : ℝ) *
      ((((n + 1) * s / (n + 2) / d : ℕ) : ℝ) - ((n * s / (n + 1) / d : ℕ) : ℝ)) := by
    exact_mod_cast h1
  have h2' : (s.totient : ℝ) = ∑ d ∈ s.divisors, ((moebius d : ℤ) : ℝ) *
      (((s / d : ℕ) : ℝ) - ((0 / d : ℕ) : ℝ)) := by
    exact_mod_cast h2
  rw [h1', h2', sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hc2 : (2 : ℝ) * (s.divisors.card : ℝ) = ∑ d ∈ s.divisors, (2 : ℝ) := by
    simp [mul_comm]
  rw [hc2]
  apply sum_le_sum
  intro d hd
  have hdd := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hsd : ((s / d : ℕ) : ℝ) = (s : ℝ) / d := Nat.cast_div hdd hd0'.ne'
  have f1 := fl ((n + 1) * s) (n + 2) d (by omega) hd0
  have f2 := fl (n * s) (n + 1) d (by omega) hd0
  have hmu : |((moebius d : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have key : ((((n + 1) * s : ℕ) : ℝ)) / (((n + 2 : ℕ) : ℝ) * d) - (((n * s : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) * d)
      = (s : ℝ) / d / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    push_cast
    field_simp
    ring
  rw [mul_div_assoc, ← mul_sub, abs_mul]
  have hbd : |((((n + 1) * s / (n + 2) / d : ℕ) : ℝ) - ((n * s / (n + 1) / d : ℕ) : ℝ)) -
      (((s / d : ℕ) : ℝ) - ((0 / d : ℕ) : ℝ)) / (((n : ℝ) + 1) * ((n : ℝ) + 2))| ≤ 2 := by
    rw [hsd]
    simp only [Nat.zero_div, Nat.cast_zero, sub_zero]
    rw [← key, abs_le]
    constructor <;> linarith [f1.1, f1.2, f2.1, f2.2]
  calc _ ≤ 1 * 2 := mul_le_mul hmu hbd (abs_nonneg _) zero_le_one
    _ = 2 := by norm_num

lemma ioc_range (g : ℕ → ℕ) (j : ℕ) :
    ∑ d ∈ Ioc 0 (j + 1), g d = g 1 + ∑ i ∈ range j, g (i + 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), ih, sum_range_succ]
    ring

lemma divsum (J : ℕ) : ∑ s ∈ Ioc 0 J, s.divisors.card ≤ J * (2 * Nat.sqrt J + 1) := by
  have h1 : ∑ s ∈ Ioc 0 J, s.divisors.card = ∑ d ∈ Ioc 0 J, (J / d) * 1 := by
    rw [← swap (fun _ => 1) J]
    apply sum_congr rfl
    intro s _
    simp
  rw [h1]
  have h2 : ∀ d ∈ Ioc 0 J, (J / d) * 1 ≤ (if d ≤ Nat.sqrt J then J else 0) + (Nat.sqrt J + 1) := by
    intro d hd
    rw [mem_Ioc] at hd
    rw [mul_one]
    split_ifs with h
    · exact (Nat.div_le_self J d).trans (by omega)
    · have h3 : J / d ≤ J / (Nat.sqrt J + 1) := Nat.div_le_div_left (by omega) (by omega)
      have h4 : J / (Nat.sqrt J + 1) < Nat.sqrt J + 2 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have := Nat.lt_succ_sqrt J
        nlinarith
      omega
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ioc, smul_eq_mul, smul_eq_mul]
  have h5 : ((Ioc 0 J).filter (fun d => d ≤ Nat.sqrt J)).card ≤ Nat.sqrt J := by
    calc _ ≤ (Ioc 0 (Nat.sqrt J)).card := card_le_card (by
          intro d
          simp only [mem_filter, mem_Ioc]
          omega)
      _ = Nat.sqrt J := by simp
  have h6 := Nat.mul_le_mul_right J h5
  rw [Nat.sub_zero]
  nlinarith [h6]

lemma cum_ge (m : ℕ) : m ≤ cumulative m := by
  unfold cumulative
  calc m = ∑ i ∈ range m, 1 := by simp
    _ ≤ _ := sum_le_sum (fun i _ => Nat.totient_pos.mpr (by omega))

lemma cum_le (m : ℕ) : cumulative m ≤ m * (m + 1) := by
  unfold cumulative
  calc _ ≤ ∑ i ∈ range m, (m + 1) := sum_le_sum (fun i hi =>
        (Nat.totient_le _).trans (by have := mem_range.mp hi; omega))
    _ = m * (m + 1) := by simp

lemma comp_spec (k : ℕ) : cumulative (completed k) ≤ k := by
  unfold completed
  exact Nat.findGreatest_spec (P := fun j => cumulative j ≤ k) (m := 0) (Nat.zero_le _)
    (by simp [cumulative])

lemma comp_lt (k : ℕ) : k < cumulative (completed k + 1) := by
  by_contra h
  rw [not_lt] at h
  have h1 : completed k + 1 ≤ k := (cum_ge _).trans h
  have h2 := Nat.le_findGreatest (P := fun j => cumulative j ≤ k) h1 h
  change completed k + 1 ≤ completed k at h2
  omega

lemma prefix_eq (n k : ℕ) : ∃ p, prefixCount n k =
    (∑ i ∈ range (completed k), rowCount n (i + 2)) + p ∧ p ≤ completed k + 2 := by
  refine ⟨_, rfl, ?_⟩
  have h1 := comp_lt k
  have h2 := comp_spec k
  have h3 : cumulative (completed k + 1) =
      cumulative (completed k) + (completed k + 2).totient := by
    unfold cumulative
    rw [sum_range_succ]
  have h4 := Nat.totient_le (completed k + 2)
  refine (List.length_filter_le _ _).trans ((List.length_take_le _ _).trans ?_)
  omega

lemma cum_lower (j : ℕ) : (j + 1) * (j + 1) ≤ 8 * (1 + cumulative j) := by
  have := totC (j + 1)
  rw [ioc_range] at this
  simpa [cumulative] using this

lemma main_bound (n k : ℕ) :
    |(prefixCount n k : ℝ) - (cumulative (completed k) : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))| ≤
      2 * (((completed k : ℝ) + 1) * (2 * Real.sqrt ((completed k : ℝ) + 1) + 1)) +
        ((completed k : ℝ) + 2) := by
  obtain ⟨p, hp, hp2⟩ := prefix_eq n k
  generalize completed k = j at *
  have hR : |((∑ i ∈ range j, rowCount n (i + 2) : ℕ) : ℝ) -
      (cumulative j : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))| ≤
      ∑ i ∈ range j, 2 * ((i + 2).divisors.card : ℝ) := by
    unfold cumulative
    push_cast
    rw [sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
    have := row_bound n (i + 2) (by omega)
    simpa using this
  have hD : (∑ i ∈ range j, 2 * ((i + 2).divisors.card : ℝ)) ≤
      2 * (((j : ℝ) + 1) * (2 * Real.sqrt ((j : ℝ) + 1) + 1)) := by
    rw [← mul_sum]
    have h1 := divsum (j + 1)
    rw [ioc_range] at h1
    have h2 : ∑ i ∈ range j, (i + 2).divisors.card ≤ (j + 1) * (2 * Nat.sqrt (j + 1) + 1) := by
      omega
    have h3 : (∑ i ∈ range j, ((i + 2).divisors.card : ℝ)) ≤
        ((j : ℝ) + 1) * (2 * (Nat.sqrt (j + 1) : ℝ) + 1) := by
      exact_mod_cast h2
    have h4 : (Nat.sqrt (j + 1) : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) := by
      have := Real.nat_sqrt_le_real_sqrt (a := j + 1)
      simpa using this
    have h5 : ((j : ℝ) + 1) * (2 * (Nat.sqrt (j + 1) : ℝ) + 1) ≤
        ((j : ℝ) + 1) * (2 * Real.sqrt ((j : ℝ) + 1) + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith
  have hp' : (p : ℝ) ≤ (j : ℝ) + 2 := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  rw [hp]
  push_cast
  push_cast at hR
  rw [abs_le] at hR ⊢
  constructor <;> linarith [hR.1, hR.2]

lemma comp_tendsto : Filter.Tendsto completed Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  rw [Filter.eventually_atTop]
  refine ⟨(b + 2) * (b + 2), fun k hk => ?_⟩
  have h1 := comp_lt k
  have h2 := cum_le (completed k + 1)
  by_contra h
  rw [not_le] at h
  have h3 : (completed k + 1) * (completed k + 1 + 1) ≤ b * (b + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

lemma step (n k : ℕ) (h : 3 ≤ completed k) :
    ‖(prefixCount n k : ℝ) / (cumulative (completed k) : ℝ) - 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))‖ ≤
      128 / Real.sqrt ((completed k : ℝ) + 1) := by
  have hb := main_bound n k
  have hl := cum_lower (completed k)
  generalize completed k = j at *
  have hl' : ((j : ℝ) + 1) * ((j : ℝ) + 1) ≤ 8 * (1 + (cumulative j : ℝ)) := by exact_mod_cast hl
  have hj : (3 : ℝ) ≤ j := by exact_mod_cast h
  have hx0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have hxx : Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) = (j : ℝ) + 1 := Real.mul_self_sqrt hx0
  have hx2 : (2 : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  generalize Real.sqrt ((j : ℝ) + 1) = x at *
  generalize (cumulative j : ℝ) = F at *
  have hc : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
  generalize ((n : ℝ) + 1) * ((n : ℝ) + 2) = c at *
  have hF : 0 < F := by nlinarith
  have hx : 0 < x := by linarith
  rw [Real.norm_eq_abs, show (prefixCount n k : ℝ) / F - 1 / c = ((prefixCount n k : ℝ) - F / c) / F by
    field_simp, abs_div, abs_of_pos hF, div_le_div_iff₀ hF hx]
  have e1 : |(prefixCount n k : ℝ) - F / c| ≤ 8 * x * (x * x) := by
    refine hb.trans ?_
    rw [← hxx]
    nlinarith [mul_nonneg hx.le hx.le, mul_nonneg (mul_nonneg hx.le hx.le) hx.le]
  have e2 : |(prefixCount n k : ℝ) - F / c| * x ≤ 8 * x * (x * x) * x :=
    mul_le_mul_of_nonneg_right e1 hx.le
  have e3 : x * x * (x * x) ≤ 16 * F := by
    have : (x * x) * (x * x) ≤ 8 * (1 + F) := by rw [hxx]; exact hl'
    nlinarith
  nlinarith

lemma lim (n : ℕ) : Filter.Tendsto
    (fun k : ℕ => (prefixCount n k : ℝ) / (cumulative (completed k) : ℝ))
    Filter.atTop (nhds (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hg : Filter.Tendsto (fun j : ℕ => (128 : ℝ) / Real.sqrt ((j : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  refine squeeze_zero_norm' ?_ (hg.comp comp_tendsto)
  filter_upwards [comp_tendsto.eventually (Filter.eventually_ge_atTop 3)] with k hk
  exact step n k hk

end P362791

open P362791 OMA.S_mo_362791 in
theorem OMA.solution : type_of% @OMA.S_mo_362791.main := by
  intro n
  have A := lim n
  have B := lim 0
  have hB : (1 : ℝ) / ((((0 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 2)) ≠ 0 := by norm_num
  have C := A.div B hB
  have hv : (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) / (1 / ((((0 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 2))) =
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    have : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
    field_simp
    norm_num
  rw [hv] at C
  refine C.congr' ?_
  filter_upwards [comp_tendsto.eventually (Filter.eventually_ge_atTop 1)] with k hk
  have hpos : (0 : ℝ) < (cumulative (completed k) : ℝ) := by
    have := cum_ge (completed k)
    exact_mod_cast (by omega : 0 < cumulative (completed k))
  exact div_div_div_cancel_right₀ hpos.ne' _ _

