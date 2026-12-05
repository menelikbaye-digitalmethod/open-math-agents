import OMAStatements.S_oeis_a320142
-- Credit: @LordMike. Shortened from the proof by @yhay81.
import Mathlib
open Finset Nat


namespace A320142Aux

open OMA.S_oeis_a320142

/-- Odd divisors below sqrt(2n). -/
def A (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => Odd d ∧ d ^ 2 < 2 * n)

/-- Odd divisors above sqrt(2n). -/
def B (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => Odd d ∧ 2 * n < d ^ 2)

lemma sum_odd (a j : ℕ) : ∑ i ∈ range (2 * j + 1), (a + i) = (2 * j + 1) * (a + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, sum_range_succ,
      sum_range_succ, ih]
    ring

lemma sum_even (a j : ℕ) :
    ∑ i ∈ range (2 * (j + 1)), (a + i) = (j + 1) * (2 * a + 2 * j + 1) := by
  induction j with
  | zero =>
    rw [show 2 * (0 + 1) = 1 + 1 by norm_num, sum_range_succ, sum_range_one]
    ring
  | succ j ih =>
    rw [show 2 * (j + 1 + 1) = 2 * (j + 1) + 1 + 1 by ring, sum_range_succ,
      sum_range_succ, ih]
    ring

lemma exists_odd (n j : ℕ) :
    (∃ a ∈ Icc 1 n, ∑ i ∈ range (2 * j + 1), (a + i) = n) ↔
      ((2 * j + 1) ∣ n ∧ (j + 1) * (2 * j + 1) ≤ n) := by
  constructor
  · rintro ⟨a, ha, h⟩
    rw [mem_Icc] at ha
    rw [sum_odd] at h
    refine ⟨⟨a + j, h.symm⟩, ?_⟩
    rw [← h, mul_comm]
    exact mul_le_mul_left _ (by omega)
  · rintro ⟨⟨c, hc⟩, hle⟩
    subst hc
    have hcj : j + 1 ≤ c := by
      rw [mul_comm] at hle
      exact le_of_mul_le_mul_left hle (by omega)
    refine ⟨c - j, ?_, ?_⟩
    · rw [mem_Icc]
      refine ⟨by omega, ?_⟩
      calc c - j ≤ c := sub_le _ _
        _ = 1 * c := (one_mul c).symm
        _ ≤ (2 * j + 1) * c := mul_le_mul_right _ (by omega)
    · rw [sum_odd, show c - j + j = c by omega]

lemma odd_lengths (n : ℕ) (hn : 1 ≤ n) : (consecutiveLengths n).filter (fun m => Odd m) = A n := by
  ext m
  unfold consecutiveLengths A
  rw [mem_filter, mem_filter, mem_filter, mem_Icc, mem_divisors]
  constructor
  · rintro ⟨⟨-, hex⟩, ⟨j, rfl⟩⟩
    obtain ⟨hd, hle⟩ := (exists_odd n j).mp hex
    refine ⟨⟨hd, by omega⟩, ⟨j, rfl⟩, ?_⟩
    have e1 : (2 * j + 1) ^ 2 + (2 * j + 1) = 2 * ((j + 1) * (2 * j + 1)) := by ring
    omega
  · rintro ⟨⟨hd, hn0⟩, ⟨j, rfl⟩, hsq⟩
    have hle : (j + 1) * (2 * j + 1) ≤ n := by
      obtain ⟨c, rfl⟩ := hd
      have hc : j + 1 ≤ c := by
        by_contra h
        push Not at h
        have h1 : (2 * j + 1) * c ≤ (2 * j + 1) * j := mul_le_mul_left _ (by omega)
        have e1 : (2 * j + 1) ^ 2 = 2 * ((2 * j + 1) * j) + (2 * j + 1) := by ring
        omega
      calc (j + 1) * (2 * j + 1) ≤ c * (2 * j + 1) := mul_le_mul_right _ hc
        _ = (2 * j + 1) * c := mul_comm _ _
    refine ⟨⟨⟨by omega, le_of_dvd (by omega) hd⟩, (exists_odd n j).mpr ⟨hd, hle⟩⟩, ⟨j, rfl⟩⟩

lemma even_mem (n m : ℕ) (hm : m ∈ (consecutiveLengths n).filter (fun m => Even m)) :
    ∃ j a, m = 2 * (j + 1) ∧ 1 ≤ a ∧ n = (j + 1) * (2 * a + 2 * j + 1) := by
  unfold consecutiveLengths at hm
  rw [mem_filter, mem_filter, mem_Icc] at hm
  obtain ⟨⟨⟨h1, -⟩, a, ha, hs⟩, k, rfl⟩ := hm
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [mem_Icc] at ha
  rw [show j + 1 + (j + 1) = 2 * (j + 1) by ring, sum_even] at hs
  exact ⟨j, a, by ring, ha.1, hs.symm⟩

lemma B_mem (n q : ℕ) (hn : 1 ≤ n) (hq : q ∈ B n) :
    ∃ r c, q = 2 * r + 1 ∧ 1 ≤ c ∧ c ≤ r ∧ n = (2 * r + 1) * c := by
  unfold B at hq
  rw [mem_filter, mem_divisors] at hq
  obtain ⟨⟨⟨c, hc⟩, -⟩, ⟨r, rfl⟩, hlt⟩ := hq
  subst hc
  have hc : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      simp at hn
    · exact h
  have hcr : c ≤ r := by
    by_contra h
    push Not at h
    have h1 : (2 * r + 1) * (r + 1) ≤ (2 * r + 1) * c := mul_le_mul_left _ (by omega)
    have e1 : (2 * r + 1) ^ 2 + (2 * r + 1) = 2 * ((2 * r + 1) * (r + 1)) := by ring
    omega
  exact ⟨r, c, rfl, hc, hcr, rfl⟩

lemma divA (j a : ℕ) :
    2 * ((j + 1) * (2 * a + 2 * j + 1)) / (2 * (j + 1)) = 2 * a + 2 * j + 1 :=
  Nat.div_eq_of_eq_mul_left (by omega) (by ring)

lemma divA' (j a : ℕ) :
    2 * ((j + 1) * (2 * a + 2 * j + 1)) / (2 * a + 2 * j + 1) = 2 * (j + 1) :=
  Nat.div_eq_of_eq_mul_left (by omega) (by ring)

lemma divB (r c : ℕ) : 2 * ((2 * r + 1) * c) / (2 * r + 1) = 2 * c :=
  Nat.div_eq_of_eq_mul_left (by omega) (by ring)

lemma divB' (r c : ℕ) (hc : 1 ≤ c) : 2 * ((2 * r + 1) * c) / (2 * c) = 2 * r + 1 :=
  Nat.div_eq_of_eq_mul_left (by omega) (by ring)

lemma even_card (n : ℕ) (hn : 1 ≤ n) :
    ((consecutiveLengths n).filter (fun m => Even m)).card = (B n).card := by
  apply card_nbij' (fun m => 2 * n / m) (fun q => 2 * n / q)
  · intro m hm
    rw [mem_coe] at hm ⊢
    obtain ⟨j, a, rfl, ha, rfl⟩ := even_mem n m hm
    beta_reduce
    rw [divA]
    unfold B
    rw [mem_filter, mem_divisors]
    refine ⟨⟨⟨j + 1, by ring⟩, by positivity⟩, ⟨a + j, by ring⟩, ?_⟩
    have h1 : (2 * (j + 1) + 1) * (2 * a + 2 * j + 1) ≤ (2 * a + 2 * j + 1) * (2 * a + 2 * j + 1) :=
      mul_le_mul_right _ (by omega)
    nlinarith
  · intro q hq
    rw [mem_coe] at hq ⊢
    obtain ⟨r, c, rfl, hc, hcr, rfl⟩ := B_mem n q hn hq
    beta_reduce
    rw [divB]
    obtain ⟨j, rfl⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
    unfold consecutiveLengths
    rw [mem_filter, mem_filter, mem_Icc]
    refine ⟨⟨⟨by omega, ?_⟩, r - j, ?_, ?_⟩, ⟨j + 1, by ring⟩⟩
    · exact mul_le_mul_right _ (by omega)
    · rw [mem_Icc]
      have h1 := Nat.le_mul_of_pos_right (2 * r + 1) (show 0 < j + 1 by omega)
      omega
    · rw [sum_even, show 2 * (r - j) + 2 * j + 1 = 2 * r + 1 by omega]
      ring
  · intro m hm
    obtain ⟨j, a, rfl, ha, rfl⟩ := even_mem n m (mem_coe.mp hm)
    beta_reduce
    rw [divA, divA']
  · intro q hq
    obtain ⟨r, c, rfl, hc, hcr, rfl⟩ := B_mem n q hn (mem_coe.mp hq)
    beta_reduce
    rw [divB, divB' r c hc]

/-- The odd part of a positive integer. -/
def oddPart (d : ℕ) : ℕ := d / 2 ^ padicValNat 2 d

lemma oddPart_eq (a o : ℕ) (ho : Odd o) : oddPart (2 ^ a * o) = o := by
  unfold oddPart
  have ho0 : o ≠ 0 := by
    rcases ho with ⟨k, rfl⟩
    omega
  have h2 : ¬ 2 ∣ o := by
    rcases ho with ⟨k, rfl⟩
    omega
  rw [padicValNat.mul (by positivity) ho0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd h2, add_zero]
  exact Nat.mul_div_cancel_left o (by positivity)

lemma window_unique (n d1 d2 : ℕ) (h1 : n ≤ 2 * d1 ^ 2) (h2 : d2 ^ 2 < 2 * n) : d2 < 2 * d1 := by
  by_contra h
  push Not at h
  have h3 := Nat.pow_le_pow_left h 2
  have e : (2 * d1) ^ 2 = 4 * d1 ^ 2 := by ring
  omega

lemma odd_dvd (e m d : ℕ) (hd : Odd d) (h : d ∣ 2 ^ e * m) : d ∣ m :=
  Coprime.dvd_of_dvd_mul_left ((Coprime.pow_left e (coprime_two_left.mpr hd)).symm) h

lemma M_mem (e m d : ℕ) (hm : Odd m) (hd : d ∈ middleDivisors (2 ^ e * m)) :
    ∃ a o, d = 2 ^ a * o ∧ Odd o ∧ a ≤ e ∧ o ∣ m ∧ 2 ^ e * m ≤ 2 * (2 ^ a * o) ^ 2 ∧
      (2 ^ a * o) ^ 2 < 2 * (2 ^ e * m) := by
  unfold middleDivisors at hd
  rw [mem_filter, mem_divisors] at hd
  obtain ⟨⟨hdvd, hn0⟩, hlo, hhi⟩ := hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hn0 (eq_zero_of_zero_dvd hdvd)
  obtain ⟨a, o, ho, rfl⟩ := exists_eq_two_pow_mul_odd hd0
  have h2a : 2 ^ a ∣ 2 ^ e * m := Dvd.dvd.trans (Dvd.intro _ rfl) hdvd
  have h2e : 2 ^ a ∣ 2 ^ e :=
    Coprime.dvd_of_dvd_mul_right (Coprime.pow_left a (coprime_two_left.mpr hm)) h2a
  have hae : a ≤ e := (pow_dvd_pow_iff_le_right (by norm_num)).mp h2e
  have hoa : o ∣ 2 ^ e * m := Dvd.dvd.trans (Dvd.intro_left _ rfl) hdvd
  exact ⟨a, o, rfl, ho, hae, odd_dvd e m o ho hoa, hlo, hhi⟩

lemma lower_aux (X Y m o : ℕ) (hXY : X ≤ Y) (hY : 0 < Y) (h : Y * m ≤ 2 * (X * o) ^ 2) :
    m ≤ 2 * Y * o ^ 2 := by
  have h1 : Y * m ≤ Y * (2 * X * o ^ 2) := by
    calc Y * m ≤ 2 * (X * o) ^ 2 := h
      _ = X * (2 * X * o ^ 2) := by ring
      _ ≤ Y * (2 * X * o ^ 2) := mul_le_mul_right _ hXY
  have h2 : m ≤ 2 * X * o ^ 2 := le_of_mul_le_mul_left h1 hY
  calc m ≤ 2 * X * o ^ 2 := h2
    _ ≤ 2 * Y * o ^ 2 := mul_le_mul_right _ (mul_le_mul_left 2 hXY)

lemma find_j (n o : ℕ) : ∀ e : ℕ, n ≤ 2 * (2 ^ e * o) ^ 2 → o ^ 2 < 2 * n →
    ∃ j, j ≤ e ∧ n ≤ 2 * (2 ^ j * o) ^ 2 ∧ (2 ^ j * o) ^ 2 < 2 * n := by
  intro e
  induction e with
  | zero =>
    intro h1 h2
    exact ⟨0, le_refl 0, h1, by simpa using h2⟩
  | succ e ih =>
    intro h1 h2
    by_cases h : (2 ^ (e + 1) * o) ^ 2 < 2 * n
    · exact ⟨e + 1, le_refl _, h1, h⟩
    · have h3 : n ≤ 2 * (2 ^ e * o) ^ 2 := by
        have e1 : (2 ^ (e + 1) * o) ^ 2 = 4 * (2 ^ e * o) ^ 2 := by ring
        omega
      obtain ⟨j, hj, hlo, hhi⟩ := ih h3 h2
      exact ⟨j, by omega, hlo, hhi⟩

lemma mid_card (e m : ℕ) (hm : Odd m) :
    (middleDivisors (2 ^ e * m)).card =
      ((A (2 ^ e * m)).filter (fun d => ¬ 2 ^ (e + 1) * d ^ 2 < m)).card := by
  have hm0 : m ≠ 0 := (Odd.pos hm).ne'
  apply card_nbij oddPart
  · intro d hd
    rw [mem_coe] at hd ⊢
    obtain ⟨a, o, rfl, ho, hae, hom, hlo, hhi⟩ := M_mem e m d hm hd
    rw [oddPart_eq a o ho]
    unfold A
    rw [mem_filter, mem_filter, mem_divisors]
    have hX : 2 ^ a ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hae
    have hXpos : 0 < 2 ^ a := by positivity
    refine ⟨⟨⟨Dvd.dvd.mul_left hom _, mul_ne_zero (by positivity) hm0⟩, ho, ?_⟩, ?_⟩
    · have h1 : o ^ 2 ≤ (2 ^ a * o) ^ 2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left o hXpos) 2
      omega
    · rw [not_lt, show 2 ^ (e + 1) * o ^ 2 = 2 * 2 ^ e * o ^ 2 by ring]
      exact lower_aux (2 ^ a) (2 ^ e) m o hX (by positivity) hlo
  · intro d1 h1 d2 h2 heq
    rw [mem_coe] at h1 h2
    obtain ⟨a1, o1, rfl, ho1, -, -, hlo1, hhi1⟩ := M_mem e m d1 hm h1
    obtain ⟨a2, o2, rfl, ho2, -, -, hlo2, hhi2⟩ := M_mem e m d2 hm h2
    rw [oddPart_eq a1 o1 ho1, oddPart_eq a2 o2 ho2] at heq
    subst heq
    rcases lt_trichotomy a1 a2 with h | h | h
    · exfalso
      have hp : 2 ^ (a1 + 1) ≤ 2 ^ a2 := Nat.pow_le_pow_right (by norm_num) h
      have hw := window_unique _ _ _ hlo1 hhi2
      have h3 : 2 * (2 ^ a1 * o1) ≤ 2 ^ a2 * o1 := by
        calc 2 * (2 ^ a1 * o1) = 2 ^ (a1 + 1) * o1 := by ring
          _ ≤ 2 ^ a2 * o1 := mul_le_mul_right _ hp
      omega
    · rw [h]
    · exfalso
      have hp : 2 ^ (a2 + 1) ≤ 2 ^ a1 := Nat.pow_le_pow_right (by norm_num) h
      have hw := window_unique _ _ _ hlo2 hhi1
      have h3 : 2 * (2 ^ a2 * o1) ≤ 2 ^ a1 * o1 := by
        calc 2 * (2 ^ a2 * o1) = 2 ^ (a2 + 1) * o1 := by ring
          _ ≤ 2 ^ a1 * o1 := mul_le_mul_right _ hp
      omega
  · intro o ho
    rw [mem_coe] at ho
    unfold A at ho
    rw [mem_filter, mem_filter, mem_divisors] at ho
    obtain ⟨⟨⟨hdvd, hn0⟩, hodd, hsq⟩, hS⟩ := ho
    rw [not_lt] at hS
    have hom : o ∣ m := odd_dvd e m o hodd hdvd
    have hQe : 2 ^ e * m ≤ 2 * (2 ^ e * o) ^ 2 := by
      calc 2 ^ e * m ≤ 2 ^ e * (2 ^ (e + 1) * o ^ 2) := mul_le_mul_left _ hS
        _ = 2 * (2 ^ e * o) ^ 2 := by ring
    obtain ⟨j, hje, hlo, hhi⟩ := find_j (2 ^ e * m) o e hQe hsq
    refine ⟨2 ^ j * o, ?_, oddPart_eq j o hodd⟩
    rw [mem_coe]
    unfold middleDivisors
    rw [mem_filter, mem_divisors]
    exact ⟨⟨mul_dvd_mul (pow_dvd_pow 2 hje) hom, hn0⟩, hlo, hhi⟩

lemma A1_card (e m : ℕ) (hm : Odd m) :
    ((A (2 ^ e * m)).filter (fun d => 2 ^ (e + 1) * d ^ 2 < m)).card = (B (2 ^ e * m)).card := by
  have hm0 : m ≠ 0 := (Odd.pos hm).ne'
  apply card_nbij' (fun d => m / d) (fun q => m / q)
  · intro d hd
    rw [mem_coe] at hd ⊢
    unfold A at hd
    rw [mem_filter, mem_filter, mem_divisors] at hd
    obtain ⟨⟨⟨hdvd, hn0⟩, hodd, -⟩, hS⟩ := hd
    obtain ⟨q, rfl⟩ : d ∣ m := odd_dvd e m d hodd hdvd
    have hd0 : 0 < d := Odd.pos hodd
    have hqodd : Odd q := (odd_mul.mp hm).2
    have hq0 : 0 < q := Odd.pos hqodd
    beta_reduce
    rw [Nat.mul_div_cancel_left q hd0]
    have hlt : 2 ^ (e + 1) * d < q := by
      have h1 : d * (2 ^ (e + 1) * d) < d * q := by
        calc d * (2 ^ (e + 1) * d) = 2 ^ (e + 1) * d ^ 2 := by ring
          _ < d * q := hS
      exact lt_of_mul_lt_mul_left h1 (zero_le d)
    unfold B
    rw [mem_filter, mem_divisors]
    refine ⟨⟨⟨2 ^ e * d, by ring⟩, hn0⟩, hqodd, ?_⟩
    calc 2 * (2 ^ e * (d * q)) = (2 ^ (e + 1) * d) * q := by ring
      _ < q * q := mul_lt_mul_of_pos_right hlt hq0
      _ = q ^ 2 := by ring
  · intro q hq
    rw [mem_coe] at hq ⊢
    unfold B at hq
    rw [mem_filter, mem_divisors] at hq
    obtain ⟨⟨hdvd, hn0⟩, hodd, hlt⟩ := hq
    obtain ⟨d, rfl⟩ : q ∣ m := odd_dvd e m q hodd hdvd
    have hq0 : 0 < q := Odd.pos hodd
    have hdodd : Odd d := (odd_mul.mp hm).2
    have hd0 : 0 < d := Odd.pos hdodd
    beta_reduce
    rw [Nat.mul_div_cancel_left d hq0]
    have h1 : 2 ^ (e + 1) * d < q := by
      have h2 : q * (2 ^ (e + 1) * d) < q * q := by
        calc q * (2 ^ (e + 1) * d) = 2 * (2 ^ e * (q * d)) := by ring
          _ < q ^ 2 := hlt
          _ = q * q := by ring
      exact lt_of_mul_lt_mul_left h2 (zero_le q)
    have hS : 2 ^ (e + 1) * d ^ 2 < q * d := by
      calc 2 ^ (e + 1) * d ^ 2 = (2 ^ (e + 1) * d) * d := by ring
        _ < q * d := mul_lt_mul_of_pos_right h1 hd0
    unfold A
    rw [mem_filter, mem_filter, mem_divisors]
    refine ⟨⟨⟨⟨2 ^ e * q, by ring⟩, hn0⟩, hdodd, ?_⟩, hS⟩
    calc d ^ 2 ≤ 2 ^ (e + 1) * d ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
      _ < q * d := hS
      _ = 1 * (q * d) := (one_mul _).symm
      _ ≤ (2 * 2 ^ e) * (q * d) := mul_le_mul_right _ (succ_le_of_lt (by positivity))
      _ = 2 * (2 ^ e * (q * d)) := by ring
  · intro d hd
    rw [mem_coe] at hd
    unfold A at hd
    rw [mem_filter, mem_filter, mem_divisors] at hd
    obtain ⟨⟨⟨hdvd, -⟩, hodd, -⟩, -⟩ := hd
    exact Nat.div_div_self (odd_dvd e m d hodd hdvd) hm0
  · intro q hq
    rw [mem_coe] at hq
    unfold B at hq
    rw [mem_filter, mem_divisors] at hq
    obtain ⟨⟨hdvd, -⟩, hodd, -⟩ := hq
    exact Nat.div_div_self (odd_dvd e m q hodd hdvd) hm0

lemma key (n : ℕ) (hn : 1 ≤ n) : (middleDivisors n).card + (B n).card = (A n).card := by
  obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  rw [mid_card e m hm, ← A1_card e m hm, add_comm]
  exact card_filter_add_card_filter_not (fun d => 2 ^ (e + 1) * d ^ 2 < m)

end A320142Aux

open OMA.S_oeis_a320142 A320142Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a320142.main := by
  intro n hn
  rw [odd_lengths n hn, even_card n hn]
  have h := key n hn
  omega
