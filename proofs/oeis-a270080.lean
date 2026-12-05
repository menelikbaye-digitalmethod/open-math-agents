import OMAStatements.S_oeis_a270080
import Mathlib

namespace OMA.S_oeis_a270080

def gB (t d : ℕ) : Bool := decide (d ≤ t ∧ (d % 2 = 0 ∨ t ≤ d + 1))

def aB (t d : ℕ) : Bool := decide (d ≤ t ∧ (t ≤ d + 1 ∨ ((t = d + 4 ∨ t = d + 5) ∧
  (d % 4 = 1 ∨ d % 4 = 2)) ∨ (d + 6 ≤ t ∧ d % 2 = 0)))

def PN (t a b : ℕ) : Bool :=
  if a = 0 ∧ b = 0 then decide (t ≤ 1) else if a = 0 ∨ b = 0 then aB t (a + b) else gB t (a + b)

def am (a : ℕ) : ℕ := if a = 0 then 1 else a - 1

def R (c n1 n2 n3 n4 : Bool) : Bool :=
  Nat.testBit 62 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat))

theorem R_eq (c n1 n2 n3 n4 : Bool) : R c n1 n2 n3 n4 =
    ((c || n1 || n2 || n3 || n4) && !(n1 && n2 && n3) && !(n1 && n2 && n4) &&
      !(n1 && n3 && n4) && !(n2 && n3 && n4)) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

theorem R_sw1 (c n1 n2 n3 n4 : Bool) : R c n1 n2 n3 n4 = R c n2 n1 n3 n4 := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

theorem R_sw2 (c n1 n2 n3 n4 : Bool) : R c n1 n2 n3 n4 = R c n1 n2 n4 n3 := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

theorem R_true (c n1 n2 n3 n4 : Bool) : R c n1 n2 n3 n4 = true ↔
    ((c = true ∨ n1 = true ∨ n2 = true ∨ n3 = true ∨ n4 = true) ∧
      ¬(n1 = true ∧ n2 = true ∧ n3 = true) ∧ ¬(n1 = true ∧ n2 = true ∧ n4 = true) ∧
      ¬(n1 = true ∧ n3 = true ∧ n4 = true) ∧ ¬(n2 = true ∧ n3 = true ∧ n4 = true)) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

theorem gB_true (t d : ℕ) : gB t d = true ↔ (d ≤ t ∧ (d % 2 = 0 ∨ t ≤ d + 1)) := by
  simp [gB]

theorem aB_true (t d : ℕ) : aB t d = true ↔ (d ≤ t ∧ (t ≤ d + 1 ∨ ((t = d + 4 ∨ t = d + 5) ∧
    (d % 4 = 1 ∨ d % 4 = 2)) ∨ (d + 6 ≤ t ∧ d % 2 = 0))) := by
  simp [aB]

theorem gB_false (t d : ℕ) : gB t d = false ↔ ¬(d ≤ t ∧ (d % 2 = 0 ∨ t ≤ d + 1)) := by
  simp [gB]

theorem aB_false (t d : ℕ) : aB t d = false ↔ ¬(d ≤ t ∧ (t ≤ d + 1 ∨ ((t = d + 4 ∨ t = d + 5) ∧
    (d % 4 = 1 ∨ d % 4 = 2)) ∨ (d + 6 ≤ t ∧ d % 2 = 0))) := by
  simp [aB]

theorem dt_true (t : ℕ) : decide (t ≤ 1) = true ↔ t ≤ 1 := by simp

theorem L_A (t d p q r s : ℕ) (hd : 4 ≤ d) (hp : p = d + 1) (hq : q + 1 = d) (hr : r = d + 1)
    (hs : s + 1 = d) : gB (t + 1) d = R (gB t d) (gB t p) (gB t q) (gB t r) (gB t s) := by
  rw [show s = q by omega]
  subst hp hr hq
  cases h0 : gB (t + 1) (q + 1) <;> cases h1 : gB t (q + 1) <;> cases h2 : gB t (q + 1 + 1) <;>
    cases h3 : gB t q <;> simp only [gB_true, gB_false] at h0 h1 h2 h3 <;> first | decide | omega

theorem L_B1 (t d p q r s : ℕ) (hd : 3 ≤ d) (hp : p = d + 1) (hq : q + 1 = d) (hr : r = d + 1)
    (hs : s + 1 = d) : gB (t + 1) d = R (gB t d) (gB t p) (aB t q) (gB t r) (gB t s) := by
  rw [show s = q by omega]
  subst hp hr hq
  cases h0 : gB (t + 1) (q + 1) <;> cases h1 : gB t (q + 1) <;> cases h2 : gB t (q + 1 + 1) <;>
    cases h3 : gB t q <;> cases h4 : aB t q <;>
    simp only [gB_true, gB_false, aB_true, aB_false] at h0 h1 h2 h3 h4 <;> first | decide | omega

theorem L_B2 (t d p q r s : ℕ) (hd : 3 ≤ d) (hp : p = d + 1) (hq : q + 1 = d) (hr : r = d + 1)
    (hs : s + 1 = d) : gB (t + 1) d = R (gB t d) (gB t p) (gB t q) (gB t r) (aB t s) := by
  rw [show s = q by omega]
  subst hp hr hq
  cases h0 : gB (t + 1) (q + 1) <;> cases h1 : gB t (q + 1) <;> cases h2 : gB t (q + 1 + 1) <;>
    cases h3 : gB t q <;> cases h4 : aB t q <;>
    simp only [gB_true, gB_false, aB_true, aB_false] at h0 h1 h2 h3 h4 <;> first | decide | omega

theorem L_D1 (t d p p' r s : ℕ) (hd : 2 ≤ d) (hp : p = d + 1) (hp' : p' = d + 1) (hr : r = d + 1)
    (hs : s + 1 = d) : aB (t + 1) d = R (aB t d) (gB t p) (gB t p') (aB t r) (aB t s) := by
  subst hp hp' hr hs
  cases h0 : aB (t + 1) (s + 1) <;> cases h1 : aB t (s + 1) <;> cases h2 : gB t (s + 1 + 1) <;>
    cases h3 : aB t (s + 1 + 1) <;> cases h4 : aB t s <;>
    simp only [gB_true, gB_false, aB_true, aB_false] at h0 h1 h2 h3 h4 <;> first | decide | omega

theorem L_D2 (t d p p' r s : ℕ) (hd : 2 ≤ d) (hp : p = d + 1) (hp' : p' = d + 1) (hr : r = d + 1)
    (hs : s + 1 = d) : aB (t + 1) d = R (aB t d) (aB t r) (aB t s) (gB t p) (gB t p') := by
  subst hp hp' hr hs
  cases h0 : aB (t + 1) (s + 1) <;> cases h1 : aB t (s + 1) <;> cases h2 : gB t (s + 1 + 1) <;>
    cases h3 : aB t (s + 1 + 1) <;> cases h4 : aB t s <;>
    simp only [gB_true, gB_false, aB_true, aB_false] at h0 h1 h2 h3 h4 <;> first | decide | omega

theorem L_C (t : ℕ) : gB (t + 1) 2 = R (gB t 2) (gB t 3) (aB t 1) (gB t 3) (aB t 1) := by
  rcases Nat.lt_or_ge t 9 with h | h
  · interval_cases t <;> decide
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 9 := ⟨t - 9, by omega⟩
    simp [R_eq, gB, aB]

theorem L_E1 (t : ℕ) : aB (t + 1) 1 = R (aB t 1) (gB t 2) (gB t 2) (aB t 2) (decide (t ≤ 1)) := by
  rcases Nat.lt_or_ge t 9 with h | h
  · interval_cases t <;> decide
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 9 := ⟨t - 9, by omega⟩
    simp [R_eq, gB, aB]

theorem L_E2 (t : ℕ) : aB (t + 1) 1 = R (aB t 1) (aB t 2) (decide (t ≤ 1)) (gB t 2) (gB t 2) := by
  rcases Nat.lt_or_ge t 9 with h | h
  · interval_cases t <;> decide
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 9 := ⟨t - 9, by omega⟩
    simp [R_eq, gB, aB]

theorem L_F (t : ℕ) : decide (t = 0) = R (decide (t ≤ 1)) (aB t 1) (aB t 1) (aB t 1) (aB t 1) := by
  rcases Nat.lt_or_ge t 9 with h | h
  · interval_cases t <;> decide
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 9 := ⟨t - 9, by omega⟩
    simp [R_eq, gB, aB]

theorem stepN (t a b : ℕ) : PN (t + 1) a b =
    R (PN t a b) (PN t (a + 1) b) (PN t (am a) b) (PN t a (b + 1)) (PN t a (am b)) := by
  rcases Nat.lt_or_ge a 2 with ha | ha <;> rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases a <;> interval_cases b <;> simp [PN, am]
    · exact L_F t
    · exact L_E1 t
    · exact L_E2 t
    · exact L_C t
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    interval_cases a <;> simp [PN, am]
    · apply L_D1 <;> omega
    · apply L_B1 <;> omega
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
    interval_cases b <;> simp [PN, am]
    · apply L_D2 <;> omega
    · apply L_B2 <;> omega
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    simp [PN, am]
    apply L_A <;> omega

theorem nb (i : ℤ) : ((i + 1).natAbs = i.natAbs + 1 ∧ (i - 1).natAbs = am i.natAbs) ∨
    ((i + 1).natAbs = am i.natAbs ∧ (i - 1).natAbs = i.natAbs + 1) := by
  unfold am
  split_ifs with h <;> omega

theorem cell_eq (t : ℕ) : ∀ i j : ℤ, cell 62 t i j = PN t i.natAbs j.natAbs := by
  induction t with
  | zero =>
    intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [cell, PN, aB, gB, hi, hj]
  | succ t ih =>
    intro i j
    show R (cell 62 t i j) (cell 62 t (i + 1) j) (cell 62 t (i - 1) j) (cell 62 t i (j + 1))
      (cell 62 t i (j - 1)) = _
    simp only [ih]
    rw [stepN]
    rcases nb i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases nb j with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h1, h2, h3, h4]
    · exact R_sw2 _ _ _ _ _
    · exact R_sw1 _ _ _ _ _
    · exact (R_sw1 _ _ _ _ _).trans (R_sw2 _ _ _ _ _)

theorem sum_sym (t : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (2 * t + 1), f ((i : ℤ) - (t : ℤ)).natAbs =
      f 0 + 2 * ∑ k ∈ Finset.range t, f (k + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ']
    have e : ∀ i : ℕ, (((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)).natAbs = ((i : ℤ) - (t : ℤ)).natAbs := by
      intro i; congr 1; push_cast; ring
    have e1 : (((2 * t + 1 + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)).natAbs = t + 1 := by omega
    have e2 : (((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)).natAbs = t + 1 := by omega
    rw [e1, e2]
    simp only [e, ih, Finset.sum_range_succ]
    ring

def A (t : ℕ) : ℕ := ∑ k ∈ Finset.range t, if aB t (k + 1) = true then 1 else 0

def G (t : ℕ) : ℕ := ∑ a ∈ Finset.range t, ∑ k ∈ Finset.range t,
  if gB t (a + 1 + (k + 1)) = true then 1 else 0

theorem PN00 (t : ℕ) : PN t 0 0 = decide (t ≤ 1) := by simp [PN]

theorem PN0s (t k : ℕ) : PN t 0 (k + 1) = aB t (k + 1) := by simp [PN]

theorem PNs0 (t k : ℕ) : PN t (k + 1) 0 = aB t (k + 1) := by simp [PN]

theorem PNss (t a k : ℕ) : PN t (a + 1) (k + 1) = gB t (a + 1 + (k + 1)) := by simp [PN]

theorem count_eq (t : ℕ) : onCount 62 t = (if t ≤ 1 then 1 else 0) + 4 * A t + 4 * G t := by
  unfold onCount
  simp only [cell_eq]
  have h1 : ∀ a : ℕ, (∑ j ∈ Finset.range (2 * t + 1),
      if PN t a ((j : ℤ) - (t : ℤ)).natAbs = true then 1 else 0) =
      (if PN t a 0 = true then 1 else 0) +
        2 * ∑ k ∈ Finset.range t, (if PN t a (k + 1) = true then 1 else 0) :=
    fun a => sum_sym t (fun b => if PN t a b = true then 1 else 0)
  simp only [h1]
  refine (sum_sym t (fun a => (if PN t a 0 = true then 1 else 0) +
    2 * ∑ k ∈ Finset.range t, (if PN t a (k + 1) = true then 1 else 0))).trans ?_
  simp only [A, G, PN00, PN0s, PNs0, PNss, decide_eq_true_eq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem A_low (t n : ℕ) (h : n + 6 ≤ t) :
    (∑ k ∈ Finset.range n, if aB t (k + 1) = true then 1 else 0) = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    simp only [aB, decide_eq_true_eq]
    split_ifs <;> omega

theorem ite_bool (b : Bool) (p : Prop) [Decidable p] (h : b = true ↔ p) :
    (if b = true then (1 : ℕ) else 0) = if p then 1 else 0 := by
  by_cases hp : p
  · rw [if_pos (h.2 hp), if_pos hp]
  · rw [if_neg (fun hb => hp (h.1 hb)), if_neg hp]

theorem A_tail (n : ℕ) (hn : n % 4 = 1) :
    (∑ x ∈ Finset.range 6, if aB (n + 6) (n + x + 1) = true then 1 else 0) = 3 := by
  calc (∑ x ∈ Finset.range 6, if aB (n + 6) (n + x + 1) = true then 1 else 0)
      = ∑ x ∈ Finset.range 6, (if (x = 0 ∨ x = 4 ∨ x = 5) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x hx
        apply ite_bool
        rw [aB_true]
        rw [Finset.mem_range] at hx
        omega
    _ = 3 := by decide

theorem A_val (m : ℕ) : A (4 * m + 7) = 2 * m + 3 := by
  unfold A
  rw [show 4 * m + 7 = (4 * m + 1) + 6 by ring, Finset.sum_range_add,
    A_low (4 * m + 1 + 6) (4 * m + 1) (by omega), A_tail (4 * m + 1) (by omega)]
  omega

theorem G_inner (t a n : ℕ) (ht : t % 2 = 1) :
    (∑ k ∈ Finset.range n, if gB t (a + 1 + (k + 1)) = true then 1 else 0) =
      if n + a + 2 ≤ t then (n + 1 - a % 2) / 2
      else (t - a - a % 2) / 2 + (if a + 2 ≤ t then 1 else 0) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; split_ifs <;> omega
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [gB, decide_eq_true_eq]
    split_ifs <;> omega

def gi (t a : ℕ) : ℕ := (t - a - a % 2) / 2 + (if a + 2 ≤ t then 1 else 0)

theorem G_row (t a : ℕ) (ht : t % 2 = 1) :
    (∑ k ∈ Finset.range t, if gB t (a + 1 + (k + 1)) = true then 1 else 0) = gi t a := by
  rw [G_inner t a t ht, if_neg (show ¬(t + a + 2 ≤ t) by omega)]
  rfl

theorem half_sum (e : ℕ) : ∑ a ∈ Finset.range (2 * e), (a + 1) / 2 = e * e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2 * (e + 1) = 2 * e + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (2 * e + 1) / 2 = e := by omega
    have h2 : (2 * e + 1 + 1) / 2 = e + 1 := by omega
    rw [h1, h2]
    ring

theorem G_val (r : ℕ) : G (2 * r + 1) = r * r + 2 * r := by
  unfold G
  rw [Finset.sum_congr rfl (fun a _ => G_row (2 * r + 1) a (by omega)), Finset.sum_range_succ]
  have key : ∑ a ∈ Finset.range (2 * r), (gi (2 * r + 1) a + (a + 1) / 2) =
      ∑ a ∈ Finset.range (2 * r), (r + 1) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    unfold gi
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, half_sum, Finset.sum_const, Finset.card_range, smul_eq_mul] at key
  have last : gi (2 * r + 1) (2 * r) = 0 := by unfold gi; split_ifs <;> omega
  rw [last]
  nlinarith [key]

theorem onCount_val (m : ℕ) : onCount 62 (4 * m + 7) = 16 * m * m + 72 * m + 72 := by
  rw [count_eq, A_val, show 4 * m + 7 = 2 * (2 * m + 3) + 1 by ring, G_val,
    if_neg (show ¬(2 * (2 * m + 3) + 1 ≤ 1) by omega)]
  ring

theorem small0 : onCount 62 0 = 1 := by
  rw [count_eq]; simp only [A, G, Finset.sum_range_succ, Finset.sum_range_zero]; decide

theorem small1 : onCount 62 1 = 5 := by
  rw [count_eq]; simp only [A, G, Finset.sum_range_succ, Finset.sum_range_zero]; decide

theorem small3 : onCount 62 3 = 20 := by
  rw [count_eq]; simp only [A, G, Finset.sum_range_succ, Finset.sum_range_zero]; decide

theorem closed (n : ℕ) (hn : 3 ≤ n) : (a n : ℚ) = (4 : ℚ) ^ n + 2 * (2 : ℚ) ^ n - 8 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h8 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, 2 ^ (k + 3) - 1 = 4 * m + 7 ∧ (m : ℚ) = 2 * 2 ^ k - 2 :=
    ⟨2 * 2 ^ k - 2, by omega, by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩
  unfold a
  rw [hm1, onCount_val]
  push_cast
  rw [hm2]
  have h4 : (4 : ℚ) ^ (k + 3) = 64 * ((2 : ℚ) ^ k) ^ 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
  rw [h4]
  ring

theorem recur (n : ℕ) (hn : 6 ≤ n) :
    (a n : ℚ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  rw [show k + 6 - 1 = k + 5 by omega, show k + 6 - 2 = k + 4 by omega,
    show k + 6 - 3 = k + 3 by omega, closed (k + 6) (by omega), closed (k + 5) (by omega),
    closed (k + 4) (by omega), closed (k + 3) (by omega)]
  ring

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 - 4 * X) : PowerSeries ℚ) =
    1 - 2 * X - X ^ 2 - 6 * X ^ 3 + 16 * X ^ 4 - 32 * X ^ 5 := by
  have e : ((1 - X) * (1 - 2 * X) * (1 - 4 * X) : PowerSeries ℚ) =
      1 - X ^ 1 * C 7 + X ^ 2 * C 14 - X ^ 3 * C 8 := by
    simp only [map_ofNat]; ring
  have e2 : (1 - 2 * X - X ^ 2 - 6 * X ^ 3 + 16 * X ^ 4 - 32 * X ^ 5 : PowerSeries ℚ) =
      1 - X ^ 1 * C 2 - X ^ 2 - X ^ 3 * C 6 + X ^ 4 * C 16 - X ^ 5 * C 32 := by
    simp only [map_ofNat]; ring
  have h0 : (a 0 : ℚ) = 1 := by unfold a; rw [show 2 ^ 0 - 1 = 0 by norm_num, small0]; norm_num
  have h1 : (a 1 : ℚ) = 5 := by unfold a; rw [show 2 ^ 1 - 1 = 1 by norm_num, small1]; norm_num
  have h2 : (a 2 : ℚ) = 20 := by unfold a; rw [show 2 ^ 2 - 1 = 3 by norm_num, small3]; norm_num
  have h3 := closed 3 (by norm_num)
  have h4 := closed 4 (by norm_num)
  have h5 := closed 5 (by norm_num)
  rw [e, e2]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← mul_assoc, map_sub, map_add, coeff_mul_C,
    coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | _ | n
  · simp [h0]
  · simp [h0, h1]; norm_num
  · simp [h0, h1, h2]; norm_num
  · simp [h0, h1, h2, h3]; norm_num
  · simp [h1, h2, h3, h4]; norm_num
  · simp [h2, h3, h4, h5]; norm_num
  · rw [show n + 1 + 1 + 1 + 1 + 1 + 1 = n + 6 by ring]
    rw [if_pos (show 1 ≤ n + 6 by omega), if_pos (show 2 ≤ n + 6 by omega),
      if_pos (show 3 ≤ n + 6 by omega), if_neg (show ¬(n + 6 = 0) by omega),
      if_neg (show ¬(n + 6 = 1) by omega), if_neg (show ¬(n + 6 = 2) by omega),
      if_neg (show ¬(n + 6 = 3) by omega), if_neg (show ¬(n + 6 = 4) by omega),
      if_neg (show ¬(n + 6 = 5) by omega), recur (n + 6) (by omega)]
    ring

end OMA.S_oeis_a270080

theorem OMA.solution : type_of% @OMA.S_oeis_a270080.main := by
  exact ⟨OMA.S_oeis_a270080.closed, OMA.S_oeis_a270080.recur, OMA.S_oeis_a270080.gf⟩
