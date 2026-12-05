import OMAReductions.R_mo_144208_R1
import Mathlib

/-!
Reduction of step mo-144208.R1.H4: the equation (1^a + ... + n^a)^b = 1^c + ... + n^c
with 0 < a, 2 ≤ b, ab < c and n ≥ 5 forces (a, b, c) = (1, 2, 3).

H1, H2, H3 are the remaining hard cases. main proves:
* b = 2 for every n (sq_case);
* b = 3 for every n ≥ 5 (cube_all);
* every b when n ≡ 0 or 3 (mod 4) (mod4_case: 2-adic valuation of power sums,
  MacMillan-Sondow 2011, proved here);
* the gap bound c ≤ ab + b - 2 for b ≥ 3 (delta_bound);
* for n ≡ 1 (mod 8) the classes 4 | b (four_dvd_b), and b even with a odd ≥ 3 (even_b_odd_a).

* H1: n ≡ 1 (mod 8), the remainder (b ≥ 4, 4 does not divide b, and a = 1 or a even when b is even).
* H2: n ≡ 5 (mod 8), b ≥ 4.
* H3: n ≡ 2 (mod 4), b ≥ 4.

Tested ranges (same as the original, exact search modulo 2^61 - 1, no solutions):
n ≤ 600, a ≤ 80, 3 ≤ b ≤ 50 and n ≤ 250, a ≤ 200, 3 ≤ b ≤ 100, all c in (ab, (a+1)b],
n ≡ 1, 2 (mod 4).

Lemmas from research legs by the same owner (branch oma/mo-144208.R1.H4-research).
-/

-- Reduction mo-144208.R1.H4.R1 of step mo-144208.R1.H4
-- Splits the open range n ≥ 5 by n modulo 8 and by the shape of b; the cases proved here
-- are closed in main, the rest are H1, H2, H3.

namespace OMA.R_mo_144208_R1_H4_R1

open Finset

lemma dvd_of_eq (a b c : ℤ) (h : a ∣ b) (e : b = c) : a ∣ c := e ▸ h


lemma icc_eq_P (c n : ℕ) (hc : 0 < c) :
    ((∑ k ∈ Icc 1 n, k ^ c : ℕ) : ℤ) = (∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ c) := by
  induction n with
  | zero => simp [hc.ne']
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih,
      Finset.sum_range_succ _ (n + 1)]
    push_cast; ring

lemma shift_dvd (y x : ℤ) (c : ℕ) : y ∣ (x + y) ^ c - x ^ c := by
  simpa using sub_dvd_pow_sub_pow (x + y) x c

lemma P_double (j c : ℕ) : (∑ k ∈ Finset.range (2 ^ (j + 1 + 1)), (k : ℤ) ^ c) =
    (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) + ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1)) ^ c := by
  rw [show 2 ^ (j + 1 + 1) = 2 ^ (j + 1) + 2 ^ (j + 1) by ring, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  push_cast; ring

lemma E_dvd (j c : ℕ) : (2 : ℤ) ^ j ∣ (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [P_double]
    have h1 : (2 : ℤ) ^ (j + 1) ∣
        ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1)) ^ c - (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro x _
      exact shift_dvd _ _ _
    have h2 : (2 : ℤ) ^ (j + 1) ∣ 2 * (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
      rw [pow_succ']; exact mul_dvd_mul_left 2 ih
    have := dvd_add h2 h1
    exact dvd_of_eq _ _ _ this (by ring)

lemma block (j c m : ℕ) :
    (2 : ℤ) ^ (2 * j + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1) * m), (k : ℤ) ^ c) - m * (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (∑ k ∈ Finset.range (2 ^ (j + 1) * (m + 1)), (k : ℤ) ^ c) = (∑ k ∈ Finset.range (2 ^ (j + 1) * m), (k : ℤ) ^ c) +
        ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1) * m) ^ c := by
      rw [show 2 ^ (j + 1) * (m + 1) = 2 ^ (j + 1) * m + 2 ^ (j + 1) by ring,
        Finset.sum_range_add]
      congr 1; apply Finset.sum_congr rfl; intro x _; push_cast; ring
    have hb : (2 : ℤ) ^ (2 * j + 1) ∣
        ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1) * m) ^ c - (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
      have hE := E_dvd j (c - 1)
      have e : ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1) * m) ^ c - (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c)
          = ∑ x ∈ range (2 ^ (j + 1)), (((x : ℤ) + 2 ^ (j + 1) * m) ^ c
              - (x : ℤ) ^ (c - 1) * (2 ^ (j + 1) * m) * c - (x : ℤ) ^ c)
            + (2 ^ (j + 1) * m * c) * (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ (c - 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [e]
      apply dvd_add
      · apply Finset.dvd_sum
        intro x _
        have hs := sq_dvd_add_pow_sub_sub ((2 : ℤ) ^ (j + 1) * m) (x : ℤ) c
        have h4 : (2 : ℤ) ^ (2 * j + 1) ∣ ((2 : ℤ) ^ (j + 1) * m) ^ 2 :=
          ⟨2 * m ^ 2, by ring⟩
        exact h4.trans hs
      · obtain ⟨r, hr⟩ := hE
        exact ⟨m * c * r, by rw [hr]; ring⟩
    have := dvd_add ih hb
    exact dvd_of_eq _ _ _ this (by rw [hsplit]; push_cast; ring)


lemma Ev (j c : ℕ) (hc : Even c) (hc0 : c ≠ 0) :
    (2 : ℤ) ^ (j + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) - 2 ^ j := by
  induction j with
  | zero => simp [Finset.sum_range_succ, hc0]
  | succ j ih =>
    rw [P_double]
    have h1 : (2 : ℤ) ^ (j + 1 + 1) ∣
        ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1)) ^ c - (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro x _
      have hs := sq_dvd_add_pow_sub_sub ((2 : ℤ) ^ (j + 1)) (x : ℤ) c
      obtain ⟨d, hd⟩ := hc
      have hcd : (c : ℤ) = 2 * d := by rw [hd]; push_cast; ring
      have h3 : (2 : ℤ) ^ (j + 1 + 1) ∣ (x : ℤ) ^ (c - 1) * 2 ^ (j + 1) * c :=
        ⟨(x : ℤ) ^ (c - 1) * d, by rw [hcd]; ring⟩
      have h4 : (2 : ℤ) ^ (j + 1 + 1) ∣ ((2 : ℤ) ^ (j + 1)) ^ 2 := ⟨2 ^ j, by ring⟩
      have := dvd_add (h4.trans hs) h3
      convert this using 1; ring
    have h2 : (2 : ℤ) ^ (j + 1 + 1) ∣ 2 * ((∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) - 2 ^ j) := by
      rw [pow_succ']; exact mul_dvd_mul_left 2 ih
    exact dvd_of_eq _ _ _ (dvd_add h2 h1) (by ring)

lemma reflect_sum (q c : ℕ) :
    ∑ k ∈ range (q + 1), ((q : ℤ) - k) ^ c = ∑ k ∈ range (q + 1), (k : ℤ) ^ c := by
  have h := Finset.sum_range_reflect (fun k : ℕ => (k : ℤ) ^ c) (q + 1)
  rw [← h]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have e : q + 1 - 1 - k = q - k := by omega
  simp only [e]
  rw [Nat.cast_sub (by omega)]

lemma pair (q c : ℕ) (hc : Odd c) : (q : ℤ) ^ 2 ∣ 2 * ∑ k ∈ range (q + 1), (k : ℤ) ^ c
    - c * q * ∑ k ∈ range (q + 1), (k : ℤ) ^ (c - 1) := by
  have e : 2 * ∑ k ∈ range (q + 1), (k : ℤ) ^ c - c * q * ∑ k ∈ range (q + 1), (k : ℤ) ^ (c - 1)
      = ∑ k ∈ range (q + 1), (((q : ℤ) - k) ^ c + (k : ℤ) ^ c - c * q * (k : ℤ) ^ (c - 1)) := by
    rw [two_mul]
    nth_rewrite 1 [← reflect_sum q c]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [e]
  apply Finset.dvd_sum
  intro k _
  have hs := sq_dvd_add_pow_sub_sub (q : ℤ) (-(k : ℤ)) c
  have e1 : (-(k : ℤ)) ^ c = -(k : ℤ) ^ c := hc.neg_pow _
  have e2 : (-(k : ℤ)) ^ (c - 1) = (k : ℤ) ^ (c - 1) := (Nat.Odd.sub_odd hc odd_one).neg_pow _
  rw [e1, e2] at hs
  convert hs using 1; ring

lemma Od (j c : ℕ) (hc : Odd c) (hc3 : 3 ≤ c) :
    (2 : ℤ) ^ (2 * j + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) - c * 2 ^ (2 * j) := by
  have hp := pair (2 ^ (j + 1)) c hc
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hp
  rw [show ∑ k ∈ range (2 ^ (j + 1)), (k : ℤ) ^ c = (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) from rfl,
    show ∑ k ∈ range (2 ^ (j + 1)), (k : ℤ) ^ (c - 1) = (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ (c - 1)) from rfl] at hp
  push_cast at hp
  have h1 := Ev j (c - 1) (Nat.Odd.sub_odd hc odd_one) (by omega)
  obtain ⟨d, rfl⟩ := hc
  simp only [Nat.add_sub_cancel] at hp h1
  set A := (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ (2 * d + 1))
  set B := (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ (2 * d))
  have key : (2 : ℤ) ^ (2 * j + 1 + 1) ∣ 2 * (A - ((2 * d + 1 : ℕ) : ℤ) * 2 ^ (2 * j)) := by
    have e : 2 * (A - ((2 * d + 1 : ℕ) : ℤ) * 2 ^ (2 * j)) =
        (2 * (A + ((2 : ℤ) ^ (j + 1)) ^ (2 * d + 1)) - (2 * (d : ℤ) + 1) * 2 ^ (j + 1) *
          (B + ((2 : ℤ) ^ (j + 1)) ^ (2 * d)))
        + (2 * (d : ℤ) + 1) * (2 ^ (j + 1) * (B - 2 ^ j))
        + (2 * (d : ℤ) - 1) * ((2 : ℤ) ^ (j + 1)) ^ (2 * d + 1) := by
      push_cast; ring
    rw [e, show (2 : ℤ) ^ (2 * j + 1 + 1) = ((2 : ℤ) ^ (j + 1)) ^ 2 by ring]
    refine dvd_add (dvd_add hp ?_) ?_
    · apply dvd_mul_of_dvd_right
      rw [sq]; exact mul_dvd_mul_left _ h1
    · apply dvd_mul_of_dvd_right
      exact pow_dvd_pow _ (by omega)
  rw [pow_succ'] at key
  exact (mul_dvd_mul_iff_left two_ne_zero).mp key

lemma not_dvd_of (e : ℕ) (S u : ℤ) (hu : Odd u) (h : (2 : ℤ) ^ (e + 1) ∣ S - u * 2 ^ e) :
    ¬ (2 : ℤ) ^ (e + 1) ∣ S := by
  intro hS
  have h2 : (2 : ℤ) ^ (e + 1) ∣ u * 2 ^ e := by
    have := dvd_sub hS h; simpa using this
  rw [pow_succ, mul_comm u] at h2
  have := (mul_dvd_mul_iff_left (pow_ne_zero e two_ne_zero)).mp h2
  exact (Int.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr this)

lemma core (c j m : ℕ) (hm : Odd m) (hc : 0 < c) (hc1 : c ≠ 1) :
    ∃ e : ℕ, ∃ u : ℤ, e ≤ 2 * j ∧ Odd u ∧
      (2 : ℤ) ^ (e + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1) * m), (k : ℤ) ^ c) - u * 2 ^ e ∧
      (2 : ℤ) ^ (e + 1) ∣ ((2 : ℤ) ^ (j + 1) * m) ^ c := by
  have hb := block j c m
  rcases Nat.even_or_odd c with hce | hco
  · refine ⟨j, m, by omega, by exact_mod_cast hm, ?_, ?_⟩
    · have hev := Ev j c hce (by omega)
      have hb' : (2 : ℤ) ^ (j + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1) * m), (k : ℤ) ^ c) - m * (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) :=
        (pow_dvd_pow 2 (by omega)).trans hb
      have := dvd_add hb' (dvd_mul_of_dvd_right hev (m : ℤ))
      exact dvd_of_eq _ _ _ this (by ring)
    · exact (dvd_mul_right _ _).trans (dvd_pow_self _ (by omega))
  · refine ⟨2 * j, (m : ℤ) * c, le_refl _, ?_, ?_, ?_⟩
    · exact Odd.mul (by exact_mod_cast hm) (by exact_mod_cast hco)
    · have hod := Od j c hco (by obtain ⟨d, hd⟩ := hco; omega)
      have := dvd_add hb (dvd_mul_of_dvd_right hod (m : ℤ))
      exact dvd_of_eq _ _ _ this (by ring)
    · rw [mul_pow]
      apply dvd_mul_of_dvd_left
      rw [← pow_mul]
      have hc3 : 3 ≤ c := by obtain ⟨d, hd⟩ := hco; omega
      exact pow_dvd_pow _ (by nlinarith)

lemma tri_eq (n : ℕ) : n * (n + 1) = (n * (n + 1) / 2) * 2 :=
  (Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd).symm

theorem pow_two_dvd_powersum (c n T : ℕ) (hc : 0 < c) (hT : 2 ^ T ∣ n * (n + 1) / 2) :
    2 ^ T ∣ ∑ k ∈ Finset.Icc 1 n, k ^ c := by
  have h2 : 2 ^ (T + 1) ∣ n * (n + 1) := by
    rw [tri_eq, pow_succ]; exact mul_dvd_mul_right hT 2
  rw [← Int.natCast_dvd_natCast, icc_eq_P c n hc]
  push_cast
  have hblk : ∀ m : ℕ, (2 : ℤ) ^ T ∣ (∑ k ∈ Finset.range (2 ^ (T + 1) * m), (k : ℤ) ^ c) := by
    intro m
    have hb := block T c m
    have hE := E_dvd T c
    have h1 : (2 : ℤ) ^ T ∣ (∑ k ∈ Finset.range (2 ^ (T + 1) * m), (k : ℤ) ^ c) - m * (∑ k ∈ Finset.range (2 ^ (T + 1)), (k : ℤ) ^ c) :=
      (pow_dvd_pow 2 (by omega)).trans hb
    have := dvd_add h1 (dvd_mul_of_dvd_right hE (m : ℤ))
    simpa using this
  rcases Nat.even_or_odd n with hne | hno
  · have hco : Nat.Coprime (2 ^ (T + 1)) (n + 1) :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hne.add_one)
    obtain ⟨m, hm⟩ := hco.dvd_of_dvd_mul_right h2
    rw [Finset.sum_range_succ, show ∑ k ∈ range n, (k : ℤ) ^ c = (∑ k ∈ Finset.range n, (k : ℤ) ^ c) from rfl, hm]
    apply dvd_add (hblk m)
    push_cast
    exact (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _).trans (dvd_pow_self _ (by omega))
  · have hco : Nat.Coprime (2 ^ (T + 1)) n :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hno)
    obtain ⟨m, hm⟩ := hco.dvd_of_dvd_mul_left h2
    rw [hm]; exact hblk m

lemma sum_one (n : ℕ) : (∑ k ∈ Icc 1 n, k ^ 1) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]; ring

theorem not_pow_two_dvd_powersum (c n T : ℕ) (hc : 0 < c) (hn : 0 < n)
    (hT : ¬ 2 ^ (T + 1) ∣ n * (n + 1) / 2) :
    ¬ 2 ^ (2 * T + 1) ∣ ∑ k ∈ Finset.Icc 1 n, k ^ c := by
  by_cases hc1 : c = 1
  · subst hc1
    have hS : n * (n + 1) / 2 = ∑ k ∈ Icc 1 n, k ^ 1 :=
      Nat.div_eq_of_eq_mul_left (by norm_num) (sum_one n).symm
    rw [← hS]
    intro h
    exact hT ((pow_dvd_pow 2 (by omega)).trans h)
  -- the even one among n, n+1
  have key : ∀ E : ℕ, E ≠ 0 → Even E → ∀ o : ℕ, n * (n + 1) = E * o →
      ∃ j m : ℕ, Odd m ∧ E = 2 ^ (j + 1) * m ∧ j ≤ T := by
    intro E hE0 hEe o ho
    obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd hE0
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
      rcases k with _ | j
      · exfalso; rw [pow_zero, one_mul] at hkm; rw [hkm] at hEe
        exact (Nat.not_even_iff_odd.mpr hm) hEe
      · exact ⟨j, rfl⟩
    refine ⟨j, m, hm, hkm, ?_⟩
    by_contra hj
    apply hT
    have : n * (n + 1) / 2 = 2 ^ j * (m * o) := by
      apply Nat.div_eq_of_eq_mul_left (by norm_num)
      rw [ho, hkm]; ring
    rw [this]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  rw [← Int.natCast_dvd_natCast, icc_eq_P c n hc]
  push_cast
  have fin : ∀ j : ℕ, j ≤ T → ∀ S : ℤ, ∀ e : ℕ, ∀ u : ℤ, e ≤ 2 * j → Odd u →
      (2 : ℤ) ^ (e + 1) ∣ S - u * 2 ^ e → ¬ (2 : ℤ) ^ (2 * T + 1) ∣ S := by
    intro j hj S e u he hu h hS
    exact not_dvd_of e S u hu h ((pow_dvd_pow 2 (by omega)).trans hS)
  rcases Nat.even_or_odd n with hne | hno
  · obtain ⟨j, m, hm, hE, hj⟩ := key n (by omega) hne (n + 1) rfl
    obtain ⟨e, u, he, hu, h1, h2⟩ := core c j m hm hc hc1
    apply fin j hj _ e u he hu
    rw [Finset.sum_range_succ, show ∑ k ∈ range n, (k : ℤ) ^ c = (∑ k ∈ Finset.range n, (k : ℤ) ^ c) from rfl, hE]
    push_cast
    have := dvd_add h1 h2
    exact dvd_of_eq _ _ _ this (by ring)
  · obtain ⟨j, m, hm, hE, hj⟩ := key (n + 1) (by omega) hno.add_one n (by ring)
    obtain ⟨e, u, he, hu, h1, h2⟩ := core c j m hm hc hc1
    apply fin j hj _ e u he hu
    rw [hE]; exact h1

lemma P_succ (c M : ℕ) : (∑ k ∈ Finset.range (M + 1), (k : ℤ) ^ c) = (∑ k ∈ Finset.range M, (k : ℤ) ^ c) + (M : ℤ) ^ c := by
  rw [Finset.sum_range_succ]

lemma YE (i t m : ℕ) (ht : Even t) (ht0 : t ≠ 0) :
    (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2) * m + 1), (k : ℤ) ^ t) - m * 2 ^ (i + 1) := by
  have hb : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2) * m), (k : ℤ) ^ t) - m * (∑ k ∈ Finset.range (2 ^ (i + 2)), (k : ℤ) ^ t) :=
    (pow_dvd_pow 2 (by omega)).trans (block (i + 1) t m)
  have hev : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2)), (k : ℤ) ^ t) - 2 ^ (i + 1) := Ev (i + 1) t ht ht0
  have hN : (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 2) * m : ℕ) : ℤ) ^ t := by
    push_cast
    exact (dvd_mul_right _ _).trans (dvd_pow_self _ ht0)
  rw [P_succ]
  have := dvd_add (dvd_add hb (dvd_mul_of_dvd_right hev (m : ℤ))) hN
  exact dvd_of_eq _ _ _ this (by ring)

lemma YO (i t m : ℕ) (ht : Odd t) (ht3 : 3 ≤ t) :
    (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2) * m + 1), (k : ℤ) ^ t) := by
  have hb : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2) * m), (k : ℤ) ^ t) - m * (∑ k ∈ Finset.range (2 ^ (i + 2)), (k : ℤ) ^ t) :=
    (pow_dvd_pow 2 (by omega)).trans (block (i + 1) t m)
  have hod : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2)), (k : ℤ) ^ t) - t * 2 ^ (2 * (i + 1)) :=
    (pow_dvd_pow 2 (by omega)).trans (Od (i + 1) t ht ht3)
  have h2 : (2 : ℤ) ^ (i + 2) ∣ (t : ℤ) * 2 ^ (2 * (i + 1)) :=
    dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _
  have hN : (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 2) * m : ℕ) : ℤ) ^ t := by
    push_cast
    exact (dvd_mul_right _ _).trans (dvd_pow_self _ (by omega))
  rw [P_succ]
  have := dvd_add (dvd_add hb (dvd_mul_of_dvd_right (dvd_add hod h2) (m : ℤ))) hN
  exact dvd_of_eq _ _ _ this (by ring)

lemma npow (i t m : ℕ) : (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 2) * m + 1 : ℕ) : ℤ) ^ t - 1 := by
  have h := shift_dvd ((2 : ℤ) ^ (i + 2) * m) 1 t
  rw [one_pow] at h
  have := (dvd_mul_right ((2 : ℤ) ^ (i + 2)) (m : ℤ)).trans h
  exact dvd_of_eq _ _ _ this (by push_cast; ring)

lemma alg_odd (M Ya Yb na nb : ℤ) (hr : M ∣ Ya) (hu : M ∣ na - 1) (hv : M ∣ nb - 1)
    (heq : (Ya + na) ^ 3 = Yb + nb) : M ∣ Yb := by
  obtain ⟨r, rfl⟩ := hr
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  obtain rfl : na = M * u + 1 := by linarith
  obtain rfl : nb = M * v + 1 := by linarith
  exact ⟨3 * (r + u) + 3 * M * (r + u) ^ 2 + M ^ 2 * (r + u) ^ 3 - v,
    by linear_combination (-1 : ℤ) * heq⟩

lemma alg_even (i : ℕ) (m Ya Yb na nb : ℤ) (hE : (2 : ℤ) ^ (i + 2) ∣ Ya - m * 2 ^ (i + 1))
    (hO : (2 : ℤ) ^ (i + 2) ∣ Yb) (hu : (2 : ℤ) ^ (i + 2) ∣ na - 1)
    (hv : (2 : ℤ) ^ (i + 2) ∣ nb - 1)
    (heq : (Ya + na) ^ 3 = Yb + nb) : (2 : ℤ) ^ (i + 2) ∣ 3 * Ya := by
  obtain ⟨r, hr⟩ := hE
  obtain ⟨s, rfl⟩ := hO
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  obtain rfl : Ya = m * 2 ^ (i + 1) + 2 ^ (i + 2) * r := by linarith
  obtain rfl : na = 2 ^ (i + 2) * u + 1 := by linarith
  obtain rfl : nb = 2 ^ (i + 2) * v + 1 := by linarith
  exact ⟨s + v - 2 ^ i * (m + 2 * r + 2 * u) ^ 2 * (3 + 2 ^ (i + 1) * (m + 2 * r + 2 * u))
    - 3 * u, by linear_combination heq⟩

lemma decomp (n : ℕ) (hn : 5 ≤ n) (hmod : n % 4 = 1) :
    ∃ i m : ℕ, Odd m ∧ n = 2 ^ (i + 2) * m + 1 := by
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (n := n - 1) (by omega)
  obtain ⟨t, rfl⟩ := hm
  obtain _ | _ | i := k
  · norm_num at hkm; omega
  · norm_num at hkm; omega
  · rw [show i + 1 + 1 = i + 2 from rfl] at hkm
    exact ⟨i, 2 * t + 1, ⟨t, rfl⟩, by omega⟩

lemma cube_gt (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Icc 1 n, k ^ 4 < (∑ k ∈ Icc 1 n, k ^ 1) ^ 3 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have hs := sum_one n
    set s := ∑ k ∈ Icc 1 n, k ^ 1
    set S := ∑ k ∈ Icc 1 n, k ^ 4
    have h2 : 4 * (n + 1) ≤ 3 * n ^ 2 := by nlinarith
    have h3 : 4 * (n + 1) ^ 4 ≤ 4 * (3 * s ^ 2 * (n + 1)) := by
      calc 4 * (n + 1) ^ 4 = 4 * (n + 1) * (n + 1) ^ 3 := by ring
        _ ≤ 3 * n ^ 2 * (n + 1) ^ 3 := Nat.mul_le_mul_right _ h2
        _ = 3 * (n * (n + 1)) ^ 2 * (n + 1) := by ring
        _ = 3 * (s * 2) ^ 2 * (n + 1) := by rw [hs]
        _ = 4 * (3 * s ^ 2 * (n + 1)) := by ring
    have h5 : (n + 1) ^ 4 ≤ 3 * s ^ 2 * (n + 1) := Nat.le_of_mul_le_mul_left h3 (by norm_num)
    have hp : 0 < (n + 1) ^ 3 := by positivity
    nlinarith

theorem cube_mod4_one (a n : ℕ) (ha : 0 < a) (hn : 5 ≤ n) (hmod : n % 4 = 1) :
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 ≠ ∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1) := by
  intro h
  by_cases ha1 : a = 1
  · subst ha1
    exact (ne_of_gt (cube_gt n (by omega))) h
  obtain ⟨i, m, hm, rfl⟩ := decomp n hn hmod
  have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
  simp only [Nat.cast_pow] at hZ
  rw [icc_eq_P _ _ ha, icc_eq_P _ _ (by omega), P_succ a (2 ^ (i + 2) * m + 1),
    P_succ (3 * a + 1) (2 ^ (i + 2) * m + 1)] at hZ
  have hmz : Odd (m : ℤ) := by exact_mod_cast hm
  rcases Nat.even_or_odd a with hae | hao
  · have hE := YE i a m hae (by omega)
    have hO := YO i (3 * a + 1) m (by obtain ⟨d, hd⟩ := hae; exact ⟨3 * d, by omega⟩) (by omega)
    have h3 := alg_even i m _ _ _ _ hE hO (npow i a m) (npow i (3 * a + 1) m) hZ
    have h4 : (2 : ℤ) ^ (i + 1 + 1) ∣ 3 * (∑ k ∈ Finset.range (2 ^ (i + 2) * m + 1), (k : ℤ) ^ a) - (3 * m) * 2 ^ (i + 1) :=
      dvd_of_eq _ _ _ (dvd_mul_of_dvd_right hE 3) (by ring)
    exact not_dvd_of (i + 1) _ (3 * m) (Odd.mul ⟨1, by norm_num⟩ hmz) h4 h3
  · have hO := YO i a m hao (by obtain ⟨d, hd⟩ := hao; omega)
    have hE := YE i (3 * a + 1) m (by obtain ⟨d, hd⟩ := hao; exact ⟨3 * d + 2, by omega⟩)
      (by omega)
    have h3 := alg_odd _ _ _ _ _ hO (npow i a m) (npow i (3 * a + 1) m) hZ
    exact not_dvd_of (i + 1) _ m hmz hE h3

lemma S_split (t N : ℕ) : (∑ k ∈ Finset.range (N + 2 + 1), (k : ℤ) ^ t) =
    (∑ k ∈ Finset.range (N + 1), (k : ℤ) ^ t) + (((N + 1 : ℕ) : ℤ) ^ t + ((N + 2 : ℕ) : ℤ) ^ t) := by
  have h : (∑ k ∈ Finset.range (N + 2), (k : ℤ) ^ t) = (∑ k ∈ Finset.range (N + 1), (k : ℤ) ^ t) + ((N + 1 : ℕ) : ℤ) ^ t := P_succ t (N + 1)
  rw [P_succ, h]; ring

lemma twopow (i t m : ℕ) (ht : i + 2 ≤ t) :
    (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 2) * m + 2 : ℕ) : ℤ) ^ t := by
  have h := shift_dvd ((2 : ℤ) ^ (i + 2) * m) 2 t
  have h1 := (dvd_mul_right ((2 : ℤ) ^ (i + 2)) (m : ℤ)).trans h
  have h2 : (2 : ℤ) ^ (i + 2) ∣ (2 : ℤ) ^ t := pow_dvd_pow 2 ht
  exact dvd_of_eq _ _ _ (dvd_add h1 h2) (by push_cast; ring)

lemma nsum (i t m : ℕ) (ht : i + 2 ≤ t) :
    (2 : ℤ) ^ (i + 2) ∣ (((2 ^ (i + 2) * m + 1 : ℕ) : ℤ) ^ t
      + ((2 ^ (i + 2) * m + 2 : ℕ) : ℤ) ^ t) - 1 :=
  dvd_of_eq _ _ _ (dvd_add (npow i t m) (twopow i t m ht)) (by ring)

theorem cube_two_mod8 (a i m : ℕ) (hm : Odd m) (ha : i + 2 ≤ a) (ha2 : 2 ≤ a) :
    (∑ k ∈ Finset.Icc 1 (2 ^ (i + 2) * m + 2), k ^ a) ^ 3
      ≠ ∑ k ∈ Finset.Icc 1 (2 ^ (i + 2) * m + 2), k ^ (3 * a + 1) := by
  intro h
  have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
  simp only [Nat.cast_pow] at hZ
  rw [icc_eq_P _ _ (by omega), icc_eq_P _ _ (by omega), S_split, S_split] at hZ
  have hu := nsum i a m ha
  have hv := nsum i (3 * a + 1) m (by omega)
  have hmz : Odd (m : ℤ) := by exact_mod_cast hm
  rcases Nat.even_or_odd a with hae | hao
  · have hE := YE i a m hae (by omega)
    have hO := YO i (3 * a + 1) m (by obtain ⟨d, hd⟩ := hae; exact ⟨3 * d, by omega⟩) (by omega)
    have h3 := alg_even i m _ _ _ _ hE hO hu hv hZ
    have h4 : (2 : ℤ) ^ (i + 1 + 1) ∣ 3 * (∑ k ∈ Finset.range (2 ^ (i + 2) * m + 1), (k : ℤ) ^ a) - (3 * m) * 2 ^ (i + 1) :=
      dvd_of_eq _ _ _ (dvd_mul_of_dvd_right hE 3) (by ring)
    exact not_dvd_of (i + 1) _ (3 * m) (Odd.mul ⟨1, by norm_num⟩ hmz) h4 h3
  · have hO := YO i a m hao (by obtain ⟨d, hd⟩ := hao; omega)
    have hE := YE i (3 * a + 1) m (by obtain ⟨d, hd⟩ := hao; exact ⟨3 * d + 2, by omega⟩)
      (by omega)
    have h3 := alg_odd _ _ _ _ _ hO hu hv hZ
    exact not_dvd_of (i + 1) _ m hmz hE h3

lemma P_mod4 (c n : ℕ) (hn : n % 8 = 6) : (4 : ℤ) ∣ (∑ k ∈ Finset.range (n + 2), (k : ℤ) ^ c) := by
  obtain ⟨k, hk⟩ : ∃ k, n + 2 = 2 ^ (2 + 1) * k := ⟨(n + 2) / 8, by norm_num; omega⟩
  rw [hk]
  have hb := dvd_trans (⟨8, by norm_num⟩ : (4 : ℤ) ∣ 2 ^ (2 * 2 + 1)) (block 2 c k)
  have he := dvd_trans (⟨1, by norm_num⟩ : (4 : ℤ) ∣ 2 ^ 2) (E_dvd 2 c)
  have := dvd_add hb (dvd_mul_of_dvd_right he (k : ℤ))
  exact dvd_of_eq _ _ _ this (by ring)

lemma S_mod4 (c n : ℕ) (hc : 0 < c) (hn : n % 8 = 6) :
    (4 : ℤ) ∣ ((∑ k ∈ Icc 1 n, k ^ c : ℕ) : ℤ) + (-1) ^ c := by
  rw [icc_eq_P c n hc]
  have hP := P_mod4 c n hn
  have hs : (∑ k ∈ Finset.range (n + 2), (k : ℤ) ^ c) = (∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ c) + ((n + 1 : ℕ) : ℤ) ^ c := by
    rw [Finset.sum_range_succ]
  have hx : (4 : ℤ) ∣ ((n + 1 : ℕ) : ℤ) - (-1) := by push_cast; omega
  have hpow := hx.trans (sub_dvd_pow_sub_pow ((n + 1 : ℕ) : ℤ) (-1) c)
  have := dvd_sub hP hpow
  exact dvd_of_eq _ _ _ this (by rw [hs]; ring)

theorem cube_mod8_six (a n : ℕ) (ha : 2 ≤ a) (hmod : n % 8 = 6) :
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 ≠ ∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1) := by
  intro h
  have hA := S_mod4 a n (by omega) hmod
  have hB := S_mod4 (3 * a + 1) n (by omega) hmod
  have hZ : ((∑ k ∈ Icc 1 n, k ^ a : ℕ) : ℤ) ^ 3 =
      ((∑ k ∈ Icc 1 n, k ^ (3 * a + 1) : ℕ) : ℤ) := by exact_mod_cast h
  generalize ((∑ k ∈ Icc 1 n, k ^ a : ℕ) : ℤ) = A at hA hZ
  generalize ((∑ k ∈ Icc 1 n, k ^ (3 * a + 1) : ℕ) : ℤ) = B at hB hZ
  rcases Nat.even_or_odd a with he | ho
  · have ho : Odd (3 * a + 1) := by obtain ⟨d, hd⟩ := he; exact ⟨3 * d, by omega⟩
    rw [he.neg_one_pow] at hA
    rw [ho.neg_one_pow] at hB
    obtain ⟨q, hq⟩ := hA
    obtain ⟨r, hr⟩ := hB
    have e1 : A = 4 * q - 1 := by linarith
    have e2 : B = 4 * r + 1 := by linarith
    subst e1 e2
    have h4 : (4 : ℤ) * (16 * q ^ 3 - 12 * q ^ 2 + 3 * q - r) = 2 := by linear_combination hZ
    have h2 : (4 : ℤ) ∣ 2 := ⟨_, h4.symm⟩
    norm_num at h2
  · have he : Even (3 * a + 1) := by obtain ⟨d, hd⟩ := ho; exact ⟨3 * d + 2, by omega⟩
    rw [ho.neg_one_pow] at hA
    rw [he.neg_one_pow] at hB
    obtain ⟨q, hq⟩ := hA
    obtain ⟨r, hr⟩ := hB
    have e1 : A = 4 * q + 1 := by linarith
    have e2 : B = 4 * r - 1 := by linarith
    subst e1 e2
    have h4 : (4 : ℤ) * (16 * q ^ 3 + 12 * q ^ 2 + 3 * q - r) = -2 := by linear_combination hZ
    have h2 : (4 : ℤ) ∣ -2 := ⟨_, h4.symm⟩
    norm_num at h2



lemma S_zero (t : ℕ) : (∑ k ∈ Finset.Icc 1 0, k ^ t) = 0 := by
  simp

lemma S_succ (t n : ℕ) : (∑ k ∈ Finset.Icc 1 (n + 1), k ^ t) = (∑ k ∈ Finset.Icc 1 n, k ^ t) + (n + 1) ^ t := by
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma two_S_le (b n : ℕ) : 2 * (∑ k ∈ Finset.Icc 1 n, k ^ (b + 1)) ≤ n * (n + 1) ^ (b + 1) := by
  induction n with
  | zero => simp [S_zero]
  | succ n ih =>
    rw [S_succ]
    have h1 : (n + 1) ^ b ≤ (n + 2) ^ b := Nat.pow_le_pow_left (by omega) b
    have h2 : (n + 2) * (n + 1) ^ (b + 1) ≤ (n + 1) * (n + 1 + 1) ^ (b + 1) := by
      rw [pow_succ, pow_succ]
      have : (n + 2) * ((n + 1) ^ b * (n + 1)) = ((n + 1) * (n + 2)) * (n + 1) ^ b := by ring
      rw [this]
      have : (n + 1) * ((n + 1 + 1) ^ b * (n + 1 + 1)) = ((n + 1) * (n + 2)) * (n + 2) ^ b := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ h1
    nlinarith

lemma step (s t x n : ℕ) (h2 : 2 * s ≤ n * x) :
    (s + x) ^ 2 + t ≤ s ^ 2 + t + x * x * (n + 1) := by
  have := Nat.mul_le_mul_right x h2
  nlinarith

lemma pow_two_succ (m a : ℕ) : m ^ (2 * a + 1) = m ^ a * m ^ a * m := by
  rw [pow_succ, two_mul, pow_add]

lemma sq_le (b n : ℕ) : (∑ k ∈ Finset.Icc 1 n, k ^ (b + 1)) ^ 2 ≤ (∑ k ∈ Finset.Icc 1 n, k ^ (2 * (b + 1) + 1)) := by
  induction n with
  | zero => simp [S_zero]
  | succ n ih =>
    rw [S_succ, S_succ, pow_two_succ]
    have := step ((∑ k ∈ Finset.Icc 1 n, k ^ (b + 1))) 0 ((n + 1) ^ (b + 1)) n (two_S_le b n)
    omega

lemma sq_lt (b n : ℕ) (hb : 1 ≤ b) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k ^ (b + 1)) ^ 2 < (∑ k ∈ Finset.Icc 1 n, k ^ (2 * (b + 1) + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, S_succ, S_succ, S_succ, S_succ, S_zero, S_zero]
    have h4 : 4 ≤ 2 ^ (b + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [zero_add, one_pow]
    norm_num
    rw [pow_two_succ 2 (b + 1)]
    nlinarith
  | succ n hn ih =>
    rw [S_succ, S_succ, pow_two_succ]
    have := step ((∑ k ∈ Finset.Icc 1 n, k ^ (b + 1))) 0 ((n + 1) ^ (b + 1)) n (two_S_le b n)
    omega

lemma S_mono (n : ℕ) {t u : ℕ} (h : t ≤ u) : (∑ k ∈ Finset.Icc 1 n, k ^ t) ≤ (∑ k ∈ Finset.Icc 1 n, k ^ u) := by
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact Nat.pow_le_pow_right (by omega) h

lemma S_strict (n : ℕ) (hn : 2 ≤ n) {t u : ℕ} (h : t < u) : (∑ k ∈ Finset.Icc 1 n, k ^ t) < (∑ k ∈ Finset.Icc 1 n, k ^ u) := by
  apply Finset.sum_lt_sum
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact Nat.pow_le_pow_right (by omega) h.le
  · refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, hn⟩, ?_⟩
    exact Nat.pow_lt_pow_right (by norm_num) h

lemma two_S_one (n : ℕ) : 2 * (∑ k ∈ Finset.Icc 1 n, k ^ 1) = n * (n + 1) := by
  induction n with
  | zero => simp [S_zero]
  | succ n ih =>
    rw [S_succ]
    nlinarith

lemma nicomachus (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, k ^ 1) ^ 2 = (∑ k ∈ Finset.Icc 1 n, k ^ 3) := by
  induction n with
  | zero => simp [S_zero]
  | succ n ih =>
    rw [S_succ, S_succ, ← ih]
    have := two_S_one n
    nlinarith

theorem sq_case (a c n : ℕ) (ha : 0 < a) (hn : 2 ≤ n) (hc : 2 * a < c)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 2 = ∑ k ∈ Finset.Icc 1 n, k ^ c) : a = 1 ∧ c = 3 := by
  change (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 2 = (∑ k ∈ Finset.Icc 1 n, k ^ c) at h
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    refine ⟨rfl, ?_⟩
    rw [nicomachus] at h
    by_contra hne
    have := S_strict n hn (show 3 < c by omega)
    omega
  · exfalso
    have h1 := sq_lt b n hb hn
    have h2 := S_mono n (show 2 * (b + 1) + 1 ≤ c by omega)
    omega

lemma mul_step (A B C P Q n : ℕ) (h1 : 2 * B ≤ n * Q) (h2 : 2 * A ≤ n * P) :
    (A + P) * (B + Q) ≤ A * B + P * Q * (n + 1) := by
  have e1 := Nat.mul_le_mul_left P h1
  have e2 := Nat.mul_le_mul_left Q h2
  nlinarith

lemma S_mul_le (u a n : ℕ) (hu : 0 < u) (ha : 0 < a) : (∑ k ∈ Finset.Icc 1 n, k ^ u) * (∑ k ∈ Finset.Icc 1 n, k ^ a) ≤ (∑ k ∈ Finset.Icc 1 n, k ^ (u + a + 1)) := by
  obtain ⟨u, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ v, a = v + 1 := ⟨a - 1, by omega⟩
  induction n with
  | zero => simp [S_zero]
  | succ n ih =>
    rw [S_succ, S_succ, S_succ]
    have hst := mul_step ((∑ k ∈ Finset.Icc 1 n, k ^ (u + 1))) ((∑ k ∈ Finset.Icc 1 n, k ^ (a + 1))) 0 ((n + 1) ^ (u + 1)) ((n + 1) ^ (a + 1)) n
      (two_S_le a n) (two_S_le u n)
    have e : (n + 1) ^ (u + 1 + (a + 1) + 1) = (n + 1) ^ (u + 1) * (n + 1) ^ (a + 1) * (n + 1) := by
      rw [pow_succ, pow_add]
    rw [e]
    omega

lemma S_two (t : ℕ) : (∑ k ∈ Finset.Icc 1 2, k ^ t) = 1 + 2 ^ t := by
  rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, S_succ, S_succ, S_zero]
  norm_num

lemma S_mul_lt (u a n : ℕ) (hu : 2 ≤ u) (ha : 0 < a) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k ^ u) * (∑ k ∈ Finset.Icc 1 n, k ^ a) < (∑ k ∈ Finset.Icc 1 n, k ^ (u + a + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [S_two, S_two, S_two, pow_succ, pow_add]
    have hP : 4 ≤ 2 ^ u := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
    have hQ : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    nlinarith
  | succ n hn ih =>
    obtain ⟨u, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    obtain ⟨a, rfl⟩ : ∃ v, a = v + 1 := ⟨a - 1, by omega⟩
    rw [S_succ, S_succ, S_succ]
    have hst := mul_step ((∑ k ∈ Finset.Icc 1 n, k ^ (u + 1))) ((∑ k ∈ Finset.Icc 1 n, k ^ (a + 1))) 0 ((n + 1) ^ (u + 1)) ((n + 1) ^ (a + 1)) n
      (two_S_le a n) (two_S_le u n)
    have e : (n + 1) ^ (u + 1 + (a + 1) + 1) = (n + 1) ^ (u + 1) * (n + 1) ^ (a + 1) * (n + 1) := by
      rw [pow_succ, pow_add]
    rw [e]
    omega

lemma S_pow_le' (a n b : ℕ) (ha : 0 < a) : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ (b + 1) ≤ (∑ k ∈ Finset.Icc 1 n, k ^ (a * (b + 1) + b)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ]
    have h1 := Nat.mul_le_mul_right ((∑ k ∈ Finset.Icc 1 n, k ^ a)) ih
    have h2 := S_mul_le (a * (b + 1) + b) a n (by positivity) ha
    have e : a * (b + 1) + b + a + 1 = a * (b + 1 + 1) + (b + 1) := by ring
    rw [e] at h2
    exact h1.trans h2

lemma S_pow_le (a n b : ℕ) (ha : 0 < a) (hb : 1 ≤ b) : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≤ (∑ k ∈ Finset.Icc 1 n, k ^ (a * b + b - 1)) := by
  obtain ⟨b, rfl⟩ : ∃ v, b = v + 1 := ⟨b - 1, by omega⟩
  have e : a * (b + 1) + (b + 1) - 1 = a * (b + 1) + b := by
    rw [← add_assoc, Nat.add_sub_cancel]
  rw [e]
  exact S_pow_le' a n b ha

lemma S_pow_lt (a n b : ℕ) (ha : 0 < a) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ (b + 3) < (∑ k ∈ Finset.Icc 1 n, k ^ (a * (b + 3) + b + 2)) := by
  induction b with
  | zero =>
    rw [pow_succ]
    have h1 := Nat.mul_le_mul_right ((∑ k ∈ Finset.Icc 1 n, k ^ a)) (S_pow_le' a n 1 ha)
    have h2 := S_mul_lt (a * (1 + 1) + 1) a n (by nlinarith) ha hn
    have e : a * (1 + 1) + 1 + a + 1 = a * (0 + 3) + 0 + 2 := by ring
    rw [e] at h2
    exact lt_of_le_of_lt h1 h2
  | succ b ih =>
    rw [pow_succ]
    have h1 := Nat.mul_le_mul_right ((∑ k ∈ Finset.Icc 1 n, k ^ a)) ih.le
    have h2 := S_mul_lt (a * (b + 3) + b + 2) a n (by omega) ha hn
    have e : a * (b + 3) + b + 2 + a + 1 = a * (b + 1 + 3) + (b + 1) + 2 := by ring
    rw [e] at h2
    exact lt_of_le_of_lt h1 h2

theorem delta_bound (a b c n : ℕ) (ha : 0 < a) (hb : 3 ≤ b) (hn : 2 ≤ n)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = ∑ k ∈ Finset.Icc 1 n, k ^ c) : c + 2 ≤ a * b + b := by
  change (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = (∑ k ∈ Finset.Icc 1 n, k ^ c) at h
  obtain ⟨b, rfl⟩ : ∃ v, b = v + 3 := ⟨b - 3, by omega⟩
  have h1 := S_pow_lt a n b ha hn
  generalize a * (b + 3) = m at h1 ⊢
  by_contra hne
  have h2 := S_mono n (show m + b + 2 ≤ c by omega)
  omega

theorem cube_case (a c n : ℕ) (ha : 0 < a) (hn : 2 ≤ n)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 = ∑ k ∈ Finset.Icc 1 n, k ^ c) : c ≤ 3 * a + 1 := by
  have := delta_bound a 3 c n ha le_rfl hn h
  omega


lemma succ_pow_le (a n : ℕ) : (n + 1) ^ (a + 1) ≤ n ^ (a + 1) + (a + 1) * (n + 1) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hm : n ^ (a + 1) ≤ (n + 1) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
    have e1 : (n + 1) ^ (a + 1 + 1) = (n + 1) * (n + 1) ^ (a + 1) := by ring
    have e2 : n ^ (a + 1 + 1) = n * n ^ (a + 1) := by ring
    have e3 : (n + 1) ^ (a + 1) = (n + 1) * (n + 1) ^ a := by ring
    rw [e1, e2]
    nlinarith

lemma bernoulli_nat (t n : ℕ) : n ^ (t + 1) + (t + 1) * n ^ t ≤ (n + 1) ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e1 : (n + 1) ^ (t + 1 + 1) = (n + 1) * (n + 1) ^ (t + 1) := by ring
    have e2 : n ^ (t + 1 + 1) = n * n ^ (t + 1) := by ring
    have e3 : n ^ (t + 1) = n * n ^ t := by ring
    have h := Nat.mul_le_mul_left (n + 1) ih
    rw [e1, e2]
    rw [e3] at h ⊢
    nlinarith [h, Nat.zero_le (n ^ t)]

lemma S_lower (a n : ℕ) : n ^ (a + 1) ≤ (a + 1) * (∑ k ∈ Finset.Icc 1 n, k ^ a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ]
    have := succ_pow_le a n
    nlinarith

lemma S_upper (t n : ℕ) : (t + 1) * (∑ k ∈ Finset.Icc 1 n, k ^ t) ≤ n ^ (t + 1) + (t + 1) * n ^ t := by
  induction n with
  | zero => simp [S_zero]
  | succ n ih =>
    rw [S_succ]
    have := bernoulli_nat t n
    nlinarith

lemma sq_le_two_pow (a : ℕ) (ha : 3 ≤ a) : (a + 1) ^ 2 ≤ 2 ^ (a + 1) := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    have e : 2 ^ (a + 1 + 1) = 2 * 2 ^ (a + 1) := by ring
    rw [e]
    nlinarith

lemma small_a_key (a n : ℕ) (ha : 0 < a) (h : 2 ^ (a + 1) + 2 ≤ n) :
    (a + 1) ^ 3 * (n + (3 * a + 2)) < (3 * a + 2) * n ^ 2 := by
  have h1 : 3 * a + 2 ≤ n ∧ 2 * (a + 1) ^ 3 < (3 * a + 2) * n := by
    rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | h3
    · norm_num at h ⊢; omega
    · norm_num at h ⊢; omega
    · have hp := sq_le_two_pow a h3
      constructor
      · nlinarith
      · have e : (a + 1) ^ 3 = (a + 1) * (a + 1) ^ 2 := by ring
        rw [e]
        nlinarith
  obtain ⟨h1, h2⟩ := h1
  have e : (a + 1) ^ 3 * (n + (3 * a + 2)) ≤ (a + 1) ^ 3 * (2 * n) :=
    Nat.mul_le_mul_left _ (by omega)
  have e2 : (a + 1) ^ 3 * (2 * n) = (2 * (a + 1) ^ 3) * n := by ring
  have hn : 0 < n := by omega
  have e3 : (3 * a + 2) * n ^ 2 = ((3 * a + 2) * n) * n := by ring
  rw [e3]
  calc (a + 1) ^ 3 * (n + (3 * a + 2)) ≤ (2 * (a + 1) ^ 3) * n := e2 ▸ e
    _ < ((3 * a + 2) * n) * n := Nat.mul_lt_mul_of_pos_right h2 hn

theorem cube_small_a (a n : ℕ) (ha : 0 < a) (h : 2 ^ (a + 1) + 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1)) < (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by
  have hL := S_lower a n
  have hU := S_upper (3 * a + 1) n
  have hK := small_a_key a n ha h
  have hn : 0 < n := by have : 0 < 2 ^ (a + 1) := by positivity
                        omega
  have hL3 : n ^ (3 * a + 3) ≤ (a + 1) ^ 3 * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by
    have := Nat.pow_le_pow_left hL 3
    calc n ^ (3 * a + 3) = (n ^ (a + 1)) ^ 3 := by ring
      _ ≤ ((a + 1) * (∑ k ∈ Finset.Icc 1 n, k ^ a)) ^ 3 := this
      _ = (a + 1) ^ 3 * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by ring
  have hK' : (a + 1) ^ 3 * (n ^ (3 * a + 2) + (3 * a + 2) * n ^ (3 * a + 1))
      < (3 * a + 2) * n ^ (3 * a + 3) := by
    have hp : 0 < n ^ (3 * a + 1) := pow_pos hn _
    have := Nat.mul_lt_mul_of_pos_right hK hp
    calc (a + 1) ^ 3 * (n ^ (3 * a + 2) + (3 * a + 2) * n ^ (3 * a + 1))
        = (a + 1) ^ 3 * (n + (3 * a + 2)) * n ^ (3 * a + 1) := by ring
      _ < (3 * a + 2) * n ^ 2 * n ^ (3 * a + 1) := this
      _ = (3 * a + 2) * n ^ (3 * a + 3) := by ring
  have hU' : (3 * a + 2) * (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1)) ≤ n ^ (3 * a + 2) + (3 * a + 2) * n ^ (3 * a + 1) := by
    simpa [show 3 * a + 1 + 1 = 3 * a + 2 by ring] using hU
  have hfin : ((3 * a + 2) * (a + 1) ^ 3) * (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1))
      < ((3 * a + 2) * (a + 1) ^ 3) * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by
    calc ((3 * a + 2) * (a + 1) ^ 3) * (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1))
        = (a + 1) ^ 3 * ((3 * a + 2) * (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1))) := by ring
      _ ≤ (a + 1) ^ 3 * (n ^ (3 * a + 2) + (3 * a + 2) * n ^ (3 * a + 1)) :=
          Nat.mul_le_mul_left _ hU'
      _ < (3 * a + 2) * n ^ (3 * a + 3) := hK'
      _ ≤ (3 * a + 2) * ((a + 1) ^ 3 * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3) := Nat.mul_le_mul_left _ hL3
      _ = ((3 * a + 2) * (a + 1) ^ 3) * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by ring
  exact Nat.lt_of_mul_lt_mul_left hfin

/-- H4 of mo-144208.R1 in the case `n ≡ 0, 3 (mod 4)` follows. -/
theorem mod4_case
    (a b c n : ℕ) (ha : 0 < a) (hb : 2 ≤ b) (hc : a * b < c) (hn : 2 ≤ n)
    (hmod : n % 4 = 0 ∨ n % 4 = 3)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = ∑ k ∈ Finset.Icc 1 n, k ^ c) :
    (a, b, c) = (1, 2, 3) := by
  have heven : 2 ∣ n * (n + 1) / 2 := by
    rcases hmod with h0 | h3
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
      refine ⟨q * (4 * q + 1), ?_⟩
      rw [show 4 * q * (4 * q + 1) = 2 * (2 * (q * (4 * q + 1))) by ring]
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
      refine ⟨(4 * q + 3) * (q + 1), ?_⟩
      rw [show (4 * q + 3) * (4 * q + 3 + 1) = 2 * (2 * ((4 * q + 3) * (q + 1))) by ring]
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
  have hm : n * (n + 1) / 2 ≠ 0 := by
    have : 2 ≤ n * (n + 1) := by nlinarith
    omega
  set T := padicValNat 2 (n * (n + 1) / 2) with hT
  have hT1 : 1 ≤ T := one_le_padicValNat_of_dvd hm heven
  have d1 := pow_two_dvd_powersum a n T ha pow_padicValNat_dvd
  have d2 : 2 ^ (T * b) ∣ ∑ k ∈ Finset.Icc 1 n, k ^ c := by
    rw [← h, pow_mul]; exact pow_dvd_pow_of_dvd d1 b
  have d3 := not_pow_two_dvd_powersum c n T (by omega) (by omega) (pow_succ_padicValNat_not_dvd hm)
  have hlt : T * b < 2 * T + 1 := by
    by_contra hh
    exact d3 (dvd_trans (pow_dvd_pow 2 (Nat.le_of_not_lt hh)) d2)
  have hb2 : b = 2 := by
    by_contra hne
    have h3 : 3 ≤ b := by omega
    have := Nat.mul_le_mul_left T h3
    omega
  subst hb2
  obtain ⟨rfl, rfl⟩ := sq_case a c n ha hn (by omega) h
  rfl

/-- The case b = 3 for every n ≥ 5 outside the class 2 (mod 8). -/
theorem cube_solved (a c n : ℕ) (ha : 0 < a) (hc : a * 3 < c) (hn : 5 ≤ n) (hmod : n % 8 ≠ 2)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 = ∑ k ∈ Finset.Icc 1 n, k ^ c) : False := by
  have hc1 := cube_case a c n ha (by omega) h
  obtain rfl : c = 3 * a + 1 := by omega
  by_cases h1 : n % 4 = 1
  · exact cube_mod4_one a n ha hn h1 h
  by_cases h6 : n % 8 = 6
  · by_cases ha1 : a = 1
    · subst ha1
      have := cube_gt n (by omega)
      rw [h] at this
      exact lt_irrefl _ this
    · exact cube_mod8_six a n (by omega) h6 h
  · have h3 := mod4_case a 3 (3 * a + 1) n ha (by norm_num) (by omega) (by omega) (by omega) h
    have : (3 : ℕ) = 2 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h3
    omega

/-- The case b = 3, complete: every n ≥ 5. -/
theorem cube_all (a c n : ℕ) (ha : 0 < a) (hc : a * 3 < c) (hn : 5 ≤ n)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 = ∑ k ∈ Finset.Icc 1 n, k ^ c) : False := by
  by_cases h2 : n % 8 = 2
  · have hc1 := cube_case a c n ha (by omega) h
    obtain rfl : c = 3 * a + 1 := by omega
    obtain ⟨i, m, hm, hnm⟩ := decomp (n - 1) (by omega) (by omega)
    obtain rfl : n = 2 ^ (i + 2) * m + 2 := by omega
    by_cases hbig : i + 2 ≤ a
    · exact cube_two_mod8 a i m hm hbig (by omega) h
    · have hm1 : 1 ≤ m := hm.pos
      have h1 : 2 ^ (a + 1) ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (i + 2) ≤ 2 ^ (i + 2) * m := Nat.le_mul_of_pos_right _ hm1
      have := cube_small_a a (2 ^ (i + 2) * m + 2) ha (by omega)
      rw [h] at this
      exact lt_irrefl _ this
  · exact cube_solved a c n ha hc hn h2 h


lemma F1 (i t m : ℕ) (ht : 0 < t) : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ t) := by
  have hb : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m), (k : ℤ) ^ t) - m * (∑ k ∈ Finset.range (2 ^ (i + 3)), (k : ℤ) ^ t) :=
    (pow_dvd_pow 2 (by omega)).trans (block (i + 2) t m)
  have hE : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3)), (k : ℤ) ^ t) := E_dvd (i + 2) t
  have hN : (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 3) * m : ℕ) : ℤ) ^ t := by
    push_cast
    exact (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _).trans (dvd_pow_self _ (by omega))
  rw [P_succ]
  have := dvd_add (dvd_add hb (dvd_mul_of_dvd_right hE (m : ℤ))) hN
  exact dvd_of_eq _ _ _ this (by ring)

lemma F3 (i t m : ℕ) (ht : Odd t) (ht3 : 3 ≤ t) :
    (2 : ℤ) ^ (i + 4) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ t) := by
  have hb : (2 : ℤ) ^ (i + 4) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m), (k : ℤ) ^ t) - m * (∑ k ∈ Finset.range (2 ^ (i + 3)), (k : ℤ) ^ t) :=
    (pow_dvd_pow 2 (by omega)).trans (block (i + 2) t m)
  have hod : (2 : ℤ) ^ (i + 4) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3)), (k : ℤ) ^ t) - t * 2 ^ (2 * (i + 2)) :=
    (pow_dvd_pow 2 (by omega)).trans (Od (i + 2) t ht ht3)
  have h2 : (2 : ℤ) ^ (i + 4) ∣ (t : ℤ) * 2 ^ (2 * (i + 2)) :=
    dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _
  have hN : (2 : ℤ) ^ (i + 4) ∣ ((2 ^ (i + 3) * m : ℕ) : ℤ) ^ t := by
    push_cast
    have e : ((2 : ℤ) ^ (i + 3) * m) ^ t = 2 ^ (i + 4) * (2 ^ (i + 2) * m ^ 2 * ((2 : ℤ) ^ (i + 3) * m) ^ (t - 2)) := by
      rw [show t = (t - 2) + 2 by omega, pow_add]
      rw [show t - 2 + 2 - 2 = t - 2 by omega]; ring
    rw [e]; exact dvd_mul_right _ _
  rw [P_succ]
  have := dvd_add (dvd_add hb (dvd_mul_of_dvd_right (dvd_add hod h2) (m : ℤ))) hN
  exact dvd_of_eq _ _ _ this (by ring)

lemma stepA (i b : ℕ) (X B : ℤ) (hb : 4 ∣ b) (hX : (2 : ℤ) ^ (i + 2) ∣ X) :
    (2 : ℤ) ^ (i + 4) ∣ (B + X) ^ b - B ^ b := by
  have hs := sq_dvd_add_pow_sub_sub X B b
  obtain ⟨r, hr⟩ := hX
  obtain ⟨k, hk⟩ := hb
  have h1 : (2 : ℤ) ^ (i + 4) ∣ X ^ 2 := ⟨2 ^ i * r ^ 2, by rw [hr]; ring⟩
  have h2 : (2 : ℤ) ^ (i + 4) ∣ B ^ (b - 1) * X * b :=
    ⟨B ^ (b - 1) * r * k, by rw [hr, hk]; push_cast; ring⟩
  exact dvd_of_eq _ _ _ (dvd_add (h1.trans hs) h2) (by ring)

lemma alg_four (i a b c : ℕ) (m N X Y : ℤ) (hm : Odd m) (hN : N = 2 ^ (i + 3) * m)
    (hb : 4 ∣ b) (hc : a * b < c) (hX : (2 : ℤ) ^ (i + 2) ∣ X)
    (hY : (Even c ∧ (2 : ℤ) ^ (i + 3) ∣ Y - m * 2 ^ (i + 2)) ∨ (Odd c ∧ (2 : ℤ) ^ (i + 4) ∣ Y))
    (heq : (X + (N + 1) ^ a) ^ b = Y + (N + 1) ^ c) : False := by
  have hA := stepA i b X ((N + 1) ^ a) hb hX
  rw [add_comm ((N + 1) ^ a) X, heq, ← pow_mul] at hA
  obtain ⟨δ, rfl⟩ : ∃ δ, c = a * b + δ := ⟨c - a * b, by omega⟩
  have hU : N ∣ (N + 1) ^ (a * b) - 1 := by
    have := shift_dvd N 1 (a * b); rw [one_pow, add_comm] at this; exact this
  have hV : N ∣ (N + 1) ^ δ - 1 := by
    have := shift_dvd N 1 δ; rw [one_pow, add_comm] at this; exact this
  have e : Y + (N + 1) ^ (a * b) * (N + 1) ^ δ - (N + 1) ^ (a * b) =
      Y + (((N + 1) ^ (a * b) - 1) * ((N + 1) ^ δ - 1) + ((N + 1) ^ δ - 1)) := by ring
  replace hA : (2 : ℤ) ^ (i + 4) ∣ Y + (((N + 1) ^ (a * b) - 1) * ((N + 1) ^ δ - 1) + ((N + 1) ^ δ - 1)) :=
    dvd_of_eq _ _ _ hA (by rw [← e, pow_add])
  have hN3 : (2 : ℤ) ^ (i + 3) ∣ N := ⟨m, hN⟩
  rcases hY with ⟨_, hYE⟩ | ⟨hco, hYO⟩
  · have h1 : (2 : ℤ) ^ (i + 3) ∣ ((N + 1) ^ (a * b) - 1) * ((N + 1) ^ δ - 1) + ((N + 1) ^ δ - 1) :=
      dvd_add (dvd_mul_of_dvd_left (hN3.trans hU) _) (hN3.trans hV)
    have h2 : (2 : ℤ) ^ (i + 3) ∣ Y := by
      have := dvd_sub ((pow_dvd_pow 2 (by omega)).trans hA) h1
      simpa using this
    exact not_dvd_of (i + 2) Y m hm hYE h2
  · have hN2 : (2 : ℤ) ^ (i + 4) ∣ N ^ 2 := ⟨2 ^ (i + 2) * m ^ 2, by rw [hN]; ring⟩
    have h1 : (2 : ℤ) ^ (i + 4) ∣ ((N + 1) ^ δ - 1) := by
      have hp : (2 : ℤ) ^ (i + 4) ∣ ((N + 1) ^ (a * b) - 1) * ((N + 1) ^ δ - 1) :=
        hN2.trans (by rw [sq]; exact mul_dvd_mul hU hV)
      have := dvd_sub (dvd_sub hA hYO) hp
      simpa using this
    have hev : Even (a * b) :=
      (even_iff_two_dvd.mpr (dvd_trans (by norm_num) hb)).mul_left a
    have hδ : Odd δ := by
      obtain ⟨e1, he1⟩ := hev
      obtain ⟨d, hd⟩ := hco
      exact ⟨d - e1, by omega⟩
    have hs := sq_dvd_add_pow_sub_sub N 1 δ
    rw [one_pow, one_pow, add_comm 1 N] at hs
    have h3 : (2 : ℤ) ^ (i + 3 + 1) ∣ ((N + 1) ^ δ - 1) - ((δ : ℤ) * m) * 2 ^ (i + 3) :=
      dvd_of_eq _ _ _ (hN2.trans hs) (by rw [hN]; ring)
    have hu : Odd ((δ : ℤ) * m) := Odd.mul (by exact_mod_cast hδ) hm
    exact not_dvd_of (i + 3) _ _ hu h3 h1

theorem four_dvd_b (a b c i m : ℕ) (hm : Odd m) (ha : 0 < a) (hb : 4 ∣ b) (hb0 : 0 < b)
    (hc : a * b < c) :
    (∑ k ∈ Finset.Icc 1 (2 ^ (i + 3) * m + 1), k ^ a) ^ b
      ≠ ∑ k ∈ Finset.Icc 1 (2 ^ (i + 3) * m + 1), k ^ c := by
  intro h
  have hc0 : 0 < c := by
    have : 0 < a * b := Nat.mul_pos ha hb0
    omega
  have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
  simp only [Nat.cast_pow] at hZ
  rw [icc_eq_P _ _ ha, icc_eq_P _ _ hc0, P_succ a (2 ^ (i + 3) * m + 1),
    P_succ c (2 ^ (i + 3) * m + 1)] at hZ
  have hn : ((2 ^ (i + 3) * m + 1 : ℕ) : ℤ) = (2 : ℤ) ^ (i + 3) * m + 1 := by push_cast; ring
  rw [hn] at hZ
  have hmz : Odd (m : ℤ) := by exact_mod_cast hm
  have hY : (Even c ∧ (2 : ℤ) ^ (i + 3) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ c) - m * 2 ^ (i + 2)) ∨
      (Odd c ∧ (2 : ℤ) ^ (i + 4) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ c)) := by
    rcases Nat.even_or_odd c with hce | hco
    · exact Or.inl ⟨hce, YE (i + 1) c m hce (by omega)⟩
    · refine Or.inr ⟨hco, F3 i c m hco ?_⟩
      have h4 : 4 ≤ a * b := by
        obtain ⟨k, hk⟩ := hb
        have : 1 ≤ k := by omega
        nlinarith
      omega
  exact alg_four i a b c m _ _ _ hmz rfl hb hc (F1 i a m ha) hY hZ


lemma alg_gen (i a b c : ℕ) (m N X Y : ℤ) (hm : Odd m) (hN : N = 2 ^ (i + 3) * m)
    (hab : Even (a * b)) (hc : a * b < c)
    (hA : (2 : ℤ) ^ (i + 4) ∣ (X + (N + 1) ^ a) ^ b - ((N + 1) ^ a) ^ b)
    (hY : (Even c ∧ (2 : ℤ) ^ (i + 3) ∣ Y - m * 2 ^ (i + 2)) ∨ (Odd c ∧ (2 : ℤ) ^ (i + 4) ∣ Y))
    (heq : (X + (N + 1) ^ a) ^ b = Y + (N + 1) ^ c) : False := by
  rw [heq, ← pow_mul] at hA
  obtain ⟨δ, rfl⟩ : ∃ δ, c = a * b + δ := ⟨c - a * b, by omega⟩
  have hU : N ∣ (N + 1) ^ (a * b) - 1 := by
    have := shift_dvd N 1 (a * b); rw [one_pow, add_comm] at this; exact this
  have hV : N ∣ (N + 1) ^ δ - 1 := by
    have := shift_dvd N 1 δ; rw [one_pow, add_comm] at this; exact this
  have e : Y + (N + 1) ^ (a * b) * (N + 1) ^ δ - (N + 1) ^ (a * b) =
      Y + (((N + 1) ^ (a * b) - 1) * ((N + 1) ^ δ - 1) + ((N + 1) ^ δ - 1)) := by ring
  replace hA : (2 : ℤ) ^ (i + 4) ∣ Y + (((N + 1) ^ (a * b) - 1) * ((N + 1) ^ δ - 1) + ((N + 1) ^ δ - 1)) :=
    dvd_of_eq _ _ _ hA (by rw [← e, pow_add])
  have hN3 : (2 : ℤ) ^ (i + 3) ∣ N := ⟨m, hN⟩
  rcases hY with ⟨_, hYE⟩ | ⟨hco, hYO⟩
  · have h1 : (2 : ℤ) ^ (i + 3) ∣ ((N + 1) ^ (a * b) - 1) * ((N + 1) ^ δ - 1) + ((N + 1) ^ δ - 1) :=
      dvd_add (dvd_mul_of_dvd_left (hN3.trans hU) _) (hN3.trans hV)
    have h2 : (2 : ℤ) ^ (i + 3) ∣ Y := by
      have := dvd_sub ((pow_dvd_pow 2 (by omega)).trans hA) h1
      simpa using this
    exact not_dvd_of (i + 2) Y m hm hYE h2
  · have hN2 : (2 : ℤ) ^ (i + 4) ∣ N ^ 2 := ⟨2 ^ (i + 2) * m ^ 2, by rw [hN]; ring⟩
    have h1 : (2 : ℤ) ^ (i + 4) ∣ ((N + 1) ^ δ - 1) := by
      have hp : (2 : ℤ) ^ (i + 4) ∣ ((N + 1) ^ (a * b) - 1) * ((N + 1) ^ δ - 1) :=
        hN2.trans (by rw [sq]; exact mul_dvd_mul hU hV)
      have := dvd_sub (dvd_sub hA hYO) hp
      simpa using this
    have hδ : Odd δ := by
      obtain ⟨e1, he1⟩ := hab
      obtain ⟨d, hd⟩ := hco
      exact ⟨d - e1, by omega⟩
    have hs := sq_dvd_add_pow_sub_sub N 1 δ
    rw [one_pow, one_pow, add_comm 1 N] at hs
    have h3 : (2 : ℤ) ^ (i + 3 + 1) ∣ ((N + 1) ^ δ - 1) - ((δ : ℤ) * m) * 2 ^ (i + 3) :=
      dvd_of_eq _ _ _ (hN2.trans hs) (by rw [hN]; ring)
    have hu : Odd ((δ : ℤ) * m) := Odd.mul (by exact_mod_cast hδ) hm
    exact not_dvd_of (i + 3) _ _ hu h3 h1

theorem even_b_odd_a (a b c i m : ℕ) (hm : Odd m) (hao : Odd a) (ha3 : 3 ≤ a) (hb : Even b)
    (hb0 : 0 < b) (hc : a * b < c) :
    (∑ k ∈ Finset.Icc 1 (2 ^ (i + 3) * m + 1), k ^ a) ^ b
      ≠ ∑ k ∈ Finset.Icc 1 (2 ^ (i + 3) * m + 1), k ^ c := by
  intro h
  have ha : 0 < a := by omega
  have h6 : 6 ≤ a * b := by
    obtain ⟨k, hk⟩ := hb
    have : 1 ≤ k := by omega
    nlinarith
  have hc0 : 0 < c := by omega
  have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
  simp only [Nat.cast_pow] at hZ
  rw [icc_eq_P _ _ ha, icc_eq_P _ _ hc0, P_succ a (2 ^ (i + 3) * m + 1),
    P_succ c (2 ^ (i + 3) * m + 1)] at hZ
  have hn : ((2 ^ (i + 3) * m + 1 : ℕ) : ℤ) = (2 : ℤ) ^ (i + 3) * m + 1 := by push_cast; ring
  rw [hn] at hZ
  have hmz : Odd (m : ℤ) := by exact_mod_cast hm
  have hY : (Even c ∧ (2 : ℤ) ^ (i + 3) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ c) - m * 2 ^ (i + 2)) ∨
      (Odd c ∧ (2 : ℤ) ^ (i + 4) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ c)) := by
    rcases Nat.even_or_odd c with hce | hco
    · exact Or.inl ⟨hce, YE (i + 1) c m hce (by omega)⟩
    · exact Or.inr ⟨hco, F3 i c m hco (by omega)⟩
  have hX := F3 i a m hao ha3
  have hA : (2 : ℤ) ^ (i + 4) ∣ ((∑ k ∈ Finset.range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ a) + ((2 : ℤ) ^ (i + 3) * m + 1) ^ a) ^ b
      - (((2 : ℤ) ^ (i + 3) * m + 1) ^ a) ^ b := by
    refine hX.trans ?_
    have := sub_dvd_pow_sub_pow ((∑ k ∈ Finset.range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ a) + ((2 : ℤ) ^ (i + 3) * m + 1) ^ a)
      (((2 : ℤ) ^ (i + 3) * m + 1) ^ a) b
    simpa using this
  exact alg_gen i a b c m _ _ _ hmz rfl (hb.mul_left a) hc hA hY hZ


lemma decomp8 (n : ℕ) (hn : 5 ≤ n) (hmod : n % 8 = 1) :
    ∃ i m : ℕ, Odd m ∧ n = 2 ^ (i + 3) * m + 1 := by
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (n := n - 1) (by omega)
  obtain ⟨t, rfl⟩ := hm
  obtain _ | _ | _ | i := k
  · norm_num at hkm; omega
  · norm_num at hkm; omega
  · norm_num at hkm; omega
  · rw [show i + 1 + 1 + 1 = i + 3 from rfl] at hkm
    exact ⟨i, 2 * t + 1, ⟨t, rfl⟩, by omega⟩

/-- The class n ≡ 1 (mod 8) outside the proved classes 4 | b and (b even, a odd ≥ 3). -/
def H1 : Prop := ∀ a b c n : ℕ, 0 < a → 4 ≤ b → ¬ 4 ∣ b → (Even b → a = 1 ∨ Even a) → a * b < c → c + 2 ≤ a * b + b → n % 8 = 1 → 5 ≤ n → (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

/-- The class n ≡ 5 (mod 8), b ≥ 4. -/
def H2 : Prop := ∀ a b c n : ℕ, 0 < a → 4 ≤ b → a * b < c → c + 2 ≤ a * b + b → n % 8 = 5 → (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

/-- The class n ≡ 2 (mod 4), b ≥ 4. -/
def H3 : Prop := ∀ a b c n : ℕ, 0 < a → 4 ≤ b → a * b < c → c + 2 ≤ a * b + b → n % 4 = 2 → 5 ≤ n → (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

theorem main : H1 → H2 → H3 → OMA.R_mo_144208_R1.H4 := by
  intro h1 h2 h3 a b c n ha hb hc hn h
  rcases (show b = 2 ∨ b = 3 ∨ 4 ≤ b by omega) with rfl | rfl | hb4
  · obtain ⟨rfl, rfl⟩ := sq_case a c n ha (by omega) (by omega) h
    rfl
  · exact (cube_all a c n ha hc hn h).elim
  have hd := delta_bound a b c n ha (by omega) (by omega) h
  rcases (show n % 4 = 0 ∨ n % 4 = 3 ∨ n % 4 = 2 ∨ n % 8 = 5 ∨ n % 8 = 1 by omega)
    with h0 | h0 | h0 | h0 | h0
  · exact mod4_case a b c n ha hb hc (by omega) (Or.inl h0) h
  · exact mod4_case a b c n ha hb hc (by omega) (Or.inr h0) h
  · exact (h3 a b c n ha hb4 hc hd h0 hn h).elim
  · exact (h2 a b c n ha hb4 hc hd h0 h).elim
  exfalso
  have hside := h1 a b c n ha hb4
  obtain ⟨i, m, hm, rfl⟩ := decomp8 n hn h0
  by_cases h4b : 4 ∣ b
  · exact four_dvd_b a b c i m hm ha h4b (by omega) hc h
  by_cases hx : Even b ∧ Odd a ∧ 3 ≤ a
  · exact even_b_odd_a a b c i m hm hx.2.1 hx.2.2 hx.1 (by omega) hc h
  refine hside h4b ?_ hc hd h0 hn h
  intro hbe
  rcases Nat.even_or_odd a with hae | hao
  · exact Or.inr hae
  · left
    obtain ⟨r, hr⟩ := hao
    by_contra hne
    exact hx ⟨hbe, ⟨r, hr⟩, by omega⟩

end OMA.R_mo_144208_R1_H4_R1
