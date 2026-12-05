import OMAStatements.S_oeis_a117972
import Mathlib

open OMA.S_oeis_a117972
open PowerSeries

theorem oddsum (j : ℕ) :
    (∑ a ∈ Finset.range (2 * j + 1), if Even a then ((2 * j + 2).choose (a + 1) : ℚ) else 0) =
      2 ^ (2 * j + 1) := by
  have htot := Nat.sum_range_choose (2 * j + 2)
  have halt := Int.alternating_sum_range_choose_of_ne (n := 2 * j + 2) (by omega)
  have h1 : (∑ i ∈ Finset.range (2 * j + 2 + 1), ((2 * j + 2).choose i : ℚ)) = 2 ^ (2 * j + 2) := by
    exact_mod_cast htot
  have h2 : (∑ i ∈ Finset.range (2 * j + 2 + 1), (-1 : ℚ) ^ i * ((2 * j + 2).choose i : ℚ)) = 0 := by
    exact_mod_cast halt
  have h3 : (∑ i ∈ Finset.range (2 * j + 2 + 1),
      (if Even i then 0 else ((2 * j + 2).choose i : ℚ))) = 2 ^ (2 * j + 1) := by
    have : ∀ i ∈ Finset.range (2 * j + 2 + 1), (if Even i then (0 : ℚ) else ((2 * j + 2).choose i : ℚ)) =
        (((2 * j + 2).choose i : ℚ) - (-1 : ℚ) ^ i * ((2 * j + 2).choose i : ℚ)) / 2 := by
      intro i _
      split_ifs with h
      · rw [h.neg_one_pow]; ring
      · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_div, Finset.sum_sub_distrib, h1, h2]
    ring
  rw [Finset.sum_range_succ', Finset.sum_range_succ] at h3
  simp only [show Even (2 * j + 2) from ⟨j + 1, by ring⟩, if_true, Even.zero, if_true, add_zero] at h3
  rw [← h3]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : Even a
  · rw [if_pos h, if_neg (by rw [Nat.even_add_one]; exact not_not.2 h)]
  · rw [if_neg h, if_pos (by rw [Nat.even_add_one]; exact h)]

theorem key (j : ℕ) : coeff (2 * j) (sinOverX ^ 2) =
    (-1) ^ j * 2 ^ (2 * j + 1) / ((2 * j + 2).factorial : ℚ) := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ a ∈ Finset.range (2 * j + 1),
      coeff (a, 2 * j - a).1 sinOverX * coeff (a, 2 * j - a).2 sinOverX =
        (-1) ^ j / ((2 * j + 2).factorial : ℚ) *
          (if Even a then ((2 * j + 2).choose (a + 1) : ℚ) else 0) := by
    intro a ha
    rw [Finset.mem_range] at ha
    simp only [sinOverX, coeff_mk, sin, Algebra.algebraMap_self, RingHom.id_apply]
    by_cases h : Even a
    · obtain ⟨b, rfl⟩ := h
      have e1 : ¬ Even (b + b + 1) := by rw [Nat.even_add_one]; exact not_not.2 ⟨b, rfl⟩
      have e2 : ¬ Even (2 * j - (b + b) + 1) := by
        rw [Nat.even_add_one, not_not]; exact ⟨j - b, by omega⟩
      rw [if_neg e1, if_neg e2, if_pos ⟨b, rfl⟩, show (b + b + 1) / 2 = b by omega,
        show (2 * j - (b + b) + 1) / 2 = j - b by omega]
      rw [Nat.cast_choose ℚ (by omega : b + b + 1 ≤ 2 * j + 2),
        show 2 * j + 2 - (b + b + 1) = 2 * j - (b + b) + 1 by omega]
      have hpow : ((-1 : ℚ) ^ b) * (-1) ^ (j - b) = (-1) ^ j := by
        rw [← pow_add, show b + (j - b) = j by omega]
      rw [← hpow]
      field_simp <;> ring
    · have e1 : Even (a + 1) := by rw [Nat.even_add_one]; exact h
      rw [if_pos e1, if_neg h]
      simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, oddsum]
  ring

theorem coeffM (n : ℕ) (hn : 2 ≤ n) : coeff (2 * n - 2) M =
    -((-1) ^ (n - 1) * 2 ^ (2 * n - 1) / ((2 * n).factorial : ℚ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (j + 1) - 2 = 2 * j by omega, M, map_sub, key, coeff_one,
    if_neg (by omega), show j + 1 - 1 = j by omega, show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
    show 2 * (j + 1) = 2 * j + 2 by omega]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a117972.main := by
  intro n hn
  set N := 2 * n with hN
  have hN0 : N ≠ 0 := by omega
  obtain ⟨k, o, ho, hfac⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_ne_zero N)
  have hk : k < N := by
    have hv := padicValNat_factorial_lt_of_ne_zero 2 hN0
    have : padicValNat 2 N.factorial = k := by
      rw [hfac, padicValNat.mul (by positivity) (by rintro rfl; simp at ho),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by
          intro h; exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 h)), add_zero]
    omega
  have hop : 0 < o := ho.pos
  have hcop : ∀ e : ℕ, Nat.Coprime (2 ^ e) o := fun e =>
    Nat.Coprime.pow_left _ ((Nat.coprime_two_left).2 ho)
  -- denominator side
  have hq : coeff (2 * n - 2) M = (-1) ^ n * ((2 ^ (N - 1 - k) : ℕ) : ℤ) / ((o : ℕ) : ℤ) := by
    rw [coeffM n hn, ← hN, hfac]
    push_cast
    have : (2 : ℚ) ^ (N - 1) = 2 ^ (N - 1 - k) * 2 ^ k := by
      rw [← pow_add, show N - 1 - k + k = N - 1 by omega]
    rw [this]
    have ho' : (o : ℚ) ≠ 0 := by positivity
    rw [show (-1 : ℚ) ^ n = (-1) ^ (n - 1) * (-1) by
      rw [← pow_succ, show n - 1 + 1 = n by omega]]
    field_simp
  have hden : (coeff (2 * n - 2) M).den = o := by
    rw [hq]
    have := Rat.den_div_eq_of_coprime (a := (-1) ^ n * ((2 ^ (N - 1 - k) : ℕ) : ℤ)) (b := (o : ℤ))
      (by exact_mod_cast hop) (by
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
          Int.natAbs_natCast, Int.natAbs_natCast]
        exact hcop _)
    push_cast at this ⊢
    exact_mod_cast this
  have hf : f n = (-1) ^ n * ((o : ℕ) : ℤ) / (((2 ^ (N + 1 - k) : ℕ) : ℤ)) := by
    unfold f
    rw [← hN, hfac]
    push_cast
    have : (2 : ℚ) ^ (N + 1) = 2 ^ (N + 1 - k) * 2 ^ k := by
      rw [← pow_add, show N + 1 - k + k = N + 1 by omega]
    rw [show 2 * n + 1 = N + 1 by omega, this]
    field_simp
  have hnum : a n = (-1) ^ n * (o : ℤ) := by
    unfold a
    rw [hf]
    have := Rat.num_div_eq_of_coprime (a := (-1) ^ n * ((o : ℕ) : ℤ)) (b := ((2 ^ (N + 1 - k) : ℕ) : ℤ))
      (by exact_mod_cast (show 0 < 2 ^ (N + 1 - k) by positivity)) (by
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
          Int.natAbs_natCast, Int.natAbs_natCast]
        exact (hcop _).symm)
    push_cast at this ⊢
    exact this
  rw [hden, hnum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
