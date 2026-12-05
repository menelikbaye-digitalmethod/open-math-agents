import OMAStatements.S_oeis_a193918
import Mathlib

/-!
# Proof of OEIS A193918: Kimberling's Fibonacci Factorization of Row Polynomials

For every even positive `n : ℕ`, we prove:
`r (n + 1) = (C (Nat.fib (n + 1) : ℤ) + X * C (Nat.fib (n + 2) : ℤ)) * ∑ i ∈ Finset.range (n / 2 + 1), C (Nat.fib (2 * i + 2) : ℤ) * X ^ (2 * i)`
by equating coefficients of `X ^ s` on both sides (`0 ≤ s ≤ n + 1` and `0` beyond `n + 1`) and
evaluating the convolution `∑_{k=0}^{min n s} F(n - k + 1) * F(s - k + 1)` via Lucas numbers
telescoping (plus the even-count tail identity at `s = n + 1`).
-/

namespace OeisA193918Proof

open OMA.S_oeis_a193918 Polynomial Finset

private def luc : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => luc (n + 1) + luc n

private lemma luc_zero : luc 0 = 2 := rfl
private lemma luc_one : luc 1 = 1 := rfl
private lemma luc_succ_succ (n : ℕ) : luc (n + 2) = luc (n + 1) + luc n := rfl

private lemma five_fib_eq_luc_add (a : ℕ) (ha : 1 ≤ a) :
    5 * (Nat.fib a : ℤ) = luc (a + 1) + luc (a - 1) := by
  induction a using Nat.twoStepInduction with
  | zero => omega
  | one => simp [luc_zero, luc_one, luc_succ_succ]
  | more a ih1 ih2 =>
    by_cases ha0 : a = 0
    · subst ha0; simp [luc_zero, luc_one, luc_succ_succ]
    · have ih1' := ih1 (by omega)
      have ih2' := ih2 (by omega)
      rw [Nat.fib_add_two]
      have ha1 : a + 1 - 1 = a := by omega
      have ha2 : a + 2 - 1 = a + 1 := by omega
      rw [ha1] at ih2'
      rw [ha2]
      have hl1 : luc (a + 2 + 1) = luc (a + 2) + luc (a + 1) := luc_succ_succ (a + 1)
      have hl2 : luc (a + 1 + 1) = luc (a + 1) + luc a := luc_succ_succ a
      have hl3 : luc (a + 1) = luc a + luc (a - 1) := by
        have h := luc_succ_succ (a - 1)
        rwa [show a - 1 + 1 = a by omega, show a - 1 + 2 = a + 1 by omega] at h
      push_cast
      linarith

private lemma five_fib_mul_fib (a b : ℕ) (hba : b ≤ a) :
    5 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) =
      luc (a + b) - (-1 : ℤ) ^ b * luc (a - b) := by
  induction b using Nat.twoStepInduction generalizing a with
  | zero => simp
  | one =>
    simpa [pow_one, Nat.fib_one, mul_one, sub_neg_eq_add] using five_fib_eq_luc_add a hba
  | more b ih1 ih2 =>
    have ih1' := ih1 a (by omega)
    have ih2' := ih2 a (by omega)
    rw [Nat.fib_add_two]
    have hadd : a + (b + 2) = (a + b) + 2 := by omega
    have hadd1 : a + (b + 1) = a + b + 1 := by omega
    have hsub : a - b = (a - (b + 2)) + 2 := by omega
    have hsub1 : a - (b + 1) = (a - (b + 2)) + 1 := by omega
    rw [hadd, luc_succ_succ (a + b)]
    rw [hadd1] at ih2'
    rw [hsub, luc_succ_succ (a - (b + 2)), ← hsub1] at ih1'
    have hpow2 : (-1 : ℤ) ^ (b + 2) = (-1 : ℤ) ^ b := by rw [pow_add]; norm_num
    have hpow1 : (-1 : ℤ) ^ (b + 1) = -((-1 : ℤ) ^ b) := by rw [pow_succ]; ring
    rw [hpow2]
    rw [hpow1] at ih2'
    push_cast
    linear_combination ih1' + ih2'

private lemma sum_luc_step (d s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), luc (d + 2 * (j + 1)) =
      luc (d + 2 * s + 3) - luc (d + 1) := by
  induction s with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, mul_zero, add_zero, mul_one]
    have h := luc_succ_succ (d + 1)
    rw [show d + 1 + 1 = d + 2 by omega, show d + 1 + 2 = d + 3 by omega] at h
    linarith
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    have h := luc_succ_succ (d + 2 * s + 3)
    rw [show d + 2 * s + 3 + 1 = d + 2 * (s + 1 + 1) by omega,
        show d + 2 * s + 3 + 2 = d + 2 * (s + 1) + 3 by omega] at h
    linarith

private lemma sum_neg_one_pow_succ (s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), (-1 : ℤ) ^ (j + 1) = if Even s then -1 else 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd s with hs | hs
    · have hne : ¬ Even (s + 1) := by rcases hs with ⟨k, rfl⟩; exact Nat.not_even_iff_odd.mpr ⟨k, by omega⟩
      rcases hs with ⟨k, rfl⟩
      rw [if_pos ⟨k, rfl⟩, if_neg hne, show k + k + 1 + 1 = 2 * (k + 1) by omega,
        (even_two_mul (k + 1)).neg_one_pow]
      ring
    · have hev : Even (s + 1) := by rcases hs with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
      have hne : ¬ Even s := Nat.not_even_iff_odd.mpr hs
      rcases hs with ⟨k, rfl⟩
      rw [if_neg hne, if_pos hev, show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega,
        (Nat.odd_iff.mpr (by omega) : Odd (2 * (k + 1) + 1)).neg_one_pow]
      ring

private lemma sum_fib_conv_le {n s : ℕ} (hsn : s ≤ n) :
    (∑ k ∈ Finset.range (s + 1), (Nat.fib (n - k + 1) : ℤ) * (Nat.fib (s - k + 1) : ℤ)) =
      if Even s then (Nat.fib (n + 1) : ℤ) * (Nat.fib (s + 2) : ℤ)
      else (Nat.fib (n + 2) : ℤ) * (Nat.fib (s + 1) : ℤ) := by
  have h5 : (5 : ℤ) * ∑ k ∈ Finset.range (s + 1),
        (Nat.fib (n - k + 1) : ℤ) * (Nat.fib (s - k + 1) : ℤ) =
      5 * (if Even s then (Nat.fib (n + 1) : ℤ) * (Nat.fib (s + 2) : ℤ)
        else (Nat.fib (n + 2) : ℤ) * (Nat.fib (s + 1) : ℤ)) := by
    rw [Finset.mul_sum]
    set d := n - s
    have hflip : ∑ k ∈ Finset.range (s + 1),
          5 * ((Nat.fib (n - k + 1) : ℤ) * (Nat.fib (s - k + 1) : ℤ)) =
        ∑ j ∈ Finset.range (s + 1),
          5 * (Nat.fib (d + (j + 1)) : ℤ) * (Nat.fib (j + 1) : ℤ) := by
      refine Finset.sum_bij (fun k _ => s - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro j hj; rw [Finset.mem_range] at hj; exact ⟨s - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [show d + (s - k + 1) = n - k + 1 by simp only [d]; omega]
        ring
    rw [hflip]
    have hterm : ∀ j ∈ Finset.range (s + 1),
        5 * (Nat.fib (d + (j + 1)) : ℤ) * (Nat.fib (j + 1) : ℤ) =
          luc (d + 2 * (j + 1)) - luc d * (-1 : ℤ) ^ (j + 1) := by
      intro j _
      have h := five_fib_mul_fib (d + (j + 1)) (j + 1) (by omega)
      rw [show d + (j + 1) + (j + 1) = d + 2 * (j + 1) by omega,
          show d + (j + 1) - (j + 1) = d by omega] at h
      rw [h]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_luc_step, sum_neg_one_pow_succ]
    rcases Nat.even_or_odd s with hs | hs
    · rw [if_pos hs, if_pos hs]
      by_cases hd : d = 0
      · have hsn' : s = n := by omega
        subst hsn'
        have hrhs := five_fib_mul_fib (s + 2) (s + 1) (by omega)
        have hodd : Odd (s + 1) := by rcases hs with ⟨k, rfl⟩; exact ⟨k, by omega⟩
        rw [show s + 2 + (s + 1) = 2 * s + 3 by omega, show s + 2 - (s + 1) = 1 by omega,
            hodd.neg_one_pow, luc_one] at hrhs
        rw [hd, zero_add, luc_one, luc_zero]
        linarith
      · have hrhs := five_fib_mul_fib (n + 1) (s + 2) (by omega)
        have hev : Even (s + 2) := Even.add hs ⟨1, rfl⟩
        rw [show n + 1 + (s + 2) = d + 2 * s + 3 by simp only [d]; omega,
            show n + 1 - (s + 2) = d - 1 by simp only [d]; omega,
            hev.neg_one_pow, one_mul] at hrhs
        have hl := luc_succ_succ (d - 1)
        rw [show d - 1 + 1 = d by omega, show d - 1 + 2 = d + 1 by omega] at hl
        linarith
    · have hne : ¬ Even s := Nat.not_even_iff_odd.mpr hs
      rw [if_neg hne, if_neg hne, mul_zero, sub_zero]
      have hrhs := five_fib_mul_fib (n + 2) (s + 1) (by omega)
      have hev : Even (s + 1) := by rcases hs with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
      rw [show n + 2 + (s + 1) = d + 2 * s + 3 by simp only [d]; omega,
          show n + 2 - (s + 1) = d + 1 by simp only [d]; omega,
          hev.neg_one_pow, one_mul] at hrhs
      linarith
  exact mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0) h5

private lemma sum_fib_top (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), Nat.fib (k + 1) * Nat.fib (k + 2) =
      Nat.fib (2 * m + 2) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := Nat.fib_add_two
    have h2 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := Nat.fib_add_two
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, show 2 * m + 1 + 2 = 2 * m + 3 by omega,
        show 2 * (m + 1) + 2 = 2 * m + 4 by omega, h2, h1]
    ring

private lemma coeff_r_eq {n s : ℕ} (hs : s ≤ n + 1) :
    (r (n + 1)).coeff s =
      ∑ k ∈ Finset.range (min n s + 1),
        (Nat.fib (n - k + 1) : ℤ) * (Nat.fib (s - k + 1) : ℤ) := by
  rw [r, Polynomial.finsetSum_coeff]
  have ht_mem : n + 1 - s ∈ Finset.range (n + 2) := by rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single (n + 1 - s)]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos (by omega)]
    simp only [Nat.add_sub_cancel, g, Nat.cast_sum, Nat.cast_mul]
    have hcut : Finset.range (min n s + 1) ⊆ Finset.range (n + 1) := by
      intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    rw [← Finset.sum_subset hcut]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [p1, if_pos (by omega), p1, if_pos (by omega),
          show n + 1 - k - (n + 1 - s) + 1 = s - k + 1 by omega]
    · intro k hk hnot
      rw [Finset.mem_range] at hk hnot
      rw [p1, if_pos (by omega), p1, if_neg (by omega)]
      simp
  · intro t ht hne
    rw [Finset.mem_range] at ht
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  · intro hnot; exact absurd ht_mem hnot

private lemma coeff_r_gt {n s : ℕ} (hs : n + 1 < s) : (r (n + 1)).coeff s = 0 := by
  rw [r, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

private lemma coeff_rhs_eq {n s : ℕ} (hn : Even n) :
    ((C (Nat.fib (n + 1) : ℤ) + X * C (Nat.fib (n + 2) : ℤ)) *
      ∑ i ∈ Finset.range (n / 2 + 1), C (Nat.fib (2 * i + 2) : ℤ) * X ^ (2 * i)).coeff s =
      if s ≤ n + 1 then
        if Even s then (Nat.fib (n + 1) : ℤ) * (Nat.fib (s + 2) : ℤ)
        else (Nat.fib (n + 2) : ℤ) * (Nat.fib (s + 1) : ℤ)
      else 0 := by
  set Q : Polynomial ℤ := ∑ i ∈ Finset.range (n / 2 + 1), C (Nat.fib (2 * i + 2) : ℤ) * X ^ (2 * i)
  have hQ_coeff : ∀ j : ℕ, Q.coeff j =
      if j ≤ n ∧ Even j then (Nat.fib (j + 2) : ℤ) else 0 := by
    intro j
    rw [show Q = ∑ i ∈ Finset.range (n / 2 + 1), C (Nat.fib (2 * i + 2) : ℤ) * X ^ (2 * i) from rfl,
        Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rcases Nat.even_or_odd j with hj | hj
    · rcases hj with ⟨i, rfl⟩
      by_cases hi : i + i ≤ n
      · have himem : i ∈ Finset.range (n / 2 + 1) := by
          rw [Finset.mem_range]; rcases hn with ⟨m, rfl⟩; omega
        rw [Finset.sum_eq_single i]
        · rw [if_pos (by omega), if_pos ⟨hi, ⟨i, rfl⟩⟩, show 2 * i + 2 = i + i + 2 by omega]
        · intro k _ hne; rw [if_neg (by omega)]
        · intro hnot; exact absurd himem hnot
      · rw [if_neg (by intro h; exact hi h.1)]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rcases hn with ⟨m, rfl⟩
        rw [if_neg (by omega)]
    · rw [if_neg (by intro h; exact Nat.not_even_iff_odd.mpr hj h.2)]
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases hj with ⟨t, rfl⟩
      rw [if_neg (by omega)]
  have hadd : (C (Nat.fib (n + 1) : ℤ) + X * C (Nat.fib (n + 2) : ℤ)) * Q =
      C (Nat.fib (n + 1) : ℤ) * Q + X * (C (Nat.fib (n + 2) : ℤ) * Q) := by ring
  rw [hadd, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  rcases Nat.even_or_odd s with hs | hs
  · cases s with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, hQ_coeff 0, if_pos ⟨Nat.zero_le n, Even.zero⟩,
          if_pos (by omega), if_pos Even.zero]
      simp
    | succ s =>
      have hne_s : ¬ Even s := by
        rcases hs with ⟨k, hk⟩
        exact Nat.not_even_iff_odd.mpr ⟨k - 1, by omega⟩
      have hqs0 : Q.coeff s = 0 := by rw [hQ_coeff]; simp [hne_s]
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, hqs0, mul_zero, add_zero, hQ_coeff (s + 1)]
      by_cases hsn : s + 1 ≤ n
      · rw [if_pos ⟨hsn, hs⟩, if_pos (by omega), if_pos hs]
      · have hngt : ¬ s + 1 ≤ n + 1 := by
          rcases hs with ⟨k, hk⟩
          rcases hn with ⟨m, rfl⟩
          omega
        rw [if_neg (by intro h; exact hsn h.1), mul_zero, if_neg hngt]
  · have hne : ¬ Even s := Nat.not_even_iff_odd.mpr hs
    cases s with
    | zero => exact absurd Even.zero hne
    | succ s =>
      have hes : Even s := by rcases hs with ⟨k, hk⟩; exact ⟨k, by omega⟩
      have hqs1 : Q.coeff (s + 1) = 0 := by rw [hQ_coeff]; simp [hne]
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, hqs1, mul_zero, zero_add, hQ_coeff s]
      by_cases hsn : s + 1 ≤ n + 1
      · rw [if_pos ⟨by omega, hes⟩, if_pos hsn, if_neg hne]
      · rw [if_neg (by intro h; exact hsn (by omega)), mul_zero, if_neg hsn]

end OeisA193918Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a193918.main := by
  intro n hn hn0
  ext s
  by_cases hs : s ≤ n + 1
  · rw [OeisA193918Proof.coeff_r_eq hs, OeisA193918Proof.coeff_rhs_eq hn, if_pos hs]
    by_cases hsn : s ≤ n
    · rw [min_eq_right hsn]
      exact OeisA193918Proof.sum_fib_conv_le hsn
    · have heq : s = n + 1 := by omega
      subst heq
      rw [min_eq_left (by omega)]
      have hodd : ¬ Even (n + 1) := by rcases hn with ⟨m, rfl⟩; exact Nat.not_even_iff_odd.mpr ⟨m, by omega⟩
      rw [if_neg hodd, show n + 1 + 1 = n + 2 by omega]
      rcases hn with ⟨m, rfl⟩
      have hflip : ∑ k ∈ Finset.range (m + m + 1),
            (Nat.fib (m + m - k + 1) : ℤ) * (Nat.fib (m + m + 1 - k + 1) : ℤ) =
          ∑ k ∈ Finset.range (2 * m + 1), (Nat.fib (k + 1) : ℤ) * (Nat.fib (k + 2) : ℤ) := by
        refine Finset.sum_bij (fun k _ => m + m - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
        · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
        · intro j hj; rw [Finset.mem_range] at hj; exact ⟨m + m - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk; rw [Finset.mem_range] at hk; rw [show m + m + 1 - k + 1 = (m + m - k) + 2 by omega]
      rw [hflip]
      have htop := OeisA193918Proof.sum_fib_top m
      have htop_z : ∑ k ∈ Finset.range (2 * m + 1),
            (Nat.fib (k + 1) : ℤ) * (Nat.fib (k + 2) : ℤ) =
          (Nat.fib (2 * m + 2) : ℤ) ^ 2 := by exact_mod_cast htop
      rw [htop_z, show m + m + 2 = 2 * m + 2 by omega, sq]
  · rw [OeisA193918Proof.coeff_r_gt (by omega), OeisA193918Proof.coeff_rhs_eq hn, if_neg hs]
