import OMAStatements.S_oeis_a112486
-- Credit: @LordMike. Shortened from the proof by @xor2k.
import Mathlib

open scoped Nat

namespace OMA.S_oeis_a112486.Proof

private lemma stirling2_eq_zero_of_lt : ∀ n k : ℕ, n < k → stirling2 n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [stirling2]
    rw [stirling2_eq_zero_of_lt n (k + 1) (by omega), stirling2_eq_zero_of_lt n k (by omega)]
    ring

private lemma stirling2_self : ∀ n : ℕ, stirling2 n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [stirling2, stirling2_eq_zero_of_lt n (n + 1) (by omega), stirling2_self n]
    ring

private lemma a_eq_zero_of_lt : ∀ n m : ℕ, n < m → a n m = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, m + 1, h => by
    simp only [a]
    rw [a_eq_zero_of_lt n (m + 1) (by omega), a_eq_zero_of_lt n m (by omega)]
    ring

private def dCoeff (n i : ℕ) : ℚ :=
  ∑ r ∈ Finset.range (i + 1),
    (-1 : ℚ) ^ (n + r) * (stirling2 (n + r) r : ℚ) /
      (((n + r)! : ℚ) * ((i - r)! : ℚ))

private lemma dCoeff_zero_eq (i : ℕ) : dCoeff 0 i = if i = 0 then 1 else 0 := by
  unfold dCoeff
  cases i with
  | zero =>
    simp [stirling2]
  | succ i =>
    rw [if_neg (Nat.succ_ne_zero i)]
    have hterm : ∀ r ∈ Finset.range (i + 2),
        (-1 : ℚ) ^ (0 + r) * (stirling2 (0 + r) r : ℚ) /
          (((0 + r)! : ℚ) * ((i + 1 - r)! : ℚ)) =
        (((i + 1)! : ℚ))⁻¹ * ((-1 : ℚ) ^ r * (Nat.choose (i + 1) r : ℚ)) := by
      intro r hr
      have hri : r ≤ i + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [zero_add, stirling2_self, Nat.cast_one, mul_one]
      have hch : (Nat.choose (i + 1) r : ℚ) * (r ! : ℚ) * ((i + 1 - r)! : ℚ) =
          ((i + 1)! : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hri
      have hfac1 : ((i + 1)! : ℚ) ≠ 0 := by positivity
      have hfac2 : (r ! : ℚ) ≠ 0 := by positivity
      have hfac3 : ((i + 1 - r)! : ℚ) ≠ 0 := by positivity
      field_simp [hfac1, hfac2, hfac3]
      linear_combination -hch
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ r ∈ Finset.range (i + 2), (-1 : ℚ) ^ r * (Nat.choose (i + 1) r : ℚ) = 0 := by
      have h := add_pow (-1 : ℚ) (1 : ℚ) (i + 1)
      simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero i), one_pow, mul_one] at h
      exact h.symm
    rw [hbin, mul_zero]

private lemma dCoeff_recurrence (n i : ℕ) :
    ((n + 1 + i : ℕ) : ℚ) * dCoeff (n + 1) i =
      (if i = 0 then 0 else dCoeff n (i - 1)) - (i : ℚ) * dCoeff n i := by
  unfold dCoeff
  rw [Finset.mul_sum]
  -- Split (n + 1 + i) = (n + 1 + r) + (i - r)
  have hsplit : ∀ r ∈ Finset.range (i + 1),
      ((n + 1 + i : ℕ) : ℚ) *
        ((-1 : ℚ) ^ (n + 1 + r) * (stirling2 (n + 1 + r) r : ℚ) /
          (((n + 1 + r)! : ℚ) * ((i - r)! : ℚ))) =
      (-1 : ℚ) ^ (n + 1 + r) * (stirling2 (n + 1 + r) r : ℚ) /
        (((n + r)! : ℚ) * ((i - r)! : ℚ)) +
      (if r < i then
        (-1 : ℚ) ^ (n + 1 + r) * (stirling2 (n + 1 + r) r : ℚ) /
          (((n + 1 + r)! : ℚ) * ((i - 1 - r)! : ℚ))
      else 0) := by
    intro r hr
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hf1 : ((n + r)! : ℚ) ≠ 0 := by positivity
    have hf2 : ((i - r)! : ℚ) ≠ 0 := by positivity
    have hfac_n : ((n + 1 + r)! : ℚ) = ((n + 1 + r : ℕ) : ℚ) * ((n + r)! : ℚ) := by
      have : n + 1 + r = (n + r) + 1 := by omega
      rw [this, Nat.factorial_succ]; push_cast; ring
    have hnr_ne : ((n + 1 + r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hlt : r < i
    · rw [if_pos hlt]
      have hfac_i : ((i - r)! : ℚ) = ((i - r : ℕ) : ℚ) * ((i - 1 - r)! : ℚ) := by
        have : i - r = (i - 1 - r) + 1 := by omega
        rw [this, Nat.factorial_succ]; push_cast; ring
      have hf3 : ((i - 1 - r)! : ℚ) ≠ 0 := by positivity
      have hir_ne : ((i - r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum : ((n + 1 + i : ℕ) : ℚ) = ((n + 1 + r : ℕ) : ℚ) + ((i - r : ℕ) : ℚ) := by
        exact_mod_cast (show n + 1 + i = (n + 1 + r) + (i - r) by omega)
      rw [hsum, add_mul, hfac_n]
      have t1 : ((n + 1 + r : ℕ) : ℚ) *
          ((-1 : ℚ) ^ (n + 1 + r) * (stirling2 (n + 1 + r) r : ℚ) /
            (((n + 1 + r : ℕ) : ℚ) * ((n + r)! : ℚ) * ((i - r)! : ℚ))) =
          (-1 : ℚ) ^ (n + 1 + r) * (stirling2 (n + 1 + r) r : ℚ) /
            (((n + r)! : ℚ) * ((i - r)! : ℚ)) := by
        field_simp [hnr_ne, hf1, hf2]
      have t2 : ((i - r : ℕ) : ℚ) *
          ((-1 : ℚ) ^ (n + 1 + r) * (stirling2 (n + 1 + r) r : ℚ) /
            (((n + 1 + r : ℕ) : ℚ) * ((n + r)! : ℚ) * ((i - r)! : ℚ))) =
          (-1 : ℚ) ^ (n + 1 + r) * (stirling2 (n + 1 + r) r : ℚ) /
            (((n + 1 + r : ℕ) : ℚ) * ((n + r)! : ℚ) * ((i - 1 - r)! : ℚ)) := by
        rw [hfac_i]
        field_simp [hnr_ne, hf1, hf3, hir_ne]
      rw [t1, t2]
    · rw [if_neg hlt, add_zero]
      have hreq : r = i := by omega
      subst hreq
      rw [hfac_n]
      field_simp [hnr_ne, hf1, hf2]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- Simplify first sum using stirling2 (n + 1 + r) r = r * stirling2 (n + r) r + stirling2 (n + r) (r - 1)
  have hfirst : ∑ r ∈ Finset.range (i + 1),
      (-1 : ℚ) ^ (n + 1 + r) * (stirling2 (n + 1 + r) r : ℚ) /
        (((n + r)! : ℚ) * ((i - r)! : ℚ)) =
    (∑ r ∈ Finset.range (i + 1),
      (-1 : ℚ) ^ (n + 1 + r) * (r : ℚ) * (stirling2 (n + r) r : ℚ) /
        (((n + r)! : ℚ) * ((i - r)! : ℚ))) +
    (∑ r ∈ Finset.range i,
      (-1 : ℚ) ^ (n + 1 + (r + 1)) * (stirling2 (n + 1 + r) r : ℚ) /
        (((n + 1 + r)! : ℚ) * ((i - 1 - r)! : ℚ))) := by
    cases i with
    | zero =>
      simp [stirling2]
    | succ i =>
      rw [Finset.sum_range_succ' (f := fun r =>
        (-1 : ℚ) ^ (n + 1 + r) * (stirling2 (n + 1 + r) r : ℚ) /
          (((n + r)! : ℚ) * ((i + 1 - r)! : ℚ)))]
      have hs0 : stirling2 (n + 1 + 0) 0 = 0 := rfl
      simp only [hs0, Nat.cast_zero, mul_zero, zero_div, add_zero]
      rw [Finset.sum_range_succ' (f := fun r =>
        (-1 : ℚ) ^ (n + 1 + r) * (r : ℚ) * (stirling2 (n + r) r : ℚ) /
          (((n + r)! : ℚ) * ((i + 1 - r)! : ℚ)))]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      have hst : stirling2 (n + 1 + (r + 1)) (r + 1) =
          (r + 1) * stirling2 (n + 1 + r) (r + 1) + stirling2 (n + 1 + r) r := by
        rw [show n + 1 + (r + 1) = (n + 1 + r) + 1 by omega]
        rfl
      rw [hst]
      have h1 : n + (r + 1) = n + 1 + r := by omega
      have h2 : i + 1 - (r + 1) = i + 1 - 1 - r := by omega
      rw [h1, h2]
      push_cast; ring
  have hsecond : ∑ r ∈ Finset.range (i + 1),
      (if r < i then
        (-1 : ℚ) ^ (n + 1 + r) * (stirling2 (n + 1 + r) r : ℚ) /
          (((n + 1 + r)! : ℚ) * ((i - 1 - r)! : ℚ))
      else 0) =
    ∑ r ∈ Finset.range i,
      (-1 : ℚ) ^ (n + 1 + r) * (stirling2 (n + 1 + r) r : ℚ) /
        (((n + 1 + r)! : ℚ) * ((i - 1 - r)! : ℚ)) := by
    rw [Finset.sum_range_succ, if_neg (lt_irrefl i), add_zero]
    apply Finset.sum_congr rfl
    intro r hr
    rw [if_pos (Finset.mem_range.mp hr)]
  rw [hfirst, hsecond]
  -- Cancel the two range i sums (opposite signs!)
  have hcancel :
      (∑ r ∈ Finset.range i,
        (-1 : ℚ) ^ (n + 1 + (r + 1)) * (stirling2 (n + 1 + r) r : ℚ) /
          (((n + 1 + r)! : ℚ) * ((i - 1 - r)! : ℚ))) +
      (∑ r ∈ Finset.range i,
        (-1 : ℚ) ^ (n + 1 + r) * (stirling2 (n + 1 + r) r : ℚ) /
          (((n + 1 + r)! : ℚ) * ((i - 1 - r)! : ℚ))) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro r _
    rw [show n + 1 + (r + 1) = (n + 1 + r) + 1 by omega, pow_succ]
    ring
  rw [add_assoc, hcancel, add_zero]
  -- Now compare with RHS: (if i = 0 then 0 else dCoeff n (i - 1)) - i * dCoeff n i
  cases i with
  | zero =>
    simp
  | succ i =>
    rw [if_neg (Nat.succ_ne_zero i), show i + 1 - 1 = i by omega, Finset.mul_sum]
    rw [Finset.sum_range_succ (f := fun r =>
      ((i + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (n + r) * (stirling2 (n + r) r : ℚ) /
        (((n + r)! : ℚ) * ((i + 1 - r)! : ℚ))))]
    rw [Finset.sum_range_succ (f := fun r =>
      (-1 : ℚ) ^ (n + 1 + r) * (r : ℚ) * (stirling2 (n + r) r : ℚ) /
        (((n + r)! : ℚ) * ((i + 1 - r)! : ℚ)))]
    have htop : (-1 : ℚ) ^ (n + 1 + (i + 1)) * ((i + 1 : ℕ) : ℚ) * (stirling2 (n + (i + 1)) (i + 1) : ℚ) /
        (((n + (i + 1))! : ℚ) * ((i + 1 - (i + 1))! : ℚ)) =
      -(((i + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (n + (i + 1)) * (stirling2 (n + (i + 1)) (i + 1) : ℚ) /
        (((n + (i + 1))! : ℚ) * ((i + 1 - (i + 1))! : ℚ)))) := by
      rw [show n + 1 + (i + 1) = (n + (i + 1)) + 1 by omega, pow_succ]
      ring
    have hbody : ∑ r ∈ Finset.range (i + 1),
        (-1 : ℚ) ^ (n + 1 + r) * (r : ℚ) * (stirling2 (n + r) r : ℚ) /
          (((n + r)! : ℚ) * ((i + 1 - r)! : ℚ)) =
      (∑ r ∈ Finset.range (i + 1),
        (-1 : ℚ) ^ (n + r) * (stirling2 (n + r) r : ℚ) /
          (((n + r)! : ℚ) * ((i - r)! : ℚ))) -
      (∑ r ∈ Finset.range (i + 1),
        ((i + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (n + r) * (stirling2 (n + r) r : ℚ) /
          (((n + r)! : ℚ) * ((i + 1 - r)! : ℚ)))) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hf1 : ((n + r)! : ℚ) ≠ 0 := by positivity
      have hf2 : ((i - r)! : ℚ) ≠ 0 := by positivity
      have hfac : ((i + 1 - r)! : ℚ) = ((i + 1 - r : ℕ) : ℚ) * ((i - r)! : ℚ) := by
        have : i + 1 - r = (i - r) + 1 := by omega
        rw [this, Nat.factorial_succ]; push_cast; ring
      have hir_ne : ((i + 1 - r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : ((i + 1 - r : ℕ) : ℚ) = ((i + 1 : ℕ) : ℚ) - (r : ℚ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hfac, show n + 1 + r = (n + r) + 1 by omega, pow_succ]
      field_simp [hf1, hf2, hir_ne]
      rw [hsub]
      push_cast; ring
    rw [hbody, htop]
    ring

private lemma dCoeff_eq_zero_of_gt : ∀ n i : ℕ, n < i → dCoeff n i = 0
  | 0, i, hi => by rw [dCoeff_zero_eq, if_neg (by omega)]
  | n + 1, i, hi => by
    have hrec := dCoeff_recurrence n i
    rw [if_neg (by omega), dCoeff_eq_zero_of_gt n (i - 1) (by omega),
      dCoeff_eq_zero_of_gt n i (by omega)] at hrec
    have hne : ((n + 1 + i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : ((n + 1 + i : ℕ) : ℚ) * dCoeff (n + 1) i = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hne

private lemma R_step (n : ℕ) :
    R (n + 1) = (Polynomial.X + 1) *
      (Polynomial.C ((n + 1 : ℕ) : ℚ) * R n + Polynomial.X * Polynomial.derivative (R n)) := by
  ext m
  have hlhs : (R (n + 1)).coeff m = if m ≤ n + 1 then (a (n + 1) m : ℚ) else 0 := by
    unfold R
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  rw [hlhs]
  have hR_coeff : ∀ k : ℕ, (R n).coeff k = (a n k : ℚ) := by
    intro k
    unfold R
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hle
    · rfl
    · rw [a_eq_zero_of_lt n k (by omega)]; simp
  have hmul : ((Polynomial.X + 1) *
      (Polynomial.C ((n + 1 : ℕ) : ℚ) * R n + Polynomial.X * Polynomial.derivative (R n))).coeff m =
    (Polynomial.X * (Polynomial.C ((n + 1 : ℕ) : ℚ) * R n + Polynomial.X * Polynomial.derivative (R n))).coeff m +
    (Polynomial.C ((n + 1 : ℕ) : ℚ) * R n + Polynomial.X * Polynomial.derivative (R n)).coeff m := by
    rw [add_mul, one_mul, Polynomial.coeff_add]
  rw [hmul]
  have hQ : ∀ k : ℕ,
      (Polynomial.C ((n + 1 : ℕ) : ℚ) * R n + Polynomial.X * Polynomial.derivative (R n)).coeff k =
      ((n + 1 + k : ℕ) : ℚ) * (a n k : ℚ) := by
    intro k
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases k with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, add_zero, hR_coeff 0]
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hR_coeff (k + 1)]
      push_cast; ring
  have hrhs : (Polynomial.X * (Polynomial.C ((n + 1 : ℕ) : ℚ) * R n + Polynomial.X * Polynomial.derivative (R n))).coeff m +
      (Polynomial.C ((n + 1 : ℕ) : ℚ) * R n + Polynomial.X * Polynomial.derivative (R n)).coeff m =
      if m ≤ n + 1 then (a (n + 1) m : ℚ) else 0 := by
    cases m with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, zero_add, hQ 0, if_pos (Nat.zero_le _)]
      simp only [add_zero, a]
      push_cast; ring
    | succ m =>
      rw [Polynomial.coeff_X_mul, hQ m, hQ (m + 1)]
      by_cases hle : m + 1 ≤ n + 1
      · rw [if_pos hle]
        simp only [a]
        push_cast; ring
      · rw [if_neg hle, a_eq_zero_of_lt n (m + 1) (by omega), a_eq_zero_of_lt n m (by omega)]
        simp
  exact hrhs.symm

private lemma R_eq_dCoeff : ∀ n : ℕ,
    R n = ∑ i ∈ Finset.range (n + 1),
      Polynomial.C (((n + i)! : ℚ) * dCoeff n i) * (Polynomial.X + 1) ^ i
  | 0 => by
    unfold R
    simp [a, dCoeff_zero_eq]
  | n + 1 => by
    rw [R_step n, R_eq_dCoeff n]
    -- Apply linear operator L_n(P) = (X + 1) * ((n + 1) * P + X * P') to each (X + 1)^i
    have hL : ∀ i : ℕ,
        (Polynomial.X + 1 : Polynomial ℚ) *
          (Polynomial.C ((n + 1 : ℕ) : ℚ) * (Polynomial.X + 1) ^ i +
            Polynomial.X * Polynomial.derivative ((Polynomial.X + 1 : Polynomial ℚ) ^ i)) =
        Polynomial.C ((n + 1 + i : ℕ) : ℚ) * (Polynomial.X + 1) ^ (i + 1) -
        Polynomial.C (i : ℚ) * (Polynomial.X + 1) ^ i := by
      intro i
      cases i with
      | zero =>
        simp [Polynomial.derivative_one]; ring
      | succ i =>
        rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
          Polynomial.derivative_one, add_zero, mul_one, Nat.add_sub_cancel]
        have hsub : Polynomial.X * (Polynomial.C ((i + 1 : ℕ) : ℚ) * (Polynomial.X + 1 : Polynomial ℚ) ^ i) =
            Polynomial.C ((i + 1 : ℕ) : ℚ) * (Polynomial.X + 1) ^ (i + 1) -
            Polynomial.C ((i + 1 : ℕ) : ℚ) * (Polynomial.X + 1) ^ i := by
          rw [pow_succ]; ring
        rw [hsub]
        have haddC : Polynomial.C ((n + 1 + (i + 1) : ℕ) : ℚ) =
            Polynomial.C ((n + 1 : ℕ) : ℚ) + Polynomial.C ((i + 1 : ℕ) : ℚ) := by
          rw [← map_add]; congr 1; push_cast; ring
        rw [haddC, pow_succ (Polynomial.X + 1) (i + 1)]
        ring
    have hderiv_sum :
        Polynomial.derivative (∑ i ∈ Finset.range (n + 1),
          Polynomial.C (((n + i)! : ℚ) * dCoeff n i) * (Polynomial.X + 1) ^ i) =
        ∑ i ∈ Finset.range (n + 1),
          Polynomial.C (((n + i)! : ℚ) * dCoeff n i) *
            Polynomial.derivative ((Polynomial.X + 1 : Polynomial ℚ) ^ i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.derivative_C_mul]
    rw [hderiv_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    have hrew : ∀ i ∈ Finset.range (n + 1),
        (Polynomial.X + 1) *
          (Polynomial.C ((n + 1 : ℕ) : ℚ) *
            (Polynomial.C (((n + i)! : ℚ) * dCoeff n i) * (Polynomial.X + 1) ^ i) +
           Polynomial.X *
            (Polynomial.C (((n + i)! : ℚ) * dCoeff n i) *
              Polynomial.derivative ((Polynomial.X + 1 : Polynomial ℚ) ^ i))) =
        Polynomial.C (((n + i)! : ℚ) * dCoeff n i * ((n + 1 + i : ℕ) : ℚ)) *
          (Polynomial.X + 1) ^ (i + 1) -
        Polynomial.C (((n + i)! : ℚ) * dCoeff n i * (i : ℚ)) *
          (Polynomial.X + 1) ^ i := by
      intro i _
      have hfactor :
          (Polynomial.X + 1) *
            (Polynomial.C ((n + 1 : ℕ) : ℚ) *
              (Polynomial.C (((n + i)! : ℚ) * dCoeff n i) * (Polynomial.X + 1) ^ i) +
             Polynomial.X *
              (Polynomial.C (((n + i)! : ℚ) * dCoeff n i) *
                Polynomial.derivative ((Polynomial.X + 1 : Polynomial ℚ) ^ i))) =
          Polynomial.C (((n + i)! : ℚ) * dCoeff n i) *
            ((Polynomial.X + 1) *
              (Polynomial.C ((n + 1 : ℕ) : ℚ) * (Polynomial.X + 1) ^ i +
                Polynomial.X * Polynomial.derivative ((Polynomial.X + 1 : Polynomial ℚ) ^ i))) := by
        ring
      rw [hfactor, hL i, mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib]
    -- Reindex both sums over Finset.range (n + 2)
    have h1 : ∑ i ∈ Finset.range (n + 1),
        Polynomial.C (((n + i)! : ℚ) * dCoeff n i * ((n + 1 + i : ℕ) : ℚ)) *
          (Polynomial.X + 1) ^ (i + 1) =
      ∑ i ∈ Finset.range (n + 2),
        Polynomial.C (if i = 0 then 0 else ((n + (i - 1))! : ℚ) * dCoeff n (i - 1) * ((n + i : ℕ) : ℚ)) *
          (Polynomial.X + 1) ^ i := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, map_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have : n + (i + 1) = n + 1 + i := by omega
      rw [this]
    have h2 : ∑ i ∈ Finset.range (n + 1),
        Polynomial.C (((n + i)! : ℚ) * dCoeff n i * (i : ℚ)) *
          (Polynomial.X + 1) ^ i =
      ∑ i ∈ Finset.range (n + 2),
        Polynomial.C (((n + i)! : ℚ) * dCoeff n i * (i : ℚ)) *
          (Polynomial.X + 1) ^ i := by
      symm
      rw [Finset.sum_range_succ, dCoeff_eq_zero_of_gt n (n + 1) (by omega)]
      simp
    rw [h1, h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul, ← map_sub]
    congr 2
    have hrec := dCoeff_recurrence n i
    have hfac1 : ((n + 1 + i)! : ℚ) = ((n + 1 + i : ℕ) : ℚ) * ((n + i)! : ℚ) := by
      have : n + 1 + i = (n + i) + 1 := by omega
      rw [this, Nat.factorial_succ]; push_cast; ring
    rw [hfac1]
    cases i with
    | zero =>
      simp only [↓reduceIte, Nat.cast_zero, mul_zero, sub_zero] at hrec ⊢
      have : ((n + 1 + 0 : ℕ) : ℚ) * dCoeff (n + 1) 0 = 0 := by linarith
      linear_combination -((n + 0)! : ℚ) * this
    | succ i =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrec ⊢
      have hfac2 : ((n + (i + 1))! : ℚ) = ((n + (i + 1) : ℕ) : ℚ) * ((n + i)! : ℚ) := by
        have : n + (i + 1) = (n + i) + 1 := by omega
        rw [this, Nat.factorial_succ]; push_cast; ring
      rw [hfac2]
      linear_combination -((n + (i + 1) : ℕ) : ℚ) * ((n + i)! : ℚ) * hrec

private lemma RKurkov_eq_dCoeff (n : ℕ) :
    RKurkov n = ∑ i ∈ Finset.range (n + 1),
      Polynomial.C (((n + i)! : ℚ) * dCoeff n i) * (Polynomial.X + 1) ^ i := by
  unfold RKurkov
  apply Finset.sum_congr rfl
  intro i _
  -- Reindex (j, k) with 0 ≤ k ≤ j ≤ i by r = j - k (0 ≤ r ≤ i) and k (0 ≤ k ≤ i - r)
  have hswap :
      (∑ j ∈ Finset.range (i + 1),
        ∑ k ∈ Finset.range (j + 1),
          Polynomial.C
            (((n + i)! : ℚ) * (stirling2 (n + j - k) (j - k) : ℚ) * (-1 : ℚ) ^ (n + j + k) /
              (((n + j - k)! : ℚ) * ((i - j)! : ℚ) * (k ! : ℚ))) *
            (Polynomial.X ^ k * (Polynomial.X + 1) ^ (j - k))) =
      ∑ r ∈ Finset.range (i + 1),
        ∑ k ∈ Finset.range (i - r + 1),
          Polynomial.C
            (((n + i)! : ℚ) * (stirling2 (n + r) r : ℚ) * (-1 : ℚ) ^ (n + r) /
              (((n + r)! : ℚ) * ((i - r - k)! : ℚ) * (k ! : ℚ))) *
            (Polynomial.X ^ k * (Polynomial.X + 1) ^ r) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro p1 hp1 p2 hp2 h
      simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
      have h2 : p1.2 = p2.2 := congrArg Sigma.snd h
      have h1 : p1.1 - p1.2 = p2.1 - p2.2 := congrArg Sigma.fst h
      exact Sigma.ext (by omega) (heq_of_eq h2)
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨q.1 + q.2, q.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have h1 : n + p.1 - p.2 = n + (p.1 - p.2) := by omega
      have h2 : i - p.1 = i - (p.1 - p.2) - p.2 := by omega
      have hsign : (-1 : ℚ) ^ (n + p.1 + p.2) = (-1 : ℚ) ^ (n + (p.1 - p.2)) := by
        have : n + p.1 + p.2 = n + (p.1 - p.2) + 2 * p.2 := by omega
        rw [this, pow_add, pow_mul]
        norm_num
      rw [h1, h2, hsign]
  rw [hswap]
  -- Evaluate inner sum over k using binomial theorem for (X + 1)^(i - r)
  have hinner : ∀ r ∈ Finset.range (i + 1),
      (∑ k ∈ Finset.range (i - r + 1),
        Polynomial.C
          (((n + i)! : ℚ) * (stirling2 (n + r) r : ℚ) * (-1 : ℚ) ^ (n + r) /
            (((n + r)! : ℚ) * ((i - r - k)! : ℚ) * (k ! : ℚ))) *
          (Polynomial.X ^ k * (Polynomial.X + 1) ^ r)) =
      Polynomial.C
        (((n + i)! : ℚ) * ((-1 : ℚ) ^ (n + r) * (stirling2 (n + r) r : ℚ) /
          (((n + r)! : ℚ) * ((i - r)! : ℚ)))) *
        (Polynomial.X + 1) ^ i := by
    intro r hr
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hbin : ∑ k ∈ Finset.range (i - r + 1),
        Polynomial.C ((((i - r - k)! : ℚ) * (k ! : ℚ))⁻¹) * Polynomial.X ^ k =
        Polynomial.C ((((i - r)! : ℚ))⁻¹) * (Polynomial.X + 1) ^ (i - r) := by
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkr : k ≤ i - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [one_pow, mul_one]
      have hC : (Nat.choose (i - r) k : Polynomial ℚ) = Polynomial.C (Nat.choose (i - r) k : ℚ) := by simp
      rw [hC, mul_comm (Polynomial.X ^ k), ← mul_assoc, ← map_mul]
      congr 2
      have hch : (Nat.choose (i - r) k : ℚ) * (k ! : ℚ) * ((i - r - k)! : ℚ) =
          ((i - r)! : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkr
      have hf1 : ((i - r)! : ℚ) ≠ 0 := by positivity
      have hf2 : (k ! : ℚ) ≠ 0 := by positivity
      have hf3 : ((i - r - k)! : ℚ) ≠ 0 := by positivity
      field_simp [hf1, hf2, hf3]
      linear_combination hch.symm
    have hfactor : ∀ k ∈ Finset.range (i - r + 1),
        Polynomial.C
          (((n + i)! : ℚ) * (stirling2 (n + r) r : ℚ) * (-1 : ℚ) ^ (n + r) /
            (((n + r)! : ℚ) * ((i - r - k)! : ℚ) * (k ! : ℚ))) *
          (Polynomial.X ^ k * (Polynomial.X + 1) ^ r) =
        (Polynomial.C (((n + i)! : ℚ) * (stirling2 (n + r) r : ℚ) * (-1 : ℚ) ^ (n + r) /
            ((n + r)! : ℚ)) * (Polynomial.X + 1) ^ r) *
          (Polynomial.C ((((i - r - k)! : ℚ) * (k ! : ℚ))⁻¹) * Polynomial.X ^ k) := by
      intro k _
      have h1 : ((n + i)! : ℚ) * (stirling2 (n + r) r : ℚ) * (-1 : ℚ) ^ (n + r) /
          (((n + r)! : ℚ) * ((i - r - k)! : ℚ) * (k ! : ℚ)) =
        (((n + i)! : ℚ) * (stirling2 (n + r) r : ℚ) * (-1 : ℚ) ^ (n + r) /
          ((n + r)! : ℚ)) * ((((i - r - k)! : ℚ) * (k ! : ℚ))⁻¹) := by
        ring
      rw [h1, map_mul]; ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, hbin]
    have hpow : (Polynomial.X + 1 : Polynomial ℚ) ^ r * (Polynomial.X + 1) ^ (i - r) =
        (Polynomial.X + 1) ^ i := by
      rw [← pow_add, Nat.add_sub_of_le hri]
    calc
      Polynomial.C (((n + i)! : ℚ) * (stirling2 (n + r) r : ℚ) * (-1 : ℚ) ^ (n + r) /
          ((n + r)! : ℚ)) * (Polynomial.X + 1) ^ r *
        (Polynomial.C ((i - r)! : ℚ)⁻¹ * (Polynomial.X + 1) ^ (i - r))
          = (Polynomial.C (((n + i)! : ℚ) * (stirling2 (n + r) r : ℚ) * (-1 : ℚ) ^ (n + r) /
              ((n + r)! : ℚ)) * Polynomial.C ((i - r)! : ℚ)⁻¹) *
            ((Polynomial.X + 1) ^ r * (Polynomial.X + 1) ^ (i - r)) := by ring
      _ = Polynomial.C
            (((n + i)! : ℚ) * ((-1 : ℚ) ^ (n + r) * (stirling2 (n + r) r : ℚ) /
              (((n + r)! : ℚ) * ((i - r)! : ℚ)))) *
          (Polynomial.X + 1) ^ i := by
          rw [hpow, ← map_mul]
          congr 2; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← map_sum, ← Finset.mul_sum]
  rfl

private lemma main_proof : ∀ n : ℕ, R n = RKurkov n := fun n => by
  rw [R_eq_dCoeff n, RKurkov_eq_dCoeff n]

end OMA.S_oeis_a112486.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a112486.main :=
  OMA.S_oeis_a112486.Proof.main_proof
