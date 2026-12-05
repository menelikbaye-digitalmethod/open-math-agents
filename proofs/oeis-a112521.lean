import OMAStatements.S_oeis_a112521
import Mathlib

namespace OMA.S_oeis_a112521.Proof

open scoped BigOperators
open Polynomial Finset

/-!
## Part 1: Bivariate polynomial coefficients via `Polynomial (Polynomial ℤ)`

Let `R := Polynomial (Polynomial ℤ)`, with `px := X` (outer variable) and `py := C X` (inner variable).
Let `q := px + py + (px - py) ^ 2`.
We prove that for all `n, k : ℕ`, `T n k` equals the `(n - 1, k - 1)`-coefficient of
`∑ m ∈ range (n + k), q ^ m` (and `0` when `n = 0` or `k = 0`).
-/

private abbrev R := Polynomial (Polynomial ℤ)

private noncomputable def px : R := Polynomial.X
private noncomputable def py : R := Polynomial.C Polynomial.X
private noncomputable def q : R := px + py + (px - py) ^ 2

private noncomputable def c (P : R) (a b : ℕ) : ℤ := (P.coeff a).coeff b

private lemma c_add (P Q : R) (a b : ℕ) : c (P + Q) a b = c P a b + c Q a b := by
  simp [c]

private lemma c_sub (P Q : R) (a b : ℕ) : c (P - Q) a b = c P a b - c Q a b := by
  simp [c]

private lemma c_neg (P : R) (a b : ℕ) : c (-P) a b = -c P a b := by
  simp [c]

private lemma c_smul_int (z : ℤ) (P : R) (a b : ℕ) :
    c (Polynomial.C (Polynomial.C z) * P) a b = z * c P a b := by
  simp [c]

private lemma c_sum {ι : Type*} (s : Finset ι) (f : ι → R) (a b : ℕ) :
    c (∑ i ∈ s, f i) a b = ∑ i ∈ s, c (f i) a b := by
  simp [c, Polynomial.finset_sum_coeff]

private lemma c_one (a b : ℕ) : c 1 a b = if a = 0 ∧ b = 0 then 1 else 0 := by
  unfold c
  by_cases ha : a = 0
  · subst ha; simp [Polynomial.coeff_one]
  · simp [Polynomial.coeff_one, ha]

private lemma c_px_mul (P : R) (a b : ℕ) :
    c (px * P) a b = if a = 0 then 0 else c P (a - 1) b := by
  cases a with
  | zero => simp [c, px]
  | succ a => simp [c, px]

private lemma c_py_mul (P : R) (a b : ℕ) :
    c (py * P) a b = if b = 0 then 0 else c P a (b - 1) := by
  cases b with
  | zero => simp [c, py]
  | succ b => simp [c, py]

private lemma c_q_mul (P : R) (a b : ℕ) :
    c (q * P) a b =
      (if a = 0 then 0 else c P (a - 1) b) +
      (if b = 0 then 0 else c P a (b - 1)) +
      (if a < 2 then 0 else c P (a - 2) b) -
      2 * (if a = 0 ∨ b = 0 then 0 else c P (a - 1) (b - 1)) +
      (if b < 2 then 0 else c P a (b - 2)) := by
  have hq : q * P = px * P + py * P + px * (px * P) -
      Polynomial.C (Polynomial.C 2) * (px * (py * P)) + py * (py * P) := by
    dsimp only [q]
    have h2 : Polynomial.C (Polynomial.C (2 : ℤ)) = (2 : R) := by
      rw [map_ofNat, map_ofNat]
    rw [h2]; ring
  rw [hq, c_add, c_sub, c_add, c_add, c_smul_int,
    c_px_mul, c_py_mul, c_px_mul, c_px_mul, c_px_mul, c_py_mul, c_py_mul, c_py_mul]
  have ha2 : (if a = 0 then 0 else if a - 1 = 0 then 0 else c P (a - 1 - 1) b) =
      if a < 2 then 0 else c P (a - 2) b := by
    by_cases h0 : a = 0
    · simp [h0]
    · by_cases h1 : a = 1
      · simp [h1]
      · have hlt : ¬ a < 2 := by omega
        have hsub : a - 1 ≠ 0 := by omega
        simp [h0, hsub, hlt, show a - 1 - 1 = a - 2 by omega]
  have hb2 : (if b = 0 then 0 else if b - 1 = 0 then 0 else c P a (b - 1 - 1)) =
      if b < 2 then 0 else c P a (b - 2) := by
    by_cases h0 : b = 0
    · simp [h0]
    · by_cases h1 : b = 1
      · simp [h1]
      · have hlt : ¬ b < 2 := by omega
        have hsub : b - 1 ≠ 0 := by omega
        simp [h0, hsub, hlt, show b - 1 - 1 = b - 2 by omega]
  have hab : (if a = 0 then 0 else if b = 0 then 0 else c P (a - 1) (b - 1)) =
      if a = 0 ∨ b = 0 then 0 else c P (a - 1) (b - 1) := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  rw [ha2, hb2, hab]

private lemma c_q_pow_eq_zero {m a b : ℕ} (h : a + b < m) : c (q ^ m) a b = 0 := by
  induction m generalizing a b with
  | zero => omega
  | succ m ih =>
    rw [pow_succ', c_q_mul]
    have h1 : (if a = 0 then 0 else c (q ^ m) (a - 1) b) = 0 := by
      split_ifs with ha
      · rfl
      · exact ih (by omega)
    have h2 : (if b = 0 then 0 else c (q ^ m) a (b - 1)) = 0 := by
      split_ifs with hb
      · rfl
      · exact ih (by omega)
    have h3 : (if a < 2 then 0 else c (q ^ m) (a - 2) b) = 0 := by
      split_ifs with ha
      · rfl
      · exact ih (by omega)
    have h4 : (if a = 0 ∨ b = 0 then 0 else c (q ^ m) (a - 1) (b - 1)) = 0 := by
      split_ifs with hab
      · rfl
      · exact ih (by omega)
    have h5 : (if b < 2 then 0 else c (q ^ m) a (b - 2)) = 0 := by
      split_ifs with hb
      · rfl
      · exact ih (by omega)
    rw [h1, h2, h3, h4, h5]; ring

private noncomputable def S (M : ℕ) : R := ∑ m ∈ Finset.range (M + 1), q ^ m

private lemma c_S_eq {M₁ M₂ a b : ℕ} (h1 : a + b ≤ M₁) (h2 : a + b ≤ M₂) :
    c (S M₁) a b = c (S M₂) a b := by
  have hbase : ∀ M, a + b ≤ M → c (S M) a b = c (S (a + b)) a b := by
    intro M hM
    unfold S
    rw [c_sum, c_sum]
    refine (Finset.sum_subset (Finset.range_mono (by omega : a + b + 1 ≤ M + 1)) ?_).symm
    intro m hm hnot
    simp only [mem_range] at hm hnot
    exact c_q_pow_eq_zero (by omega)
  rw [hbase M₁ h1, hbase M₂ h2]

private noncomputable def B (n k : ℕ) : ℤ :=
  if n = 0 ∨ k = 0 then 0 else c (S (n + k)) (n - 1) (k - 1)

private lemma B_rec (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    B n k = (if n = 1 ∧ k = 1 then 1 else 0) +
      B (n - 1) k + B n (k - 1) + B (n - 2) k - 2 * B (n - 1) (k - 1) + B n (k - 2) := by
  let a := n - 1
  let b := k - 1
  have ha : n = a + 1 := by omega
  have hb : k = b + 1 := by omega
  let M := a + b
  have hgeom : (1 - q) * S M = 1 - q ^ (M + 1) := by
    unfold S
    have := geom_sum_mul q (M + 1)
    -- (∑ q^m) * (q - 1) = q^(M+1) - 1
    linear_combination -this
  have hcoeff := congrArg (fun P => c P a b) hgeom
  rw [sub_mul, one_mul, c_sub, c_sub, c_one, c_q_mul, c_q_pow_eq_zero (by omega : a + b < M + 1)] at hcoeff
  have hB0 : B n k = c (S M) a b := by
    unfold B; rw [if_neg (by omega)]; exact c_S_eq (by omega) (by omega)
  have hB1 : B (n - 1) k = if a = 0 then 0 else c (S M) (a - 1) b := by
    unfold B; by_cases h : a = 0
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]; exact c_S_eq (by omega) (by omega)
  have hB2 : B n (k - 1) = if b = 0 then 0 else c (S M) a (b - 1) := by
    unfold B; by_cases h : b = 0
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]; exact c_S_eq (by omega) (by omega)
  have hB3 : B (n - 2) k = if a < 2 then 0 else c (S M) (a - 2) b := by
    unfold B; by_cases h : a < 2
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]; exact c_S_eq (by omega) (by omega)
  have hB4 : B (n - 1) (k - 1) = if a = 0 ∨ b = 0 then 0 else c (S M) (a - 1) (b - 1) := by
    unfold B; by_cases h : a = 0 ∨ b = 0
    · rw [if_pos h]
    · rw [if_neg h]
  have hB5 : B n (k - 2) = if b < 2 then 0 else c (S M) a (b - 2) := by
    unfold B; by_cases h : b < 2
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]; exact c_S_eq (by omega) (by omega)
  have h11 : (if a = 0 ∧ b = 0 then (1 : ℤ) else 0) = if n = 1 ∧ k = 1 then 1 else 0 := by
    by_cases h : n = 1 ∧ k = 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [hB0, hB1, hB2, hB3, hB4, hB5, ← h11]
  linarith

private lemma T_eq_B (n k : ℕ) : T n k = B n k := by
  induction hsum : n + k using Nat.strong_induction_on generalizing n k with
  | h s ih =>
    match n, k with
    | 0, _ => simp [T, B]
    | m + 1, 0 => simp [T, B]
    | 1, 1 =>
      rw [B_rec 1 1 (by omega) (by omega)]
      simp [T, B]
    | 1, k + 2 =>
      rw [T, B_rec 1 (k + 2) (by omega) (by omega)]
      have h0 : B 0 (k + 2) = 0 := by simp [B]
      have h01 : B 0 (k + 1) = 0 := by simp [B]
      rw [ih (1 + k) (by omega) 1 k rfl, ih (1 + (k + 1)) (by omega) 1 (k + 1) rfl]
      rw [if_neg (by omega : ¬ (1 = 1 ∧ k + 2 = 1))]
      simp only [show 1 - 1 = 0 by omega, show 1 - 2 = 0 by omega,
        show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, h0, h01]
      ring
    | n + 2, 1 =>
      rw [T, B_rec (n + 2) 1 (by omega) (by omega)]
      have h0 : B (n + 2) 0 = 0 := by simp [B]
      have h01 : B (n + 1) 0 = 0 := by simp [B]
      rw [ih ((n + 1) + 1) (by omega) (n + 1) 1 rfl, ih (n + 1) (by omega) n 1 rfl]
      rw [if_neg (by omega : ¬ (n + 2 = 1 ∧ 1 = 1))]
      simp only [show 1 - 1 = 0 by omega, show 1 - 2 = 0 by omega,
        show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, h0, h01]
      ring
    | n + 2, k + 2 =>
      rw [T, B_rec (n + 2) (k + 2) (by omega) (by omega)]
      rw [ih ((n + 2) + k) (by omega) (n + 2) k rfl,
        ih ((n + 2) + (k + 1)) (by omega) (n + 2) (k + 1) rfl,
        ih ((n + 1) + (k + 1)) (by omega) (n + 1) (k + 1) rfl,
        ih ((n + 1) + (k + 2)) (by omega) (n + 1) (k + 2) rfl,
        ih (n + (k + 2)) (by omega) n (k + 2) rfl]
      rw [if_neg (by omega : ¬ (n + 2 = 1 ∧ k + 2 = 1))]
      simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
        show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
      ring

/-!
## Part 2: Diagonal evaluation of `B (m + 1) (m + 1)`
-/

private lemma c_homog_pow (r s a b : ℕ) :
    c ((px - py) ^ r * (px + py) ^ s) a b =
      if a + b = r + s then (((Polynomial.X - 1 : Polynomial ℤ) ^ r *
        (Polynomial.X + 1) ^ s).coeff a) else 0 := by
  induction r generalizing a b with
  | zero =>
    simp only [pow_zero, one_mul, zero_add]
    induction s generalizing a b with
    | zero =>
      simp only [pow_zero, c_one, Polynomial.coeff_one]
      by_cases hab : a + b = 0
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        simp [hab, ha, hb]
      · have hnot : ¬ (a = 0 ∧ b = 0) := by omega
        simp [hab, hnot]
    | succ s ihs =>
      rw [pow_succ', add_mul, c_add, c_px_mul, c_py_mul]
      rw [pow_succ', add_mul, one_mul, Polynomial.coeff_add]
      by_cases hab : a + b = s + 1
      · rw [if_pos hab]
        cases a with
        | zero =>
          simp only [↓reduceIte, zero_add, Polynomial.coeff_X_mul_zero]
          have hb : b ≠ 0 := by omega
          rw [if_neg hb, ihs 0 (b - 1), if_pos (by omega)]
        | succ a =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_X_mul]
          rw [ihs a b, if_pos (by omega)]
          cases b with
          | zero =>
            simp only [↓reduceIte, add_zero]
            have hdeg : ((Polynomial.X + 1 : Polynomial ℤ) ^ s).coeff (a + 1) = 0 := by
              apply Polynomial.coeff_eq_zero_of_natDegree_lt
              calc ((Polynomial.X + 1 : Polynomial ℤ) ^ s).natDegree
                  ≤ s * (Polynomial.X + 1 : Polynomial ℤ).natDegree := Polynomial.natDegree_pow_le
                _ ≤ s * 1 := Nat.mul_le_mul_left s (by compute_degree!)
                _ < a + 1 := by omega
            rw [hdeg, add_zero]
          | succ b =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [ihs (a + 1) b, if_pos (by omega)]
      · rw [if_neg hab]
        have h1 : (if a = 0 then 0 else c ((px + py) ^ s) (a - 1) b) = 0 := by
          split_ifs with ha
          · rfl
          · rw [ihs (a - 1) b, if_neg (by omega)]
        have h2 : (if b = 0 then 0 else c ((px + py) ^ s) a (b - 1)) = 0 := by
          split_ifs with hb
          · rfl
          · rw [ihs a (b - 1), if_neg (by omega)]
        rw [h1, h2, add_zero]
  | succ r ihr =>
    rw [pow_succ', mul_assoc, sub_mul, c_sub, c_px_mul, c_py_mul]
    rw [pow_succ', mul_assoc, sub_mul, one_mul, Polynomial.coeff_sub]
    by_cases hab : a + b = r + 1 + s
    · rw [if_pos hab]
      cases a with
      | zero =>
        simp only [↓reduceIte, zero_sub, Polynomial.coeff_X_mul_zero]
        have hb : b ≠ 0 := by omega
        rw [if_neg hb, ihr 0 (b - 1), if_pos (by omega)]
      | succ a =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_X_mul]
        rw [ihr a b, if_pos (by omega)]
        cases b with
        | zero =>
          simp only [↓reduceIte, sub_zero]
          have hdeg : (((Polynomial.X - 1 : Polynomial ℤ) ^ r *
              (Polynomial.X + 1) ^ s)).coeff (a + 1) = 0 := by
            apply Polynomial.coeff_eq_zero_of_natDegree_lt
            calc ((Polynomial.X - 1 : Polynomial ℤ) ^ r * (Polynomial.X + 1) ^ s).natDegree
                ≤ ((Polynomial.X - 1 : Polynomial ℤ) ^ r).natDegree +
                    ((Polynomial.X + 1 : Polynomial ℤ) ^ s).natDegree := Polynomial.natDegree_mul_le
              _ ≤ r * (Polynomial.X - 1 : Polynomial ℤ).natDegree +
                    s * (Polynomial.X + 1 : Polynomial ℤ).natDegree :=
                  Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
              _ ≤ r * 1 + s * 1 := Nat.add_le_add (Nat.mul_le_mul_left r (by compute_degree!))
                  (Nat.mul_le_mul_left s (by compute_degree!))
              _ < a + 1 := by omega
          rw [hdeg, sub_zero]
        | succ b =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [ihr (a + 1) b, if_pos (by omega)]
    · rw [if_neg hab]
      have h1 : (if a = 0 then 0 else c ((px - py) ^ r * (px + py) ^ s) (a - 1) b) = 0 := by
        split_ifs with ha
        · rfl
        · rw [ihr (a - 1) b, if_neg (by omega)]
      have h2 : (if b = 0 then 0 else c ((px - py) ^ r * (px + py) ^ s) a (b - 1)) = 0 := by
        split_ifs with hb
        · rfl
        · rw [ihr a (b - 1), if_neg (by omega)]
      rw [h1, h2, sub_zero]

private lemma middle_coeff_identity (a b : ℕ) :
    (((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * a) * (Polynomial.X + 1) ^ (2 * b)).coeff (a + b)) *
      ((a + b).choose a : ℤ) =
    (-1 : ℤ) ^ a * ((2 * a).choose a : ℤ) * ((2 * b).choose b : ℤ) := by
  induction a generalizing b with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, one_mul, zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hbin : (Polynomial.X + 1 : Polynomial ℤ) ^ (2 * b) =
        ∑ k ∈ Finset.range (2 * b + 1), Polynomial.C (((2 * b).choose k : ℤ)) * Polynomial.X ^ k := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, mul_comm]; simp
    rw [hbin, Polynomial.finset_sum_coeff]
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb; simp [Polynomial.coeff_X_pow, hkb.symm]
    · intro hb; exact absurd (mem_range.mpr (by omega)) hb
  | succ a ih =>
    -- Use (X + 1)^2 - (X - 1)^2 = 4 * X!
    have hpoly : (Polynomial.X - 1 : Polynomial ℤ) ^ (2 * (a + 1)) * (Polynomial.X + 1) ^ (2 * b) =
        (Polynomial.X - 1) ^ (2 * a) * (Polynomial.X + 1) ^ (2 * (b + 1)) -
        4 * Polynomial.X * ((Polynomial.X - 1) ^ (2 * a) * (Polynomial.X + 1) ^ (2 * b)) := by
      have h4 : ((Polynomial.X + 1 : Polynomial ℤ) ^ 2 - (Polynomial.X - 1) ^ 2) = 4 * Polynomial.X := by ring
      calc (Polynomial.X - 1 : Polynomial ℤ) ^ (2 * (a + 1)) * (Polynomial.X + 1) ^ (2 * b)
          = (Polynomial.X - 1) ^ (2 * a) * (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ (2 * b) := by
            rw [show 2 * (a + 1) = 2 * a + 2 by ring, pow_add]
        _ = (Polynomial.X - 1) ^ (2 * a) * ((Polynomial.X + 1) ^ 2 - 4 * Polynomial.X) *
            (Polynomial.X + 1) ^ (2 * b) := by congr 2; linear_combination h4
        _ = (Polynomial.X - 1) ^ (2 * a) * (Polynomial.X + 1) ^ (2 * (b + 1)) -
            4 * Polynomial.X * ((Polynomial.X - 1) ^ (2 * a) * (Polynomial.X + 1) ^ (2 * b)) := by
            rw [show 2 * (b + 1) = 2 * b + 2 by ring, pow_add]; ring
    have hrec : (((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * (a + 1)) *
        (Polynomial.X + 1) ^ (2 * b)).coeff (a + 1 + b)) =
        (((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * a) * (Polynomial.X + 1) ^ (2 * (b + 1))).coeff (a + (b + 1))) -
        4 * (((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * a) * (Polynomial.X + 1) ^ (2 * b)).coeff (a + b)) := by
      let P : Polynomial ℤ := (Polynomial.X - 1) ^ (2 * a) * (Polynomial.X + 1) ^ (2 * b)
      have h4P : (4 : Polynomial ℤ) * Polynomial.X * P = Polynomial.C 4 * (Polynomial.X * P) := by
        simp [mul_assoc]
      rw [hpoly, Polynomial.coeff_sub, show a + 1 + b = (a + b) + 1 by omega]
      change ((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * a) * (Polynomial.X + 1) ^ (2 * (b + 1))).coeff (a + b + 1) -
        ((4 : Polynomial ℤ) * Polynomial.X * P).coeff (a + b + 1) = _
      rw [h4P, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      rfl
    -- Clear denominator via ih (b+1) and ih b
    have ih1 := ih (b + 1)
    have ih0 := ih b
    -- Binomial identities in ℤ
    have hch1 : ((a + 1 + b).choose (a + 1) : ℤ) * ((a + 1 : ℕ) : ℤ) =
        ((a + b + 1 : ℕ) : ℤ) * ((a + b).choose a : ℤ) := by
      have hnat : (a + 1 + b).choose (a + 1) * (a + 1) = (a + b + 1) * (a + b).choose a := by
        rw [show a + 1 + b = (a + b) + 1 by omega]
        exact (Nat.add_one_mul_choose_eq (a + b) a).symm.trans (by ring)
      exact_mod_cast hnat
    have hch2 : ((a + (b + 1)).choose a : ℤ) * ((b + 1 : ℕ) : ℤ) =
        ((a + b + 1 : ℕ) : ℤ) * ((a + b).choose a : ℤ) := by
      have hnat : (a + (b + 1)).choose a * (b + 1) = (a + b + 1) * (a + b).choose a := by
        have h1 := Nat.choose_succ_right_eq (a + b + 1) a
        have h2 := Nat.add_one_mul_choose_eq (a + b) a
        rw [show a + (b + 1) = a + b + 1 by omega]
        have h3 : a + b + 1 - a = b + 1 := by omega
        rw [h3] at h1
        linarith
      exact_mod_cast hnat
    have hcb_a : ((2 * (a + 1)).choose (a + 1) : ℤ) * ((a + 1 : ℕ) : ℤ) =
        2 * (2 * (a : ℤ) + 1) * ((2 * a).choose a : ℤ) := by
      have hnat : (2 * (a + 1)).choose (a + 1) * (a + 1) = 2 * (2 * a + 1) * (2 * a).choose a := by
        have hcb := Nat.succ_mul_centralBinom_succ a
        simp only [Nat.centralBinom_eq_two_mul_choose] at hcb
        linarith
      exact_mod_cast hnat
    have hcb_b : ((2 * (b + 1)).choose (b + 1) : ℤ) * ((b + 1 : ℕ) : ℤ) =
        2 * (2 * (b : ℤ) + 1) * ((2 * b).choose b : ℤ) := by
      have hnat : (2 * (b + 1)).choose (b + 1) * (b + 1) = 2 * (2 * b + 1) * (2 * b).choose b := by
        have hcb := Nat.succ_mul_centralBinom_succ b
        simp only [Nat.centralBinom_eq_two_mul_choose] at hcb
        linarith
      exact_mod_cast hnat
    -- Multiply target by (a + 1) ≠ 0 and evaluate cleanly by calc
    have hnz : ((a + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hnz
    rw [hrec, pow_succ]
    push_cast at hch1 hch2 hcb_a hcb_b ⊢
    let g1 := (((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * a) * (Polynomial.X + 1) ^ (2 * (b + 1))).coeff (a + (b + 1)))
    let g0 := (((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * a) * (Polynomial.X + 1) ^ (2 * b)).coeff (a + b))
    have hstep1 : g1 * ((a + (b + 1)).choose a : ℤ) =
        (-1 : ℤ) ^ a * ((2 * a).choose a : ℤ) * ((2 * (b + 1)).choose (b + 1) : ℤ) := ih1
    have hstep0 : g0 * ((a + b).choose a : ℤ) =
        (-1 : ℤ) ^ a * ((2 * a).choose a : ℤ) * ((2 * b).choose b : ℤ) := ih0
    calc (g1 - 4 * g0) * ((a + 1 + b).choose (a + 1) : ℤ) * ((a : ℤ) + 1)
        = (g1 - 4 * g0) * (((a + 1 + b).choose (a + 1) : ℤ) * ((a : ℤ) + 1)) := by ring
      _ = (g1 - 4 * g0) * (((a : ℤ) + (b : ℤ) + 1) * ((a + b).choose a : ℤ)) := by rw [hch1]
      _ = g1 * (((a : ℤ) + (b : ℤ) + 1) * ((a + b).choose a : ℤ)) -
          4 * (g0 * ((a + b).choose a : ℤ)) * ((a : ℤ) + (b : ℤ) + 1) := by ring
      _ = g1 * (((a + (b + 1)).choose a : ℤ) * ((b : ℤ) + 1)) -
          4 * ((-1 : ℤ) ^ a * ((2 * a).choose a : ℤ) * ((2 * b).choose b : ℤ)) * ((a : ℤ) + (b : ℤ) + 1) := by
          rw [← hch2, hstep0]
      _ = (g1 * ((a + (b + 1)).choose a : ℤ)) * ((b : ℤ) + 1) -
          4 * ((-1 : ℤ) ^ a * ((2 * a).choose a : ℤ) * ((2 * b).choose b : ℤ)) * ((a : ℤ) + (b : ℤ) + 1) := by ring
      _ = (-1 : ℤ) ^ a * ((2 * a).choose a : ℤ) * (((2 * (b + 1)).choose (b + 1) : ℤ) * ((b : ℤ) + 1)) -
          4 * ((-1 : ℤ) ^ a * ((2 * a).choose a : ℤ) * ((2 * b).choose b : ℤ)) * ((a : ℤ) + (b : ℤ) + 1) := by
          rw [hstep1]; ring
      _ = (-1 : ℤ) ^ a * ((2 * a).choose a : ℤ) * (2 * (2 * (b : ℤ) + 1) * ((2 * b).choose b : ℤ)) -
          4 * ((-1 : ℤ) ^ a * ((2 * a).choose a : ℤ) * ((2 * b).choose b : ℤ)) * ((a : ℤ) + (b : ℤ) + 1) := by
          rw [hcb_b]
      _ = (-1 : ℤ) ^ a * (-1) * (2 * (2 * (a : ℤ) + 1) * ((2 * a).choose a : ℤ)) * ((2 * b).choose b : ℤ) := by
          ring
      _ = (-1 : ℤ) ^ a * (-1) * (((2 * (a + 1)).choose (a + 1) : ℤ) * ((a : ℤ) + 1)) * ((2 * b).choose b : ℤ) := by
          rw [← hcb_a]
      _ = (-1 : ℤ) ^ a * (-1) * ((2 * (a + 1)).choose (a + 1) : ℤ) * ((2 * b).choose b : ℤ) * ((a : ℤ) + 1) := by
          ring

private lemma choose_prod_eq (m j : ℕ) (hj : j ≤ m) :
    ((2 * m - j).choose j) * ((2 * (m - j)).choose (m - j)) =
    ((2 * m - j).choose (m - j)) * (m.choose j) := by
  have h := Nat.choose_mul (n := 2 * m - j) (k := m) (s := j) hj
  rw [show 2 * m - j - j = 2 * (m - j) by omega,
    Nat.choose_symm_of_eq_add (show 2 * m - j = m + (m - j) by omega)] at h
  exact h.symm

private lemma B_diag_eq_a (m : ℕ) : B (m + 1) (m + 1) = a (m + 1) := by
  unfold B a
  rw [if_neg (by omega)]
  simp only [Nat.add_sub_cancel]
  rw [c_S_eq (M₂ := 2 * m) (by omega) (by omega)]
  unfold S
  rw [c_sum]
  -- Expand q ^ r = ((px - py)^2 + (px + py))^r
  have hterm : ∀ r ∈ Finset.range (2 * m + 1),
      c (q ^ r) m m =
        ∑ j ∈ Finset.range (r + 1),
          ((r.choose j : ℤ)) *
          (if 2 * m = 2 * j + (r - j) then
            (((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * j) * (Polynomial.X + 1) ^ (r - j)).coeff m)
          else 0) := by
    intro r _
    have hq : q ^ r = ∑ j ∈ Finset.range (r + 1),
        Polynomial.C (Polynomial.C (r.choose j : ℤ)) * ((px - py) ^ (2 * j) * (px + py) ^ (r - j)) := by
      dsimp only [q]
      rw [show px + py + (px - py) ^ 2 = (px - py) ^ 2 + (px + py) by ring, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc : ((r.choose j : ℕ) : R) = Polynomial.C (Polynomial.C (r.choose j : ℤ)) := by simp
      rw [← pow_mul, hc]; ring
    rw [hq, c_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [c_smul_int, c_homog_pow]
    simp only [show m + m = 2 * m by omega]
  rw [Finset.sum_congr rfl hterm]
  -- Swap sums: only r = 2*m - j contributes for each j ≤ m!
  have hswap : ∑ r ∈ Finset.range (2 * m + 1), ∑ j ∈ Finset.range (r + 1),
      ((r.choose j : ℤ)) *
        (if 2 * m = 2 * j + (r - j) then
          (((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * j) * (Polynomial.X + 1) ^ (r - j)).coeff m)
        else 0) =
      ∑ j ∈ Finset.range (m + 1),
        (((2 * m - j).choose j : ℤ)) *
          (((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * j) * (Polynomial.X + 1) ^ (2 * (m - j))).coeff m) := by
    -- Extend inner sum to range (2*m + 1) with indicator j ≤ r, then swap!
    have hext : ∀ r ∈ Finset.range (2 * m + 1),
        ∑ j ∈ Finset.range (r + 1),
          ((r.choose j : ℤ)) *
            (if 2 * m = 2 * j + (r - j) then
              (((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * j) * (Polynomial.X + 1) ^ (r - j)).coeff m)
            else 0) =
        ∑ j ∈ Finset.range (2 * m + 1),
          if j ≤ r ∧ 2 * m = 2 * j + (r - j) then
            ((r.choose j : ℤ)) *
              (((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * j) * (Polynomial.X + 1) ^ (r - j)).coeff m)
          else 0 := by
      intro r hr
      rw [← Finset.sum_filter]
      have hsub : (Finset.range (2 * m + 1)).filter (fun j => j ≤ r ∧ 2 * m = 2 * j + (r - j)) ⊆
          Finset.range (r + 1) := by
        intro j hj; simp only [mem_filter, mem_range] at hj ⊢; omega
      symm
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hcond := (mem_filter.mp hj).2.2
        rw [if_pos hcond]
      · intro j hj hnot
        simp only [mem_filter, mem_range] at hj hnot
        have hne : 2 * m ≠ 2 * j + (r - j) := by omega
        rw [if_neg hne, mul_zero]
    rw [Finset.sum_congr rfl hext, Finset.sum_comm]
    -- Restrict outer sum from range (2*m + 1) to range (m + 1)
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ 2 * m + 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [Finset.sum_eq_single (2 * m - j)]
      · rw [if_pos ⟨by omega, by omega⟩, show 2 * m - j - j = 2 * (m - j) by omega]
      · intro r hr hne
        rw [if_neg (by intro ⟨h1, h2⟩; apply hne; omega)]
      · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
    · intro j hj hnot
      simp only [mem_range] at hj hnot
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [mem_range] at hr
      rw [if_neg (by omega)]
  rw [hswap]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hmid := middle_coeff_identity j (m - j)
  rw [show j + (m - j) = m by omega] at hmid
  have hch : (((2 * m - j).choose j : ℤ)) * (((2 * (m - j)).choose (m - j) : ℤ)) =
      (((2 * m - j).choose (m - j) : ℤ)) * ((m.choose j : ℤ)) := by
    exact_mod_cast choose_prod_eq m j hjm
  have hnz : (m.choose j : ℤ) ≠ 0 := by
    have := Nat.choose_pos hjm; positivity
  apply mul_right_cancel₀ hnz
  calc (((2 * m - j).choose j : ℤ)) *
        (((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * j) * (Polynomial.X + 1) ^ (2 * (m - j))).coeff m) *
        (m.choose j : ℤ)
      = (((2 * m - j).choose j : ℤ)) *
        ((((Polynomial.X - 1 : Polynomial ℤ) ^ (2 * j) * (Polynomial.X + 1) ^ (2 * (m - j))).coeff m) *
          (m.choose j : ℤ)) := by ring
    _ = (((2 * m - j).choose j : ℤ)) *
        ((-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) * ((2 * (m - j)).choose (m - j) : ℤ)) := by rw [hmid]
    _ = (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) *
        ((((2 * m - j).choose j : ℤ)) * ((2 * (m - j)).choose (m - j) : ℤ)) := by ring
    _ = (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) *
        ((((2 * m - j).choose (m - j) : ℤ)) * (m.choose j : ℤ)) := by rw [hch]
    _ = (-1 : ℤ) ^ j * (((2 * j).choose j : ℤ) *
        (((2 * (m + 1) - j - 2).choose (m + 1 - j - 1) : ℤ))) * (m.choose j : ℤ) := by
          rw [show 2 * (m + 1) - j - 2 = 2 * m - j by omega,
            show m + 1 - j - 1 = m - j by omega]
          ring

theorem proof_main : ∀ n : ℕ, 1 ≤ n → a n = T n n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [T_eq_B, B_diag_eq_a]

end OMA.S_oeis_a112521.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a112521.main :=
  OMA.S_oeis_a112521.Proof.proof_main
