import OMAStatements.S_oeis_a326604
import Mathlib

/-!
# Proof of OEIS A326604

Given `A : ℚ⟦X⟧` with `(3 - X) * A = 1 + 2 * PowerSeries.subst (X * A) A`:
1. Extracting coefficients shows `coeff 0 A = 1`, `coeff 1 A = 1`, and a
   recurrence expressing `coeff n A` as an integer polynomial in earlier
   coefficients, lifting `A` to `A_int : ℤ⟦X⟧` with `3 ∣ coeff n A_int`
   for all `n ≥ 2`.
2. Writing `A_int = 1 + X + C 3 * B` and cancelling `3` gives
   `A_int - 1 - X * A_int = 2 * subst (X * A_int) B` in `ℤ⟦X⟧`, which
   reduces modulo `3` to `subst (X + X ^ 2) B3 = X ^ 2` in `(ZMod 3)⟦X⟧`.
3. For each truncation index `m`, `P m = (1 + X) * R m` (where `R 0 = 1`
   and `R (m + 1) = (1 + X) * subst (X ^ 3) (R m)`) satisfies
   `subst (X + X ^ 2) (P m - (1 + 2 * X)) = X ^ 2 - (1 - X) * X ^ (3 ^ m)`
   by Freshman's dream in characteristic `3`. Uniqueness of solutions to
   `subst (X + X ^ 2) D = 0` below degree `3 ^ m` equates `coeff k B3`
   with `coeff k (P (y + 1)) = 2` for `k = 3 * y + 1 ≥ 4` when all base-3
   digits of `y` are at most `1`, yielding `coeff k A = 9 * z + 6`.
-/

namespace OMA.A326604Proof

open PowerSeries Finset

noncomputable section

private lemma isInt_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = (z : ℚ)) :
    ∃ z : ℤ, ∑ i ∈ s, f i = (z : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨z1, hz1⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨z2, hz2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨z1 + z2, by rw [hz1, hz2]; push_cast; ring⟩

private lemma isInt_coeff_pow {A : PowerSeries ℚ} :
    ∀ (m d : ℕ), (∀ j ≤ d, ∃ z : ℤ, coeff j A = (z : ℚ)) →
      ∃ z : ℤ, coeff d (A ^ m) = (z : ℚ)
  | 0, d, _ => by
    by_cases hd : d = 0
    · subst hd; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [coeff_one, hd]⟩
  | m + 1, d, hA => by
    rw [pow_succ, coeff_mul]
    refine isInt_sum (antidiagonal d) _ fun p hp => ?_
    have hpd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    obtain ⟨z1, hz1⟩ := isInt_coeff_pow m p.1 (fun j hj => hA j (by omega))
    obtain ⟨z2, hz2⟩ := hA p.2 (by omega)
    exact ⟨z1 * z2, by rw [hz1, hz2]; push_cast; ring⟩

private lemma coeff_X_mul_pow_lt {R : Type*} [CommRing R] (F : PowerSeries R) {n m : ℕ}
    (h : n < m) : coeff n ((X * F) ^ m) = 0 := by
  rw [mul_pow, coeff_X_pow_mul', if_neg (not_le.mpr h)]

private lemma coeff_X_mul_pow_self {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) :
    coeff n ((X * F) ^ n) = (constantCoeff F) ^ n := by
  rw [mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, map_pow]

private lemma coeff_X_mul_pow_ge {R : Type*} [CommRing R] (F : PowerSeries R) {n m : ℕ}
    (h : m ≤ n) : coeff n ((X * F) ^ m) = coeff (n - m) (F ^ m) := by
  rw [mul_pow, coeff_X_pow_mul', if_pos h]

private lemma coeff_subst_X_mul {R : Type*} [CommRing R] (F G : PowerSeries R) (n : ℕ) :
    coeff n (PowerSeries.subst (X * F) G) =
      ∑ m ∈ range (n + 1), coeff m G * coeff n ((X * F) ^ m) := by
  have hXF : HasSubst (X * F) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hXF, finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · simp [smul_eq_mul]
  · intro m hm
    by_contra hout
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hout
    change coeff m G • coeff n ((X * F) ^ m) ≠ 0 at hm
    rw [coeff_X_mul_pow_lt F (by omega), smul_zero] at hm
    exact hm rfl

private lemma coeff_zero_eq_one {A : PowerSeries ℚ}
    (hA : (3 - X) * A = 1 + 2 * PowerSeries.subst (X * A) A) :
    coeff 0 A = 1 := by
  have h0 := congrArg (coeff 0) hA
  have hL : coeff 0 ((3 - X) * A) = 3 * coeff 0 A := by
    have h3 : (3 - X : PowerSeries ℚ) = C 3 - X := by rw [← map_ofNat C 3]
    have hX0 : coeff 0 (X * A) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
    rw [h3, sub_mul, map_sub, coeff_C_mul, hX0, sub_zero]
  have hR : coeff 0 (1 + 2 * PowerSeries.subst (X * A) A) = 1 + 2 * coeff 0 A := by
    have h2 : (2 : PowerSeries ℚ) = C 2 := (map_ofNat C 2).symm
    rw [map_add, coeff_one, if_pos rfl, h2, coeff_C_mul, coeff_subst_X_mul]
    simp
  rw [hL, hR] at h0
  linarith

private lemma coeff_rec_rat {A : PowerSeries ℚ}
    (hA : (3 - X) * A = 1 + 2 * PowerSeries.subst (X * A) A) {n : ℕ} (hn : 1 ≤ n) :
    coeff n A = coeff (n - 1) A +
      2 * ∑ m ∈ Ico 1 n, coeff m A * coeff (n - m) (A ^ m) := by
  have h0 := coeff_zero_eq_one hA
  have hn_eq := congrArg (coeff n) hA
  have hL : coeff n ((3 - X) * A) = 3 * coeff n A - coeff (n - 1) A := by
    have h3 : (3 - X : PowerSeries ℚ) = C 3 - X := by rw [← map_ofNat C 3]
    have hs : n = (n - 1) + 1 := by omega
    rw [h3, sub_mul, map_sub, coeff_C_mul]
    conv_lhs => rhs; rw [hs, coeff_succ_X_mul]
  have hR_subst : coeff n (PowerSeries.subst (X * A) A) =
      coeff n A + ∑ m ∈ Ico 1 n, coeff m A * coeff (n - m) (A ^ m) := by
    rw [coeff_subst_X_mul, Finset.sum_range_succ, coeff_X_mul_pow_self,
      ← coeff_zero_eq_constantCoeff, h0, one_pow, mul_one]
    have hsplit : range n = insert 0 (Ico 1 n) := by
      ext m
      simp only [mem_range, mem_insert, mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hm0 : coeff 0 A * coeff n ((X * A) ^ 0) = 0 := by
      rw [pow_zero, coeff_one, if_neg (by omega), mul_zero]
    rw [hm0, zero_add, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := by
      have := Finset.mem_Ico.mp hm
      omega
    rw [coeff_X_mul_pow_ge A hmn]
  have hR : coeff n (1 + 2 * PowerSeries.subst (X * A) A) =
      2 * (coeff n A + ∑ m ∈ Ico 1 n, coeff m A * coeff (n - m) (A ^ m)) := by
    have h2 : (2 : PowerSeries ℚ) = C 2 := (map_ofNat C 2).symm
    rw [map_add, coeff_one, if_neg (by omega), zero_add, h2, coeff_C_mul, hR_subst]
  rw [hL, hR] at hn_eq
  linarith

private lemma coeff_isInt {A : PowerSeries ℚ}
    (hA : (3 - X) * A = 1 + 2 * PowerSeries.subst (X * A) A) :
    ∀ n : ℕ, ∃ z : ℤ, coeff n A = (z : ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, coeff_zero_eq_one hA⟩
    · rw [coeff_rec_rat hA hn]
      obtain ⟨z0, hz0⟩ := ih (n - 1) (by omega)
      have hsum : ∃ z1 : ℤ,
          ∑ m ∈ Ico 1 n, coeff m A * coeff (n - m) (A ^ m) = (z1 : ℚ) := by
        refine isInt_sum (Ico 1 n) _ fun m hm => ?_
        have hm_b := Finset.mem_Ico.mp hm
        obtain ⟨zm, hzm⟩ := ih m hm_b.2
        obtain ⟨zp, hzp⟩ := isInt_coeff_pow m (n - m) fun j hj => ih j (by omega)
        exact ⟨zm * zp, by rw [hzm, hzp]; push_cast; ring⟩
      obtain ⟨z1, hz1⟩ := hsum
      exact ⟨z0 + 2 * z1, by rw [hz0, hz1]; push_cast; ring⟩

private lemma three_dvd_coeff_int {A_int : PowerSeries ℤ}
    (h0 : coeff 0 A_int = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      coeff n A_int = coeff (n - 1) A_int +
        2 * ∑ m ∈ Ico 1 n, coeff m A_int * coeff (n - m) (A_int ^ m)) :
    ∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ coeff n A_int := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn2
    by_cases hn3 : n = 2
    · subst hn3
      rw [hrec 2 (by omega)]
      have h1 : coeff 1 A_int = 1 := by
        rw [hrec 1 (by omega)]
        simp [h0]
      have hico : Ico 1 2 = {1} := by decide
      rw [hico, Finset.sum_singleton, show 2 - 1 = 1 from rfl, pow_one, h1]
      norm_num
    · have hn_ge3 : 3 ≤ n := by omega
      rw [hrec n (by omega)]
      have hdvd_prev : (3 : ℤ) ∣ coeff (n - 1) A_int := ih (n - 1) (by omega) (by omega)
      have hdvd_sum : (3 : ℤ) ∣
          ∑ m ∈ Ico 1 n, coeff m A_int * coeff (n - m) (A_int ^ m) := by
        refine Finset.dvd_sum fun m hm => ?_
        have hm_b := Finset.mem_Ico.mp hm
        by_cases hm1 : m = 1
        · subst hm1
          rw [pow_one]
          exact dvd_mul_of_dvd_right (ih (n - 1) (by omega) (by omega)) _
        · have hdvd_m : (3 : ℤ) ∣ coeff m A_int := ih m hm_b.2 (by omega)
          exact dvd_mul_of_dvd_left hdvd_m _
      exact dvd_add hdvd_prev (dvd_mul_of_dvd_right hdvd_sum 2)

private lemma subst_X_add_X_sq_unique {D : PowerSeries (ZMod 3)} {N : ℕ}
    (hD : ∀ n < N, coeff n (PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3)) D) = (0 : ZMod 3)) :
    ∀ n < N, coeff n D = 0 := by
  have hT : HasSubst (X + X ^ 2 : PowerSeries (ZMod 3)) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hTpow : ∀ m : ℕ, (X + X ^ 2 : PowerSeries (ZMod 3)) ^ m = X ^ m * (1 + X) ^ m := by
    intro m
    rw [show (X + X ^ 2 : PowerSeries (ZMod 3)) = X * (1 + X) by ring, mul_pow]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnN
    have hcoeff := hD n hnN
    rw [coeff_subst' hT, finsum_eq_sum_of_support_subset (s := {n})] at hcoeff
    · simp only [Finset.sum_singleton, smul_eq_mul] at hcoeff
      have hTn : coeff n ((X + X ^ 2 : PowerSeries (ZMod 3)) ^ n) = 1 := by
        rw [hTpow n, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
          coeff_zero_eq_constantCoeff, map_pow, map_add, map_one, constantCoeff_X,
          add_zero, one_pow]
      rwa [hTn, mul_one] at hcoeff
    · intro m hm
      by_contra hout
      simp only [Finset.mem_coe, Finset.mem_singleton] at hout
      change coeff m D • coeff n ((X + X ^ 2 : PowerSeries (ZMod 3)) ^ m) ≠ 0 at hm
      rcases lt_trichotomy m n with hlt | heq | hgt
      · rw [ih m hlt (by omega), zero_smul] at hm
        exact hm rfl
      · exact hout heq
      · rw [hTpow m, coeff_X_pow_mul', if_neg (not_le.mpr hgt), smul_zero] at hm
        exact hm rfl

private def R : ℕ → PowerSeries (ZMod 3)
  | 0 => 1
  | m + 1 => (1 + X) * PowerSeries.subst (X ^ 3 : PowerSeries (ZMod 3)) (R m)

private def P (m : ℕ) : PowerSeries (ZMod 3) := (1 + X) * R m

private lemma three_eq_zero_ps : (3 : PowerSeries (ZMod 3)) = 0 := by
  rw [← map_ofNat C 3]
  have h : (3 : ZMod 3) = 0 := rfl
  rw [h, map_zero]

private lemma add_pow_three_ps (a b : PowerSeries (ZMod 3)) : (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  calc
    (a + b) ^ 3 = a ^ 3 + 3 * (a ^ 2 * b + a * b ^ 2) + b ^ 3 := by ring
    _ = a ^ 3 + b ^ 3 := by rw [three_eq_zero_ps, zero_mul, add_zero]

private lemma subst_X_add_X_sq_comm_X_pow3 (F : PowerSeries (ZMod 3)) :
    PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3))
        (PowerSeries.subst (X ^ 3 : PowerSeries (ZMod 3)) F) =
      PowerSeries.subst (X ^ 3 : PowerSeries (ZMod 3))
        (PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3)) F) := by
  have hT : HasSubst (X + X ^ 2 : PowerSeries (ZMod 3)) := HasSubst.of_constantCoeff_zero' (by simp)
  have hX3 : HasSubst (X ^ 3 : PowerSeries (ZMod 3)) := HasSubst.X_pow (by decide : (3 : ℕ) ≠ 0)
  rw [subst_comp_subst_apply hX3 hT F, subst_comp_subst_apply hT hX3 F]
  have h1 : PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3)) (X ^ 3 : PowerSeries (ZMod 3)) =
      X ^ 3 + X ^ 6 := by
    rw [← coe_substAlgHom hT, map_pow, substAlgHom_X, add_pow_three_ps, ← pow_mul]
  have h2 : PowerSeries.subst (X ^ 3 : PowerSeries (ZMod 3)) (X + X ^ 2 : PowerSeries (ZMod 3)) =
      X ^ 3 + X ^ 6 := by
    rw [← coe_substAlgHom hX3, map_add, map_pow, substAlgHom_X, ← pow_mul]
  rw [h1, h2]

private lemma one_sub_X_mul_subst_R (m : ℕ) :
    (1 - X) * PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3)) (R m) = 1 - X ^ (3 ^ m) := by
  have hT : HasSubst (X + X ^ 2 : PowerSeries (ZMod 3)) := HasSubst.of_constantCoeff_zero' (by simp)
  have hX3 : HasSubst (X ^ 3 : PowerSeries (ZMod 3)) := HasSubst.X_pow (by decide : (3 : ℕ) ≠ 0)
  induction m with
  | zero =>
    change (1 - X) * PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3)) 1 = 1 - X ^ (3 ^ 0)
    rw [← coe_substAlgHom hT, map_one, mul_one, pow_zero, pow_one]
  | succ m ih =>
    change (1 - X) * PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3))
      ((1 + X) * PowerSeries.subst (X ^ 3 : PowerSeries (ZMod 3)) (R m)) = 1 - X ^ (3 ^ (m + 1))
    rw [← coe_substAlgHom hT, map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom,
      subst_X_add_X_sq_comm_X_pow3]
    have h1T : (1 - X : PowerSeries (ZMod 3)) * (1 + (X + X ^ 2)) =
        PowerSeries.subst (X ^ 3 : PowerSeries (ZMod 3)) (1 - X : PowerSeries (ZMod 3)) := by
      have hs : PowerSeries.subst (X ^ 3 : PowerSeries (ZMod 3)) (1 - X : PowerSeries (ZMod 3)) =
          1 - X ^ 3 := by
        rw [← coe_substAlgHom hX3, map_sub, map_one, substAlgHom_X]
      rw [hs]
      ring
    rw [← mul_assoc, h1T, ← coe_substAlgHom hX3, ← map_mul, coe_substAlgHom, ih]
    rw [← coe_substAlgHom hX3, map_sub, map_one, map_pow, substAlgHom_X,
      ← pow_mul, mul_comm 3 (3 ^ m), ← pow_succ]

private lemma subst_X_add_X_sq_P (m : ℕ) :
    PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3)) (P m) = (1 - X) * (1 - X ^ (3 ^ m)) := by
  have hT : HasSubst (X + X ^ 2 : PowerSeries (ZMod 3)) := HasSubst.of_constantCoeff_zero' (by simp)
  dsimp only [P]
  rw [← coe_substAlgHom hT, map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom]
  have hsq : (1 + (X + X ^ 2) : PowerSeries (ZMod 3)) = (1 - X) ^ 2 := by
    calc
      (1 + (X + X ^ 2) : PowerSeries (ZMod 3)) = (1 - X) ^ 2 + 3 * X := by ring
      _ = (1 - X) ^ 2 := by rw [three_eq_zero_ps, zero_mul, add_zero]
  rw [hsq, pow_two, mul_assoc, one_sub_X_mul_subst_R]

private lemma subst_X_add_X_sq_P_sub (m : ℕ) :
    PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3)) (P m - (1 + 2 * X : PowerSeries (ZMod 3))) =
      (X ^ 2 : PowerSeries (ZMod 3)) - (1 - X) * X ^ (3 ^ m) := by
  have hT : HasSubst (X + X ^ 2 : PowerSeries (ZMod 3)) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [← coe_substAlgHom hT, map_sub, coe_substAlgHom, subst_X_add_X_sq_P]
  have hlin : PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3))
      (1 + 2 * X : PowerSeries (ZMod 3)) = 1 - X - X ^ 2 := by
    rw [← coe_substAlgHom hT, map_add, map_one, map_mul, map_ofNat, substAlgHom_X]
    calc
      (1 + 2 * (X + X ^ 2) : PowerSeries (ZMod 3)) = 1 - X - X ^ 2 + 3 * (X + X ^ 2) := by ring
      _ = 1 - X - X ^ 2 := by rw [three_eq_zero_ps, zero_mul, add_zero]
  rw [hlin]
  ring

private lemma coeff_subst_X_pow3_mul (G : PowerSeries (ZMod 3)) (y : ℕ) :
    coeff (3 * y) (PowerSeries.subst (X ^ 3 : PowerSeries (ZMod 3)) G) = coeff y G := by
  have hX3 : HasSubst (X ^ 3 : PowerSeries (ZMod 3)) := HasSubst.X_pow (by decide : (3 : ℕ) ≠ 0)
  rw [coeff_subst' hX3, finsum_eq_sum_of_support_subset (s := {y})]
  · simp only [Finset.sum_singleton, smul_eq_mul, ← pow_mul, coeff_X_pow, ↓reduceIte, mul_one]
  · intro j hj
    by_contra hout
    simp only [Finset.mem_coe, Finset.mem_singleton] at hout
    change coeff j G • coeff (3 * y) ((X ^ 3) ^ j) ≠ 0 at hj
    rw [← pow_mul, coeff_X_pow, if_neg (by omega), smul_zero] at hj
    exact hj rfl

private lemma coeff_subst_X_pow3_not_dvd (G : PowerSeries (ZMod 3)) {n : ℕ}
    (hn : ¬ 3 ∣ n) :
    coeff n (PowerSeries.subst (X ^ 3 : PowerSeries (ZMod 3)) G) = 0 := by
  have hX3 : HasSubst (X ^ 3 : PowerSeries (ZMod 3)) := HasSubst.X_pow (by decide : (3 : ℕ) ≠ 0)
  rw [coeff_subst' hX3]
  apply finsum_eq_zero_of_forall_eq_zero
  intro j
  change coeff j G • coeff n ((X ^ 3 : PowerSeries (ZMod 3)) ^ j) = 0
  have hne : n ≠ 3 * j := fun h => hn ⟨j, h⟩
  rw [← pow_mul, coeff_X_pow, if_neg hne, smul_zero]

private lemma coeff_R_eq_one :
    ∀ m y : ℕ, y < 3 ^ m → (∀ d ∈ Nat.digits 3 y, d ≤ 1) → coeff y (R m) = 1
  | 0, y, hy, _ => by
    have hy0 : y = 0 := by simpa using hy
    subst hy0
    simp [R]
  | m + 1, y, hy, hdig => by
    let H : PowerSeries (ZMod 3) := PowerSeries.subst (X ^ 3 : PowerSeries (ZMod 3)) (R m)
    have hR : R (m + 1) = H + X * H := by
      dsimp only [R, H]
      ring
    rw [hR, map_add]
    by_cases hy0 : y = 0
    · subst hy0
      have hX0 : coeff 0 (X * H) = 0 := by
        rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
      rw [hX0, add_zero]
      change coeff (3 * 0) H = 1
      rw [coeff_subst_X_pow3_mul]
      exact coeff_R_eq_one m 0 (by positivity) (fun _ h => by simp at h)
    · have hdef : Nat.digits 3 y = y % 3 :: Nat.digits 3 (y / 3) :=
        Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hy0)
      have hmod_le : y % 3 ≤ 1 := hdig (y % 3) (by rw [hdef]; simp)
      have hdiv_dig : ∀ d ∈ Nat.digits 3 (y / 3), d ≤ 1 :=
        fun d hd => hdig d (by rw [hdef]; exact List.mem_cons_of_mem _ hd)
      have hdiv_lt : y / 3 < 3 ^ m := by
        rw [pow_succ'] at hy
        exact Nat.div_lt_of_lt_mul hy
      have hih : coeff (y / 3) (R m) = 1 := coeff_R_eq_one m (y / 3) hdiv_lt hdiv_dig
      have hsucc : y = (y - 1) + 1 := by omega
      rcases Nat.lt_or_eq_of_le hmod_le with hmod0 | hmod1
      · have hy3 : y = 3 * (y / 3) := by omega
        have hndiv : ¬ 3 ∣ (y - 1) := by omega
        conv_lhs =>
          lhs; rw [hy3]
        conv_lhs =>
          rhs; rw [hsucc]
        rw [coeff_subst_X_pow3_mul, coeff_succ_X_mul, coeff_subst_X_pow3_not_dvd _ hndiv,
          add_zero, hih]
      · have hy3 : y - 1 = 3 * (y / 3) := by omega
        have hndiv : ¬ 3 ∣ y := by omega
        rw [coeff_subst_X_pow3_not_dvd _ hndiv, zero_add]
        conv_lhs => rw [hsucc]
        rw [coeff_succ_X_mul, show y - 1 = 3 * (y / 3) from hy3, coeff_subst_X_pow3_mul, hih]

private lemma coeff_P_succ (m y : ℕ) :
    coeff (3 * y + 1) (P (m + 1)) = 2 * coeff y (R m) := by
  let H : PowerSeries (ZMod 3) := PowerSeries.subst (X ^ 3 : PowerSeries (ZMod 3)) (R m)
  have hP : P (m + 1) = H + C (2 : ZMod 3) * (X * H) + X ^ 2 * H := by
    dsimp only [P, R, H]
    rw [map_ofNat C 2]
    ring
  rw [hP, map_add, map_add, coeff_C_mul]
  have h1 : coeff (3 * y + 1) H = 0 := coeff_subst_X_pow3_not_dvd _ (by omega)
  have h2 : coeff (3 * y + 1) (X * H) = coeff y (R m) := by
    rw [coeff_succ_X_mul]
    exact coeff_subst_X_pow3_mul (R m) y
  have h3 : coeff (3 * y + 1) (X ^ 2 * H) = 0 := by
    by_cases hy0 : y = 0
    · subst hy0
      rw [coeff_X_pow_mul', if_neg (by omega)]
    · rw [coeff_X_pow_mul', if_pos (by omega)]
      exact coeff_subst_X_pow3_not_dvd _ (by omega)
  rw [h1, h2, h3, zero_add, add_zero]

private lemma lt_three_pow_self (n : ℕ) : n < 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    omega

private lemma coeff_k_eq_9z_add_6 (A : PowerSeries ℚ)
    (hA : (3 - X) * A = 1 + 2 * PowerSeries.subst (X * A) A)
    {k : ℕ} (hk : OMA.S_oeis_a326604.InA191107 k) (hk1 : k ≠ 1) :
    ∃ z : ℤ, coeff k A = 9 * z + 6 := by
  obtain ⟨y, rfl, hdig⟩ := hk
  have hy1 : 1 ≤ y := by omega
  have hInt := coeff_isInt hA
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hex_A_int : ∃ A_int : PowerSeries ℤ, A_int.map φ = A := by
    refine ⟨PowerSeries.mk fun n => Classical.choose (hInt n), PowerSeries.ext fun n => ?_⟩
    rw [coeff_map, coeff_mk]
    exact (Classical.choose_spec (hInt n)).symm
  obtain ⟨A_int, hA_eq⟩ := hex_A_int
  have h0_int : coeff 0 A_int = 1 := by
    apply Int.cast_injective (α := ℚ)
    change φ (coeff 0 A_int) = 1
    rw [← coeff_map, hA_eq, coeff_zero_eq_one hA]
  have h1_int : coeff 1 A_int = 1 := by
    apply Int.cast_injective (α := ℚ)
    change φ (coeff 1 A_int) = 1
    rw [← coeff_map, hA_eq, coeff_rec_rat hA (by omega)]
    simp [coeff_zero_eq_one hA]
  have hrec_int : ∀ n : ℕ, 1 ≤ n →
      coeff n A_int = coeff (n - 1) A_int +
        2 * ∑ m ∈ Ico 1 n, coeff m A_int * coeff (n - m) (A_int ^ m) := by
    intro n hn
    apply Int.cast_injective (α := ℚ)
    have hq := coeff_rec_rat hA hn
    rw [← hA_eq] at hq
    have hc : ∀ j : ℕ, ((coeff j A_int : ℤ) : ℚ) = coeff j (A_int.map φ) := fun j => by
      rw [coeff_map]
      rfl
    have hcp : ∀ j m : ℕ, ((coeff j (A_int ^ m) : ℤ) : ℚ) = coeff j ((A_int.map φ) ^ m) := by
      intro j m
      rw [← map_pow (PowerSeries.map φ) A_int m, coeff_map]
      rfl
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, hc, hcp] using hq
  have h3dvd := three_dvd_coeff_int h0_int hrec_int
  have hA_int_eq : (3 - X) * A_int = 1 + 2 * PowerSeries.subst (X * A_int) A_int := by
    have hmap : PowerSeries.map φ ((3 - X) * A_int) =
        PowerSeries.map φ (1 + 2 * PowerSeries.subst (X * A_int) A_int) := by
      have hXA_int : HasSubst (X * A_int) := HasSubst.of_constantCoeff_zero' (by simp)
      have h3phi : PowerSeries.map φ 3 = 3 := by
        rw [← map_ofNat C 3, map_C]
        rfl
      have h2phi : PowerSeries.map φ 2 = 2 := by
        rw [← map_ofNat C 2, map_C]
        rfl
      have hXA_map : PowerSeries.map φ (X * A_int) = X * A := by
        rw [map_mul (PowerSeries.map φ), map_X, hA_eq]
      have hm1 : PowerSeries.map φ ((3 - X) * A_int) = (3 - X) * A := by
        rw [map_mul (PowerSeries.map φ), map_sub (PowerSeries.map φ), map_X, h3phi, hA_eq]
      have hm2 : PowerSeries.map φ (1 + 2 * PowerSeries.subst (X * A_int) A_int) =
          1 + 2 * PowerSeries.subst (X * A) A := by
        have hms : PowerSeries.map φ (PowerSeries.subst (X * A_int) A_int) =
            PowerSeries.subst (X * A) A := by
          have h : PowerSeries.map φ (PowerSeries.subst (X * A_int) A_int) =
              PowerSeries.subst (PowerSeries.map φ (X * A_int)) (PowerSeries.map φ A_int) :=
            PowerSeries.map_subst hXA_int A_int
          rw [h, hXA_map, hA_eq]
        rw [map_add (PowerSeries.map φ), map_one (PowerSeries.map φ),
          map_mul (PowerSeries.map φ), h2phi, hms]
      rw [hm1, hm2, hA]
    apply PowerSeries.ext
    intro n
    apply Int.cast_injective (α := ℚ)
    change φ (coeff n _) = φ (coeff n _)
    rw [← coeff_map, ← coeff_map]
    exact congrArg (coeff n) hmap
  have hex_B : ∃ B : PowerSeries ℤ, ∀ m : ℕ, coeff m B = if m < 2 then 0 else coeff m A_int / 3 :=
    ⟨PowerSeries.mk fun n => if n < 2 then 0 else coeff n A_int / 3, fun m => coeff_mk m _⟩
  obtain ⟨B, hB_coeff⟩ := hex_B
  have hAB : A_int = 1 + X + C (3 : ℤ) * B := by
    apply PowerSeries.ext
    intro n
    rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · rw [map_add, map_add, coeff_one, if_pos rfl, coeff_X, if_neg (by omega),
          coeff_C_mul, hB_coeff, if_pos (by omega), mul_zero, add_zero, add_zero, h0_int]
      · rw [map_add, map_add, coeff_one, if_neg (by omega), coeff_X, if_pos rfl,
          coeff_C_mul, hB_coeff, if_pos (by omega), mul_zero, zero_add, add_zero, h1_int]
    · have hne0 : n ≠ 0 := by omega
      have hne1 : n ≠ 1 := by omega
      have hnnot : ¬ n < 2 := by omega
      rw [map_add, map_add, coeff_one, if_neg hne0, coeff_X, if_neg hne1,
        coeff_C_mul, hB_coeff, if_neg hnnot, zero_add, zero_add]
      exact (Int.mul_ediv_cancel' (h3dvd n hn2)).symm
  have hB_eq : A_int - 1 - X * A_int = 2 * PowerSeries.subst (X * A_int) B := by
    have hXA_int : HasSubst (X * A_int) := HasSubst.of_constantCoeff_zero' (by simp)
    have hsub_A : PowerSeries.subst (X * A_int) A_int =
        1 + X * A_int + C (3 : ℤ) * PowerSeries.subst (X * A_int) B := by
      rw [← coe_substAlgHom hXA_int]
      conv_lhs => rhs; rw [hAB]
      rw [map_add, map_add, map_one, substAlgHom_X, map_mul, coe_substAlgHom, subst_C]
      rfl
    have h3eq : C (3 : ℤ) * (A_int - 1 - X * A_int) =
        C (3 : ℤ) * (2 * PowerSeries.subst (X * A_int) B) := by
      have hmain := hA_int_eq
      rw [hsub_A] at hmain
      have hc3 : C (3 : ℤ) = (3 : PowerSeries ℤ) := by simp
      rw [hc3]
      calc
        3 * (A_int - 1 - X * A_int) = (3 - X) * A_int - 3 - 2 * X * A_int := by ring
        _ = (1 + 2 * (1 + X * A_int + C 3 * PowerSeries.subst (X * A_int) B)) -
              3 - 2 * X * A_int := by rw [hmain]
        _ = 3 * (2 * PowerSeries.subst (X * A_int) B) := by rw [hc3]; ring
    apply PowerSeries.ext
    intro n
    have hcn := congrArg (coeff n) h3eq
    rw [coeff_C_mul, coeff_C_mul] at hcn
    exact Int.eq_of_mul_eq_mul_left (by decide : (3 : ℤ) ≠ 0) hcn
  let π : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
  set B3 : PowerSeries (ZMod 3) := B.map π
  have hA3 : A_int.map π = 1 + X := by
    rw [hAB, map_add (PowerSeries.map π), map_add (PowerSeries.map π),
      map_one (PowerSeries.map π), map_X, map_mul (PowerSeries.map π), map_C]
    have h3pi : π 3 = 0 := rfl
    rw [h3pi, map_zero, zero_mul, add_zero]
  have hsubst_B3 : PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3)) B3 = X ^ 2 := by
    have hXA_int : HasSubst (X * A_int) := HasSubst.of_constantCoeff_zero' (by simp)
    have hmap := congrArg (PowerSeries.map π) hB_eq
    have hmL : PowerSeries.map π (A_int - 1 - X * A_int) = -(X ^ 2) := by
      rw [map_sub (PowerSeries.map π), map_sub (PowerSeries.map π),
        map_one (PowerSeries.map π), map_mul (PowerSeries.map π), map_X, hA3]
      ring
    have hmR : PowerSeries.map π (2 * PowerSeries.subst (X * A_int) B) =
        -(PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3)) B3) := by
      have hXA_pi : PowerSeries.map π (X * A_int) = X + X ^ 2 := by
        rw [map_mul (PowerSeries.map π), map_X, hA3]
        ring
      have h2pi : PowerSeries.map π 2 = (2 : PowerSeries (ZMod 3)) := by
        rw [← map_ofNat C 2, map_C]
        rfl
      have h2neg : (2 : PowerSeries (ZMod 3)) = -1 := by
        rw [← map_ofNat C 2]
        have h : (2 : ZMod 3) = -1 := rfl
        rw [h, map_neg, map_one]
      have hms : PowerSeries.map π (PowerSeries.subst (X * A_int) B) =
          PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3)) B3 := by
        have h : PowerSeries.map π (PowerSeries.subst (X * A_int) B) =
            PowerSeries.subst (PowerSeries.map π (X * A_int)) (PowerSeries.map π B) :=
          PowerSeries.map_subst hXA_int B
        rw [h, hXA_pi]
      rw [map_mul (PowerSeries.map π), h2pi, hms, h2neg, neg_one_mul]
    rw [hmL, hmR] at hmap
    exact (neg_inj.mp hmap).symm
  set M : ℕ := y + 1
  have hk_lt : 3 * y + 1 < 3 ^ M := by
    have hylt : y < 3 ^ y := lt_three_pow_self y
    dsimp only [M]
    rw [pow_succ']
    omega
  have hdiff_subst : ∀ n < 3 ^ M,
      coeff n (PowerSeries.subst (X + X ^ 2 : PowerSeries (ZMod 3))
        (B3 - (P M - (1 + 2 * X : PowerSeries (ZMod 3))))) = (0 : ZMod 3) := by
    intro n hn
    have hT : HasSubst (X + X ^ 2 : PowerSeries (ZMod 3)) :=
      HasSubst.of_constantCoeff_zero' (by simp)
    rw [← coe_substAlgHom hT, map_sub, coe_substAlgHom, hsubst_B3, subst_X_add_X_sq_P_sub]
    have hsub : (X ^ 2 : PowerSeries (ZMod 3)) - (X ^ 2 - (1 - X) * X ^ (3 ^ M)) =
        X ^ (3 ^ M) * (1 - X) := by ring
    rw [hsub, coeff_X_pow_mul', if_neg (not_le.mpr hn)]
  have hB3_eq := subst_X_add_X_sq_unique hdiff_subst (3 * y + 1) hk_lt
  have hcoeff_B3 : coeff (3 * y + 1) B3 = 2 := by
    have hsub0 : coeff (3 * y + 1) B3 - coeff (3 * y + 1) (P M - (1 + 2 * X)) = 0 := by
      rwa [← map_sub]
    have hlin0 : coeff (3 * y + 1) (1 + 2 * X : PowerSeries (ZMod 3)) = 0 := by
      have h2 : (2 : PowerSeries (ZMod 3)) = C 2 := (map_ofNat C 2).symm
      rw [map_add, coeff_one, if_neg (by omega), zero_add, h2, coeff_C_mul, coeff_X,
        if_neg (by omega), mul_zero]
    have hPM : coeff (3 * y + 1) (P M) = 2 := by
      dsimp only [M]
      rw [coeff_P_succ, coeff_R_eq_one y y (lt_three_pow_self y) hdig, mul_one]
    rw [sub_eq_zero] at hsub0
    rw [hsub0, map_sub, hlin0, sub_zero, hPM]
  have hB_zmod : ((coeff (3 * y + 1) B : ℤ) : ZMod 3) = 2 := by
    change π (coeff (3 * y + 1) B) = 2
    rw [← coeff_map]
    exact hcoeff_B3
  have hdvd3 : (3 : ℤ) ∣ coeff (3 * y + 1) B - 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    simp [hB_zmod]
  obtain ⟨z, hz⟩ := hdvd3
  have hB_z : coeff (3 * y + 1) B = 3 * z + 2 := by omega
  have hA_z : coeff (3 * y + 1) A_int = 9 * z + 6 := by
    have hc := congrArg (coeff (3 * y + 1)) hAB
    have hge4 : 2 ≤ 3 * y + 1 := by omega
    rw [map_add, map_add, coeff_one, if_neg (by omega), coeff_X, if_neg (by omega),
      coeff_C_mul, zero_add, zero_add, hB_z] at hc
    omega
  refine ⟨z, ?_⟩
  rw [← hA_eq, coeff_map]
  change ((coeff (3 * y + 1) A_int : ℤ) : ℚ) = 9 * (z : ℚ) + 6
  rw [hA_z]
  push_cast
  ring

end

end OMA.A326604Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a326604.main := by
  intro A hA k hk hk1
  exact OMA.A326604Proof.coeff_k_eq_9z_add_6 A hA hk hk1
