import OMAStatements.S_oeis_a395838

/-!
# Proof of OEIS A395838 conjecture

We construct for every `n ≥ 2` the integer power series `F` satisfying
`F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n)`, and prove by a positive-coefficient
Catalan/binomial-shift majorant argument that `F` must have a negative coefficient.
-/

namespace OeisA395838Proof

open scoped BigOperators Topology
open PowerSeries Filter Finset Finset.HasAntidiagonal

section Existence

private lemma coeff_X_pow_mul_eq {R : Type*} [Semiring R] (m k : ℕ) (f : PowerSeries R) :
    coeff k ((X : PowerSeries R) ^ m * f) = if m ≤ k then coeff (k - m) f else 0 := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    cases k with
    | zero =>
      simp
    | succ j =>
      rw [coeff_succ_X_mul, ih j]
      by_cases hm : m ≤ j
      · have hsm : m + 1 ≤ j + 1 := Nat.succ_le_succ hm
        rw [if_pos hm, if_pos hsm, Nat.succ_sub_succ]
      · have hnsm : ¬ (m + 1 ≤ j + 1) := by omega
        rw [if_neg hm, if_neg hnsm]

private lemma coeff_mul_congr {R : Type*} [Semiring R] {d : ℕ} {A B C D : PowerSeries R}
    (hAB : ∀ i ≤ d, coeff i A = coeff i B) (hCD : ∀ i ≤ d, coeff i C = coeff i D) :
    ∀ i ≤ d, coeff i (A * C) = coeff i (B * D) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hsum : ij.1 + ij.2 = i := mem_antidiagonal.mp hij
  have h1 : ij.1 ≤ d := by omega
  have h2 : ij.2 ≤ d := by omega
  rw [hAB ij.1 h1, hCD ij.2 h2]

private lemma coeff_pow_congr {R : Type*} [Semiring R] {d : ℕ} {A B : PowerSeries R}
    (hAB : ∀ i ≤ d, coeff i A = coeff i B) (m : ℕ) :
    ∀ i ≤ d, coeff i (A ^ m) = coeff i (B ^ m) := by
  induction m with
  | zero => intro i _; simp
  | succ m ih =>
    intro i hi
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr ih hAB i hi

private noncomputable def iterOp (n : ℕ) (g : PowerSeries ℤ) : PowerSeries ℤ :=
  1 + X * g ^ 2 - X ^ n * g ^ (2 * n)

private lemma iterOp_congr {n d : ℕ} (hn : 1 ≤ n) {A B : PowerSeries ℤ}
    (hAB : ∀ i ≤ d, coeff i A = coeff i B) :
    ∀ i ≤ d + 1, coeff i (iterOp n A) = coeff i (iterOp n B) := by
  intro i hi
  unfold iterOp
  rw [map_sub, map_add, map_sub, map_add]
  cases i with
  | zero =>
    have h1 : coeff 0 (X ^ n * A ^ (2 * n)) = 0 := by
      rw [coeff_X_pow_mul_eq, if_neg (by omega)]
    have h2 : coeff 0 (X ^ n * B ^ (2 * n)) = 0 := by
      rw [coeff_X_pow_mul_eq, if_neg (by omega)]
    simp [h1, h2]
  | succ j =>
    have hj : j ≤ d := by omega
    rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_pow_congr hAB 2 j hj]
    rw [coeff_X_pow_mul_eq, coeff_X_pow_mul_eq]
    by_cases hnj : n ≤ j + 1
    · rw [if_pos hnj, if_pos hnj, coeff_pow_congr hAB (2 * n) (j + 1 - n) (by omega)]
    · rw [if_neg hnj, if_neg hnj]

private noncomputable def iterG (n : ℕ) : ℕ → PowerSeries ℤ
  | 0 => 1
  | k + 1 => iterOp n (iterG n k)

private lemma iterG_step (n : ℕ) (hn : 1 ≤ n) :
    ∀ k i, i ≤ k → coeff i (iterG n (k + 1)) = coeff i (iterG n k) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    change coeff 0 (iterOp n 1) = coeff 0 (1 : PowerSeries ℤ)
    unfold iterOp
    rw [map_sub, map_add, coeff_X_pow_mul_eq, if_neg (by omega)]
    simp
  | succ k ih =>
    intro i hi
    change coeff i (iterOp n (iterG n (k + 1))) = coeff i (iterOp n (iterG n k))
    exact iterOp_congr hn ih i hi

private lemma iterG_stable (n : ℕ) (hn : 1 ≤ n) :
    ∀ k m, k ≤ m → coeff k (iterG n m) = coeff k (iterG n k) := by
  intro k m hkm
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · rw [iterG_step n hn m k (by omega), ih (by omega)]

private noncomputable def solF (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => coeff k (iterG n k)

private lemma solF_eq {n : ℕ} (hn : 1 ≤ n) : solF n = iterOp n (solF n) := by
  ext k
  have hagree : ∀ i ≤ k, coeff i (solF n) = coeff i (iterG n k) := by
    intro i hi
    unfold solF
    rw [coeff_mk]
    exact (iterG_stable n hn i k hi).symm
  have hstep := iterOp_congr hn hagree k (by omega)
  rw [hstep]
  change _ = coeff k (iterG n (k + 1))
  rw [iterG_step n hn k k le_rfl]
  unfold solF
  rw [coeff_mk]

end Existence

section CatalanBounds

private lemma catalan_rec (k : ℕ) :
    (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  have h1 : (k + 2) * catalan (k + 1) = Nat.centralBinom (k + 1) :=
    succ_mul_catalan_eq_centralBinom (k + 1)
  have h2 : (k + 1) * catalan k = Nat.centralBinom k :=
    succ_mul_catalan_eq_centralBinom k
  have h3 := Nat.succ_mul_centralBinom_succ k
  rw [← h1, ← h2] at h3
  nlinarith

private lemma catalan_le_succ (k : ℕ) : catalan k ≤ catalan (k + 1) := by
  have h := catalan_rec k
  have hmul : (k + 2) * catalan k ≤ (k + 2) * catalan (k + 1) := by nlinarith
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma catalan_succ_le_four_mul (k : ℕ) : catalan (k + 1) ≤ 4 * catalan k := by
  have h := catalan_rec k
  have hmul : (k + 2) * catalan (k + 1) ≤ (k + 2) * (4 * catalan k) := by nlinarith
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma catalan_le_four_pow (k : ℕ) : catalan k ≤ 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := catalan_succ_le_four_mul k
    rw [pow_succ']
    omega

private lemma catalan_sq_sum_le (k : ℕ) :
    ∑ ij ∈ antidiagonal k,
      (if ij.1 = 0 then (0 : ℝ) else (catalan ij.1 : ℝ)) *
        (if ij.2 = 0 then (0 : ℝ) else (catalan ij.2 : ℝ)) ≤
      4 * (catalan k : ℝ) := by
  have hle1 :
      ∑ ij ∈ antidiagonal k,
        (if ij.1 = 0 then (0 : ℝ) else (catalan ij.1 : ℝ)) *
          (if ij.2 = 0 then (0 : ℝ) else (catalan ij.2 : ℝ)) ≤
        ∑ ij ∈ antidiagonal k, (catalan ij.1 : ℝ) * (catalan ij.2 : ℝ) := by
    refine Finset.sum_le_sum fun ij _ => ?_
    refine mul_le_mul ?_ ?_ ?_ (Nat.cast_nonneg _)
    · split_ifs <;> simp [Nat.cast_nonneg]
    · split_ifs <;> simp [Nat.cast_nonneg]
    · split_ifs <;> simp [Nat.cast_nonneg]
  have hcat :
      ∑ ij ∈ antidiagonal k, (catalan ij.1 : ℝ) * (catalan ij.2 : ℝ) =
        (catalan (k + 1) : ℝ) := by
    exact_mod_cast (catalan_succ' k).symm
  have h4 : (catalan (k + 1) : ℝ) ≤ 4 * (catalan k : ℝ) := by
    exact_mod_cast catalan_succ_le_four_mul k
  exact le_trans hle1 (hcat ▸ h4)

end CatalanBounds

section NonnegPowerSeries

private def NonnegPS (P : PowerSeries ℝ) : Prop :=
  ∀ m : ℕ, 0 ≤ coeff m P

private lemma nonnegPS_one : NonnegPS (1 : PowerSeries ℝ) := by
  intro m
  cases m <;> simp

private lemma nonnegPS_X : NonnegPS (X : PowerSeries ℝ) := by
  intro m
  rw [coeff_X]
  split_ifs <;> norm_num

private lemma nonnegPS_C {r : ℝ} (hr : 0 ≤ r) : NonnegPS (C r) := by
  intro m
  cases m <;> simp [hr]

private lemma nonnegPS_add {P Q : PowerSeries ℝ} (hP : NonnegPS P) (hQ : NonnegPS Q) :
    NonnegPS (P + Q) := by
  intro m
  rw [map_add]
  exact add_nonneg (hP m) (hQ m)

private lemma nonnegPS_mul {P Q : PowerSeries ℝ} (hP : NonnegPS P) (hQ : NonnegPS Q) :
    NonnegPS (P * Q) := by
  intro m
  rw [coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (hP ij.1) (hQ ij.2)

private lemma nonnegPS_pow {P : PowerSeries ℝ} (hP : NonnegPS P) (p : ℕ) :
    NonnegPS (P ^ p) := by
  induction p with
  | zero => simpa using nonnegPS_one
  | succ p ih => rw [pow_succ]; exact nonnegPS_mul ih hP

private lemma eval_nonneg_mul {P Q : PowerSeries ℝ} (hP : NonnegPS P) (hQ : NonnegPS Q)
    {x : ℝ} (hx : 0 ≤ x)
    (hsP : Summable fun m => coeff m P * x ^ m)
    (hsQ : Summable fun m => coeff m Q * x ^ m) :
    Summable (fun m => coeff m (P * Q) * x ^ m) ∧
      (∑' m, coeff m (P * Q) * x ^ m) =
        (∑' m, coeff m P * x ^ m) * (∑' m, coeff m Q * x ^ m) := by
  let f : ℕ → ℝ := fun m => coeff m P * x ^ m
  let g : ℕ → ℝ := fun m => coeff m Q * x ^ m
  have hsP' : Summable f := hsP
  have hsQ' : Summable g := hsQ
  have hf_nn : ∀ m, 0 ≤ f m := fun m => mul_nonneg (hP m) (pow_nonneg hx m)
  have hg_nn : ∀ m, 0 ≤ g m := fun m => mul_nonneg (hQ m) (pow_nonneg hx m)
  have hf_norm : Summable fun m => ‖f m‖ :=
    hsP'.congr fun m => (Real.norm_of_nonneg (hf_nn m)).symm
  have hg_norm : Summable fun m => ‖g m‖ :=
    hsQ'.congr fun m => (Real.norm_of_nonneg (hg_nn m)).symm
  have hsum := summable_sum_mul_antidiagonal_of_summable_mul (hsP'.mul_of_nonneg hsQ' hf_nn hg_nn)
  have htsum := (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm).symm
  have hrew : ∀ m, (∑ kl ∈ antidiagonal m, f kl.1 * g kl.2) = coeff m (P * Q) * x ^ m := by
    intro m
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hkl_sum : kl.1 + kl.2 = m := mem_antidiagonal.mp hkl
    dsimp only [f, g]
    rw [mul_mul_mul_comm, ← pow_add, hkl_sum]
  exact ⟨hsum.congr hrew, (tsum_congr hrew).symm.trans htsum⟩

private lemma eval_nonneg_pow {P : PowerSeries ℝ} (hP : NonnegPS P) {x : ℝ} (hx : 0 ≤ x)
    (hsP : Summable fun m => coeff m P * x ^ m) (p : ℕ) :
    Summable (fun m => coeff m (P ^ p) * x ^ m) ∧
      (∑' m, coeff m (P ^ p) * x ^ m) = (∑' m, coeff m P * x ^ m) ^ p := by
  induction p with
  | zero =>
    have h1 : (fun m => coeff m (1 : PowerSeries ℝ) * x ^ m) = fun m => if m = 0 then (1 : ℝ) else 0 := by
      ext m
      cases m <;> simp
    simp only [pow_zero, h1]
    refine ⟨summable_of_ne_finset_zero (s := {0}) (fun b hb => ?_), ?_⟩
    · simp only [Finset.mem_singleton] at hb
      rw [if_neg hb]
    · rw [tsum_eq_single 0 (fun b hb => by rw [if_neg hb])]
      simp
  | succ p ih =>
    rw [pow_succ, pow_succ]
    have hmul := eval_nonneg_mul (nonnegPS_pow hP p) hP hx ih.1 hsP
    rw [ih.2] at hmul
    exact hmul

private lemma summable_X_pow_mul {P : PowerSeries ℝ} {x : ℝ}
    (hsP : Summable fun m => coeff m P * x ^ m) :
    Summable (fun m => coeff m (X * P) * x ^ m) ∧
      (∑' m, coeff m (X * P) * x ^ m) = x * (∑' m, coeff m P * x ^ m) := by
  have hshift : Summable fun m => coeff (m + 1) (X * P) * x ^ (m + 1) := by
    have hfun : (fun m => coeff (m + 1) (X * P) * x ^ (m + 1)) =
        fun m => x * (coeff m P * x ^ m) := by
      ext m
      rw [coeff_succ_X_mul, pow_succ']
      ring
    rw [hfun]
    exact hsP.mul_left x
  have hsum : Summable fun m => coeff m (X * P) * x ^ m :=
    (summable_nat_add_iff 1).mp hshift
  have hsplit := hsum.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X,
    zero_mul, pow_zero, mul_one, zero_add] at hsplit
  have hfun : (fun m => coeff (m + 1) (X * P) * x ^ (m + 1)) =
      fun m => x * (coeff m P * x ^ m) := by
    ext m
    rw [coeff_succ_X_mul, pow_succ']
    ring
  rw [hfun, tsum_mul_left] at hsplit
  exact ⟨hsum, hsplit.symm⟩

private lemma summable_X_pow_mul_pow {P : PowerSeries ℝ} {x : ℝ}
    (hsP : Summable fun m => coeff m P * x ^ m) (r : ℕ) :
    Summable (fun m => coeff m (X ^ r * P) * x ^ m) ∧
      (∑' m, coeff m (X ^ r * P) * x ^ m) = x ^ r * (∑' m, coeff m P * x ^ m) := by
  induction r with
  | zero => simpa using hsP
  | succ r ih =>
    rw [pow_succ', mul_assoc, pow_succ']
    have hstep := summable_X_pow_mul ih.1
    rw [ih.2, ← mul_assoc x (x ^ r)] at hstep
    exact hstep

end NonnegPowerSeries

section ShiftOperator

private noncomputable def shiftPS (x₀ : ℝ) (P : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => ∑' m : ℕ, (Nat.choose (m + k) k : ℝ) * coeff (m + k) P * x₀ ^ m

private def BoundAt (x₁ : ℝ) (P : PowerSeries ℝ) : Prop :=
  NonnegPS P ∧ Summable fun m => coeff m P * x₁ ^ m

private lemma summable_shift_coeff {x₀ x₁ : ℝ} {P : PowerSeries ℝ}
    (hx₀ : 0 ≤ x₀) (hxlt : x₀ < x₁) (hP : BoundAt x₁ P) (k : ℕ) :
    Summable fun m : ℕ => (Nat.choose (m + k) k : ℝ) * coeff (m + k) P * x₀ ^ m := by
  let d : ℝ := x₁ - x₀
  have hd_pos : 0 < d := sub_pos.mpr hxlt
  have hdom : Summable fun m : ℕ => coeff (m + k) P * x₁ ^ (m + k) / d ^ k :=
    (hP.2.comp_injective (add_left_injective k)).div_const _
  refine hdom.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP.1 (m + k))) (pow_nonneg hx₀ m)
  · have hx1_eq : x₀ + d = x₁ := add_sub_cancel x₀ x₁
    have hbin : (Nat.choose (m + k) k : ℝ) * x₀ ^ m * d ^ k ≤ x₁ ^ (m + k) := by
      have hpow : x₁ ^ (m + k) =
          ∑ j ∈ Finset.range (m + k + 1),
            (Nat.choose (m + k) j : ℝ) * x₀ ^ (m + k - j) * d ^ j := by
        rw [← hx1_eq, add_comm x₀ d, add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hpow]
      have hmem : k ∈ Finset.range (m + k + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun j => (Nat.choose (m + k) j : ℝ) * x₀ ^ (m + k - j) * d ^ j)
        (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx₀ _)) (pow_nonneg hd_pos.le _)) hmem
      simpa [Nat.add_sub_cancel] using hle
    have hmul := mul_le_mul_of_nonneg_left hbin (hP.1 (m + k))
    have hdiv := div_le_div_of_nonneg_right hmul (pow_nonneg hd_pos.le k)
    have hdk : d ^ k ≠ 0 := pow_ne_zero k hd_pos.ne'
    calc
      (Nat.choose (m + k) k : ℝ) * coeff (m + k) P * x₀ ^ m
          = coeff (m + k) P * ((Nat.choose (m + k) k : ℝ) * x₀ ^ m * d ^ k) / d ^ k := by
        field_simp [hdk]
      _ ≤ coeff (m + k) P * x₁ ^ (m + k) / d ^ k := hdiv

private lemma nonnegPS_shiftPS {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {P : PowerSeries ℝ} (hP : NonnegPS P) :
    NonnegPS (shiftPS x₀ P) := by
  intro k
  unfold shiftPS
  rw [coeff_mk]
  exact tsum_nonneg fun m =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP (m + k))) (pow_nonneg hx₀ m)

private lemma shiftPS_one (x₀ : ℝ) : shiftPS x₀ (1 : PowerSeries ℝ) = 1 := by
  ext k
  unfold shiftPS
  rw [coeff_mk]
  cases k with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, coeff_one, add_zero]
    rw [tsum_eq_single 0]
    · simp
    · intro m hm; simp [hm]
  | succ k =>
    rw [coeff_one, if_neg (Nat.succ_ne_zero k)]
    have h0 : ∀ m : ℕ, (Nat.choose (m + (k + 1)) (k + 1) : ℝ) *
        coeff (m + (k + 1)) (1 : PowerSeries ℝ) * x₀ ^ m = 0 := by
      intro m
      rw [coeff_one, if_neg (by omega)]
      simp
    simp_rw [h0, tsum_zero]

private lemma shiftPS_X (x₀ : ℝ) : shiftPS x₀ (X : PowerSeries ℝ) = C x₀ + X := by
  ext k
  unfold shiftPS
  rw [coeff_mk, map_add, coeff_C, coeff_X]
  rcases k with _ | _ | k
  · rw [if_pos rfl, if_neg (by decide), add_zero]
    have hzero : ∀ m : ℕ, m ≠ 1 →
        (Nat.choose (m + 0) 0 : ℝ) * coeff (m + 0) (X : PowerSeries ℝ) * x₀ ^ m = 0 := by
      intro m hm
      rw [add_zero, coeff_X, if_neg hm]
      simp
    rw [tsum_eq_single 1 hzero]
    simp [coeff_X]
  · rw [if_neg (by decide), if_pos rfl, zero_add]
    have hzero : ∀ m : ℕ, m ≠ 0 →
        (Nat.choose (m + 1) 1 : ℝ) * coeff (m + 1) (X : PowerSeries ℝ) * x₀ ^ m = 0 := by
      intro m hm
      have hne : m + 1 ≠ 1 := by omega
      rw [coeff_X, if_neg hne]
      simp
    rw [tsum_eq_single 0 hzero]
    simp [coeff_X]
  · rw [if_neg (by omega), if_neg (by omega), add_zero]
    have h0 : ∀ m : ℕ, (Nat.choose (m + (k + 2)) (k + 2) : ℝ) *
        coeff (m + (k + 2)) (X : PowerSeries ℝ) * x₀ ^ m = 0 := by
      intro m
      rw [coeff_X, if_neg (by omega)]
      simp
    simp_rw [h0, tsum_zero]

private lemma shiftPS_add {x₀ x₁ : ℝ} {P Q : PowerSeries ℝ}
    (hx₀ : 0 ≤ x₀) (hxlt : x₀ < x₁) (hP : BoundAt x₁ P) (hQ : BoundAt x₁ Q) :
    shiftPS x₀ (P + Q) = shiftPS x₀ P + shiftPS x₀ Q := by
  ext k
  unfold shiftPS
  rw [map_add, coeff_mk, coeff_mk, coeff_mk]
  have h1 := summable_shift_coeff hx₀ hxlt hP k
  have h2 := summable_shift_coeff hx₀ hxlt hQ k
  have hfun :
      (fun m : ℕ => (Nat.choose (m + k) k : ℝ) * coeff (m + k) (P + Q) * x₀ ^ m) =
        fun m : ℕ =>
          (Nat.choose (m + k) k : ℝ) * coeff (m + k) P * x₀ ^ m +
          (Nat.choose (m + k) k : ℝ) * coeff (m + k) Q * x₀ ^ m := by
    ext m
    rw [map_add]
    ring
  rw [hfun, h1.tsum_add h2]

private lemma tsum_finset_sum_comm {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hi : Summable (f i) := hf i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, Summable (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum_s : Summable fun a => ∑ j ∈ s, f j a :=
      summable_sum hs
    rw [Finset.sum_insert his, ih hs, ← hi.tsum_add hsum_s]
    refine tsum_congr fun a => ?_
    rw [Finset.sum_insert his]

private noncomputable def shiftTerm (x₀ : ℝ) (P Q : PowerSeries ℝ) (ij ab : ℕ × ℕ) : ℝ :=
  (Nat.choose ab.1 ij.1 : ℝ) * (Nat.choose ab.2 ij.2 : ℝ) *
    coeff ab.1 P * coeff ab.2 Q * x₀ ^ (ab.1 - ij.1) * x₀ ^ (ab.2 - ij.2)

private lemma shiftPS_mul_term {x₀ x₁ : ℝ} {P Q : PowerSeries ℝ}
    (hx₀ : 0 ≤ x₀) (hxlt : x₀ < x₁) (hP : BoundAt x₁ P) (hQ : BoundAt x₁ Q) (ij : ℕ × ℕ) :
    Summable (shiftTerm x₀ P Q ij) ∧
      (∑' ab : ℕ × ℕ, shiftTerm x₀ P Q ij ab) =
        coeff ij.1 (shiftPS x₀ P) * coeff ij.2 (shiftPS x₀ Q) := by
  let f : ℕ → ℝ := fun u => (Nat.choose (u + ij.1) ij.1 : ℝ) * coeff (u + ij.1) P * x₀ ^ u
  let g : ℕ → ℝ := fun v => (Nat.choose (v + ij.2) ij.2 : ℝ) * coeff (v + ij.2) Q * x₀ ^ v
  have hf : Summable f := summable_shift_coeff hx₀ hxlt hP ij.1
  have hg : Summable g := summable_shift_coeff hx₀ hxlt hQ ij.2
  have hf_nn : ∀ u, 0 ≤ f u := fun u =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP.1 _)) (pow_nonneg hx₀ u)
  have hg_nn : ∀ v, 0 ≤ g v := fun v =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hQ.1 _)) (pow_nonneg hx₀ v)
  have hfg : Summable fun uv : ℕ × ℕ => f uv.1 * g uv.2 := hf.mul_of_nonneg hg hf_nn hg_nn
  have hf_norm : Summable fun u => ‖f u‖ :=
    hf.congr fun u => (Real.norm_of_nonneg (hf_nn u)).symm
  have hg_norm : Summable fun v => ‖g v‖ :=
    hg.congr fun v => (Real.norm_of_nonneg (hg_nn v)).symm
  have hprod_tsum : (∑' u, f u) * (∑' v, g v) = ∑' uv : ℕ × ℕ, f uv.1 * g uv.2 :=
    tsum_mul_tsum_of_summable_norm hf_norm hg_norm
  let injMap : ℕ × ℕ → ℕ × ℕ := fun uv => (uv.1 + ij.1, uv.2 + ij.2)
  have hinj : Function.Injective injMap := by
    intro a b hab
    simp only [injMap, Prod.mk.injEq] at hab
    ext <;> omega
  have hsupp : Function.support (shiftTerm x₀ P Q ij) ⊆ Set.range injMap := by
    intro ab hab
    rw [Function.mem_support] at hab
    have hc1 : ij.1 ≤ ab.1 := by
      by_contra hlt
      apply hab
      simp [shiftTerm, Nat.choose_eq_zero_of_lt (by omega : ab.1 < ij.1)]
    have hc2 : ij.2 ≤ ab.2 := by
      by_contra hlt
      apply hab
      simp [shiftTerm, Nat.choose_eq_zero_of_lt (by omega : ab.2 < ij.2)]
    refine ⟨(ab.1 - ij.1, ab.2 - ij.2), ?_⟩
    ext <;> simp [injMap] <;> omega
  have hcomp' : ∀ uv : ℕ × ℕ, shiftTerm x₀ P Q ij (injMap uv) = f uv.1 * g uv.2 := by
    intro uv
    dsimp only [injMap, shiftTerm, f, g]
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring
  have hzero : ∀ ab, ab ∉ Set.range injMap → shiftTerm x₀ P Q ij ab = 0 := by
    intro ab hab
    by_contra hne
    exact hab (hsupp (Function.mem_support.mpr hne))
  have hsum_ab : Summable (shiftTerm x₀ P Q ij) := by
    rw [← hinj.summable_iff hzero]
    exact hfg.congr (fun uv => (hcomp' uv).symm)
  have htsum_ab : ∑' ab : ℕ × ℕ, shiftTerm x₀ P Q ij ab = (∑' u, f u) * (∑' v, g v) := by
    rw [← hinj.tsum_eq hsupp]
    simp_rw [hcomp']
    exact hprod_tsum.symm
  refine ⟨hsum_ab, ?_⟩
  rw [htsum_ab]
  unfold shiftPS
  rw [coeff_mk, coeff_mk]

private noncomputable def shiftTotal (x₀ : ℝ) (P Q : PowerSeries ℝ) (k : ℕ)
    (ab : ℕ × ℕ) : ℝ :=
  if k ≤ ab.1 + ab.2 then
    (Nat.choose (ab.1 + ab.2) k : ℝ) * coeff ab.1 P * coeff ab.2 Q * x₀ ^ (ab.1 + ab.2 - k)
  else 0

private lemma shiftPS_mul_inner (x₀ : ℝ) (P Q : PowerSeries ℝ) (k : ℕ) (ab : ℕ × ℕ) :
    (∑ ij ∈ antidiagonal k, shiftTerm x₀ P Q ij ab) = shiftTotal x₀ P Q k ab := by
  unfold shiftTotal
  by_cases hkab : k ≤ ab.1 + ab.2
  · rw [if_pos hkab]
    have hterm_rw : ∀ ij ∈ antidiagonal k,
        shiftTerm x₀ P Q ij ab =
          ((Nat.choose ab.1 ij.1 : ℝ) * (Nat.choose ab.2 ij.2 : ℝ)) *
            (coeff ab.1 P * coeff ab.2 Q * x₀ ^ (ab.1 + ab.2 - k)) := by
      intro ij hij
      have hij_sum : ij.1 + ij.2 = k := mem_antidiagonal.mp hij
      by_cases hle : ij.1 ≤ ab.1 ∧ ij.2 ≤ ab.2
      · have hexp : (ab.1 - ij.1) + (ab.2 - ij.2) = ab.1 + ab.2 - k := by omega
        dsimp only [shiftTerm]
        calc
          (Nat.choose ab.1 ij.1 : ℝ) * (Nat.choose ab.2 ij.2 : ℝ) * coeff ab.1 P * coeff ab.2 Q *
              x₀ ^ (ab.1 - ij.1) * x₀ ^ (ab.2 - ij.2)
              = ((Nat.choose ab.1 ij.1 : ℝ) * (Nat.choose ab.2 ij.2 : ℝ)) *
                  (coeff ab.1 P * coeff ab.2 Q * (x₀ ^ (ab.1 - ij.1) * x₀ ^ (ab.2 - ij.2))) := by
            ring
          _ = ((Nat.choose ab.1 ij.1 : ℝ) * (Nat.choose ab.2 ij.2 : ℝ)) *
                  (coeff ab.1 P * coeff ab.2 Q * x₀ ^ (ab.1 + ab.2 - k)) := by
            rw [← pow_add, hexp]
      · have hzero : (Nat.choose ab.1 ij.1 : ℝ) * (Nat.choose ab.2 ij.2 : ℝ) = 0 := by
          rcases not_and_or.mp hle with h1 | h2
          · simp [Nat.choose_eq_zero_of_lt (by omega : ab.1 < ij.1)]
          · simp [Nat.choose_eq_zero_of_lt (by omega : ab.2 < ij.2)]
        have hfact : shiftTerm x₀ P Q ij ab =
            ((Nat.choose ab.1 ij.1 : ℝ) * (Nat.choose ab.2 ij.2 : ℝ)) *
              (coeff ab.1 P * coeff ab.2 Q * x₀ ^ (ab.1 - ij.1) * x₀ ^ (ab.2 - ij.2)) := by
          dsimp only [shiftTerm]; ring
        rw [hfact, hzero, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl hterm_rw, ← Finset.sum_mul]
    have hvand : (∑ ij ∈ antidiagonal k, (Nat.choose ab.1 ij.1 : ℝ) * (Nat.choose ab.2 ij.2 : ℝ)) =
        (Nat.choose (ab.1 + ab.2) k : ℝ) := by
      exact_mod_cast (Nat.add_choose_eq ab.1 ab.2 k).symm
    rw [hvand]
    ring
  · rw [if_neg hkab]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hij_sum : ij.1 + ij.2 = k := mem_antidiagonal.mp hij
    have hbad : ab.1 < ij.1 ∨ ab.2 < ij.2 := by omega
    rcases hbad with h1 | h2
    · simp [shiftTerm, Nat.choose_eq_zero_of_lt h1]
    · simp [shiftTerm, Nat.choose_eq_zero_of_lt h2]

private lemma tsum_shiftTotal (x₀ : ℝ) (P Q : PowerSeries ℝ) (k : ℕ)
    (htot : Summable (shiftTotal x₀ P Q k)) :
    (∑' ab : ℕ × ℕ, shiftTotal x₀ P Q k ab) =
      ∑' m : ℕ, (Nat.choose (m + k) k : ℝ) * coeff (m + k) (P * Q) * x₀ ^ m := by
  have hsig_sum :
      Summable (shiftTotal x₀ P Q k ∘ (sigmaAntidiagonalEquivProd (A := ℕ))) :=
    (sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.mpr htot
  have htsum_sig :
      (∑' ab : ℕ × ℕ, shiftTotal x₀ P Q k ab) =
        ∑' n : ℕ, ∑ ab ∈ antidiagonal n, shiftTotal x₀ P Q k ab := by
    have hsig_eq :
        (∑' ab : ℕ × ℕ, shiftTotal x₀ P Q k ab) =
          ∑' x : (Σ n : ℕ, antidiagonal n),
            (shiftTotal x₀ P Q k ∘ (sigmaAntidiagonalEquivProd (A := ℕ))) x :=
      ((sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq (shiftTotal x₀ P Q k)).symm
    rw [hsig_eq, hsig_sum.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
    refine tsum_congr fun n => ?_
    rw [tsum_fintype (L := .unconditional _)]
    exact Finset.sum_finset_coe (shiftTotal x₀ P Q k) (antidiagonal n)
  rw [htsum_sig]
  have hanti_sum : Summable fun n : ℕ => ∑ ab ∈ antidiagonal n, shiftTotal x₀ P Q k ab := by
    have hfun : (fun n : ℕ => ∑ ab ∈ antidiagonal n, shiftTotal x₀ P Q k ab) =
        fun n : ℕ =>
          ∑' ab : antidiagonal n, (shiftTotal x₀ P Q k ∘ (sigmaAntidiagonalEquivProd (A := ℕ))) ⟨n, ab⟩ := by
      ext n
      rw [tsum_fintype (L := .unconditional _)]
      exact (Finset.sum_finset_coe (shiftTotal x₀ P Q k) (antidiagonal n)).symm
    rw [hfun]
    exact hsig_sum.sigma' fun n => (hasSum_fintype _).summable
  have hsplit := hanti_sum.sum_add_tsum_nat_add k
  have hhead : ∑ n ∈ Finset.range k, ∑ ab ∈ antidiagonal n, shiftTotal x₀ P Q k ab = 0 := by
    refine Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun ab hab => ?_
    have hlt : n < k := Finset.mem_range.mp hn
    have hsum : ab.1 + ab.2 = n := mem_antidiagonal.mp hab
    simp [shiftTotal, show ¬ (k ≤ ab.1 + ab.2) by omega]
  rw [hhead, zero_add] at hsplit
  rw [← hsplit]
  refine tsum_congr fun m => ?_
  have hterm_mk : ∀ ab ∈ antidiagonal (m + k),
      shiftTotal x₀ P Q k ab =
        (Nat.choose (m + k) k : ℝ) * (coeff ab.1 P * coeff ab.2 Q) * x₀ ^ m := by
    intro ab hab
    have hsum : ab.1 + ab.2 = m + k := mem_antidiagonal.mp hab
    dsimp only [shiftTotal]
    rw [if_pos (by omega), hsum, Nat.add_sub_cancel]
    ring
  rw [Finset.sum_congr rfl hterm_mk, coeff_mul, Finset.mul_sum, Finset.sum_mul]

private lemma shiftPS_mul {x₀ x₁ : ℝ} {P Q : PowerSeries ℝ}
    (hx₀ : 0 ≤ x₀) (hxlt : x₀ < x₁) (hP : BoundAt x₁ P) (hQ : BoundAt x₁ Q) :
    shiftPS x₀ (P * Q) = shiftPS x₀ P * shiftPS x₀ Q := by
  ext k
  rw [coeff_mul]
  have hterm_sum : ∀ ij ∈ antidiagonal k,
      Summable (shiftTerm x₀ P Q ij) ∧
        (∑' ab : ℕ × ℕ, shiftTerm x₀ P Q ij ab) =
          coeff ij.1 (shiftPS x₀ P) * coeff ij.2 (shiftPS x₀ Q) :=
    fun ij _ => shiftPS_mul_term hx₀ hxlt hP hQ ij
  have hRHS_eq :
      ∑ ij ∈ antidiagonal k, coeff ij.1 (shiftPS x₀ P) * coeff ij.2 (shiftPS x₀ Q) =
        ∑' ab : ℕ × ℕ, ∑ ij ∈ antidiagonal k, shiftTerm x₀ P Q ij ab := by
    calc
      ∑ ij ∈ antidiagonal k, coeff ij.1 (shiftPS x₀ P) * coeff ij.2 (shiftPS x₀ Q)
          = ∑ ij ∈ antidiagonal k, ∑' ab : ℕ × ℕ, shiftTerm x₀ P Q ij ab :=
        Finset.sum_congr rfl fun ij hij => (hterm_sum ij hij).2.symm
      _ = ∑' ab : ℕ × ℕ, ∑ ij ∈ antidiagonal k, shiftTerm x₀ P Q ij ab :=
        tsum_finset_sum_comm (antidiagonal k) (shiftTerm x₀ P Q) fun ij hij => (hterm_sum ij hij).1
  have htot_sum : Summable (shiftTotal x₀ P Q k) :=
    (summable_sum fun ij hij => (hterm_sum ij hij).1).congr (shiftPS_mul_inner x₀ P Q k)
  have htsum_eq :
      (∑' ab : ℕ × ℕ, ∑ ij ∈ antidiagonal k, shiftTerm x₀ P Q ij ab) =
        ∑' ab : ℕ × ℕ, shiftTotal x₀ P Q k ab :=
    tsum_congr (shiftPS_mul_inner x₀ P Q k)
  rw [hRHS_eq, htsum_eq, tsum_shiftTotal x₀ P Q k htot_sum]
  unfold shiftPS
  rw [coeff_mk]

private lemma shiftPS_pow {x₀ x₁ : ℝ} {P : PowerSeries ℝ}
    (hx₀ : 0 ≤ x₀) (hxlt : x₀ < x₁) (hP : BoundAt x₁ P) (p : ℕ) :
    shiftPS x₀ (P ^ p) = (shiftPS x₀ P) ^ p := by
  induction p with
  | zero => simpa using shiftPS_one x₀
  | succ p ih =>
    have hPp : BoundAt x₁ (P ^ p) :=
      ⟨nonnegPS_pow hP.1 p, (eval_nonneg_pow hP.1 (le_trans hx₀ hxlt.le) hP.2 p).1⟩
    rw [pow_succ, pow_succ, shiftPS_mul hx₀ hxlt hPp hP, ih]

private lemma boundAt_one (x₁ : ℝ) : BoundAt x₁ (1 : PowerSeries ℝ) := by
  refine ⟨nonnegPS_one, summable_of_ne_finset_zero (s := {0}) fun b hb => ?_⟩
  simp only [Finset.mem_singleton] at hb
  simp [hb]

private lemma boundAt_X (x₁ : ℝ) : BoundAt x₁ (X : PowerSeries ℝ) := by
  refine ⟨nonnegPS_X, summable_of_ne_finset_zero (s := {1}) fun b hb => ?_⟩
  simp only [Finset.mem_singleton] at hb
  simp [coeff_X, hb]

private lemma boundAt_mul {x₁ : ℝ} (hx₁ : 0 ≤ x₁) {P Q : PowerSeries ℝ}
    (hP : BoundAt x₁ P) (hQ : BoundAt x₁ Q) : BoundAt x₁ (P * Q) :=
  ⟨nonnegPS_mul hP.1 hQ.1, (eval_nonneg_mul hP.1 hQ.1 hx₁ hP.2 hQ.2).1⟩

private lemma boundAt_pow {x₁ : ℝ} (hx₁ : 0 ≤ x₁) {P : PowerSeries ℝ}
    (hP : BoundAt x₁ P) (p : ℕ) : BoundAt x₁ (P ^ p) :=
  ⟨nonnegPS_pow hP.1 p, (eval_nonneg_pow hP.1 hx₁ hP.2 p).1⟩

end ShiftOperator

section Contradiction

private lemma bernoulli_ge {t : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * (1 - t) ≤ t ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [pow_succ]
    have h1 := mul_le_mul_of_nonneg_right ih ht0
    nlinarith [sq_nonneg (1 - t)]

private lemma delta_lower_bound {n : ℕ} (hn : 2 ≤ n) {x₀ y₀ : ℝ}
    (hx₀ : 0 ≤ x₀) (hy1 : 1 ≤ y₀) (hy2 : y₀ ≤ 2)
    (heq : y₀ + x₀ ^ n * y₀ ^ (2 * n) = 1 + x₀ * y₀ ^ 2) :
    1 / (4 * (n : ℝ)) ≤ 1 + 2 * (n : ℝ) * x₀ ^ n * y₀ ^ (2 * n - 1) - 2 * x₀ * y₀ := by
  let v₀ : ℝ := x₀ * y₀ ^ 2
  have hv₀_nn : 0 ≤ v₀ := mul_nonneg hx₀ (sq_nonneg y₀)
  have hvn_eq : x₀ ^ n * y₀ ^ (2 * n) = v₀ ^ n := by
    dsimp only [v₀]
    rw [mul_pow, ← pow_mul, mul_comm 2 n]
  have hy_eq : y₀ = 1 + v₀ - v₀ ^ n := by linarith
  have hv_le1 : v₀ ≤ 1 := by
    by_contra hgt
    have hvgt1 : 1 < v₀ := lt_of_not_ge hgt
    have hpow : v₀ < v₀ ^ n := by
      have h1 : v₀ ^ 1 < v₀ ^ n := pow_lt_pow_right₀ hvgt1 (by omega)
      simpa using h1
    linarith
  have hprod_eq :
      (1 + 2 * (n : ℝ) * x₀ ^ n * y₀ ^ (2 * n - 1) - 2 * x₀ * y₀) * y₀ =
        1 - v₀ + (2 * (n : ℝ) - 1) * v₀ ^ n := by
    have h1n : 1 ≤ 2 * n := by omega
    have hypow : y₀ ^ (2 * n - 1) * y₀ = y₀ ^ (2 * n) := by
      rw [← pow_succ, Nat.sub_add_cancel h1n]
    calc
      (1 + 2 * (n : ℝ) * x₀ ^ n * y₀ ^ (2 * n - 1) - 2 * x₀ * y₀) * y₀
          = y₀ + 2 * (n : ℝ) * x₀ ^ n * (y₀ ^ (2 * n - 1) * y₀) - 2 * (x₀ * y₀ ^ 2) := by ring
      _ = (1 + v₀ - v₀ ^ n) + 2 * (n : ℝ) * v₀ ^ n - 2 * v₀ := by
        have hvdef : x₀ * y₀ ^ 2 = v₀ := rfl
        rw [hypow, mul_assoc (2 * (n : ℝ)) (x₀ ^ n), hvn_eq, hvdef, hy_eq]
      _ = 1 - v₀ + (2 * (n : ℝ) - 1) * v₀ ^ n := by ring
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hrhs_ge : 1 / (2 * (n : ℝ)) ≤ 1 - v₀ + (2 * (n : ℝ) - 1) * v₀ ^ n := by
    by_cases hvsplit : v₀ ≤ 1 - 1 / (2 * (n : ℝ))
    · have h1 : 1 / (2 * (n : ℝ)) ≤ 1 - v₀ := by linarith
      have h2 : 0 ≤ (2 * (n : ℝ) - 1) * v₀ ^ n :=
        mul_nonneg (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]) (pow_nonneg hv₀_nn n)
      linarith
    · have hvgt : 1 - 1 / (2 * (n : ℝ)) < v₀ := lt_of_not_ge hvsplit
      have hbern := bernoulli_ge hv₀_nn hv_le1 n
      have hndiv : (n : ℝ) * (1 - v₀) ≤ 1 / 2 := by
        have h1 : 1 - v₀ < 1 / (2 * (n : ℝ)) := by linarith
        have h2 : (n : ℝ) * (1 - v₀) < (n : ℝ) * (1 / (2 * (n : ℝ))) :=
          mul_lt_mul_of_pos_left h1 hn_pos
        have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have h3 : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp [hne]
        linarith
      have hpow_ge : 1 / 2 ≤ v₀ ^ n := by linarith
      have h2n1 : (3 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hterm_ge : 3 / 2 ≤ (2 * (n : ℝ) - 1) * v₀ ^ n := by nlinarith
      have hsmall : 1 / (2 * (n : ℝ)) ≤ 3 / 2 := by
        have h4 : (4 : ℝ) ≤ 2 * (n : ℝ) := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
  have hy_pos : 0 < y₀ := by linarith
  have hLHS : 1 / (2 * (n : ℝ)) ≤
      (1 + 2 * (n : ℝ) * x₀ ^ n * y₀ ^ (2 * n - 1) - 2 * x₀ * y₀) * y₀ :=
    hprod_eq ▸ hrhs_ge
  have hdiv := div_le_div_of_nonneg_right hLHS hy_pos.le
  rw [mul_div_cancel_right₀ _ hy_pos.ne'] at hdiv
  have h4n : 1 / (4 * (n : ℝ)) ≤ (1 / (2 * (n : ℝ))) / y₀ := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact le_trans h4n hdiv

private lemma shift_U_quad {n : ℕ} (hn : 2 ≤ n) {x₀ y₀ : ℝ}
    (hx₀_nn : 0 ≤ x₀) (hx₀_le1 : x₀ ≤ 1) (hy₀_ge1 : 1 ≤ y₀) (hy₀_le2 : y₀ ≤ 2)
    (hy₀_eq : y₀ + x₀ ^ n * y₀ ^ (2 * n) = 1 + x₀ * y₀ ^ 2)
    {U : PowerSeries ℝ} (hU_nn : NonnegPS U)
    (hG_eq : (C y₀ + U) + (C x₀ + X) ^ n * (C y₀ + U) ^ (2 * n) =
      1 + (C x₀ + X) * (C y₀ + U) ^ 2) :
    ∀ k : ℕ, 1 ≤ k →
      (1 / (4 * (n : ℝ))) * coeff k U ≤ coeff k (U ^ 2 + 4 * X + 4 * X * U + X * U ^ 2) := by
  let P₁ : PowerSeries ℝ :=
    ∑ i ∈ Finset.Ico 1 (n + 1), C ((Nat.choose n i : ℝ) * x₀ ^ (n - i)) * X ^ i
  let P₂ : PowerSeries ℝ :=
    ∑ j ∈ Finset.Ico 2 (2 * n + 1), C ((Nat.choose (2 * n) j : ℝ) * y₀ ^ (2 * n - j)) * U ^ j
  have hP₁_nn : NonnegPS P₁ := by
    intro m
    dsimp only [P₁]
    rw [map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    exact nonnegPS_mul (nonnegPS_C (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx₀_nn _)))
      (nonnegPS_pow nonnegPS_X i) m
  have hP₂_nn : NonnegPS P₂ := by
    intro m
    dsimp only [P₂]
    rw [map_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    exact nonnegPS_mul (nonnegPS_C (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith : 0 ≤ y₀) _)))
      (nonnegPS_pow hU_nn j) m
  have hCx_pow : (C x₀ + X) ^ n = C (x₀ ^ n) + P₁ := by
    rw [add_comm (C x₀) X, add_pow]
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    congr 1
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero, pow_zero, mul_one]
      rw [← map_pow]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_pow, ← map_natCast C (Nat.choose n i)]
      calc
        X ^ i * C (x₀ ^ (n - i)) * C (Nat.choose n i : ℝ)
            = (C (Nat.choose n i : ℝ) * C (x₀ ^ (n - i))) * X ^ i := by ring
        _ = C ((Nat.choose n i : ℝ) * x₀ ^ (n - i)) * X ^ i := by rw [← map_mul]
  have hCy_pow : (C y₀ + U) ^ (2 * n) =
      C (y₀ ^ (2 * n)) + C (2 * (n : ℝ) * y₀ ^ (2 * n - 1)) * U + P₂ := by
    rw [add_comm (C y₀) U, add_pow]
    have h0mem : 0 ∉ Finset.Ico 1 (2 * n + 1) := by simp
    have hsplit0 : Finset.range (2 * n + 1) = insert 0 (Finset.Ico 1 (2 * n + 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hsplit1 : Finset.Ico 1 (2 * n + 1) = insert 1 (Finset.Ico 2 (2 * n + 1)) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit0, Finset.sum_insert h0mem, hsplit1, Finset.sum_insert (by simp), ← add_assoc]
    congr 1
    · congr 1
      · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero, pow_zero, mul_one]
        rw [← map_pow]
      · rw [pow_one, Nat.choose_one_right, ← map_pow, ← map_natCast C (2 * n), mul_assoc U,
          ← map_mul]
        push_cast
        ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_pow, ← map_natCast C (Nat.choose (2 * n) j)]
      calc
        U ^ j * C (y₀ ^ (2 * n - j)) * C (Nat.choose (2 * n) j : ℝ)
            = (C (Nat.choose (2 * n) j : ℝ) * C (y₀ ^ (2 * n - j))) * U ^ j := by ring
        _ = C ((Nat.choose (2 * n) j : ℝ) * y₀ ^ (2 * n - j)) * U ^ j := by rw [← map_mul]
  let Δ : ℝ := 1 + 2 * (n : ℝ) * x₀ ^ n * y₀ ^ (2 * n - 1) - 2 * x₀ * y₀
  have hΔ_ge : 1 / (4 * (n : ℝ)) ≤ Δ := delta_lower_bound hn hx₀_nn hy₀_ge1 hy₀_le2 hy₀_eq
  intro k hk
  have hmain_id :
      C (y₀ + x₀ ^ n * y₀ ^ (2 * n)) + C Δ * U + C (x₀ ^ n) * P₂ + P₁ * (C y₀ + U) ^ (2 * n) =
        C (1 + x₀ * y₀ ^ 2) + C x₀ * U ^ 2 + X * (C y₀ + U) ^ 2 := by
    calc
      C (y₀ + x₀ ^ n * y₀ ^ (2 * n)) + C Δ * U + C (x₀ ^ n) * P₂ + P₁ * (C y₀ + U) ^ (2 * n)
          = C y₀ + U + C (x₀ ^ n) *
              (C (y₀ ^ (2 * n)) + C (2 * (n : ℝ) * y₀ ^ (2 * n - 1)) * U + P₂) +
            P₁ * (C y₀ + U) ^ (2 * n) - C (2 * x₀ * y₀) * U := by
        dsimp only [Δ]
        simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_natCast]
        ring
      _ = C y₀ + U + (C (x₀ ^ n) + P₁) * (C y₀ + U) ^ (2 * n) - C (2 * x₀ * y₀) * U := by
        rw [← hCy_pow]
        ring
      _ = C y₀ + U + (C x₀ + X) ^ n * (C y₀ + U) ^ (2 * n) - C (2 * x₀ * y₀) * U := by
        rw [← hCx_pow]
      _ = 1 + (C x₀ + X) * (C y₀ + U) ^ 2 - C (2 * x₀ * y₀) * U := by
        rw [hG_eq]
      _ = C (1 + x₀ * y₀ ^ 2) + C x₀ * U ^ 2 + X * (C y₀ + U) ^ 2 := by
        simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
        ring
  have hcoeff := congrArg (coeff k) hmain_id
  have hc_const1 : coeff k (C (y₀ + x₀ ^ n * y₀ ^ (2 * n))) = 0 := by
    rw [coeff_C, if_neg (by omega)]
  have hc_const2 : coeff k (C (1 + x₀ * y₀ ^ 2)) = 0 := by
    rw [coeff_C, if_neg (by omega)]
  have hnonneg_extra : 0 ≤ coeff k (C (x₀ ^ n) * P₂ + P₁ * (C y₀ + U) ^ (2 * n)) :=
    nonnegPS_add (nonnegPS_mul (nonnegPS_C (pow_nonneg hx₀_nn n)) hP₂_nn)
      (nonnegPS_mul hP₁_nn (nonnegPS_pow (nonnegPS_add (nonnegPS_C (by linarith : 0 ≤ y₀)) hU_nn) (2 * n))) k
  have hle_rhs : Δ * coeff k U ≤ coeff k (C x₀ * U ^ 2 + X * (C y₀ + U) ^ 2) := by
    rw [map_add (coeff k), map_add (coeff k), map_add (coeff k), coeff_C_mul, coeff_C_mul] at hcoeff
    rw [map_add (coeff k), map_add (coeff k), coeff_C_mul] at hcoeff
    rw [hc_const1, hc_const2, zero_add, zero_add] at hcoeff
    have h_extra : 0 ≤ x₀ ^ n * coeff k P₂ + coeff k (P₁ * (C y₀ + U) ^ (2 * n)) := by
      have hcP₂ : x₀ ^ n * coeff k P₂ = coeff k (C (x₀ ^ n) * P₂) := (coeff_C_mul k P₂ (x₀ ^ n)).symm
      rw [hcP₂, ← map_add (coeff k)]
      exact hnonneg_extra
    rw [map_add (coeff k), coeff_C_mul]
    linarith
  have hbound1 : coeff k (C x₀ * U ^ 2) ≤ coeff k (U ^ 2) := by
    rw [coeff_C_mul]
    exact mul_le_of_le_one_left (nonnegPS_pow hU_nn 2 k) hx₀_le1
  have hbound2 : coeff k (X * (C y₀ + U) ^ 2) ≤ coeff k (4 * X + 4 * X * U + X * U ^ 2) := by
    have hid1 : (C y₀ + U) ^ 2 = C (y₀ ^ 2) + 2 * C y₀ * U + U ^ 2 := by
      rw [add_sq, ← map_pow]
    have hX_sum : X * (C y₀ + U) ^ 2 = C (y₀ ^ 2) * X + C (2 * y₀) * (X * U) + X * U ^ 2 := by
      rw [hid1]
      simp only [map_mul, map_ofNat]
      ring
    have h4_sum : (4 : PowerSeries ℝ) * X + 4 * X * U + X * U ^ 2 =
        (4 : PowerSeries ℝ) * X + 4 * (X * U) + X * U ^ 2 := by
      ring
    rw [hX_sum, h4_sum]
    simp only [map_add, coeff_C_mul]
    have hy_sq : y₀ ^ 2 ≤ 4 := by nlinarith
    have hy_2 : 2 * y₀ ≤ 4 := by linarith
    have h1 : y₀ ^ 2 * coeff k X ≤ 4 * coeff k X :=
      mul_le_mul_of_nonneg_right hy_sq (nonnegPS_X k)
    have h2 : (2 * y₀) * coeff k (X * U) ≤ 4 * coeff k (X * U) :=
      mul_le_mul_of_nonneg_right hy_2 (nonnegPS_mul nonnegPS_X hU_nn k)
    have hcoe4 : coeff k ((4 : PowerSeries ℝ) * X) = 4 * coeff k X := by
      rw [← map_ofNat C 4, coeff_C_mul]
    have hcoe4xu : coeff k ((4 : PowerSeries ℝ) * (X * U)) = 4 * coeff k (X * U) := by
      rw [← map_ofNat C 4, coeff_C_mul]
    rw [hcoe4, hcoe4xu]
    linarith
  have hΔ₀_le : (1 / (4 * (n : ℝ))) * coeff k U ≤ Δ * coeff k U :=
    mul_le_mul_of_nonneg_right hΔ_ge (hU_nn k)
  have hsum_coeff : coeff k (C x₀ * U ^ 2 + X * (C y₀ + U) ^ 2) ≤
      coeff k (U ^ 2 + 4 * X + 4 * X * U + X * U ^ 2) := by
    have heq : U ^ 2 + 4 * X + 4 * X * U + X * U ^ 2 =
        U ^ 2 + (4 * X + 4 * X * U + X * U ^ 2) := by ring
    rw [heq, map_add, map_add]
    linarith
  exact le_trans hΔ₀_le (le_trans hle_rhs hsum_coeff)

private lemma shift_U_majorant {n : ℕ} (hn : 2 ≤ n) {U : PowerSeries ℝ}
    (hU0 : coeff 0 U = 0) (hU_nn : NonnegPS U)
    (hquad : ∀ k : ℕ, 1 ≤ k →
      (1 / (4 * (n : ℝ))) * coeff k U ≤ coeff k (U ^ 2 + 4 * X + 4 * X * U + X * U ^ 2)) :
    ∀ k : ℕ, 1 ≤ k → coeff k U ≤ (1 / (32 * (n : ℝ))) * (catalan k : ℝ) * (1024 * (n : ℝ) ^ 2) ^ k := by
  let Δ₀ : ℝ := 1 / (4 * (n : ℝ))
  let α : ℝ := 1 / (32 * (n : ℝ))
  let β : ℝ := 1024 * (n : ℝ) ^ 2
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hk_ineq := hquad k hk
    have ih0 : ∀ i : ℕ, i < k →
        coeff i U ≤ if i = 0 then (0 : ℝ) else α * (catalan i : ℝ) * β ^ i := by
      intro i hi
      by_cases hi0 : i = 0
      · simp [hi0, hU0]
      · rw [if_neg hi0]
        exact ih i hi (Nat.pos_of_ne_zero hi0)
    have hU2_le : ∀ m : ℕ, m ≤ k →
        coeff m (U ^ 2) ≤ (4 * α ^ 2 * (catalan m : ℝ)) * β ^ m := by
      intro m hm
      rw [pow_two, coeff_mul]
      calc
        ∑ ij ∈ antidiagonal m, coeff ij.1 U * coeff ij.2 U
            ≤ ∑ ij ∈ antidiagonal m,
                (if ij.1 = 0 then (0 : ℝ) else α * (catalan ij.1 : ℝ) * β ^ ij.1) *
                  (if ij.2 = 0 then (0 : ℝ) else α * (catalan ij.2 : ℝ) * β ^ ij.2) := by
          refine Finset.sum_le_sum fun ij hij => ?_
          have hij_sum : ij.1 + ij.2 = m := mem_antidiagonal.mp hij
          rcases eq_or_lt_of_le hm with rfl | hmlt
          · by_cases h1 : ij.1 = 0
            · simp [h1, hU0]
            · by_cases h2 : ij.2 = 0
              · simp [h2, hU0]
              · have hi1 : ij.1 < m := by omega
                have hi2 : ij.2 < m := by omega
                rw [if_neg h1, if_neg h2]
                exact mul_le_mul (ih ij.1 hi1 (Nat.pos_of_ne_zero h1))
                  (ih ij.2 hi2 (Nat.pos_of_ne_zero h2))
                  (hU_nn ij.2) (by positivity)
          · have hi1 : ij.1 < k := by omega
            have hi2 : ij.2 < k := by omega
            refine mul_le_mul (ih0 ij.1 hi1) (ih0 ij.2 hi2) (hU_nn ij.2) ?_
            split_ifs <;> positivity
        _ = α ^ 2 * β ^ m * ∑ ij ∈ antidiagonal m,
                (if ij.1 = 0 then (0 : ℝ) else (catalan ij.1 : ℝ)) *
                  (if ij.2 = 0 then (0 : ℝ) else (catalan ij.2 : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ij hij => ?_
          have hij_sum : ij.1 + ij.2 = m := mem_antidiagonal.mp hij
          by_cases h1 : ij.1 = 0
          · simp [h1]
          · by_cases h2 : ij.2 = 0
            · simp [h2]
            · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
              calc
                α * (catalan ij.1 : ℝ) * β ^ ij.1 * (α * (catalan ij.2 : ℝ) * β ^ ij.2)
                    = α ^ 2 * (β ^ ij.1 * β ^ ij.2) * ((catalan ij.1 : ℝ) * (catalan ij.2 : ℝ)) := by
                  ring
                _ = α ^ 2 * β ^ m * ((catalan ij.1 : ℝ) * (catalan ij.2 : ℝ)) := by
                  rw [← pow_add, hij_sum]
        _ ≤ α ^ 2 * β ^ m * (4 * (catalan m : ℝ)) :=
          mul_le_mul_of_nonneg_left (catalan_sq_sum_le m) (by positivity)
        _ = (4 * α ^ 2 * (catalan m : ℝ)) * β ^ m := by ring
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hU2_1 : coeff 1 (U ^ 2) = 0 := by
        rw [pow_two, coeff_mul]
        refine Finset.sum_eq_zero fun ij hij => ?_
        have hij_sum : ij.1 + ij.2 = 1 := mem_antidiagonal.mp hij
        rcases Nat.eq_zero_or_pos ij.1 with h1 | h1
        · simp [h1, hU0]
        · have h2 : ij.2 = 0 := by omega
          simp [h2, hU0]
      have h4X_1 : coeff 1 ((4 : PowerSeries ℝ) * X) = 4 := by
        rw [← map_ofNat C 4, coeff_C_mul, coeff_X, if_pos rfl, mul_one]
      have h4XU_1 : coeff 1 ((4 : PowerSeries ℝ) * X * U) = 0 := by
        rw [mul_assoc, ← map_ofNat C 4, coeff_C_mul, coeff_succ_X_mul, hU0, mul_zero]
      have hXU2_1 : coeff 1 (X * U ^ 2) = 0 := by
        rw [coeff_succ_X_mul, pow_two, coeff_mul, Finset.Nat.antidiagonal_zero]
        simp [hU0]
      rw [map_add, map_add, map_add, hU2_1, h4X_1, h4XU_1, hXU2_1] at hk_ineq
      simp only [zero_add, add_zero] at hk_ineq
      have hgoal1 : α * (catalan 1 : ℝ) * β ^ 1 = 32 * (n : ℝ) := by
        dsimp only [α, β]
        simp only [catalan_one, Nat.cast_one, mul_one, pow_one]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]
        norm_num
      have hbound1 : coeff 1 U ≤ 16 * (n : ℝ) := by
        have heq1 : 4 / Δ₀ = 16 * (n : ℝ) := by
          dsimp only [Δ₀]
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp [hn0]
          norm_num
        rw [← heq1, le_div_iff₀' hΔ₀_pos]
        exact hk_ineq
      linarith
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
      have hj1 : 1 ≤ j := by omega
      have h4X : coeff (j + 1) ((4 : PowerSeries ℝ) * X) = 0 := by
        rw [← map_ofNat C 4, coeff_C_mul, coeff_X, if_neg (by omega), mul_zero]
      have h4XU : coeff (j + 1) ((4 : PowerSeries ℝ) * X * U) ≤
          (4 * α * (catalan j : ℝ)) * β ^ j := by
        rw [mul_assoc, ← map_ofNat C 4, coeff_C_mul, coeff_succ_X_mul]
        have := ih j (by omega) hj1
        linarith
      have hXU2 : coeff (j + 1) (X * U ^ 2) ≤ (4 * α ^ 2 * (catalan j : ℝ)) * β ^ j := by
        rw [coeff_succ_X_mul]
        exact hU2_le j (by omega)
      have hU2 : coeff (j + 1) (U ^ 2) ≤ (4 * α ^ 2 * (catalan (j + 1) : ℝ)) * β ^ (j + 1) :=
        hU2_le (j + 1) le_rfl
      have hcat_j : (catalan j : ℝ) ≤ (catalan (j + 1) : ℝ) := by
        exact_mod_cast catalan_le_succ j
      have h4XU' : coeff (j + 1) ((4 : PowerSeries ℝ) * X * U) ≤
          (4 / β) * (α * (catalan (j + 1) : ℝ) * β ^ (j + 1)) := by
        have h1 : (4 * α * (catalan j : ℝ)) * β ^ j ≤ (4 * α * (catalan (j + 1) : ℝ)) * β ^ j := by
          gcongr
        have h2 : (4 * α * (catalan (j + 1) : ℝ)) * β ^ j =
            (4 / β) * (α * (catalan (j + 1) : ℝ) * β ^ (j + 1)) := by
          have hβ0 : β ≠ 0 := hβ_pos.ne'
          have hp : β ^ (j + 1) = β ^ j * β := pow_succ β j
          rw [hp]
          field_simp [hβ0]
        linarith
      have hXU2' : coeff (j + 1) (X * U ^ 2) ≤
          (4 * α / β) * (α * (catalan (j + 1) : ℝ) * β ^ (j + 1)) := by
        have h1 : (4 * α ^ 2 * (catalan j : ℝ)) * β ^ j ≤
            (4 * α ^ 2 * (catalan (j + 1) : ℝ)) * β ^ j := by
          gcongr
        have h2 : (4 * α ^ 2 * (catalan (j + 1) : ℝ)) * β ^ j =
            (4 * α / β) * (α * (catalan (j + 1) : ℝ) * β ^ (j + 1)) := by
          have hβ0 : β ≠ 0 := hβ_pos.ne'
          have hp : β ^ (j + 1) = β ^ j * β := pow_succ β j
          rw [hp]
          field_simp [hβ0]
        linarith
      have hU2' : coeff (j + 1) (U ^ 2) ≤
          (4 * α) * (α * (catalan (j + 1) : ℝ) * β ^ (j + 1)) := by
        linarith [show (4 * α ^ 2 * (catalan (j + 1) : ℝ)) * β ^ (j + 1) =
          (4 * α) * (α * (catalan (j + 1) : ℝ) * β ^ (j + 1)) by ring]
      rw [map_add, map_add, map_add, h4X, add_zero] at hk_ineq
      have hrhs_comb : Δ₀ * coeff (j + 1) U ≤
          (4 * α + 4 / β + 4 * α / β) * (α * (catalan (j + 1) : ℝ) * β ^ (j + 1)) := by
        linarith
      have hcoeff_lt : 4 * α + 4 / β + 4 * α / β ≤ Δ₀ := by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have h4a : 4 * α = 1 / (8 * (n : ℝ)) := by
          dsimp only [α]; field_simp [hn0]; norm_num
        have h4b : 4 / β ≤ 1 / (512 * (n : ℝ)) := by
          dsimp only [β]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h4ab : 4 * α / β ≤ 1 / (32768 * (n : ℝ)) := by
          have h4ab_eq : 4 * α / β = 1 / (8192 * (n : ℝ) ^ 3) := by
            dsimp only [α, β]
            field_simp [hn0]
            norm_num
          rw [h4ab_eq, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [show (8 : ℝ) ≤ (n : ℝ) ^ 3 by nlinarith]
        have hsum_le : 1 / (8 * (n : ℝ)) + 1 / (512 * (n : ℝ)) + 1 / (32768 * (n : ℝ)) ≤ Δ₀ := by
          dsimp only [Δ₀]
          rw [div_add_div _ _ (by positivity) (by positivity),
            div_add_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have h_nonneg_rhs : 0 ≤ α * (catalan (j + 1) : ℝ) * β ^ (j + 1) := by positivity
      have hstep : Δ₀ * coeff (j + 1) U ≤ Δ₀ * (α * (catalan (j + 1) : ℝ) * β ^ (j + 1)) :=
        le_trans hrhs_comb (mul_le_mul_of_nonneg_right hcoeff_lt h_nonneg_rhs)
      exact le_of_mul_le_mul_left hstep hΔ₀_pos

private lemma partial_sum_shifted_le {FR G : PowerSeries ℝ} {x₀ x₁ y₀ α β h : ℝ}
    (hx₀_nn : 0 ≤ x₀) (hx₀_lt_x₁ : x₀ < x₁) (hFR_bound : BoundAt x₁ FR)
    (hG_eq : G = shiftPS x₀ FR) (hG_c0 : coeff 0 G = y₀) (hy₀_le2 : y₀ ≤ 2)
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hh_pos : 0 < h) (hval : 4 * β * h = 1 / 2)
    (hG_maj : ∀ k : ℕ, 1 ≤ k → coeff k G ≤ α * (catalan k : ℝ) * β ^ k) (M : ℕ) :
    ∑ m ∈ Finset.range M, coeff m FR * (x₀ + h) ^ m ≤ 2 + 2 * α := by
  have hbin : ∀ m ∈ Finset.range M,
      coeff m FR * (x₀ + h) ^ m =
        ∑ k ∈ Finset.range M,
          (Nat.choose m k : ℝ) * coeff m FR * x₀ ^ (m - k) * h ^ k := by
    intro m hm
    have hmM : m < M := Finset.mem_range.mp hm
    rw [add_comm x₀ h, add_pow, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ M))]
    · refine Finset.sum_congr rfl fun k _ => by ring
    · intro k _ hknot
      have hlt : m < k := by
        rw [Finset.mem_range, not_lt] at hknot
        exact hknot
      simp [Nat.choose_eq_zero_of_lt hlt]
  rw [Finset.sum_congr rfl hbin, Finset.sum_comm]
  have h_inner_le : ∀ k ∈ Finset.range M,
      (∑ m ∈ Finset.range M, (Nat.choose m k : ℝ) * coeff m FR * x₀ ^ (m - k) * h ^ k) ≤
        coeff k G * h ^ k := by
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hh_pos.le k)
    have hsub_sum :
        ∑ m ∈ Finset.range M, (Nat.choose m k : ℝ) * coeff m FR * x₀ ^ (m - k) =
          ∑ u ∈ Finset.range (M - k), (Nat.choose (u + k) k : ℝ) * coeff (u + k) FR * x₀ ^ u := by
      have hsplit : Finset.range M = Finset.range k ∪ Finset.Ico k M := by
        ext m
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun m hm1 hm2 => by
        rw [Finset.mem_range] at hm1
        rw [Finset.mem_Ico] at hm2
        omega)]
      have hzero : ∑ m ∈ Finset.range k, (Nat.choose m k : ℝ) * coeff m FR * x₀ ^ (m - k) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hm)]
      rw [hzero, zero_add]
      refine Finset.sum_nbij' (fun m => m - k) (fun u => u + k) ?_ ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
      · intro u hu; rw [Finset.mem_range] at hu; rw [Finset.mem_Ico]; omega
      · intro m hm; rw [Finset.mem_Ico] at hm; omega
      · intro u _; omega
      · intro m hm; rw [Finset.mem_Ico] at hm; rw [Nat.sub_add_cancel hm.1]
    rw [hsub_sum, hG_eq]
    unfold shiftPS
    rw [coeff_mk]
    exact (summable_shift_coeff hx₀_nn hx₀_lt_x₁ hFR_bound k).sum_le_tsum
      (Finset.range (M - k)) fun u _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hFR_bound.1 _)) (pow_nonneg hx₀_nn u)
  have hcoeff_maj : ∀ k ∈ Finset.range M,
      coeff k G * h ^ k ≤ (if k = 0 then (2 : ℝ) else α * (4 * β * h) ^ k) := by
    intro k _
    by_cases hk0 : k = 0
    · subst hk0
      simp [hG_c0, hy₀_le2]
    · rw [if_neg hk0]
      have h1 := hG_maj k (Nat.pos_of_ne_zero hk0)
      have h2 : (catalan k : ℝ) ≤ 4 ^ k := by exact_mod_cast catalan_le_four_pow k
      have h12 : coeff k G ≤ α * (4 : ℝ) ^ k * β ^ k := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hα_pos.le)
          (pow_nonneg hβ_pos.le k)
        linarith
      calc
        coeff k G * h ^ k ≤ (α * (4 : ℝ) ^ k * β ^ k) * h ^ k :=
          mul_le_mul_of_nonneg_right h12 (pow_nonneg hh_pos.le k)
        _ = α * (4 * β * h) ^ k := by rw [mul_pow, mul_pow]; ring
  have hsplit_maj :
      ∑ k ∈ Finset.range M, (if k = 0 then (2 : ℝ) else α * (4 * β * h) ^ k) ≤
        2 + ∑ k ∈ Finset.range M, α * (4 * β * h) ^ k := by
    cases M with
    | zero => norm_num
    | succ M' =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_zero, mul_one]
      linarith [show 0 ≤ α from hα_pos.le]
  have hgeom_sum : ∑ k ∈ Finset.range M, α * (4 * β * h) ^ k ≤ 2 * α := by
    rw [← Finset.mul_sum]
    simp_rw [hval]
    have hgeom : Summable fun k : ℕ => ((1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum_le : ∑ k ∈ Finset.range M, ((1 / 2 : ℝ) ^ k) ≤ ∑' k : ℕ, ((1 / 2 : ℝ) ^ k) :=
      hgeom.sum_le_tsum (Finset.range M) fun k _ => by positivity
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum_le
    have hts : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [hts] at hsum_le
    nlinarith
  calc
    ∑ k ∈ Finset.range M, ∑ m ∈ Finset.range M,
        (Nat.choose m k : ℝ) * coeff m FR * x₀ ^ (m - k) * h ^ k
        ≤ ∑ k ∈ Finset.range M, coeff k G * h ^ k := Finset.sum_le_sum h_inner_le
    _ ≤ ∑ k ∈ Finset.range M, (if k = 0 then (2 : ℝ) else α * (4 * β * h) ^ k) :=
      Finset.sum_le_sum hcoeff_maj
    _ ≤ 2 + ∑ k ∈ Finset.range M, α * (4 * β * h) ^ k := hsplit_maj
    _ ≤ 2 + 2 * α := by linarith

private lemma neg_coeff_of_eq {n : ℕ} (hn : 2 ≤ n) (F : PowerSeries ℤ)
    (hFeq : F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n)) :
    ∃ m : ℕ, coeff m F < 0 := by
  by_contra hnone
  push Not at hnone
  have hF_add : F + X ^ n * F ^ (2 * n) = 1 + X * F ^ 2 := by
    nth_rw 1 [hFeq]
    ring
  let FR : PowerSeries ℝ := PowerSeries.map (Int.castRingHom ℝ) F
  have hFR_nn : NonnegPS FR := by
    intro m
    dsimp only [FR]
    rw [coeff_map]
    change (0 : ℝ) ≤ ((coeff m F : ℤ) : ℝ)
    exact_mod_cast hnone m
  have hFR_eq : FR + X ^ n * FR ^ (2 * n) = 1 + X * FR ^ 2 := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom ℝ)) hF_add
    simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at hm
    exact hm
  have hc0 : coeff 0 FR = 1 := by
    have h := congrArg (coeff 0) hFR_eq
    rw [map_add, map_add, coeff_X_pow_mul_eq, if_neg (by omega), add_zero, coeff_one,
      if_pos rfl, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, add_zero] at h
    simpa [coeff_zero_eq_constantCoeff] using h
  have hc1 : coeff 1 FR = 1 := by
    have h := congrArg (coeff 1) hFR_eq
    rw [map_add, map_add, coeff_X_pow_mul_eq, if_neg (by omega), add_zero, coeff_one,
      if_neg (by omega), zero_add, coeff_succ_X_mul, pow_two, coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
    simpa [hc0] using h
  have hcat_bound : ∀ m : ℕ, coeff m FR ≤ (catalan m : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have hm := congrArg (coeff m) hFR_eq
      have hnn_term : 0 ≤ coeff m (X ^ n * FR ^ (2 * n)) :=
        nonnegPS_mul (nonnegPS_pow nonnegPS_X n) (nonnegPS_pow hFR_nn (2 * n)) m
      have hle_rhs : coeff m FR ≤ coeff m (1 + X * FR ^ 2) := by
        rw [map_add] at hm
        linarith
      cases m with
      | zero => simp [hc0]
      | succ k =>
        rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero k), zero_add,
          coeff_succ_X_mul, pow_two, coeff_mul] at hle_rhs
        have hsum_le :
            ∑ ij ∈ antidiagonal k, coeff ij.1 FR * coeff ij.2 FR ≤
              ∑ ij ∈ antidiagonal k, (catalan ij.1 : ℝ) * (catalan ij.2 : ℝ) := by
          refine Finset.sum_le_sum fun ij hij => ?_
          have hsum := mem_antidiagonal.mp hij
          exact mul_le_mul (ih ij.1 (by omega)) (ih ij.2 (by omega))
            (hFR_nn ij.2) (Nat.cast_nonneg _)
        have hcat_eq :
            ∑ ij ∈ antidiagonal k, (catalan ij.1 : ℝ) * (catalan ij.2 : ℝ) =
              (catalan (k + 1) : ℝ) := by
          exact_mod_cast (catalan_succ' k).symm
        exact le_trans hle_rhs (hcat_eq ▸ hsum_le)
  let E : Set ℝ := {x : ℝ | 0 ≤ x ∧ Summable fun m => coeff m FR * x ^ m}
  have h_lt_quarter : ∀ x : ℝ, 0 ≤ x → x < 1 / 4 → x ∈ E := by
    intro x hx0 hx4
    refine ⟨hx0, ?_⟩
    have h4x_lt : 4 * x < 1 := by linarith
    have hgeom : Summable fun m : ℕ => (4 * x) ^ m :=
      summable_geometric_of_lt_one (mul_nonneg (by norm_num) hx0) h4x_lt
    refine hgeom.of_nonneg_of_le (fun m => mul_nonneg (hFR_nn m) (pow_nonneg hx0 m)) fun m => ?_
    have hcm : coeff m FR ≤ 4 ^ m := le_trans (hcat_bound m) (by exact_mod_cast catalan_le_four_pow m)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hcm (pow_nonneg hx0 m)
  have hE_ne : E.Nonempty := ⟨1 / 8, h_lt_quarter (1 / 8) (by norm_num) (by norm_num)⟩
  have hE_prop : ∀ x ∈ E,
      (∑' m, coeff m FR * x ^ m) + x ^ n * (∑' m, coeff m FR * x ^ m) ^ (2 * n) =
        1 + x * (∑' m, coeff m FR * x ^ m) ^ 2 ∧
      1 + x ≤ (∑' m, coeff m FR * x ^ m) ∧
      (∑' m, coeff m FR * x ^ m) ≤ 2 ∧
      x ≤ 1 := by
    intro x hxE
    rcases hxE with ⟨hx0, hsum⟩
    let y : ℝ := ∑' m, coeff m FR * x ^ m
    have hy2 := eval_nonneg_pow hFR_nn hx0 hsum 2
    have hy2n := eval_nonneg_pow hFR_nn hx0 hsum (2 * n)
    have hX2 := summable_X_pow_mul hy2.1
    have hXn2n := summable_X_pow_mul_pow hy2n.1 n
    have heq_tsum : y + x ^ n * y ^ (2 * n) = 1 + x * y ^ 2 := by
      have hlhs : ∑' m, coeff m (FR + X ^ n * FR ^ (2 * n)) * x ^ m = y + x ^ n * y ^ (2 * n) := by
        simp only [map_add, add_mul]
        rw [hsum.tsum_add hXn2n.1, hXn2n.2, hy2n.2]
      have hrhs : ∑' m, coeff m (1 + X * FR ^ 2) * x ^ m = 1 + x * y ^ 2 := by
        have h1sum : ∑' m, coeff m (1 : PowerSeries ℝ) * x ^ m = 1 := by
          rw [tsum_eq_single 0]
          · simp
          · intro m hm; simp [hm]
        simp only [map_add, add_mul]
        rw [(boundAt_one x).2.tsum_add hX2.1, h1sum, hX2.2, hy2.2]
      rw [← hlhs, ← hrhs, hFR_eq]
    have h1x_le : 1 + x ≤ y := by
      have hsub := hsum.sum_le_tsum (Finset.range 2)
        (fun m _ => mul_nonneg (hFR_nn m) (pow_nonneg hx0 m))
      simpa [Finset.sum_range_succ, hc0, hc1] using hsub
    have hy_le2 : y ≤ 2 := by
      let v : ℝ := x * y ^ 2
      have hv_nn : 0 ≤ v := mul_nonneg hx0 (sq_nonneg y)
      have hvn : x ^ n * y ^ (2 * n) = v ^ n := by
        dsimp only [v]
        rw [mul_pow, ← pow_mul, mul_comm 2 n]
      have hy_v : y = 1 + v - v ^ n := by linarith
      by_cases hv1 : v ≤ 1
      · have hvn0 : 0 ≤ v ^ n := pow_nonneg hv_nn n
        linarith
      · have hvgt : 1 < v := lt_of_not_ge hv1
        have hv2 : v ≤ v ^ 2 := by nlinarith
        have hvn_ge : v ^ 2 ≤ v ^ n := pow_le_pow_right₀ hvgt.le hn
        linarith
    have hx_le1 : x ≤ 1 := by linarith
    exact ⟨heq_tsum, h1x_le, hy_le2, hx_le1⟩
  have hE_bdd : BddAbove E := ⟨1, fun _ hx => (hE_prop _ hx).2.2.2⟩
  let R : ℝ := sSup E
  have hR_ge : 1 / 8 ≤ R := le_csSup hE_bdd (h_lt_quarter (1 / 8) (by norm_num) (by norm_num))
  let α : ℝ := 1 / (32 * (n : ℝ))
  let β : ℝ := 1024 * (n : ℝ) ^ 2
  let h : ℝ := 1 / (8 * β)
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hh_pos : 0 < h := by positivity
  let x₀ : ℝ := max 0 (R - h / 2)
  have hx₀_nn : 0 ≤ x₀ := le_max_left _ _
  have hx₀_lt_R : x₀ < R := max_lt (by linarith) (by linarith)
  have hR_lt_x₀h : R < x₀ + h := by
    have := le_max_right (0 : ℝ) (R - h / 2)
    linarith
  obtain ⟨x₁, hx₁E, hx₀_lt_x₁⟩ := exists_lt_of_lt_csSup hE_ne hx₀_lt_R
  have hx₀_E : x₀ ∈ E := by
    refine ⟨hx₀_nn, hx₁E.2.of_nonneg_of_le (fun m => mul_nonneg (hFR_nn m) (pow_nonneg hx₀_nn m))
      fun m => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀_nn hx₀_lt_x₁.le m) (hFR_nn m)⟩
  rcases hE_prop x₀ hx₀_E with ⟨hy₀_eq, h1x₀_le, hy₀_le2, hx₀_le1⟩
  let y₀ : ℝ := ∑' m, coeff m FR * x₀ ^ m
  have hy₀_ge1 : 1 ≤ y₀ := by linarith
  have hFR_bound : BoundAt x₁ FR := ⟨hFR_nn, hx₁E.2⟩
  let G : PowerSeries ℝ := shiftPS x₀ FR
  have hG_nn : NonnegPS G := nonnegPS_shiftPS hx₀_nn hFR_nn
  have hG_c0 : coeff 0 G = y₀ := by
    dsimp only [G, y₀]
    unfold shiftPS
    rw [coeff_mk]
    simp
  have hG_eq : G + (C x₀ + X) ^ n * G ^ (2 * n) = 1 + (C x₀ + X) * G ^ 2 := by
    have hshift_lhs : shiftPS x₀ (FR + X ^ n * FR ^ (2 * n)) =
        G + (C x₀ + X) ^ n * G ^ (2 * n) := by
      have h1 := boundAt_pow (le_trans hx₀_nn hx₀_lt_x₁.le) (boundAt_X x₁) n
      have h2 := boundAt_pow (le_trans hx₀_nn hx₀_lt_x₁.le) hFR_bound (2 * n)
      have hmul := boundAt_mul (le_trans hx₀_nn hx₀_lt_x₁.le) h1 h2
      rw [shiftPS_add hx₀_nn hx₀_lt_x₁ hFR_bound hmul,
        shiftPS_mul hx₀_nn hx₀_lt_x₁ h1 h2,
        shiftPS_pow hx₀_nn hx₀_lt_x₁ (boundAt_X x₁) n,
        shiftPS_pow hx₀_nn hx₀_lt_x₁ hFR_bound (2 * n),
        shiftPS_X]
    have hshift_rhs : shiftPS x₀ (1 + X * FR ^ 2) = 1 + (C x₀ + X) * G ^ 2 := by
      have h2 := boundAt_pow (le_trans hx₀_nn hx₀_lt_x₁.le) hFR_bound 2
      have hmul := boundAt_mul (le_trans hx₀_nn hx₀_lt_x₁.le) (boundAt_X x₁) h2
      rw [shiftPS_add hx₀_nn hx₀_lt_x₁ (boundAt_one x₁) hmul,
        shiftPS_one,
        shiftPS_mul hx₀_nn hx₀_lt_x₁ (boundAt_X x₁) h2,
        shiftPS_X,
        shiftPS_pow hx₀_nn hx₀_lt_x₁ hFR_bound 2]
    rw [← hshift_lhs, ← hshift_rhs, hFR_eq]
  let U : PowerSeries ℝ := G - C y₀
  have hU0 : coeff 0 U = 0 := by
    dsimp only [U]
    rw [map_sub, hG_c0, coeff_C, if_pos rfl, sub_self]
  have hUk : ∀ k : ℕ, 1 ≤ k → coeff k U = coeff k G := by
    intro k hk
    dsimp only [U]
    rw [map_sub, coeff_C, if_neg (by omega), sub_zero]
  have hU_nn : NonnegPS U := by
    intro k
    cases k with
    | zero => simp [hU0]
    | succ k => rw [hUk (k + 1) (by omega)]; exact hG_nn (k + 1)
  have hGU : G = C y₀ + U := by dsimp only [U]; ring
  have hquad := shift_U_quad hn hx₀_nn hx₀_le1 hy₀_ge1 hy₀_le2 hy₀_eq hU_nn (hGU ▸ hG_eq)
  have hU_maj := shift_U_majorant hn hU0 hU_nn hquad
  have hG_maj : ∀ k : ℕ, 1 ≤ k → coeff k G ≤ α * (catalan k : ℝ) * β ^ k := by
    intro k hk
    rw [← hUk k hk]
    exact hU_maj k hk
  have hval : 4 * β * h = 1 / 2 := by
    dsimp only [h]
    have hβ0 : β ≠ 0 := hβ_pos.ne'
    field_simp [hβ0]
    norm_num
  have hpart_bdd := partial_sum_shifted_le hx₀_nn hx₀_lt_x₁ hFR_bound rfl hG_c0 hy₀_le2
    hα_pos hβ_pos hh_pos hval hG_maj
  have hsum_new : Summable fun m : ℕ => coeff m FR * (x₀ + h) ^ m :=
    summable_of_sum_range_le
      (fun m => mul_nonneg (hFR_nn m) (pow_nonneg (add_nonneg hx₀_nn hh_pos.le) m)) hpart_bdd
  have hx₀h_E : x₀ + h ∈ E := ⟨add_nonneg hx₀_nn hh_pos.le, hsum_new⟩
  have hle_R : x₀ + h ≤ R := le_csSup hE_bdd hx₀h_E
  linarith

end Contradiction

end OeisA395838Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a395838.main := by
  intro n hn
  refine ⟨OeisA395838Proof.solF n, OeisA395838Proof.solF_eq (by omega), ?_⟩
  exact OeisA395838Proof.neg_coeff_of_eq hn (OeisA395838Proof.solF n)
    (OeisA395838Proof.solF_eq (by omega))
