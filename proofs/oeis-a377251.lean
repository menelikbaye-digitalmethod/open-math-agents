import OMAStatements.S_oeis_a377251

namespace Proof_S_oeis_a377251

open PowerSeries

private noncomputable def F : PowerSeries ℚ := 1 + X

private noncomputable def U : PowerSeries ℚ := F⁻¹

private noncomputable def g : PowerSeries ℚ := -X * U

private lemma F_const : constantCoeff F = 1 := by
  simp [F]

private lemma U_const : constantCoeff U = 1 := by
  simp [U, constantCoeff_inv, F_const]

private lemma g_const : constantCoeff g = 0 := by
  simp [g]

private lemma F_mul_U : F * U = 1 :=
  PowerSeries.mul_inv_cancel F (by simp [F_const])

private lemma U_mul_F : U * F = 1 := by
  rw [mul_comm, F_mul_U]

private lemma g_hasSubst : HasSubst g :=
  HasSubst.of_constantCoeff_zero' g_const

private noncomputable def s : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ :=
  substAlgHom g_hasSubst

private lemma s_eq_subst (B : PowerSeries ℚ) : s B = subst g B := by
  change substAlgHom g_hasSubst B = subst g B
  rw [coe_substAlgHom]

private lemma s_X : s X = g :=
  substAlgHom_X g_hasSubst

private lemma s_C (a : ℚ) : s (C a) = C a := by
  rw [s_eq_subst, subst_C]
  rfl

private lemma s_F : s F = U := by
  change s (1 + X) = U
  rw [map_add, map_one, s_X]
  calc
    1 + g = F * U - X * U := by rw [F_mul_U]; simp [g, sub_eq_add_neg]
    _ = U := by unfold F; ring

private lemma s_U : s U = F := by
  have h := congrArg (fun B => s B) F_mul_U
  simp only [map_mul, s_F, map_one] at h
  calc
    s U = (F * U) * s U := by rw [F_mul_U, one_mul]
    _ = F := by rw [mul_assoc, h, mul_one]

private lemma s_g : s g = X := by
  unfold g
  rw [map_mul, map_neg, s_X, s_U]
  change -(-X * U) * F = X
  simp only [neg_mul, neg_neg]
  rw [mul_assoc, U_mul_F, mul_one]

private lemma s_s (B : PowerSeries ℚ) : s (s B) = B := by
  have hg : subst g g = X := (s_eq_subst g).symm.trans s_g
  rw [s_eq_subst, s_eq_subst, subst_comp_subst_apply g_hasSubst g_hasSubst, hg, X_subst]

private lemma s_const (B : PowerSeries ℚ) : constantCoeff (s B) = constantCoeff B := by
  have h := congrArg (fun Q => constantCoeff (s Q)) (sub_const_eq_X_mul_shift B)
  simp only [map_sub, map_mul, s_C, s_X, g_const, zero_mul, constantCoeff_C] at h
  exact sub_eq_zero.mp h

/-- Substitute the involution and clear the denominator with the indicated weight. -/
private noncomputable def transform (d : ℕ) (B : PowerSeries ℚ) : PowerSeries ℚ :=
  F ^ d * s B

private lemma transform_add (d : ℕ) (B D : PowerSeries ℚ) :
    transform d (B + D) = transform d B + transform d D := by
  simp [transform, mul_add]

private lemma transform_sub (d : ℕ) (B D : PowerSeries ℚ) :
    transform d (B - D) = transform d B - transform d D := by
  simp [transform, mul_sub]

private lemma transform_mul (d e : ℕ) (B D : PowerSeries ℚ) :
    transform (d + e) (B * D) = transform d B * transform e D := by
  simp only [transform, pow_add, map_mul]
  ac_rfl

private lemma transform_pow (d n : ℕ) (B : PowerSeries ℚ) :
    transform (d * n) (B ^ n) = transform d B ^ n := by
  rw [transform, pow_mul, map_pow, ← mul_pow, transform]

private lemma transform_involutive (d : ℕ) (B : PowerSeries ℚ) :
    transform d (transform d B) = B := by
  simp only [transform, map_mul, map_pow, s_F, s_s]
  rw [← mul_assoc, ← mul_pow, F_mul_U, one_pow, one_mul]

private lemma transform_F : transform 2 F = F := by
  rw [transform, s_F, pow_two, mul_assoc, F_mul_U, mul_one]

private lemma transform_const (d : ℕ) (B : PowerSeries ℚ) :
    constantCoeff (transform d B) = constantCoeff B := by
  simp [transform, F_const, s_const]

private lemma g_pow (i : ℕ) :
    g ^ i = X ^ i * (C ((-1 : ℚ) ^ i) * U ^ i) := by
  have hg : g = X * (C (-1) * U) := by simp [g, C]
  rw [hg, mul_pow, mul_pow, map_pow]

private lemma transform_X_pow_mul (d i : ℕ) (B : PowerSeries ℚ) :
    transform d (X ^ i * B) =
      X ^ i * (C ((-1 : ℚ) ^ i) * (F ^ d * U ^ i * s B)) := by
  simp only [transform, map_mul, map_pow, s_X, g_pow]
  ac_rfl

private lemma leading_coeff (d i : ℕ) (B : PowerSeries ℚ) :
    coeff i (transform d (X ^ i * B)) = (-1 : ℚ) ^ i * constantCoeff B := by
  rw [transform_X_pow_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  simp [F_const, U_const, s_const]

private lemma F_pow_U_pow {d i : ℕ} (h : i ≤ d) : F ^ d * U ^ i = F ^ (d - i) := by
  conv_lhs => rw [← Nat.sub_add_cancel h, pow_add]
  rw [mul_assoc, ← mul_pow, F_mul_U, one_pow, mul_one]

private lemma coeff_F_pow (d i : ℕ) : coeff i (F ^ d) = (d.choose i : ℚ) := by
  have h : (((1 + Polynomial.X : Polynomial ℚ) ^ d : Polynomial ℚ) : PowerSeries ℚ) =
      F ^ d := by simp [F]
  rw [← h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private lemma coeff_transform_monomial (d i : ℕ) (h : i ≤ d) (a : ℚ) :
    coeff (d + 1) (transform d (monomial i a)) = 0 := by
  rw [monomial_eq_C_mul_X_pow, mul_comm, transform_X_pow_mul, F_pow_U_pow h, s_C]
  rw [coeff_X_pow_mul', if_pos (by omega), coeff_C_mul, coeff_mul_C, coeff_F_pow]
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, mul_zero]

private lemma coeff_transform_trunc (d j : ℕ) (h : j ≤ d + 1) (B : PowerSeries ℚ) :
    coeff (d + 1) (transform d (trunc j B : PowerSeries ℚ)) = 0 := by
  induction j with
  | zero => simp [transform]
  | succ j ih =>
    rw [trunc_succ, Polynomial.coe_add, Polynomial.coe_monomial, transform_add, map_add,
      ih (by omega), coeff_transform_monomial d j (by omega), add_zero]

/-- In weight d, monomials of degree at most d transform to polynomials of degree
at most d. The coefficient in degree d + 1 sees only the leading sign of the tail. -/
private lemma coeff_transform (d : ℕ) (B : PowerSeries ℚ) :
    coeff (d + 1) (transform d B) = (-1 : ℚ) ^ (d + 1) * coeff (d + 1) B := by
  conv_lhs => rw [eq_X_pow_mul_shift_add_trunc (d + 1) B]
  rw [transform_add, map_add, coeff_transform_trunc d (d + 1) le_rfl, add_zero, leading_coeff]
  simp

private lemma coeff_X_pow_mul_self (m : ℕ) (B : PowerSeries ℚ) :
    coeff m (X ^ m * B) = constantCoeff B := by
  rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]

private lemma transform_coeff_one (A : PowerSeries ℚ)
    (ha0 : constantCoeff A = 1) (ha1 : coeff 1 A = 1) :
    coeff 1 (transform 2 A) = 1 := by
  have h : (X : PowerSeries ℚ) ^ 2 ∣ A - F := X_pow_dvd_iff.mpr (by
    intro i hi
    interval_cases i <;> simp [F, ha0, ha1, coeff_one])
  obtain ⟨Q, hQ⟩ := h
  have hs := congrArg (transform 2) hQ
  rw [transform_sub, transform_F, transform_X_pow_mul] at hs
  have hc := congrArg (fun B => coeff 1 B) hs
  simpa [coeff_X_pow_mul', F, coeff_one, sub_eq_zero] using hc

/-- If A and B differ first at degree m, their nth powers have n times that
difference in degree m when both constant terms are one. -/
private lemma pow_sub_factor {A B Q : PowerSeries ℚ} {m : ℕ}
    (h : A - B = X ^ m * Q) (ha : constantCoeff A = 1) (hb : constantCoeff B = 1)
    (n : ℕ) :
    ∃ R : PowerSeries ℚ, A ^ n - B ^ n = X ^ m * R ∧
      constantCoeff R = (n : ℚ) * constantCoeff Q := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨R, hR, hc⟩ := ih
    refine ⟨A * R + Q * B ^ n, ?_, ?_⟩
    · calc
        A ^ (n + 1) - B ^ (n + 1) =
            A * (A ^ n - B ^ n) + (A - B) * B ^ n := by
          rw [pow_succ', pow_succ']
          ring
        _ = _ := by rw [hR, h]; ring
    · simp only [map_add, map_mul, map_pow, ha, hb, hc, one_mul, one_pow, mul_one,
        Nat.cast_succ]
      ring

/-- The vanishing diagonals force A to be fixed by the transform of weight two.
An even first differing coefficient contradicts the involution, and an odd
first differing coefficient contradicts the vanishing diagonal. -/
private lemma transform_fixed (A : PowerSeries ℚ)
    (ha0 : constantCoeff A = 1) (ha1 : coeff 1 A = 1)
    (hvanish : ∀ n : ℕ, coeff (2 * n + 1) (A ^ n) = 0) :
    transform 2 A = A := by
  let B := transform 2 A
  have hb0 : constantCoeff B = 1 := (transform_const 2 A).trans ha0
  have hb1 : coeff 1 B = 1 := transform_coeff_one A ha0 ha1
  have hbvanish (n : ℕ) : coeff (2 * n + 1) (B ^ n) = 0 := by
    change coeff (2 * n + 1) (transform 2 A ^ n) = 0
    rw [← transform_pow, coeff_transform, hvanish, mul_zero]
  have hanti : transform 2 (A - B) = -(A - B) := by
    simp only [transform_sub, B, transform_involutive]
    abel
  change B = A
  symm
  apply PowerSeries.ext
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hdvd : (X : PowerSeries ℚ) ^ m ∣ A - B := X_pow_dvd_iff.mpr (by
      intro i hi
      rw [map_sub, ih i hi, sub_self])
    obtain ⟨Q, hQ⟩ := hdvd
    have hc : coeff m (A - B) = constantCoeff Q := by rw [hQ, coeff_X_pow_mul_self]
    apply sub_eq_zero.mp
    rw [← map_sub, hc]
    rcases Nat.even_or_odd m with he | ⟨n, rfl⟩
    · have hs : coeff m (transform 2 (A - B)) = constantCoeff Q := by
        rw [hQ, leading_coeff, he.neg_one_pow, one_mul]
      rw [hanti, map_neg, hc] at hs
      linarith
    · by_cases hn : n = 0
      · subst n
        exact hc.symm.trans (by simp [ha1, hb1])
      · obtain ⟨R, hR, hRc⟩ := pow_sub_factor hQ ha0 hb0 n
        have hz : coeff (2 * n + 1) (A ^ n - B ^ n) = 0 := by
          rw [map_sub, hvanish, hbvanish, sub_zero]
        rw [hR, coeff_X_pow_mul_self, hRc] at hz
        exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn)

private lemma identities (A : PowerSeries ℚ)
    (ha0 : constantCoeff A = 1) (ha1 : coeff 1 A = 1)
    (hvanish : ∀ n : ℕ, coeff (2 * n + 1) (A ^ n) = 0) :
    (∀ n : ℕ, coeff (2 * n + 2) (A ^ n) = -coeff (2 * n + 3) (A ^ n)) ∧
    (∀ n k : ℕ, coeff (2 * n + 2 * k + 1) ((1 + X) ^ k * A ^ n) = 0) := by
  have hfix := transform_fixed A ha0 ha1 hvanish
  have hv (n k : ℕ) : coeff (2 * n + 2 * k + 1) (F ^ k * A ^ n) = 0 := by
    have h : transform (2 * n + 2 * k) (F ^ k * A ^ n) = F ^ k * A ^ n := by
      rw [add_comm (2 * n) (2 * k), transform_mul, transform_pow, transform_pow,
        transform_F, hfix]
    have hc := coeff_transform (2 * n + 2 * k) (F ^ k * A ^ n)
    have he : Even (2 * n + 2 * k) := ⟨n + k, by omega⟩
    rw [h, pow_succ, he.neg_one_pow] at hc
    linarith
  refine ⟨?_, hv⟩
  intro n
  have hk := hv n 1
  change coeff (2 * n + 2 + 1) (F ^ 1 * A ^ n) = 0 at hk
  rw [pow_one, F, add_mul, one_mul, map_add, coeff_succ_X_mul] at hk
  linarith

end Proof_S_oeis_a377251

theorem OMA.solution : type_of% @OMA.S_oeis_a377251.main := by
  intro A hA
  obtain ⟨h0, h1, _, hv⟩ := hA
  exact Proof_S_oeis_a377251.identities A
    (by simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0) h1 hv
