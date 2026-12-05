import OMAStatements.S_oeis_a365574

/-!
# Parity and mod-16 residues of OEIS A365574

Let `A(x)` be a formal power series over `ℚ` with constant term `1` satisfying
`[x^(n-1)] (1 + (n+1)*x*A)^n / A^n = n*(n+2)^(n-2)` for all `n > 1`.

1. Uniqueness: the coefficient condition at `n` enters linearly in `coeff (n - 1) A`
   with coefficient `-n`, so `A` is uniquely determined.
2. Existence via Lagrange inversion: let `F(u) = (u - 2*u^3 - 2*u^4) / (1 + u - 2*u^2)^2`
   over `ℤ`, let `U = F.substInv` be its compositional inverse, and define `B : PowerSeries ℤ`
   by `U = X * B`. Then `B` satisfies Georg Fischer's quartic equation
   `(1 - 2*X)*B = 1 - 3*X^2*B^2 + (2*X^2 - 4*X^3)*B^3 + (2*X^3 + 4*X^4)*B^4`.
   Over `ℚ`, `F'(u) = 1/(1-u)^2 - (2/3)/(1-u)^3 + (2/3)/(1+2u)^3`, and formal
   Lagrange-Burmann inversion gives `coeff (n-1) ((1 + (n+1)*U)^n / B^n) = n*(n+2)^(n-2)`.
   Hence `A` equals `B` cast to `ℚ`.
3. Parity: modulo `2`, `B₂ = 1 + X^2 * B₂^2 = 1 + X^2 * expand 2 B₂`, so `coeff k B` is odd
   iff `k = 2^n - 2` for some `n ≥ 1`.
4. Mod-16 congruence: lifting `S = ∑_{n≥1} X^(2^n - 2)` through three iterations of
   `Φ(f) = 1 + 2*X*f - 3*X^2*f^2 + (2*X^2 - 4*X^3)*f^3 + (2*X^3 + 4*X^4)*f^4` yields
   `B₁₆ = Φ(Φ(Φ(S)))` in `PowerSeries (ZMod 16)`. Splitting by `S = 1 + X^2 * expand 2 S`
   stabilizes at a fixed polynomial `F₄` after four parity slices, proving
   `coeff (2^n - 2) B ≡ 3 [ZMOD 16]` for all `n > 1`.
-/

namespace OMA.A365574Proof

open OMA.S_oeis_a365574
open PowerSeries

section Construction

noncomputable def dz : PowerSeries ℤ := 1 + X - 2 * X ^ 2

lemma constantCoeff_dz : constantCoeff dz = 1 := by
  simp [dz]

noncomputable def dzInv : PowerSeries ℤ := invOfUnit dz 1

lemma dz_mul_dzInv : dz * dzInv = 1 :=
  mul_invOfUnit dz 1 (by simpa using constantCoeff_dz)

noncomputable def fz : PowerSeries ℤ :=
  (X - 2 * X ^ 3 - 2 * X ^ 4) * dzInv ^ 2

lemma constantCoeff_fz : constantCoeff fz = 0 := by
  simp [fz]

lemma constantCoeff_map' {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (φ : PowerSeries R) : constantCoeff (PowerSeries.map f φ) = f (constantCoeff φ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

lemma coeff_one_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    coeff 1 (f * g) = constantCoeff f * coeff 1 g + coeff 1 f * constantCoeff g := by
  have hf := eq_X_mul_shift_add_const f
  have hg := eq_X_mul_shift_add_const g
  set f1 : PowerSeries R := mk fun p => coeff (p + 1) f
  set g1 : PowerSeries R := mk fun p => coeff (p + 1) g
  have hmul : f * g = C (constantCoeff f * constantCoeff g) +
      X * (C (constantCoeff f) * g1 + C (constantCoeff g) * f1) +
      X ^ 2 * (f1 * g1) := by
    conv_lhs => rw [hf, hg]
    rw [map_mul]
    ring
  have h1 : coeff 1 f = coeff 0 f1 := by simp [f1]
  have h2 : coeff 1 g = coeff 0 g1 := by simp [g1]
  rw [hmul, map_add, map_add, coeff_C, if_neg one_ne_zero, zero_add]
  rw [show (1 : ℕ) = 0 + 1 by rfl, coeff_succ_X_mul]
  rw [coeff_X_pow_mul', if_neg (by omega), add_zero]
  simp only [coeff_zero_eq_constantCoeff_apply, map_add, map_mul, constantCoeff_C]
  rw [← coeff_zero_eq_constantCoeff_apply f1, ← coeff_zero_eq_constantCoeff_apply g1, ← h1, ← h2]
  ring

lemma coeff_one_fz : coeff 1 fz = 1 := by
  have hcc : constantCoeff dzInv = 1 := by
    simp [dzInv, constantCoeff_invOfUnit]
  have hcc2 : constantCoeff (dzInv ^ 2) = 1 := by simp [hcc]
  have h0 : constantCoeff (X - 2 * X ^ 3 - 2 * X ^ 4 : PowerSeries ℤ) = 0 := by simp
  have h1 : coeff 1 (X - 2 * X ^ 3 - 2 * X ^ 4 : PowerSeries ℤ) = 1 := by
    rw [show (2 : PowerSeries ℤ) = C 2 from rfl, map_sub, map_sub, coeff_X, coeff_C_mul_X_pow,
      coeff_C_mul_X_pow]
    simp
  rw [fz, coeff_one_mul, hcc2, h0, h1]
  ring

local instance instInvertibleCoeffOneFz : Invertible (coeff 1 fz) := by
  rw [coeff_one_fz]
  exact invertibleOne

noncomputable def uz : PowerSeries ℤ := fz.substInv

lemma constantCoeff_uz : constantCoeff uz = 0 :=
  constantCoeff_substInv fz

lemma hasSubst_uz : HasSubst uz :=
  HasSubst.substInv fz

lemma coeff_one_uz : coeff 1 uz = 1 := by
  rw [uz, coeff_one_substInv]
  exact invOf_eq_right_inv (by rw [coeff_one_fz, mul_one])

lemma fz_subst_uz : fz.subst uz = X :=
  subst_substInv_right fz constantCoeff_fz

noncomputable def bz : PowerSeries ℤ :=
  PowerSeries.mk fun k => coeff (k + 1) uz

lemma uz_eq_X_mul_bz : uz = X * bz := by
  ext k
  cases k with
  | zero => simp [constantCoeff_uz]
  | succ k => simp [bz, coeff_succ_X_mul]

lemma constantCoeff_bz : constantCoeff bz = 1 := by
  simpa [bz] using coeff_one_uz

lemma bz_quartic :
    (1 - 2 * X) * bz =
      1 - 3 * X ^ 2 * bz ^ 2 + (2 * X ^ 2 - 4 * X ^ 3) * bz ^ 3 +
        (2 * X ^ 3 + 4 * X ^ 4) * bz ^ 4 := by
  have hfz : fz * dz ^ 2 = X - 2 * X ^ 3 - 2 * X ^ 4 := by
    calc
      fz * dz ^ 2 = (X - 2 * X ^ 3 - 2 * X ^ 4) * (dz * dzInv) ^ 2 := by
        rw [fz]
        ring
      _ = X - 2 * X ^ 3 - 2 * X ^ 4 := by
        rw [dz_mul_dzInv, one_pow, mul_one]
  have hsub := congrArg (subst uz) hfz
  have hu := hasSubst_uz
  rw [subst_mul hu, subst_pow hu, fz_subst_uz] at hsub
  have hdz_eq : dz = C 1 + X - C 2 * X ^ 2 := by simp [dz]
  have hdz : dz.subst uz = 1 + uz - 2 * uz ^ 2 := by
    rw [hdz_eq, subst_sub hu, subst_add hu, subst_mul hu, subst_pow hu, subst_X hu, subst_C,
      subst_C]
    simp
  have hrhs_eq : (X - 2 * X ^ 3 - 2 * X ^ 4 : PowerSeries ℤ) =
      X - C 2 * X ^ 3 - C 2 * X ^ 4 := by
    simp
  have hrhs : (X - 2 * X ^ 3 - 2 * X ^ 4 : PowerSeries ℤ).subst uz =
      uz - 2 * uz ^ 3 - 2 * uz ^ 4 := by
    rw [hrhs_eq, subst_sub hu, subst_sub hu, subst_mul hu, subst_mul hu, subst_pow hu,
      subst_pow hu, subst_X hu, subst_C]
    simp
  rw [hdz, hrhs, uz_eq_X_mul_bz] at hsub
  have hX : X * ((1 - 2 * X) * bz -
      (1 - 3 * X ^ 2 * bz ^ 2 + (2 * X ^ 2 - 4 * X ^ 3) * bz ^ 3 +
        (2 * X ^ 3 + 4 * X ^ 4) * bz ^ 4)) = 0 := by
    linear_combination -hsub
  have hXne : (X : PowerSeries ℤ) ≠ 0 := X_ne_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left hXne)

end Construction

section RationalGF

noncomputable def bq : PowerSeries ℚ :=
  PowerSeries.map (Int.castRingHom ℚ) bz

noncomputable def uq : PowerSeries ℚ :=
  PowerSeries.map (Int.castRingHom ℚ) uz

noncomputable def fq : PowerSeries ℚ :=
  PowerSeries.map (Int.castRingHom ℚ) fz

noncomputable def dq : PowerSeries ℚ := 1 + X - 2 * X ^ 2

lemma uq_eq_X_mul_bq : uq = X * bq := by
  simpa [uq, bq, map_mul, map_X] using
    congrArg (PowerSeries.map (Int.castRingHom ℚ)) uz_eq_X_mul_bz

lemma constantCoeff_uq : constantCoeff uq = 0 := by
  simp [uq, constantCoeff_map', constantCoeff_uz]

lemma hasSubst_uq : HasSubst uq :=
  HasSubst.of_constantCoeff_zero' constantCoeff_uq

lemma constantCoeff_bq : constantCoeff bq = 1 := by
  simp [bq, constantCoeff_map', constantCoeff_bz]

lemma bq_mul_inv : bq * bq⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel bq (by simp [constantCoeff_bq])

lemma fq_subst_uq : fq.subst uq = X := by
  have h : MvPowerSeries.map (Int.castRingHom ℚ) (fz.subst uz) =
      PowerSeries.map (Int.castRingHom ℚ) X :=
    congrArg (PowerSeries.map (Int.castRingHom ℚ)) fz_subst_uz
  rw [PowerSeries.map_subst hasSubst_uz, map_X] at h
  exact h

lemma fq_mul_dq_sq : fq * dq ^ 2 = X - 2 * X ^ 3 - 2 * X ^ 4 := by
  have hfz : fz * dz ^ 2 = X - 2 * X ^ 3 - 2 * X ^ 4 := by
    calc
      fz * dz ^ 2 = (X - 2 * X ^ 3 - 2 * X ^ 4) * (dz * dzInv) ^ 2 := by
        rw [fz]; ring
      _ = X - 2 * X ^ 3 - 2 * X ^ 4 := by rw [dz_mul_dzInv, one_pow, mul_one]
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hfz
  simpa [fq, dq, dz, map_mul, map_pow, map_sub, map_add, map_X, map_ofNat] using h

noncomputable def p1 : PowerSeries ℚ := (1 - X)⁻¹

noncomputable def p2 : PowerSeries ℚ := (1 + 2 * X)⁻¹

lemma one_sub_X_mul_p1 : (1 - X) * p1 = 1 :=
  PowerSeries.mul_inv_cancel (1 - X) (by simp)

lemma one_add_2X_mul_p2 : (1 + 2 * X) * p2 = 1 :=
  PowerSeries.mul_inv_cancel (1 + 2 * X) (by simp)

lemma constantCoeff_p1 : constantCoeff p1 = 1 := by
  simp [p1, constantCoeff_inv]

lemma constantCoeff_p2 : constantCoeff p2 = 1 := by
  simp [p2, constantCoeff_inv]

lemma coeff_one_p2 : coeff 1 p2 = -2 := by
  have h := congrArg (coeff 1) one_add_2X_mul_p2
  rw [coeff_one, coeff_one_mul] at h
  have hc0 : constantCoeff (1 + 2 * X : PowerSeries ℚ) = 1 := by simp
  have hc1 : coeff 1 (1 + 2 * X : PowerSeries ℚ) = 2 := by
    rw [show (2 : PowerSeries ℚ) = C 2 from rfl, map_add, coeff_one, coeff_C_mul, coeff_X]
    simp
  rw [hc0, hc1, constantCoeff_p2] at h
  simp only [one_ne_zero, ↓reduceIte, one_mul, mul_one] at h
  linarith

lemma dq_eq_mul : dq = (1 - X) * (1 + 2 * X) := by
  rw [dq]
  ring

lemma derivative_fq :
    d⁄dX ℚ fq = p1 ^ 2 - C (2 / 3 : ℚ) * p1 ^ 3 + C (2 / 3 : ℚ) * p2 ^ 3 := by
  have hderiv := congrArg (d⁄dX ℚ) fq_mul_dq_sq
  have hd_dq : d⁄dX ℚ dq = 1 - 4 * X := by
    rw [dq, show (2 : PowerSeries ℚ) = C 2 from rfl]
    simp [map_sub, map_add]
    rw [map_ofNat]
    ring
  have hd_rhs : d⁄dX ℚ (X - 2 * X ^ 3 - 2 * X ^ 4 : PowerSeries ℚ) =
      1 - 6 * X ^ 2 - 8 * X ^ 3 := by
    rw [show (2 : PowerSeries ℚ) = C 2 from rfl]
    simp [map_sub]
    rw [map_ofNat]
    ring
  rw [Derivation.leibniz, derivative_pow, hd_dq, hd_rhs] at hderiv
  have hmul : (d⁄dX ℚ fq) * dq ^ 3 =
      (1 - 6 * X ^ 2 - 8 * X ^ 3) * dq -
        2 * (fq * dq ^ 2) * (1 - 4 * X) := by
    linear_combination dq * hderiv
  rw [fq_mul_dq_sq] at hmul
  have hpoly : (1 - 6 * X ^ 2 - 8 * X ^ 3) * dq -
      2 * (X - 2 * X ^ 3 - 2 * X ^ 4) * (1 - 4 * X) =
      1 - X - 10 * X ^ 3 - 8 * X ^ 4 := by
    rw [dq]
    ring
  rw [hpoly] at hmul
  have hsplit : (p1 ^ 2 - C (2 / 3 : ℚ) * p1 ^ 3 + C (2 / 3 : ℚ) * p2 ^ 3) * dq ^ 3 =
      1 - X - 10 * X ^ 3 - 8 * X ^ 4 := by
    have hp1 : (1 - X) * p1 = 1 := one_sub_X_mul_p1
    have hp2 : (1 + 2 * X) * p2 = 1 := one_add_2X_mul_p2
    have h1 : p1 ^ 2 * dq ^ 3 = (1 - X) * (1 + 2 * X) ^ 3 := by
      rw [dq_eq_mul]
      calc
        p1 ^ 2 * ((1 - X) * (1 + 2 * X)) ^ 3 =
            ((1 - X) * p1) ^ 2 * (1 - X) * (1 + 2 * X) ^ 3 := by ring
        _ = (1 - X) * (1 + 2 * X) ^ 3 := by rw [hp1, one_pow, one_mul]
    have h2 : p1 ^ 3 * dq ^ 3 = (1 + 2 * X) ^ 3 := by
      rw [dq_eq_mul]
      calc
        p1 ^ 3 * ((1 - X) * (1 + 2 * X)) ^ 3 =
            ((1 - X) * p1) ^ 3 * (1 + 2 * X) ^ 3 := by ring
        _ = (1 + 2 * X) ^ 3 := by rw [hp1, one_pow, one_mul]
    have h3 : p2 ^ 3 * dq ^ 3 = (1 - X) ^ 3 := by
      rw [dq_eq_mul]
      calc
        p2 ^ 3 * ((1 - X) * (1 + 2 * X)) ^ 3 =
            ((1 + 2 * X) * p2) ^ 3 * (1 - X) ^ 3 := by ring
        _ = (1 - X) ^ 3 := by rw [hp2, one_pow, one_mul]
    rw [add_mul, sub_mul, h1]
    rw [mul_assoc (C (2 / 3 : ℚ)), mul_assoc (C (2 / 3 : ℚ)), h2, h3]
    have h3ne : (3 : PowerSeries ℚ) ≠ 0 := by
      intro h0
      have h0' : constantCoeff (C (3 : ℚ)) = 0 := by
        simpa [map_ofNat] using congrArg constantCoeff h0
      rw [constantCoeff_C] at h0'
      norm_num at h0'
    apply mul_left_cancel₀ h3ne
    have hc3 : (3 : PowerSeries ℚ) * C (2 / 3 : ℚ) = 2 := by
      rw [← map_ofNat C 3, ← map_mul C, show (3 : ℚ) * (2 / 3 : ℚ) = 2 by norm_num, map_ofNat]
    calc
      3 * ((1 - X) * (1 + 2 * X) ^ 3 - C (2 / 3 : ℚ) * (1 + 2 * X) ^ 3 +
          C (2 / 3 : ℚ) * (1 - X) ^ 3)
          = 3 * (1 - X) * (1 + 2 * X) ^ 3 - (3 * C (2 / 3 : ℚ)) * (1 + 2 * X) ^ 3 +
              (3 * C (2 / 3 : ℚ)) * (1 - X) ^ 3 := by ring
      _ = 3 * (1 - X) * (1 + 2 * X) ^ 3 - 2 * (1 + 2 * X) ^ 3 + 2 * (1 - X) ^ 3 := by
            rw [hc3]
      _ = 3 * (1 - X - 10 * X ^ 3 - 8 * X ^ 4) := by ring
  have hcancel : ((d⁄dX ℚ fq) - (p1 ^ 2 - C (2 / 3 : ℚ) * p1 ^ 3 + C (2 / 3 : ℚ) * p2 ^ 3)) *
      dq ^ 3 = 0 := by
    rw [sub_mul, hmul, hsplit, sub_self]
  have hdq_ne : dq ^ 3 ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    simp [dq] at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_right hdq_ne)

lemma coeff_sub_one_X_pow_mul_inv (n m k : ℕ) (hn : 1 < n) (hm : 2 ≤ m) (hk : m ≤ k)
    (hkn : k ≤ n) :
    coeff (n - 1) ((1 - X : PowerSeries ℚ) ^ k * p1 ^ m * X ^ (n - k)) = 0 := by
  have hpow : (1 - X : PowerSeries ℚ) ^ k * p1 ^ m = (1 - X : PowerSeries ℚ) ^ (k - m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_add, mul_assoc, ← mul_pow, one_sub_X_mul_p1, one_pow, mul_one]
  rw [hpow]
  let q : Polynomial ℚ := (1 - Polynomial.X) ^ (k - m) * Polynomial.X ^ (n - k)
  have hcoe : (q : PowerSeries ℚ) = (1 - X : PowerSeries ℚ) ^ (k - m) * X ^ (n - k) := by
    simp [q]
  rw [← hcoe, Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hdeg1 : (1 - Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by compute_degree!
  have hdeg2 : ((1 - Polynomial.X : Polynomial ℚ) ^ (k - m)).natDegree ≤ k - m :=
    (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (k - m) hdeg1)
  have hdeg3 : (Polynomial.X ^ (n - k) : Polynomial ℚ).natDegree ≤ n - k :=
    Polynomial.natDegree_X_pow_le (n - k)
  have hdegq : q.natDegree ≤ (k - m) + (n - k) :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg2 hdeg3)
  omega

lemma coeff_add_2X_pow_mul_inv (n k : ℕ) (hn : 1 < n) (hk : 3 ≤ k) (hkn : k ≤ n) :
    coeff (n - 1) ((1 + 2 * X : PowerSeries ℚ) ^ k * p2 ^ 3 * X ^ (n - k)) = 0 := by
  have hpow : (1 + 2 * X : PowerSeries ℚ) ^ k * p2 ^ 3 =
      (1 + 2 * X : PowerSeries ℚ) ^ (k - 3) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_add, mul_assoc, ← mul_pow, one_add_2X_mul_p2, one_pow, mul_one]
  rw [hpow]
  let q : Polynomial ℚ := (1 + Polynomial.C 2 * Polynomial.X) ^ (k - 3) * Polynomial.X ^ (n - k)
  have hcoe : (q : PowerSeries ℚ) = (1 + 2 * X : PowerSeries ℚ) ^ (k - 3) * X ^ (n - k) := by
    rw [show (2 : PowerSeries ℚ) = C 2 from rfl]
    simp [q]
  rw [← hcoe, Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hdeg1 : (1 + Polynomial.C 2 * Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by compute_degree!
  have hdeg2 : ((1 + Polynomial.C 2 * Polynomial.X : Polynomial ℚ) ^ (k - 3)).natDegree ≤ k - 3 :=
    (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (k - 3) hdeg1)
  have hdeg3 : (Polynomial.X ^ (n - k) : Polynomial ℚ).natDegree ≤ n - k :=
    Polynomial.natDegree_X_pow_le (n - k)
  have hdegq : q.natDegree ≤ (k - 3) + (n - k) :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg2 hdeg3)
  omega

lemma coeff_main_rhs (n : ℕ) (hn : 1 < n) :
    coeff (n - 1) ((1 + ((n : PowerSeries ℚ) + 1) * X) ^ n * d⁄dX ℚ fq) =
      (n : ℚ) * ((n : ℚ) + 2) ^ (n - 2) := by
  rw [derivative_fq, mul_add, mul_sub, map_add, map_sub]
  have hbinom1 : (1 + ((n : PowerSeries ℚ) + 1) * X) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k : ℚ) * ((n : ℚ) + 2) ^ (n - k)) *
          ((1 - X) ^ k * X ^ (n - k)) := by
    have hlin : (1 + ((n : PowerSeries ℚ) + 1) * X) = (1 - X) + C ((n : ℚ) + 2) * X := by
      simp only [map_add, map_natCast, map_ofNat]
      ring
    rw [hlin, add_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [mul_pow, ← map_pow C, map_mul C, map_natCast]
    ring
  have hbinom2 : (1 + ((n : PowerSeries ℚ) + 1) * X) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k : ℚ) * ((n : ℚ) - 1) ^ (n - k)) *
          ((1 + 2 * X) ^ k * X ^ (n - k)) := by
    have hlin : (1 + ((n : PowerSeries ℚ) + 1) * X) =
        (1 + 2 * X) + C ((n : ℚ) - 1) * X := by
      simp only [map_sub, map_natCast, map_one]
      ring
    rw [hlin, add_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [mul_pow, ← map_pow C, map_mul C, map_natCast]
    ring
  have hc1 : coeff (n - 1) ((1 + ((n : PowerSeries ℚ) + 1) * X) ^ n * p1 ^ 2) =
      (n : ℚ) * ((n : ℚ) + 2) ^ (n - 1) := by
    rw [hbinom1, Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single 1]
    · have hmul : C ((n.choose 1 : ℚ) * ((n : ℚ) + 2) ^ (n - 1)) *
          ((1 - X : PowerSeries ℚ) ^ 1 * X ^ (n - 1)) * p1 ^ 2 =
          C ((n : ℚ) * ((n : ℚ) + 2) ^ (n - 1)) * (X ^ (n - 1) * p1) := by
        have hp : (1 - X) * p1 ^ 2 = p1 := by
          calc
            (1 - X) * p1 ^ 2 = ((1 - X) * p1) * p1 := by ring
            _ = p1 := by rw [one_sub_X_mul_p1, one_mul]
        simp only [Nat.choose_one_right, pow_one]
        calc
          C ((n : ℚ) * ((n : ℚ) + 2) ^ (n - 1)) * ((1 - X) * X ^ (n - 1)) * p1 ^ 2 =
              C ((n : ℚ) * ((n : ℚ) + 2) ^ (n - 1)) * (X ^ (n - 1) * ((1 - X) * p1 ^ 2)) := by
            ring
          _ = C ((n : ℚ) * ((n : ℚ) + 2) ^ (n - 1)) * (X ^ (n - 1) * p1) := by rw [hp]
      rw [hmul, coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        coeff_zero_eq_constantCoeff, constantCoeff_p1, mul_one]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rw [mul_assoc, coeff_C_mul]
      rcases k with _ | _ | k
      · simp only [Nat.sub_zero, pow_zero, one_mul]
        rw [coeff_X_pow_mul', if_neg (by omega), mul_zero]
      · exact absurd rfl hne
      · have heq : (1 - X : PowerSeries ℚ) ^ (k + 2) * X ^ (n - (k + 2)) * p1 ^ 2 =
            (1 - X : PowerSeries ℚ) ^ (k + 2) * p1 ^ 2 * X ^ (n - (k + 2)) := by ring
        rw [heq, coeff_sub_one_X_pow_mul_inv n 2 (k + 2) hn le_rfl (by omega) (by omega),
          mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hc2 : coeff (n - 1) ((1 + ((n : PowerSeries ℚ) + 1) * X) ^ n * (C (2 / 3 : ℚ) * p1 ^ 3)) =
      (2 / 3 : ℚ) * ((n : ℚ) * ((n : ℚ) + 2) ^ (n - 1) +
        ((n.choose 2 : ℚ) * ((n : ℚ) + 2) ^ (n - 2))) := by
    rw [mul_left_comm, coeff_C_mul, hbinom1, Finset.sum_mul, map_sum]
    have hsum : ∑ k ∈ Finset.range (n + 1),
        coeff (n - 1) (C ((n.choose k : ℚ) * ((n : ℚ) + 2) ^ (n - k)) *
          ((1 - X) ^ k * X ^ (n - k)) * p1 ^ 3) =
        coeff (n - 1) (C ((n.choose 1 : ℚ) * ((n : ℚ) + 2) ^ (n - 1)) *
          ((1 - X) ^ 1 * X ^ (n - 1)) * p1 ^ 3) +
        coeff (n - 1) (C ((n.choose 2 : ℚ) * ((n : ℚ) + 2) ^ (n - 2)) *
          ((1 - X) ^ 2 * X ^ (n - 2)) * p1 ^ 3) := by
      have h1mem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have h2mem : 2 ∈ (Finset.range (n + 1)).erase 1 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h2mem]
      have hrest : ∑ k ∈ ((Finset.range (n + 1)).erase 1).erase 2,
          coeff (n - 1) (C ((n.choose k : ℚ) * ((n : ℚ) + 2) ^ (n - k)) *
            ((1 - X) ^ k * X ^ (n - k)) * p1 ^ 3) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk1 : k ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hk2 : k ≠ 2 := (Finset.mem_erase.mp hk).1
        have hkr : k < n + 1 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
        rw [mul_assoc, coeff_C_mul]
        rcases lt_trichotomy k 1 with hk0 | rfl | hkgt
        · have hk0' : k = 0 := by omega
          subst hk0'
          have : (1 - X : PowerSeries ℚ) ^ 0 * X ^ (n - 0) * p1 ^ 3 = X ^ n * p1 ^ 3 := by simp
          rw [this, coeff_X_pow_mul', if_neg (by omega), mul_zero]
        · exact absurd rfl hk1
        · have hk3 : 3 ≤ k := by omega
          have heq : (1 - X : PowerSeries ℚ) ^ k * X ^ (n - k) * p1 ^ 3 =
              (1 - X : PowerSeries ℚ) ^ k * p1 ^ 3 * X ^ (n - k) := by ring
          rw [heq, coeff_sub_one_X_pow_mul_inv n 3 k hn (by omega) hk3 (by omega), mul_zero]
      rw [hrest, add_zero]
    rw [hsum]
    have ht1 : coeff (n - 1) (C ((n.choose 1 : ℚ) * ((n : ℚ) + 2) ^ (n - 1)) *
        ((1 - X : PowerSeries ℚ) ^ 1 * X ^ (n - 1)) * p1 ^ 3) =
        (n : ℚ) * ((n : ℚ) + 2) ^ (n - 1) := by
      have hp : (1 - X) * p1 ^ 3 = p1 ^ 2 := by
        calc
          (1 - X) * p1 ^ 3 = ((1 - X) * p1) * p1 ^ 2 := by ring
          _ = p1 ^ 2 := by rw [one_sub_X_mul_p1, one_mul]
      have hmul : C ((n.choose 1 : ℚ) * ((n : ℚ) + 2) ^ (n - 1)) *
          ((1 - X : PowerSeries ℚ) ^ 1 * X ^ (n - 1)) * p1 ^ 3 =
          C ((n : ℚ) * ((n : ℚ) + 2) ^ (n - 1)) * (X ^ (n - 1) * p1 ^ 2) := by
        simp only [Nat.choose_one_right, pow_one]
        calc
          C ((n : ℚ) * ((n : ℚ) + 2) ^ (n - 1)) * ((1 - X) * X ^ (n - 1)) * p1 ^ 3 =
              C ((n : ℚ) * ((n : ℚ) + 2) ^ (n - 1)) * (X ^ (n - 1) * ((1 - X) * p1 ^ 3)) := by
            ring
          _ = C ((n : ℚ) * ((n : ℚ) + 2) ^ (n - 1)) * (X ^ (n - 1) * p1 ^ 2) := by rw [hp]
      rw [hmul, coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        coeff_zero_eq_constantCoeff, map_pow, constantCoeff_p1, one_pow, mul_one]
    have ht2 : coeff (n - 1) (C ((n.choose 2 : ℚ) * ((n : ℚ) + 2) ^ (n - 2)) *
        ((1 - X : PowerSeries ℚ) ^ 2 * X ^ (n - 2)) * p1 ^ 3) =
        (n.choose 2 : ℚ) * ((n : ℚ) + 2) ^ (n - 2) := by
      have hp : (1 - X) ^ 2 * p1 ^ 3 = p1 := by
        calc
          (1 - X) ^ 2 * p1 ^ 3 = ((1 - X) * p1) ^ 2 * p1 := by ring
          _ = p1 := by rw [one_sub_X_mul_p1, one_pow, one_mul]
      have hmul : C ((n.choose 2 : ℚ) * ((n : ℚ) + 2) ^ (n - 2)) *
          ((1 - X : PowerSeries ℚ) ^ 2 * X ^ (n - 2)) * p1 ^ 3 =
          C ((n.choose 2 : ℚ) * ((n : ℚ) + 2) ^ (n - 2)) * (X ^ (n - 2) * p1) := by
        calc
          C ((n.choose 2 : ℚ) * ((n : ℚ) + 2) ^ (n - 2)) *
              ((1 - X : PowerSeries ℚ) ^ 2 * X ^ (n - 2)) * p1 ^ 3 =
              C ((n.choose 2 : ℚ) * ((n : ℚ) + 2) ^ (n - 2)) *
                (X ^ (n - 2) * ((1 - X) ^ 2 * p1 ^ 3)) := by ring
          _ = C ((n.choose 2 : ℚ) * ((n : ℚ) + 2) ^ (n - 2)) * (X ^ (n - 2) * p1) := by rw [hp]
      rw [hmul, coeff_C_mul, coeff_X_pow_mul' p1 (n - 2) (n - 1), if_pos (by omega)]
      have hsub1 : n - 1 - (n - 2) = 1 := by omega
      rw [hsub1]
      have hcoeff1_p1 : coeff 1 p1 = 1 := by
        have h := congrArg (coeff 1) one_sub_X_mul_p1
        rw [coeff_one, coeff_one_mul] at h
        have hc0 : constantCoeff (1 - X : PowerSeries ℚ) = 1 := by simp
        have hc1 : coeff 1 (1 - X : PowerSeries ℚ) = -1 := by simp
        rw [hc0, hc1, constantCoeff_p1] at h
        simp only [one_ne_zero, ↓reduceIte, one_mul, mul_one] at h
        linarith
      rw [hcoeff1_p1, mul_one]
    rw [ht1, ht2]
  have hc3 : coeff (n - 1) ((1 + ((n : PowerSeries ℚ) + 1) * X) ^ n * (C (2 / 3 : ℚ) * p2 ^ 3)) =
      0 := by
    rw [mul_left_comm, coeff_C_mul, hbinom2, Finset.sum_mul, map_sum]
    have hsum : ∑ k ∈ Finset.range (n + 1),
        coeff (n - 1) (C ((n.choose k : ℚ) * ((n : ℚ) - 1) ^ (n - k)) *
          ((1 + 2 * X) ^ k * X ^ (n - k)) * p2 ^ 3) =
        coeff (n - 1) (C ((n.choose 1 : ℚ) * ((n : ℚ) - 1) ^ (n - 1)) *
          ((1 + 2 * X) ^ 1 * X ^ (n - 1)) * p2 ^ 3) +
        coeff (n - 1) (C ((n.choose 2 : ℚ) * ((n : ℚ) - 1) ^ (n - 2)) *
          ((1 + 2 * X) ^ 2 * X ^ (n - 2)) * p2 ^ 3) := by
      have h1mem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have h2mem : 2 ∈ (Finset.range (n + 1)).erase 1 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h2mem]
      have hrest : ∑ k ∈ ((Finset.range (n + 1)).erase 1).erase 2,
          coeff (n - 1) (C ((n.choose k : ℚ) * ((n : ℚ) - 1) ^ (n - k)) *
            ((1 + 2 * X) ^ k * X ^ (n - k)) * p2 ^ 3) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk1 : k ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkr : k < n + 1 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
        have hk2 : k ≠ 2 := (Finset.mem_erase.mp hk).1
        rw [mul_assoc, coeff_C_mul]
        rcases lt_trichotomy k 1 with hk0 | rfl | hkgt
        · have hk0' : k = 0 := by omega
          subst hk0'
          have : (1 + 2 * X : PowerSeries ℚ) ^ 0 * X ^ (n - 0) * p2 ^ 3 = X ^ n * p2 ^ 3 := by simp
          rw [this, coeff_X_pow_mul', if_neg (by omega), mul_zero]
        · exact absurd rfl hk1
        · have hk3 : 3 ≤ k := by omega
          have heq : (1 + 2 * X : PowerSeries ℚ) ^ k * X ^ (n - k) * p2 ^ 3 =
              (1 + 2 * X : PowerSeries ℚ) ^ k * p2 ^ 3 * X ^ (n - k) := by ring
          rw [heq, coeff_add_2X_pow_mul_inv n k hn hk3 (by omega), mul_zero]
      rw [hrest, add_zero]
    rw [hsum]
    have ht1 : coeff (n - 1) (C ((n.choose 1 : ℚ) * ((n : ℚ) - 1) ^ (n - 1)) *
        ((1 + 2 * X : PowerSeries ℚ) ^ 1 * X ^ (n - 1)) * p2 ^ 3) =
        (n : ℚ) * ((n : ℚ) - 1) ^ (n - 1) := by
      have hp : (1 + 2 * X) * p2 ^ 3 = p2 ^ 2 := by
        calc
          (1 + 2 * X) * p2 ^ 3 = ((1 + 2 * X) * p2) * p2 ^ 2 := by ring
          _ = p2 ^ 2 := by rw [one_add_2X_mul_p2, one_mul]
      have hmul : C ((n.choose 1 : ℚ) * ((n : ℚ) - 1) ^ (n - 1)) *
          ((1 + 2 * X : PowerSeries ℚ) ^ 1 * X ^ (n - 1)) * p2 ^ 3 =
          C ((n : ℚ) * ((n : ℚ) - 1) ^ (n - 1)) * (X ^ (n - 1) * p2 ^ 2) := by
        simp only [Nat.choose_one_right, pow_one]
        calc
          C ((n : ℚ) * ((n : ℚ) - 1) ^ (n - 1)) * ((1 + 2 * X) * X ^ (n - 1)) * p2 ^ 3 =
              C ((n : ℚ) * ((n : ℚ) - 1) ^ (n - 1)) * (X ^ (n - 1) * ((1 + 2 * X) * p2 ^ 3)) := by
            ring
          _ = C ((n : ℚ) * ((n : ℚ) - 1) ^ (n - 1)) * (X ^ (n - 1) * p2 ^ 2) := by rw [hp]
      rw [hmul, coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        coeff_zero_eq_constantCoeff, map_pow, constantCoeff_p2, one_pow, mul_one]
    have ht2 : coeff (n - 1) (C ((n.choose 2 : ℚ) * ((n : ℚ) - 1) ^ (n - 2)) *
        ((1 + 2 * X : PowerSeries ℚ) ^ 2 * X ^ (n - 2)) * p2 ^ 3) =
        -((n.choose 2 : ℚ) * ((n : ℚ) - 1) ^ (n - 2) * 2) := by
      have hp : (1 + 2 * X) ^ 2 * p2 ^ 3 = p2 := by
        calc
          (1 + 2 * X) ^ 2 * p2 ^ 3 = ((1 + 2 * X) * p2) ^ 2 * p2 := by ring
          _ = p2 := by rw [one_add_2X_mul_p2, one_pow, one_mul]
      have hmul : C ((n.choose 2 : ℚ) * ((n : ℚ) - 1) ^ (n - 2)) *
          ((1 + 2 * X : PowerSeries ℚ) ^ 2 * X ^ (n - 2)) * p2 ^ 3 =
          C ((n.choose 2 : ℚ) * ((n : ℚ) - 1) ^ (n - 2)) * (X ^ (n - 2) * p2) := by
        calc
          C ((n.choose 2 : ℚ) * ((n : ℚ) - 1) ^ (n - 2)) *
              ((1 + 2 * X : PowerSeries ℚ) ^ 2 * X ^ (n - 2)) * p2 ^ 3 =
              C ((n.choose 2 : ℚ) * ((n : ℚ) - 1) ^ (n - 2)) *
                (X ^ (n - 2) * ((1 + 2 * X) ^ 2 * p2 ^ 3)) := by ring
          _ = C ((n.choose 2 : ℚ) * ((n : ℚ) - 1) ^ (n - 2)) * (X ^ (n - 2) * p2) := by rw [hp]
      rw [hmul, coeff_C_mul, coeff_X_pow_mul' p2 (n - 2) (n - 1), if_pos (by omega)]
      have hsub1 : n - 1 - (n - 2) = 1 := by omega
      rw [hsub1, coeff_one_p2]
      ring
    rw [ht1, ht2]
    have hch2 : (n.choose 2 : ℚ) * 2 = (n : ℚ) * ((n : ℚ) - 1) := by
      have hc := Nat.choose_two_right n
      have : (2 : ℚ) * (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
        have hnat : 2 * n.choose 2 = n * (n - 1) := by
          rw [hc]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
        have hcast : ((2 * n.choose 2 : ℕ) : ℚ) = ((n * (n - 1) : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
        exact hcast
      linarith
    have hpow_rel : ((n : ℚ) - 1) ^ (n - 1) = ((n : ℚ) - 1) * ((n : ℚ) - 1) ^ (n - 2) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    have hzero : (n : ℚ) * ((n : ℚ) - 1) ^ (n - 1) +
        -((n.choose 2 : ℚ) * ((n : ℚ) - 1) ^ (n - 2) * 2) = 0 := by
      rw [hpow_rel]
      calc
        (n : ℚ) * (((n : ℚ) - 1) * ((n : ℚ) - 1) ^ (n - 2)) +
            -((n.choose 2 : ℚ) * ((n : ℚ) - 1) ^ (n - 2) * 2)
            = ((n : ℚ) * ((n : ℚ) - 1) - (n.choose 2 : ℚ) * 2) * ((n : ℚ) - 1) ^ (n - 2) := by
              ring
        _ = 0 := by rw [hch2, sub_self, zero_mul]
    rw [hzero, mul_zero]
  rw [hc1, hc2, hc3, add_zero]
  have hch2 : 2 * (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
    have hc := Nat.choose_two_right n
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [hc]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hcast : ((2 * n.choose 2 : ℕ) : ℚ) = ((n * (n - 1) : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
    exact hcast
  have hpow_rel : ((n : ℚ) + 2) ^ (n - 1) = ((n : ℚ) + 2) * ((n : ℚ) + 2) ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have hch2' : (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by linarith
  rw [hpow_rel, hch2']
  ring

lemma coeff_X_mul_deriv_sub (E : PowerSeries ℚ) (n : ℕ) (hn : 1 < n) :
    coeff (n - 1) (X * d⁄dX ℚ E - C ((n : ℚ) - 1) * E) = 0 := by
  rw [map_sub, coeff_C_mul]
  obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
  rw [hm, coeff_succ_X_mul, coeff_derivative]
  have hcast : ((m : ℚ) + 1) = ((n : ℚ) - 1) := by
    have : (m + 1 : ℕ) = n - 1 := hm.symm
    have hq : ((m + 1 : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) := by exact_mod_cast this
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hq
    exact hq
  rw [hcast]
  ring

lemma lagrange_algebra (n : ℕ) (hn : 1 < n) (c : ℚ) (bv uv Q R H : PowerSeries ℚ)
    (huv : uv = X * bv) (hbv_inv : bv * bv⁻¹ = 1) (hu : HasSubst uv)
    (hsub_H : H.subst uv * d⁄dX ℚ uv = (1 + ((n : PowerSeries ℚ) + 1) * uv) ^ n)
    (hH_eq : H = (X * d⁄dX ℚ Q - C ((n : ℚ) - 1) * Q) +
      C c * X ^ (n - 1) + X ^ n * R) :
    (1 + ((n : PowerSeries ℚ) + 1) * X * bv) ^ n * bv⁻¹ ^ n =
      (X * d⁄dX ℚ (Q.subst uv * bv⁻¹ ^ (n - 1)) -
        C ((n : ℚ) - 1) * (Q.subst uv * bv⁻¹ ^ (n - 1))) +
      C c * X ^ (n - 1) * (1 + X * bv⁻¹ * d⁄dX ℚ bv) +
      X ^ n * (R.subst uv * d⁄dX ℚ uv) := by
  have h1 := congrArg (subst uv) hH_eq
  have hQ1 : (X * d⁄dX ℚ Q - C ((n : ℚ) - 1) * Q).subst uv =
      uv * (d⁄dX ℚ Q).subst uv - C ((n : ℚ) - 1) * Q.subst uv := by
    rw [subst_sub hu, subst_mul hu, subst_mul hu, subst_X hu, subst_C]
    rfl
  have hQ2 : (C c * X ^ (n - 1) : PowerSeries ℚ).subst uv = C c * uv ^ (n - 1) := by
    rw [subst_mul hu, subst_pow hu, subst_X hu, subst_C]
    rfl
  have hQ3 : (X ^ n * R).subst uv = uv ^ n * R.subst uv := by
    simp [subst_mul hu, subst_pow hu, subst_X hu]
  rw [subst_add hu, subst_add hu, hQ1, hQ2, hQ3] at h1
  have hdu : d⁄dX ℚ uv = bv + X * d⁄dX ℚ bv := by
    rw [huv, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X, mul_one, add_comm]
  have hdQ : d⁄dX ℚ (Q.subst uv) = (d⁄dX ℚ Q).subst uv * d⁄dX ℚ uv :=
    derivative_subst hu
  have hdbinv : d⁄dX ℚ (bv⁻¹ ^ (n - 1)) = -C ((n : ℚ) - 1) * bv⁻¹ ^ n * d⁄dX ℚ bv := by
    rw [derivative_pow, derivative_inv']
    have hpow : bv⁻¹ ^ (n - 1 - 1) * bv⁻¹ ^ 2 = bv⁻¹ ^ n := by
      rw [← pow_add, show n - 1 - 1 + 2 = n by omega]
    have hCn : ((n - 1 : ℕ) : PowerSeries ℚ) = C ((n : ℚ) - 1) := by
      simp [Nat.cast_sub (by omega : 1 ≤ n)]
    rw [hCn]
    calc
      C ((n : ℚ) - 1) * bv⁻¹ ^ (n - 1 - 1) * (-bv⁻¹ ^ 2 * d⁄dX ℚ bv) =
          -C ((n : ℚ) - 1) * (bv⁻¹ ^ (n - 1 - 1) * bv⁻¹ ^ 2) * d⁄dX ℚ bv := by ring
      _ = -C ((n : ℚ) - 1) * bv⁻¹ ^ n * d⁄dX ℚ bv := by rw [hpow]
  have hbv_pow : bv * bv⁻¹ ^ n = bv⁻¹ ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [pow_add, pow_one, ← mul_assoc, mul_comm bv (bv⁻¹ ^ (n - 1)), mul_assoc, hbv_inv, mul_one]
  have hE : X * d⁄dX ℚ (Q.subst uv * bv⁻¹ ^ (n - 1)) -
      C ((n : ℚ) - 1) * (Q.subst uv * bv⁻¹ ^ (n - 1)) =
      (uv * (d⁄dX ℚ Q).subst uv - C ((n : ℚ) - 1) * Q.subst uv) * d⁄dX ℚ uv * bv⁻¹ ^ n := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdQ, hdbinv]
    have hA : X * (bv⁻¹ ^ (n - 1) * ((d⁄dX ℚ Q).subst uv * d⁄dX ℚ uv)) =
        uv * (d⁄dX ℚ Q).subst uv * d⁄dX ℚ uv * bv⁻¹ ^ n := by
      calc
        X * (bv⁻¹ ^ (n - 1) * ((d⁄dX ℚ Q).subst uv * d⁄dX ℚ uv)) =
            (X * bv) * (d⁄dX ℚ Q).subst uv * d⁄dX ℚ uv * bv⁻¹ ^ n := by
          rw [← hbv_pow]
          ring
        _ = uv * (d⁄dX ℚ Q).subst uv * d⁄dX ℚ uv * bv⁻¹ ^ n := by rw [← huv]
    have hB : X * (Q.subst uv * (-C ((n : ℚ) - 1) * bv⁻¹ ^ n * d⁄dX ℚ bv)) -
        C ((n : ℚ) - 1) * (Q.subst uv * bv⁻¹ ^ (n - 1)) =
        -(C ((n : ℚ) - 1) * Q.subst uv) * d⁄dX ℚ uv * bv⁻¹ ^ n := by
      rw [hdu, ← hbv_pow]
      ring
    calc
      X * (Q.subst uv * (-C ((n : ℚ) - 1) * bv⁻¹ ^ n * d⁄dX ℚ bv) +
            bv⁻¹ ^ (n - 1) * ((d⁄dX ℚ Q).subst uv * d⁄dX ℚ uv)) -
          C ((n : ℚ) - 1) * (Q.subst uv * bv⁻¹ ^ (n - 1))
          = X * (bv⁻¹ ^ (n - 1) * ((d⁄dX ℚ Q).subst uv * d⁄dX ℚ uv)) +
              (X * (Q.subst uv * (-C ((n : ℚ) - 1) * bv⁻¹ ^ n * d⁄dX ℚ bv)) -
                C ((n : ℚ) - 1) * (Q.subst uv * bv⁻¹ ^ (n - 1))) := by ring
      _ = uv * (d⁄dX ℚ Q).subst uv * d⁄dX ℚ uv * bv⁻¹ ^ n +
            -(C ((n : ℚ) - 1) * Q.subst uv) * d⁄dX ℚ uv * bv⁻¹ ^ n := by rw [hA, hB]
      _ = (uv * (d⁄dX ℚ Q).subst uv - C ((n : ℚ) - 1) * Q.subst uv) *
            d⁄dX ℚ uv * bv⁻¹ ^ n := by ring
  have hmid : C c * uv ^ (n - 1) * d⁄dX ℚ uv * bv⁻¹ ^ n =
      C c * X ^ (n - 1) * (1 + X * bv⁻¹ * d⁄dX ℚ bv) := by
    rw [hdu]
    conv_lhs => rw [huv, mul_pow]
    have hbm : bv ^ (n - 1) * bv⁻¹ ^ (n - 1) = 1 := by
      rw [← mul_pow, hbv_inv, one_pow]
    have hbnp : bv⁻¹ ^ n = bv⁻¹ * bv⁻¹ ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [pow_add, pow_one, mul_comm]
    rw [hbnp]
    calc
      C c * (X ^ (n - 1) * bv ^ (n - 1)) * (bv + X * d⁄dX ℚ bv) * (bv⁻¹ * bv⁻¹ ^ (n - 1)) =
          C c * X ^ (n - 1) * ((bv ^ (n - 1) * bv⁻¹ ^ (n - 1)) * ((bv * bv⁻¹) +
            X * bv⁻¹ * d⁄dX ℚ bv)) := by ring
      _ = C c * X ^ (n - 1) * (1 + X * bv⁻¹ * d⁄dX ℚ bv) := by
          rw [hbm, hbv_inv, one_mul]
  have htail : uv ^ n * R.subst uv * d⁄dX ℚ uv * bv⁻¹ ^ n =
      X ^ n * (R.subst uv * d⁄dX ℚ uv) := by
    have ht := congrArg (fun z => z ^ n * R.subst uv * d⁄dX ℚ uv * bv⁻¹ ^ n) huv
    have hbm : bv ^ n * bv⁻¹ ^ n = 1 := by rw [← mul_pow, hbv_inv, one_pow]
    rw [ht, mul_pow]
    calc
      X ^ n * bv ^ n * R.subst uv * d⁄dX ℚ uv * bv⁻¹ ^ n =
          X ^ n * (bv ^ n * bv⁻¹ ^ n) * (R.subst uv * d⁄dX ℚ uv) := by ring
      _ = X ^ n * (R.subst uv * d⁄dX ℚ uv) := by rw [hbm, mul_one]
  rw [mul_assoc ((n : PowerSeries ℚ) + 1) X bv, ← huv, ← hsub_H]
  calc
    (H.subst uv * d⁄dX ℚ uv) * bv⁻¹ ^ n =
        ((uv * (d⁄dX ℚ Q).subst uv - C ((n : ℚ) - 1) * Q.subst uv) +
          C c * uv ^ (n - 1) + uv ^ n * R.subst uv) * d⁄dX ℚ uv * bv⁻¹ ^ n := by
      rw [h1]
    _ = (uv * (d⁄dX ℚ Q).subst uv - C ((n : ℚ) - 1) * Q.subst uv) * d⁄dX ℚ uv * bv⁻¹ ^ n +
          C c * uv ^ (n - 1) * d⁄dX ℚ uv * bv⁻¹ ^ n +
          uv ^ n * R.subst uv * d⁄dX ℚ uv * bv⁻¹ ^ n := by ring
    _ = _ := by rw [hE, hmid, htail]

lemma lagrange_coeff (n : ℕ) (hn : 1 < n) :
    coeff (n - 1) ((1 + ((n : PowerSeries ℚ) + 1) * X * bq) ^ n * bq⁻¹ ^ n) =
      coeff (n - 1) ((1 + ((n : PowerSeries ℚ) + 1) * X) ^ n * d⁄dX ℚ fq) := by
  let H : PowerSeries ℚ := (1 + ((n : PowerSeries ℚ) + 1) * X) ^ n * d⁄dX ℚ fq
  let c : ℚ := coeff (n - 1) H
  let Q : PowerSeries ℚ :=
    ∑ j ∈ Finset.range (n - 1),
      C (coeff j H / ((j : ℚ) - ((n : ℚ) - 1))) * X ^ j
  have hQ_deriv :
      X * d⁄dX ℚ Q - C ((n : ℚ) - 1) * Q =
        ∑ j ∈ Finset.range (n - 1), C (coeff j H) * X ^ j := by
    dsimp [Q]
    rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hne : ((j : ℚ) - ((n : ℚ) - 1)) ≠ 0 := by
      intro h0
      have : (j : ℚ) = (n : ℚ) - 1 := sub_eq_zero.mp h0
      have : (j : ℚ) < (n : ℚ) - 1 := by
        have hj' : (j : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast hj
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hj'
        exact hj'
      linarith
    have hd : d⁄dX ℚ (C (coeff j H / ((j : ℚ) - ((n : ℚ) - 1))) * X ^ j) =
        C (coeff j H / ((j : ℚ) - ((n : ℚ) - 1))) * ((j : PowerSeries ℚ) * X ^ (j - 1)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_C, mul_zero, add_zero,
        derivative_pow, derivative_X, mul_one]
    rw [hd]
    rcases j with _ | j
    · simp only [Nat.cast_zero, zero_sub, pow_zero, mul_one, zero_mul, mul_zero]
      rw [← map_mul C, ← map_neg C]
      congr 1
      have hne' : (n : ℚ) - 1 ≠ 0 := by
        intro h0
        apply hne
        simp [h0]
      field_simp [hne']
    · have hterm : X * (C (coeff (j + 1) H / (((j + 1 : ℕ) : ℚ) - ((n : ℚ) - 1))) *
            (((j + 1 : ℕ) : PowerSeries ℚ) * X ^ (j + 1 - 1))) -
          C ((n : ℚ) - 1) * (C (coeff (j + 1) H / (((j + 1 : ℕ) : ℚ) - ((n : ℚ) - 1))) *
            X ^ (j + 1)) =
          C ((coeff (j + 1) H / (((j + 1 : ℕ) : ℚ) - ((n : ℚ) - 1))) *
            ((((j + 1 : ℕ) : ℚ) - ((n : ℚ) - 1)))) * X ^ (j + 1) := by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_mul, map_sub, map_natCast,
          map_add, map_one]
        ring
      rw [hterm, div_mul_cancel₀ _ hne]
  let rem : PowerSeries ℚ :=
    H - (∑ j ∈ Finset.range (n - 1), C (coeff j H) * X ^ j) - C c * X ^ (n - 1)
  have hdvd : X ^ n ∣ rem := by
    rw [X_pow_dvd_iff]
    intro k hk
    simp only [rem, map_sub, map_sum, coeff_C_mul_X_pow]
    have hsum : (∑ j ∈ Finset.range (n - 1), if k = j then coeff j H else 0) =
        if k < n - 1 then coeff k H else 0 := by
      split_ifs with hlt
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hne; simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_range.mpr hlt) hm
      · apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        simp [show k ≠ j by omega]
    rw [hsum]
    rcases lt_or_eq_of_le (show k ≤ n - 1 by omega) with hlt | heq
    · rw [if_pos hlt, if_neg (by omega), sub_self, sub_zero]
    · rw [heq, if_neg (lt_irrefl _), if_pos rfl, sub_zero, sub_self]
  obtain ⟨R, hR⟩ := hdvd
  have hH_eq : H = (X * d⁄dX ℚ Q - C ((n : ℚ) - 1) * Q) +
      C c * X ^ (n - 1) + X ^ n * R := by
    rw [hQ_deriv]
    have hthis : H - (∑ j ∈ Finset.range (n - 1), C (coeff j H) * X ^ j) - C c * X ^ (n - 1) =
        X ^ n * R := hR
    linear_combination hthis
  have hu := hasSubst_uq
  have hchain : (d⁄dX ℚ fq).subst uq * d⁄dX ℚ uq = 1 := by
    have h := congrArg (d⁄dX ℚ) fq_subst_uq
    rw [derivative_subst hu, derivative_X] at h
    exact h
  have hsub_H : H.subst uq * d⁄dX ℚ uq = (1 + ((n : PowerSeries ℚ) + 1) * uq) ^ n := by
    have hlin : ((1 + ((n : PowerSeries ℚ) + 1) * X) ^ n).subst uq =
        (1 + ((n : PowerSeries ℚ) + 1) * uq) ^ n := by
      have hCn : ((n : PowerSeries ℚ) + 1) = C ((n : ℚ) + 1) := by simp
      have hC : (C ((n : ℚ) + 1)).subst uq = C ((n : ℚ) + 1) := subst_C _
      have h1 : (1 : PowerSeries ℚ).subst uq = 1 := by
        simpa using subst_C (a := uq) (1 : ℚ)
      rw [hCn, subst_pow hu, subst_add hu, subst_mul hu, subst_X hu, hC, h1]
    rw [show H = (1 + ((n : PowerSeries ℚ) + 1) * X) ^ n * d⁄dX ℚ fq from rfl,
      subst_mul hu, hlin, mul_assoc, hchain, mul_one]
  have hsub_rhs := lagrange_algebra n hn c bq uq Q R H uq_eq_X_mul_bq bq_mul_inv hu hsub_H hH_eq
  rw [hsub_rhs, map_add, map_add, coeff_X_mul_deriv_sub _ n hn, zero_add]
  have hmid_c : coeff (n - 1) (C c * X ^ (n - 1) * (1 + X * bq⁻¹ * d⁄dX ℚ bq)) = c := by
    have heq : C c * X ^ (n - 1) * (1 + X * bq⁻¹ * d⁄dX ℚ bq) =
        C c * X ^ (n - 1) + X ^ n * (C c * bq⁻¹ * d⁄dX ℚ bq) := by
      have hXn : (X : PowerSeries ℚ) ^ (n - 1) * X = X ^ n := by
        rw [← pow_succ, show n - 1 + 1 = n by omega]
      calc
        C c * X ^ (n - 1) * (1 + X * bq⁻¹ * d⁄dX ℚ bq) =
            C c * X ^ (n - 1) + C c * (X ^ (n - 1) * X) * bq⁻¹ * d⁄dX ℚ bq := by ring
        _ = C c * X ^ (n - 1) + X ^ n * (C c * bq⁻¹ * d⁄dX ℚ bq) := by rw [hXn]; ring
    rw [heq, map_add, coeff_C_mul_X_pow, if_pos rfl, coeff_X_pow_mul', if_neg (by omega),
      add_zero]
  have htail_c : coeff (n - 1) (X ^ n * (R.subst uq * d⁄dX ℚ uq)) = 0 := by
    rw [coeff_X_pow_mul', if_neg (by omega)]
  rw [hmid_c, htail_c, add_zero]

lemma isGF_bq : IsGF bq := by
  refine ⟨constantCoeff_bq, fun n hn => ?_⟩
  rw [lagrange_coeff n hn, coeff_main_rhs n hn]

end RationalGF

section Uniqueness

lemma isGF_unique (A : PowerSeries ℚ) (hA : IsGF A) : A = bq := by
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k
    · simpa only [coeff_zero_eq_constantCoeff] using hA.1.trans constantCoeff_bq.symm
    · have hdiff_dvd : X ^ (k + 1) ∣ A - bq := by
        rw [X_pow_dvd_iff]
        intro j hj
        simp [ih j hj]
      obtain ⟨r, hr⟩ := hdiff_dvd
      have hA_inv : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A (by simp [hA.1])
      have hinv_diff : A⁻¹ - bq⁻¹ = -(A⁻¹ * bq⁻¹) * (A - bq) := by
        calc
          A⁻¹ - bq⁻¹ = A⁻¹ * (bq * bq⁻¹) - (A⁻¹ * A) * bq⁻¹ := by
            rw [bq_mul_inv, mul_one, mul_comm A⁻¹ A, hA_inv, one_mul]
          _ = -(A⁻¹ * bq⁻¹) * (A - bq) := by ring
      have hinv_dvd : X ^ (k + 1) ∣ A⁻¹ - bq⁻¹ := by
        rw [hinv_diff]
        exact dvd_mul_of_dvd_right ⟨r, hr⟩ _
      let FA : PowerSeries ℚ := A⁻¹ + (((k + 2 : ℕ) : PowerSeries ℚ) + 1) * X
      let FB : PowerSeries ℚ := bq⁻¹ + (((k + 2 : ℕ) : PowerSeries ℚ) + 1) * X
      have hFA_eq : (1 + ((k + 2 : PowerSeries ℚ) + 1) * X * A) ^ (k + 2) * A⁻¹ ^ (k + 2) =
          FA ^ (k + 2) := by
        have h1 : (1 + (((k + 2 : ℕ) : PowerSeries ℚ) + 1) * X * A) * A⁻¹ = FA := by
          dsimp [FA]
          rw [add_mul, one_mul, mul_assoc, mul_assoc, hA_inv, mul_one]
        rw [← mul_pow]
        simpa using congrArg (· ^ (k + 2)) h1
      have hFB_eq : (1 + ((k + 2 : PowerSeries ℚ) + 1) * X * bq) ^ (k + 2) * bq⁻¹ ^ (k + 2) =
          FB ^ (k + 2) := by
        have h1 : (1 + (((k + 2 : ℕ) : PowerSeries ℚ) + 1) * X * bq) * bq⁻¹ = FB := by
          dsimp [FB]
          rw [add_mul, one_mul, mul_assoc, mul_assoc, bq_mul_inv, mul_one]
        rw [← mul_pow]
        simpa using congrArg (· ^ (k + 2)) h1
      have hcoeff_eq : coeff (k + 1) (FA ^ (k + 2)) = coeff (k + 1) (FB ^ (k + 2)) := by
        rw [← hFA_eq, ← hFB_eq]
        have ha := hA.2 (k + 2) (by omega)
        have hb := isGF_bq.2 (k + 2) (by omega)
        simpa using ha.trans hb.symm
      have hpow_diff : FA ^ (k + 2) - FB ^ (k + 2) =
          (FA - FB) * ∑ i ∈ Finset.range (k + 2), FA ^ i * FB ^ (k + 2 - 1 - i) :=
        ((Commute.all FA FB).mul_geom_sum₂ (k + 2)).symm
      let G : PowerSeries ℚ := ∑ i ∈ Finset.range (k + 2), FA ^ i * FB ^ (k + 2 - 1 - i)
      have hFA_cc : constantCoeff FA = 1 := by
        simp [FA, constantCoeff_inv, hA.1]
      have hFB_cc : constantCoeff FB = 1 := by
        simp [FB, constantCoeff_inv, constantCoeff_bq]
      have hG_cc : constantCoeff G = (k + 2 : ℚ) := by
        simp [G, hFA_cc, hFB_cc]
      have hsub_coeff : coeff (k + 1) (FA ^ (k + 2) - FB ^ (k + 2)) = 0 := by
        rw [map_sub, hcoeff_eq, sub_self]
      have hinv_coeff : coeff (k + 1) (FA - FB) = 0 := by
        have hdvd_FA : X ^ (k + 1) ∣ FA - FB := by
          have : FA - FB = A⁻¹ - bq⁻¹ := by
            dsimp [FA, FB]
            ring
          rw [this]
          exact hinv_dvd
        obtain ⟨q, hq⟩ := hdvd_FA
        have hmul_eq : FA ^ (k + 2) - FB ^ (k + 2) = X ^ (k + 1) * (q * G) := by
          rw [hpow_diff, hq, mul_assoc]
        have hzero : coeff (k + 1) (X ^ (k + 1) * (q * G)) = 0 := by
          rw [← hmul_eq, hsub_coeff]
        rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff,
          map_mul, hG_cc, mul_eq_zero] at hzero
        have hk2_ne : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        have hq0 : constantCoeff q = 0 := hzero.resolve_right (by simpa using hk2_ne)
        rw [hq, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, hq0]
      have hA_coeff : coeff (k + 1) (A - bq) = 0 := by
        have hdvd_A : A - bq = X ^ (k + 1) * r := hr
        have hFA_FB : FA - FB = -(A⁻¹ * bq⁻¹) * (A - bq) := by
          dsimp [FA, FB]
          calc
            A⁻¹ + (((k + 2 : ℕ) : PowerSeries ℚ) + 1) * X -
                (bq⁻¹ + (((k + 2 : ℕ) : PowerSeries ℚ) + 1) * X) = A⁻¹ - bq⁻¹ := by ring
            _ = -(A⁻¹ * bq⁻¹) * (A - bq) := hinv_diff
        have h1 : coeff (k + 1) (-(A⁻¹ * bq⁻¹) * (X ^ (k + 1) * r)) = 0 := by
          rw [← hdvd_A, ← hFA_FB, hinv_coeff]
        have h2 : -(A⁻¹ * bq⁻¹) * (X ^ (k + 1) * r) = X ^ (k + 1) * (-(A⁻¹ * bq⁻¹) * r) := by ring
        rw [h2, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff,
          map_mul, map_neg, map_mul, constantCoeff_inv, constantCoeff_inv, hA.1,
          constantCoeff_bq] at h1
        have hr0 : constantCoeff r = 0 := by
          simpa using h1
        rw [hdvd_A, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff,
          hr0]
      rw [map_sub, sub_eq_zero] at hA_coeff
      exact hA_coeff

end Uniqueness

section Parity

open Classical in
noncomputable def sz : PowerSeries ℤ :=
  PowerSeries.mk fun k => if ∃ n : ℕ, 1 ≤ n ∧ k = 2 ^ n - 2 then 1 else 0

open Classical in
lemma sz_eq : sz = 1 + X ^ 2 * sz.expand 2 two_ne_zero := by
  ext k
  rcases k with _ | _ | m
  · simp [sz]
    exact ⟨1, le_rfl, rfl⟩
  · have hno : ¬ ∃ n : ℕ, 1 ≤ n ∧ 1 = 2 ^ n - 2 := by
      rintro ⟨n, hn, heq⟩
      rcases n with _ | _ | n
      · omega
      · simp at heq
      · have : 4 ≤ 2 ^ (n + 2) := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ n + 2 by omega)
          simpa using this
        omega
    simp [sz, hno, coeff_X_pow_mul']
  · rw [map_add, coeff_one, if_neg (by omega), zero_add, coeff_X_pow_mul']
    rw [if_pos (by omega), show m + 2 - 2 = m by omega]
    rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hm : m = 2 * j := by omega
      rw [hm, coeff_expand_mul]
      simp only [sz, coeff_mk]
      have hiff : (∃ n : ℕ, 1 ≤ n ∧ 2 * j + 2 = 2 ^ n - 2) ↔
          (∃ n : ℕ, 1 ≤ n ∧ j = 2 ^ n - 2) := by
        constructor
        · rintro ⟨n, hn, heq⟩
          rcases n with _ | _ | n
          · omega
          · simp at heq
          · refine ⟨n + 1, by omega, ?_⟩
            have h4 : 4 ≤ 2 ^ (n + 2) := by
              have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ n + 2 by omega)
              simpa using this
            have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ']
            omega
        · rintro ⟨n, hn, heq⟩
          refine ⟨n + 1, by omega, ?_⟩
          have h2 : 2 ≤ 2 ^ n := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
            simpa using this
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
          omega
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
    · have hm : m = 2 * j + 1 := hj
      rw [hm, coeff_expand_of_not_dvd 2 two_ne_zero sz (by omega)]
      have hno : ¬ ∃ n : ℕ, 1 ≤ n ∧ 2 * j + 1 + 2 = 2 ^ n - 2 := by
        rintro ⟨n, hn, heq⟩
        rcases n with _ | _ | n
        · omega
        · simp at heq
        · have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ']
          omega
      simp [sz, hno]

lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

open Finset.HasAntidiagonal in
lemma zmod2_sq (f : PowerSeries (ZMod 2)) : f ^ 2 = f.expand 2 two_ne_zero := by
  ext k
  rw [pow_two, coeff_mul]
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hk : k = 2 * j := by omega
    rw [hk, coeff_expand_mul]
    have hdiag : (j, j) ∈ antidiagonal (2 * j) := mem_antidiagonal.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hdiag]
    have hrest : ∑ x ∈ (antidiagonal (2 * j)).erase (j, j),
        coeff x.1 f * coeff x.2 f = 0 := by
      apply Finset.sum_involution (fun x _ => (x.2, x.1))
      · intro x _
        rw [mul_comm]
        rcases zmod2_eq_zero_or_one (coeff x.2 f * coeff x.1 f) with h | h <;>
          (rw [h]; decide)
      · intro x hx _ heq
        rw [Finset.mem_erase, mem_antidiagonal] at hx
        apply hx.1
        have h1 : x.2 = x.1 := congrArg Prod.fst heq
        ext <;> simp <;> omega
      · intro x hx
        rw [Finset.mem_erase, mem_antidiagonal] at hx
        rw [Finset.mem_erase, mem_antidiagonal]
        refine ⟨fun heq => hx.1 (by ext <;> simp_all), by omega⟩
      · intro x _
        ext <;> rfl
    rw [hrest, add_zero]
    rcases zmod2_eq_zero_or_one (coeff j f) with h | h <;> (rw [h]; decide)
  · have hk : k = 2 * j + 1 := hj
    rw [hk, coeff_expand_of_not_dvd 2 two_ne_zero f (by omega)]
    apply Finset.sum_involution (fun x _ => (x.2, x.1))
    · intro x _
      rw [mul_comm]
      rcases zmod2_eq_zero_or_one (coeff x.2 f * coeff x.1 f) with h | h <;>
        (rw [h]; decide)
    · intro x hx _ heq
      rw [mem_antidiagonal] at hx
      have h1 : x.2 = x.1 := congrArg Prod.fst heq
      omega
    · intro x hx
      rw [mem_antidiagonal] at hx ⊢
      omega
    · intro x _
      ext <;> rfl

noncomputable def b2 : PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2)) bz

noncomputable def s2 : PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2)) sz

lemma b2_eq_s2 : b2 = s2 := by
  have hb : b2 = 1 + X ^ 2 * b2.expand 2 two_ne_zero := by
    have hq := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) bz_quartic
    simp only [map_mul, map_sub, map_add, map_one, map_pow, map_X, map_ofNat] at hq
    have hred : b2 = 1 + X ^ 2 * b2 ^ 2 := by
      have htwo : (2 : PowerSeries (ZMod 2)) = 0 := by
        rw [← map_ofNat C 2]
        simp [show (2 : ZMod 2) = 0 from rfl]
      have hthree : (3 : PowerSeries (ZMod 2)) = 1 := by
        rw [← map_ofNat C 3]
        simp [show (3 : ZMod 2) = 1 from rfl]
      have hfour : (4 : PowerSeries (ZMod 2)) = 0 := by
        rw [← map_ofNat C 4]
        simp [show (4 : ZMod 2) = 0 from rfl]
      change (1 - 2 * X) * b2 =
          1 - 3 * X ^ 2 * b2 ^ 2 + (2 * X ^ 2 - 4 * X ^ 3) * b2 ^ 3 +
            (2 * X ^ 3 + 4 * X ^ 4) * b2 ^ 4 at hq
      rw [htwo, hthree, hfour] at hq
      calc
        b2 = (1 - 0 * X) * b2 := by ring
        _ = 1 - 1 * X ^ 2 * b2 ^ 2 + (0 * X ^ 2 - 0 * X ^ 3) * b2 ^ 3 +
              (0 * X ^ 3 + 0 * X ^ 4) * b2 ^ 4 := hq
        _ = 1 + X ^ 2 * b2 ^ 2 - 2 * (X ^ 2 * b2 ^ 2) := by ring
        _ = 1 + X ^ 2 * b2 ^ 2 := by rw [htwo, zero_mul, sub_zero]
    rw [← zmod2_sq b2]
    exact hred
  have hs : s2 = 1 + X ^ 2 * s2.expand 2 two_ne_zero := by
    have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) sz_eq
    simpa [s2, map_add, map_one, map_mul, map_pow, map_X, map_expand] using h
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | m
    · rw [hb, hs]; simp
    · rw [hb, hs]
      simp only [map_add, coeff_one, one_ne_zero, if_false, zero_add, coeff_X_pow_mul',
        show ¬ (2 ≤ 1) by omega, if_false]
    · rw [hb, hs]
      simp only [map_add, coeff_one, if_neg (by omega : m + 2 ≠ 0), zero_add,
        coeff_X_pow_mul', if_pos (by omega : 2 ≤ m + 2), show m + 2 - 2 = m by omega]
      rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hm : m = 2 * j := by omega
        rw [hm, coeff_expand_mul, coeff_expand_mul]
        exact ih j (by omega)
      · have hm : m = 2 * j + 1 := hj
        rw [hm, coeff_expand_of_not_dvd 2 two_ne_zero b2 (by omega),
          coeff_expand_of_not_dvd 2 two_ne_zero s2 (by omega)]

open Classical in
lemma bz_parity (k : ℕ) :
    (∃ z : ℤ, coeff k bq = 2 * z + 1) ↔ ∃ n : ℕ, 1 ≤ n ∧ k = 2 ^ n - 2 := by
  have hbq : coeff k bq = ((coeff k bz : ℤ) : ℚ) := by
    simp [bq, coeff_map]
  have hmod : ((coeff k bz : ℤ) : ZMod 2) = coeff k s2 := by
    rw [← b2_eq_s2, b2, coeff_map]
    rfl
  have hs2 : coeff k s2 = if ∃ n : ℕ, 1 ≤ n ∧ k = 2 ^ n - 2 then (1 : ZMod 2) else 0 := by
    simp [s2, sz, coeff_map]
  rw [hbq]
  constructor
  · rintro ⟨z, hz⟩
    have hz' : coeff k bz = 2 * z + 1 := by exact_mod_cast hz
    have h1 : ((coeff k bz : ℤ) : ZMod 2) = 1 := by
      rw [hz', Int.cast_add, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul,
        zero_add, Int.cast_one]
    rw [hmod, hs2] at h1
    split_ifs at h1 with h
    · exact h
    · exact absurd h1 (by decide)
  · intro h
    have h1 : ((coeff k bz : ℤ) : ZMod 2) = 1 := by
      rw [hmod, hs2, if_pos h]
    have hsub : (((coeff k bz - 1 : ℤ)) : ZMod 2) = 0 := by
      simp [Int.cast_sub, h1]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
    obtain ⟨z, hz⟩ := hsub
    refine ⟨z, ?_⟩
    have : coeff k bz = 2 * z + 1 := by omega
    exact_mod_cast this

end Parity

section Mod16

noncomputable def b16 : PowerSeries (ZMod 16) :=
  PowerSeries.map (Int.castRingHom (ZMod 16)) bz

noncomputable def s16 : PowerSeries (ZMod 16) :=
  PowerSeries.map (Int.castRingHom (ZMod 16)) sz

noncomputable def phiPS (f : PowerSeries (ZMod 16)) : PowerSeries (ZMod 16) :=
  1 + 2 * X * f - 3 * X ^ 2 * f ^ 2 + (2 * X ^ 2 - 4 * X ^ 3) * f ^ 3 +
    (2 * X ^ 3 + 4 * X ^ 4) * f ^ 4

lemma b16_eq_phiPS : b16 = phiPS b16 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 16))) bz_quartic
  simp only [map_mul, map_sub, map_add, map_one, map_pow, map_X, map_ofNat] at h
  change (1 - 2 * X) * b16 =
      1 - 3 * X ^ 2 * b16 ^ 2 + (2 * X ^ 2 - 4 * X ^ 3) * b16 ^ 3 +
        (2 * X ^ 3 + 4 * X ^ 4) * b16 ^ 4 at h
  dsimp [phiPS]
  linear_combination h

lemma s16_eq : s16 = 1 + X ^ 2 * s16.expand 2 two_ne_zero := by
  have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 16))) sz_eq
  simpa [s16, map_add, map_one, map_mul, map_pow, map_X, map_expand] using h

lemma constantCoeff_s16 : constantCoeff s16 = 1 := by
  rw [s16_eq]
  simp

lemma two_dvd_b16_sub_s16 : (2 : PowerSeries (ZMod 16)) ∣ b16 - s16 := by
  have hdiff : ∃ w : PowerSeries ℤ, bz - sz = 2 * w := by
    refine ⟨PowerSeries.mk fun k => (coeff k bz - coeff k sz) / 2, ?_⟩
    ext k
    have heven : ((coeff k bz - coeff k sz : ℤ) : ZMod 2) = 0 := by
      have hb : ((coeff k bz : ℤ) : ZMod 2) = coeff k b2 := by simp [b2, coeff_map]
      have hs : ((coeff k sz : ℤ) : ZMod 2) = coeff k s2 := by simp [s2, coeff_map]
      rw [Int.cast_sub, hb, hs, b2_eq_s2, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at heven
    obtain ⟨q, hq⟩ := heven
    rw [show (2 : PowerSeries ℤ) = C 2 from rfl, coeff_C_mul, coeff_mk]
    simp only [map_sub]
    omega
  obtain ⟨w, hw⟩ := hdiff
  refine ⟨PowerSeries.map (Int.castRingHom (ZMod 16)) w, ?_⟩
  have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 16))) hw
  simpa [b16, s16, map_sub, map_mul, map_ofNat] using h

lemma pow_two_dvd_phiPS_sub {r : ℕ} (_hr : 1 ≤ r) {f g : PowerSeries (ZMod 16)}
    (hd : (2 : PowerSeries (ZMod 16)) ^ r ∣ f - g) (h2 : (2 : PowerSeries (ZMod 16)) ∣ f + g) :
    (2 : PowerSeries (ZMod 16)) ^ (r + 1) ∣ phiPS f - phiPS g := by
  obtain ⟨h, hh⟩ := hd
  obtain ⟨s, hs⟩ := h2
  have hfg : f - g = 2 ^ r * h := hh
  have hsq : f ^ 2 - g ^ 2 = 2 ^ (r + 1) * (h * s) := by
    calc
      f ^ 2 - g ^ 2 = (f - g) * (f + g) := by ring
      _ = (2 ^ r * h) * (2 * s) := by rw [hfg, hs]
      _ = 2 ^ (r + 1) * (h * s) := by rw [pow_succ]; ring
  have hcub : f ^ 3 - g ^ 3 = 2 ^ r * (h * (f ^ 2 + f * g + g ^ 2)) := by
    calc
      f ^ 3 - g ^ 3 = (f - g) * (f ^ 2 + f * g + g ^ 2) := by ring
      _ = 2 ^ r * (h * (f ^ 2 + f * g + g ^ 2)) := by rw [hfg]; ring
  have hfour : f ^ 4 - g ^ 4 = 2 ^ (r + 1) * (h * s * (f ^ 2 + g ^ 2)) := by
    calc
      f ^ 4 - g ^ 4 = (f ^ 2 - g ^ 2) * (f ^ 2 + g ^ 2) := by ring
      _ = 2 ^ (r + 1) * (h * s * (f ^ 2 + g ^ 2)) := by rw [hsq]; ring
  have hdiff : phiPS f - phiPS g =
      2 ^ (r + 1) * (X * h - 3 * X ^ 2 * (h * s) + (X ^ 2 - 2 * X ^ 3) * (h * (f ^ 2 + f * g + g ^ 2)) +
        (2 * X ^ 3 + 4 * X ^ 4) * (h * s * (f ^ 2 + g ^ 2))) := by
    dsimp [phiPS]
    have h1 : 2 * X * f - 2 * X * g = 2 ^ (r + 1) * (X * h) := by
      calc
        2 * X * f - 2 * X * g = 2 * X * (f - g) := by ring
        _ = 2 * X * (2 ^ r * h) := by rw [hfg]
        _ = 2 ^ (r + 1) * (X * h) := by rw [pow_succ]; ring
    have h2' : 3 * X ^ 2 * f ^ 2 - 3 * X ^ 2 * g ^ 2 = 2 ^ (r + 1) * (3 * X ^ 2 * (h * s)) := by
      calc
        3 * X ^ 2 * f ^ 2 - 3 * X ^ 2 * g ^ 2 = 3 * X ^ 2 * (f ^ 2 - g ^ 2) := by ring
        _ = 3 * X ^ 2 * (2 ^ (r + 1) * (h * s)) := by rw [hsq]
        _ = 2 ^ (r + 1) * (3 * X ^ 2 * (h * s)) := by ring
    have h3 : (2 * X ^ 2 - 4 * X ^ 3) * f ^ 3 - (2 * X ^ 2 - 4 * X ^ 3) * g ^ 3 =
        2 ^ (r + 1) * ((X ^ 2 - 2 * X ^ 3) * (h * (f ^ 2 + f * g + g ^ 2))) := by
      calc
        (2 * X ^ 2 - 4 * X ^ 3) * f ^ 3 - (2 * X ^ 2 - 4 * X ^ 3) * g ^ 3 =
            2 * (X ^ 2 - 2 * X ^ 3) * (f ^ 3 - g ^ 3) := by ring
        _ = 2 * (X ^ 2 - 2 * X ^ 3) * (2 ^ r * (h * (f ^ 2 + f * g + g ^ 2))) := by rw [hcub]
        _ = 2 ^ (r + 1) * ((X ^ 2 - 2 * X ^ 3) * (h * (f ^ 2 + f * g + g ^ 2))) := by
            rw [pow_succ]; ring
    have h4 : (2 * X ^ 3 + 4 * X ^ 4) * f ^ 4 - (2 * X ^ 3 + 4 * X ^ 4) * g ^ 4 =
        2 ^ (r + 1) * ((2 * X ^ 3 + 4 * X ^ 4) * (h * s * (f ^ 2 + g ^ 2))) := by
      calc
        (2 * X ^ 3 + 4 * X ^ 4) * f ^ 4 - (2 * X ^ 3 + 4 * X ^ 4) * g ^ 4 =
            (2 * X ^ 3 + 4 * X ^ 4) * (f ^ 4 - g ^ 4) := by ring
        _ = (2 * X ^ 3 + 4 * X ^ 4) * (2 ^ (r + 1) * (h * s * (f ^ 2 + g ^ 2))) := by rw [hfour]
        _ = 2 ^ (r + 1) * ((2 * X ^ 3 + 4 * X ^ 4) * (h * s * (f ^ 2 + g ^ 2))) := by ring
    linear_combination h1 - h2' + h3 + h4
  exact ⟨_, hdiff⟩

lemma b16_eq_phiPS3 : b16 = phiPS (phiPS (phiPS s16)) := by
  have h1 : (2 : PowerSeries (ZMod 16)) ∣ b16 - s16 := two_dvd_b16_sub_s16
  have h1s : (2 : PowerSeries (ZMod 16)) ∣ b16 + s16 := by
    have : b16 + s16 = (b16 - s16) + 2 * s16 := by ring
    rw [this]
    exact dvd_add h1 ⟨s16, rfl⟩
  have h2 : (2 : PowerSeries (ZMod 16)) ^ 2 ∣ b16 - phiPS s16 := by
    rw [b16_eq_phiPS]
    exact pow_two_dvd_phiPS_sub le_rfl (by simpa using h1) h1s
  have h2_1 : (2 : PowerSeries (ZMod 16)) ∣ b16 - phiPS s16 :=
    dvd_trans (by rw [pow_two]; exact dvd_mul_right 2 2) h2
  have h2s : (2 : PowerSeries (ZMod 16)) ∣ b16 + phiPS s16 := by
    have : b16 + phiPS s16 = (b16 - phiPS s16) + 2 * phiPS s16 := by ring
    rw [this]
    exact dvd_add h2_1 ⟨phiPS s16, rfl⟩
  have h3 : (2 : PowerSeries (ZMod 16)) ^ 3 ∣ b16 - phiPS (phiPS s16) := by
    rw [b16_eq_phiPS]
    exact pow_two_dvd_phiPS_sub (by decide) h2 h2s
  have h3_1 : (2 : PowerSeries (ZMod 16)) ∣ b16 - phiPS (phiPS s16) :=
    dvd_trans (by rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one]; exact dvd_mul_right 2 _) h3
  have h3s : (2 : PowerSeries (ZMod 16)) ∣ b16 + phiPS (phiPS s16) := by
    have : b16 + phiPS (phiPS s16) = (b16 - phiPS (phiPS s16)) + 2 * phiPS (phiPS s16) := by ring
    rw [this]
    exact dvd_add h3_1 ⟨phiPS (phiPS s16), rfl⟩
  have h4 : (2 : PowerSeries (ZMod 16)) ^ 4 ∣ b16 - phiPS (phiPS (phiPS s16)) := by
    rw [b16_eq_phiPS]
    exact pow_two_dvd_phiPS_sub (by decide) h3 h3s
  have hz4 : (2 : PowerSeries (ZMod 16)) ^ 4 = 0 := by
    have h2c : (2 : PowerSeries (ZMod 16)) = C (2 : ZMod 16) := rfl
    rw [h2c, ← map_pow, show (2 : ZMod 16) ^ 4 = 0 from rfl, map_zero]
  rw [hz4, zero_dvd_iff, sub_eq_zero] at h4
  exact h4

abbrev Poly1 := List (ZMod 16)
abbrev Poly2 := List Poly1

def trim1 : Poly1 → Poly1
  | [] => []
  | a :: as =>
    let r := trim1 as
    if r.isEmpty && a == 0 then [] else a :: r

def add1 : Poly1 → Poly1 → Poly1
  | [], q => trim1 q
  | p, [] => trim1 p
  | a :: as, b :: bs =>
    let s := a + b
    let r := add1 as bs
    if r.isEmpty && s == 0 then [] else s :: r

def scale1 (c : ZMod 16) : Poly1 → Poly1
  | [] => []
  | a :: as =>
    let s := c * a
    let r := scale1 c as
    if r.isEmpty && s == 0 then [] else s :: r

def shift1 : ℕ → Poly1 → Poly1
  | 0, p => trim1 p
  | k + 1, p =>
    let r := shift1 k p
    if r.isEmpty then [] else 0 :: r

def mul1 : Poly1 → Poly1 → Poly1
  | [], _ => []
  | a :: as, q => add1 (scale1 a q) (shift1 1 (mul1 as q))

def even1 : Poly1 → Poly1
  | [] => []
  | [a] => trim1 [a]
  | a :: _ :: xs =>
    let r := even1 xs
    if r.isEmpty && a == 0 then [] else a :: r

def odd1 : Poly1 → Poly1
  | [] => []
  | [_] => []
  | _ :: b :: xs =>
    let r := odd1 xs
    if r.isEmpty && b == 0 then [] else b :: r

def trim2 : Poly2 → Poly2
  | [] => []
  | p :: ps =>
    let p' := trim1 p
    let ps' := trim2 ps
    if ps'.isEmpty && p'.isEmpty then [] else p' :: ps'

def add2 : Poly2 → Poly2 → Poly2
  | [], q => trim2 q
  | p, [] => trim2 p
  | p :: ps, q :: qs =>
    let s := add1 p q
    let r := add2 ps qs
    if r.isEmpty && s.isEmpty then [] else s :: r

def scale2 (c : ZMod 16) : Poly2 → Poly2
  | [] => []
  | p :: ps =>
    let s := scale1 c p
    let r := scale2 c ps
    if r.isEmpty && s.isEmpty then [] else s :: r

def shiftX2 (k : ℕ) : Poly2 → Poly2
  | [] => []
  | p :: ps =>
    let s := shift1 k p
    let r := shiftX2 k ps
    if r.isEmpty && s.isEmpty then [] else s :: r

def shiftS2 : ℕ → Poly2 → Poly2
  | 0, P => trim2 P
  | k + 1, P =>
    let r := shiftS2 k P
    if r.isEmpty then [] else [] :: r

def mul2 : Poly2 → Poly2 → Poly2
  | [], _ => []
  | p :: ps, Q => add2 (Q.map (mul1 p)) (shiftS2 1 (mul2 ps Q))

def phi2 (f : Poly2) : Poly2 :=
  let f2 := mul2 f f
  let f3 := mul2 f2 f
  let f4 := mul2 f3 f
  let t0 : Poly2 := [[1]]
  let t1 := scale2 2 (shiftX2 1 f)
  let t2 := scale2 (-3) (shiftX2 2 f2)
  let t3 := add2 (scale2 2 (shiftX2 2 f3)) (scale2 (-4) (shiftX2 3 f3))
  let t4 := add2 (scale2 2 (shiftX2 3 f4)) (scale2 4 (shiftX2 4 f4))
  add2 t0 (add2 t1 (add2 t2 (add2 t3 t4)))

def substS2 : Poly2 → Poly2
  | [] => []
  | p :: ps =>
    let r := substS2 ps
    add2 [p] (add2 r (shiftX2 2 (shiftS2 1 r)))

def slice0 (P : Poly2) : Poly2 := trim2 (P.map even1)

def slice1 (P : Poly2) : Poly2 := trim2 (P.map odd1)

def evalAtOne0 : Poly2 → ZMod 16
  | [] => 0
  | p :: ps => p.headD 0 + evalAtOne0 ps

noncomputable def eval1 : Poly1 → PowerSeries (ZMod 16)
  | [] => 0
  | a :: as => C a + X * eval1 as

noncomputable def eval2 : Poly2 → PowerSeries (ZMod 16) → PowerSeries (ZMod 16)
  | [], _ => 0
  | p :: ps, s => eval1 p + s * eval2 ps s

lemma eval1_trim1 (p : Poly1) : eval1 (trim1 p) = eval1 p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    dsimp [trim1]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      have h0 : eval1 (trim1 as) = 0 := by rw [h.1]; rfl
      rw [ih] at h0
      simp [eval1, h0, h.2]
    · simp [eval1, ih]

lemma eval1_add1 (p q : Poly1) : eval1 (add1 p q) = eval1 p + eval1 q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp [add1, trim1, eval1]
    | cons b bs =>
      simpa [add1, eval1] using eval1_trim1 (b :: bs)
  | cons a as ih =>
    cases q with
    | nil =>
      simpa [add1, eval1] using eval1_trim1 (a :: as)
    | cons b bs =>
      dsimp [add1]
      split_ifs with h
      · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
        have hr : eval1 (add1 as bs) = 0 := by rw [h.1]; rfl
        rw [ih] at hr
        have hzero : C (a + b) + X * (eval1 as + eval1 bs) = 0 := by
          rw [h.2, hr]
          simp
        have hsum : eval1 (a :: as) + eval1 (b :: bs) =
            C (a + b) + X * (eval1 as + eval1 bs) := by
          simp [eval1, map_add]
          ring
        rw [hsum, hzero]
        rfl
      · simp [eval1, ih, map_add]
        ring

lemma eval1_scale1 (c : ZMod 16) (p : Poly1) : eval1 (scale1 c p) = C c * eval1 p := by
  induction p with
  | nil => simp [scale1, eval1]
  | cons a as ih =>
    dsimp [scale1]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      have hr : eval1 (scale1 c as) = 0 := by rw [h.1]; rfl
      rw [ih] at hr
      have : C c * eval1 (a :: as) = C (c * a) + X * (C c * eval1 as) := by
        simp [eval1, map_mul]; ring
      rw [this, h.2, hr]
      simp [eval1]
    · simp [eval1, ih, map_mul]
      ring

lemma eval1_shift1 (k : ℕ) (p : Poly1) : eval1 (shift1 k p) = X ^ k * eval1 p := by
  induction k with
  | zero => simpa [shift1] using eval1_trim1 p
  | succ k ih =>
    dsimp [shift1]
    split_ifs with h
    · have hr : eval1 (shift1 k p) = 0 := by rw [List.isEmpty_iff.mp h]; rfl
      rw [ih] at hr
      rw [pow_succ', mul_assoc, hr, mul_zero]
      rfl
    · simp [eval1, ih, pow_succ']
      ring

lemma eval1_mul1 (p q : Poly1) : eval1 (mul1 p q) = eval1 p * eval1 q := by
  induction p with
  | nil => simp [mul1, eval1]
  | cons a as ih =>
    simp [mul1, eval1_add1, eval1_scale1, eval1_shift1, eval1, ih]
    ring

lemma eval1_even_odd (p : Poly1) :
    eval1 p = (eval1 (even1 p)).expand 2 two_ne_zero +
      X * (eval1 (odd1 p)).expand 2 two_ne_zero := by
  match p with
  | [] => simp [even1, odd1, eval1]
  | [a] =>
    simp only [even1, odd1]
    rw [eval1_trim1]
    simp [eval1, expand_C]
  | a :: b :: xs =>
    have ih := eval1_even_odd xs
    have heven : eval1 (even1 (a :: b :: xs)) = C a + X * eval1 (even1 xs) := by
      dsimp [even1]
      split_ifs with h
      · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
        have hr : eval1 (even1 xs) = 0 := by rw [h.1]; rfl
        rw [hr, h.2]
        simp [eval1]
      · simp [eval1]
    have hodd : eval1 (odd1 (a :: b :: xs)) = C b + X * eval1 (odd1 xs) := by
      dsimp [odd1]
      split_ifs with h
      · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
        have hr : eval1 (odd1 xs) = 0 := by rw [h.1]; rfl
        rw [hr, h.2]
        simp [eval1]
      · simp [eval1]
    rw [heven, hodd]
    simp only [eval1, map_add, map_mul, expand_C, expand_X, ih]
    ring

lemma eval2_trim2 (P : Poly2) (s : PowerSeries (ZMod 16)) :
    eval2 (trim2 P) s = eval2 P s := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    dsimp [trim2]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      have hps : eval2 (trim2 ps) s = 0 := by rw [h.1]; rfl
      have hp : eval1 (trim1 p) = 0 := by rw [h.2]; rfl
      rw [eval1_trim1] at hp
      rw [ih] at hps
      simp [eval2, hp, hps]
    · simp [eval2, eval1_trim1, ih]

lemma eval2_add2 (P Q : Poly2) (s : PowerSeries (ZMod 16)) :
    eval2 (add2 P Q) s = eval2 P s + eval2 Q s := by
  induction P generalizing Q with
  | nil =>
    cases Q with
    | nil => simp [add2, trim2, eval2]
    | cons q qs => simpa [add2, eval2] using eval2_trim2 (q :: qs) s
  | cons p ps ih =>
    cases Q with
    | nil => simpa [add2, eval2] using eval2_trim2 (p :: ps) s
    | cons q qs =>
      dsimp [add2]
      split_ifs with h
      · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        have hr : eval2 (add2 ps qs) s = 0 := by rw [h.1]; rfl
        have hs : eval1 (add1 p q) = 0 := by rw [h.2]; rfl
        rw [ih] at hr
        rw [eval1_add1] at hs
        have heq : eval2 (p :: ps) s + eval2 (q :: qs) s =
            (eval1 p + eval1 q) + s * (eval2 ps s + eval2 qs s) := by
          simp [eval2]; ring
        rw [heq, hs, hr]
        simp [eval2]
      · simp [eval2, eval1_add1, ih]
        ring

lemma eval2_scale2 (c : ZMod 16) (P : Poly2) (s : PowerSeries (ZMod 16)) :
    eval2 (scale2 c P) s = C c * eval2 P s := by
  induction P with
  | nil => simp [scale2, eval2]
  | cons p ps ih =>
    dsimp [scale2]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      have hr : eval2 (scale2 c ps) s = 0 := by rw [h.1]; rfl
      have hs : eval1 (scale1 c p) = 0 := by rw [h.2]; rfl
      rw [ih] at hr
      rw [eval1_scale1] at hs
      have heq : C c * eval2 (p :: ps) s = C c * eval1 p + s * (C c * eval2 ps s) := by
        simp [eval2]; ring
      rw [heq, hs, hr]
      simp [eval2]
    · simp [eval2, eval1_scale1, ih]
      ring

lemma eval2_shiftX2 (k : ℕ) (P : Poly2) (s : PowerSeries (ZMod 16)) :
    eval2 (shiftX2 k P) s = X ^ k * eval2 P s := by
  induction P with
  | nil => simp [shiftX2, eval2]
  | cons p ps ih =>
    dsimp [shiftX2]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      have hr : eval2 (shiftX2 k ps) s = 0 := by rw [h.1]; rfl
      have hs : eval1 (shift1 k p) = 0 := by rw [h.2]; rfl
      rw [ih] at hr
      rw [eval1_shift1] at hs
      have heq : X ^ k * eval2 (p :: ps) s = X ^ k * eval1 p + s * (X ^ k * eval2 ps s) := by
        simp [eval2]; ring
      rw [heq, hs, hr]
      simp [eval2]
    · simp [eval2, eval1_shift1, ih]
      ring

lemma eval2_shiftS2 (k : ℕ) (P : Poly2) (s : PowerSeries (ZMod 16)) :
    eval2 (shiftS2 k P) s = s ^ k * eval2 P s := by
  induction k with
  | zero => simpa [shiftS2] using eval2_trim2 P s
  | succ k ih =>
    dsimp [shiftS2]
    split_ifs with h
    · have hr : eval2 (shiftS2 k P) s = 0 := by rw [List.isEmpty_iff.mp h]; rfl
      rw [ih] at hr
      rw [pow_succ', mul_assoc, hr, mul_zero]
      rfl
    · simp [eval2, eval1, ih, pow_succ']
      ring

lemma eval2_map_mul1 (p : Poly1) (Q : Poly2) (s : PowerSeries (ZMod 16)) :
    eval2 (Q.map (mul1 p)) s = eval1 p * eval2 Q s := by
  induction Q with
  | nil => simp [eval2]
  | cons q qs ih =>
    simp [eval2, eval1_mul1, ih]
    ring

lemma eval2_mul2 (P Q : Poly2) (s : PowerSeries (ZMod 16)) :
    eval2 (mul2 P Q) s = eval2 P s * eval2 Q s := by
  induction P with
  | nil => simp [mul2, eval2]
  | cons p ps ih =>
    simp [mul2, eval2_add2, eval2_map_mul1, eval2_shiftS2, eval2, ih]
    ring

lemma eval2_phi2 (P : Poly2) (s : PowerSeries (ZMod 16)) :
    eval2 (phi2 P) s = phiPS (eval2 P s) := by
  dsimp [phi2, phiPS]
  simp only [eval2_add2, eval2_scale2, eval2_shiftX2, eval2_mul2]
  have ht0 : eval2 [[1]] s = 1 := by simp [eval2, eval1]
  have h2 : C (2 : ZMod 16) = 2 := rfl
  have h3 : C (-3 : ZMod 16) = -3 := by rw [map_neg]; rfl
  have h4 : C (-4 : ZMod 16) = -4 := by rw [map_neg]; rfl
  have h4' : C (4 : ZMod 16) = 4 := rfl
  rw [ht0, h2, h3, h4, h4']
  ring

lemma eval2_substS2 (P : Poly2) (t : PowerSeries (ZMod 16)) :
    eval2 (substS2 P) t = eval2 P (1 + X ^ 2 * t) := by
  induction P with
  | nil => simp [substS2, eval2]
  | cons p ps ih =>
    have hp : eval2 [p] t = eval1 p := by simp [eval2]
    rw [substS2, eval2_add2, eval2_add2, eval2_shiftX2, eval2_shiftS2, pow_one, hp, ih]
    simp only [eval2]
    ring

lemma eval2_slice (P : Poly2) (s : PowerSeries (ZMod 16)) :
    eval2 P (s.expand 2 two_ne_zero) =
      (eval2 (slice0 P) s).expand 2 two_ne_zero +
        X * (eval2 (slice1 P) s).expand 2 two_ne_zero := by
  rw [slice0, slice1, eval2_trim2, eval2_trim2]
  induction P with
  | nil => simp [eval2]
  | cons p ps ih =>
    simp only [List.map_cons, eval2, ih, map_add, map_mul]
    rw [eval1_even_odd p]
    ring

lemma coeff_two_mul_eval2 (P : Poly2) (m : ℕ) :
    coeff (2 * m) (eval2 P s16) = coeff m (eval2 (slice0 (substS2 P)) s16) := by
  have hs : eval2 P s16 = eval2 (substS2 P) (s16.expand 2 two_ne_zero) := by
    rw [eval2_substS2, ← s16_eq]
  rw [hs, eval2_slice, map_add, coeff_expand_mul]
  have hodd : coeff (2 * m) (X * (eval2 (slice1 (substS2 P)) s16).expand 2 two_ne_zero) = 0 := by
    rcases m with _ | m
    · simp
    · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_succ_X_mul,
        coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)]
  rw [hodd, add_zero]

lemma coeff_two_mul_add_one_eval2 (P : Poly2) (m : ℕ) :
    coeff (2 * m + 1) (eval2 P s16) = coeff m (eval2 (slice1 (substS2 P)) s16) := by
  have hs : eval2 P s16 = eval2 (substS2 P) (s16.expand 2 two_ne_zero) := by
    rw [eval2_substS2, ← s16_eq]
  rw [hs, eval2_slice, map_add]
  have heven : coeff (2 * m + 1) ((eval2 (slice0 (substS2 P)) s16).expand 2 two_ne_zero) = 0 :=
    coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)
  rw [heven, zero_add, coeff_succ_X_mul, coeff_expand_mul]

lemma constantCoeff_eval2 (P : Poly2) :
    constantCoeff (eval2 P s16) = evalAtOne0 P := by
  induction P with
  | nil => simp [eval2, evalAtOne0]
  | cons p ps ih =>
    have hp : constantCoeff (eval1 p) = p.headD 0 := by
      cases p with
      | nil => simp [eval1]
      | cons a as => simp [eval1]
    simp [eval2, hp, ih, constantCoeff_s16, evalAtOne0]

def step0 (P : Poly2) : Poly2 := slice0 (substS2 P)
def step1 (P : Poly2) : Poly2 := slice1 (substS2 P)

def z : ℕ → Poly1 → Poly1
  | 0, l => l
  | k+1, l => 0 :: z k l

def u : ℕ → ℕ → Poly1
  | 0, _ => []
  | k+1, v => (((v &&& 15) : ℕ) : ZMod 16) :: u k (v >>> 4)

def polyB1Lit : Poly2 := [[1],[0,2],[0,0,13],[0,0,2,12],z 3 [2,4]]
def polyB2Lit : Poly2 := [u 5 0x4ef21,[0,0,4,0,8],u 6 0xcca000,z 3 [4,8,4],u 9 0x80b040000,z 6 [4,4,8],z 6 [12,12,2,4],z 7 [8,12],z 8 [4,12,0,2,4],[],z 10 [8]]
def polyB3Lit : Poly2 := [u 13 0x428028b04c321,u 9 0x808008000,u 12 0x804048840000,u 12 0x800088080000,u 16 0x88ca468460800000,z 7 [8,8,0,0,8,8,8],u 15 0xc84c04880000000,z 9 [8,0,8,8,8,8],u 21 0x8c04a8b84088000000000,z 14 [8,8,8],z 14 [8,8,12,4,8,8],z 16 [8,8,0,8],z 16 [8,8,4,4,6,4,0,8],z 20 [8,8],z 20 [8,0,12],z 22 [8],z 22 [8,8,4,12,8,2,4],[],[],[],z 30 [8]]
def polyF1Lit : Poly2 := [u 16 0x8484cece766e3031,z 6 [8,0,0,8],u 14 0xc40c80400c0000,u 15 0x880800808800000,u 20 0x80004acc6e6400000000,z 9 [8,0,8,8,0,0,8],z 10 [8,0,12,8,0,0,0,12],z 13 [8,0,0,0,0,8],z 13 [8,4,11,14,4,2,12,8,0,8],z 16 [8,8],z 17 [8,4,0,4,4],z 19 [8,0,8,8],z 20 [8,4,6,12],z 23 [8],z 24 [8,4],z 26 [8],z 27 [8,4,8,4,8],[],[],[],z 35 [8]]
def polyF2Lit : Poly2 := [u 18 0x80888440c0f02abe33,u 14 0x88080088888000,u 15 0xc848ccccc480000,u 14 0x88080080800000,u 22 0x800004c40cecee00000000,z 9 [8,8,8,0,8,0,0,8,8],z 13 [4,12,0,8,0,12],z 13 [8,8],z 14 [8,11,4,4,8,12,12],z 17 [8,8,0,8,8],z 18 [8,8,4,8,4],z 20 [8,8],z 22 [4,4,12],z 24 [8,8],z 26 [4],[],z 29 [8,8,8,0,8],[],[],[],z 37 [8]]
def polyF3Lit : Poly2 := [u 19 0x8088808404cf42eb633,u 14 0x80000880888800,u 14 0x8080c4c04c0000,u 14 0x80080888800000,u 23 0x8000008c880ec6600000000,z 9 [8,8,8,8,8,0,0,0,8],z 12 [12,4],z 13 [8,8],z 15 [11,12,4,8,12,8],z 17 [8,0,0,0,8],z 19 [8,0,8],z 21 [8],z 23 [4,8],z 25 [8],[],[],z 30 [8,8,8,0,8],[],[],[],z 38 [8]]
def polyF4Lit : Poly2 := [u 16 0x80084844f42eb633,u 14 0x80000880888800,u 14 0x8080c4c04c0000,u 14 0x80080888800000,u 17 0x8c080e46e00000000,z 9 [8,8,8,8,8,0,0,0,8],z 12 [12,4],z 13 [8,8],z 15 [11,12,4,8,12,8],z 17 [8,0,0,0,8],z 19 [8,0,8],z 21 [8],z 23 [4,8],z 25 [8],[],[],z 31 [8]]

lemma hB1 : phi2 [[], [1]] = polyB1Lit := by decide
set_option maxRecDepth 16384 in
lemma hB2 : phi2 polyB1Lit = polyB2Lit := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma hB3 : phi2 polyB2Lit = polyB3Lit := by decide
set_option maxRecDepth 16384 in
lemma hF1 : step0 polyB3Lit = polyF1Lit := by decide
set_option maxRecDepth 16384 in
lemma hF2 : step1 polyF1Lit = polyF2Lit := by decide
set_option maxRecDepth 16384 in
lemma hF3 : step1 polyF2Lit = polyF3Lit := by decide
set_option maxRecDepth 16384 in
lemma hF4 : step1 polyF3Lit = polyF4Lit := by decide

lemma eval_polyB3 : eval2 polyB3Lit s16 = b16 := by
  have hs : eval2 [[], [1]] s16 = s16 := by
    simp [eval2, eval1]
  rw [b16_eq_phiPS3, ← hB3, ← hB2, ← hB1]
  simp only [eval2_phi2, hs]

set_option maxRecDepth 16384 in
lemma step1_polyF4 : step1 polyF4Lit = polyF4Lit := by
  decide

lemma evalAtOne_F1 : evalAtOne0 (step1 polyF1Lit) = 3 := by rw [hF2]; decide
lemma evalAtOne_F2 : evalAtOne0 (step1 polyF2Lit) = 3 := by rw [hF3]; decide
lemma evalAtOne_F3 : evalAtOne0 (step1 polyF3Lit) = 3 := by rw [hF4]; decide
lemma evalAtOne_F4 : evalAtOne0 (step1 polyF4Lit) = 3 := by rw [step1_polyF4]; decide

lemma coeff_one_eval2 (P : Poly2) :
    coeff 1 (eval2 P s16) = evalAtOne0 (step1 P) := by
  have h := coeff_two_mul_add_one_eval2 P 0
  rw [mul_zero, zero_add] at h
  rw [h, coeff_zero_eq_constantCoeff_apply, constantCoeff_eval2]
  rfl

lemma coeff_two_pow_sub_one_F4 (k : ℕ) (hk : 1 ≤ k) :
    coeff (2 ^ k - 1) (eval2 polyF4Lit s16) = 3 := by
  induction k, hk using Nat.le_induction with
  | base =>
    change coeff 1 (eval2 polyF4Lit s16) = 3
    rw [coeff_one_eval2, evalAtOne_F4]
  | succ k hk ih =>
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hexp : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ']
      omega
    rw [hexp, coeff_two_mul_add_one_eval2]
    change coeff (2 ^ k - 1) (eval2 (step1 polyF4Lit) s16) = 3
    rw [step1_polyF4]
    exact ih

lemma coeff_b16_two_pow_sub_two (n : ℕ) (hn : 1 < n) :
    coeff (2 ^ n - 2) b16 = 3 := by
  rw [← eval_polyB3]
  have h1 : 2 ^ n - 2 = 2 * (2 ^ (n - 1) - 1) := by
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have h2 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  rw [h1, coeff_two_mul_eval2]
  change coeff (2 ^ (n - 1) - 1) (eval2 (step0 polyB3Lit) s16) = 3
  rw [hF1]
  rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn2
  · change coeff 1 (eval2 polyF1Lit s16) = 3
    rw [coeff_one_eval2, evalAtOne_F1]
  · have h2 : 2 ^ (n - 1) - 1 = 2 * (2 ^ (n - 2) - 1) + 1 := by
      have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
      have := Nat.one_le_two_pow (n := n - 2)
      omega
    rw [h2, coeff_two_mul_add_one_eval2]
    change coeff (2 ^ (n - 2) - 1) (eval2 (step1 polyF1Lit) s16) = 3
    rw [hF2]
    rcases eq_or_lt_of_le (show 3 ≤ n by omega) with rfl | hn3
    · change coeff 1 (eval2 polyF2Lit s16) = 3
      rw [coeff_one_eval2, evalAtOne_F2]
    · have h3 : 2 ^ (n - 2) - 1 = 2 * (2 ^ (n - 3) - 1) + 1 := by
        have hpow : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
          conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
        have := Nat.one_le_two_pow (n := n - 3)
        omega
      rw [h3, coeff_two_mul_add_one_eval2]
      change coeff (2 ^ (n - 3) - 1) (eval2 (step1 polyF2Lit) s16) = 3
      rw [hF3]
      rcases eq_or_lt_of_le (show 4 ≤ n by omega) with rfl | hn4
      · change coeff 1 (eval2 polyF3Lit s16) = 3
        rw [coeff_one_eval2, evalAtOne_F3]
      · have h4 : 2 ^ (n - 3) - 1 = 2 * (2 ^ (n - 4) - 1) + 1 := by
          have hpow : 2 ^ (n - 3) = 2 * 2 ^ (n - 4) := by
            conv_lhs => rw [show n - 3 = (n - 4) + 1 by omega, pow_succ']
          have := Nat.one_le_two_pow (n := n - 4)
          omega
        rw [h4, coeff_two_mul_add_one_eval2]
        change coeff (2 ^ (n - 4) - 1) (eval2 (step1 polyF3Lit) s16) = 3
        rw [hF4]
        exact coeff_two_pow_sub_one_F4 (n - 4) (by omega)

lemma bz_mod16 (n : ℕ) (hn : 1 < n) :
    ∃ z : ℤ, coeff (2 ^ n - 2) bq = 16 * z + 3 := by
  have h1 : ((coeff (2 ^ n - 2) bz : ℤ) : ZMod 16) = 3 := by
    have hb : ((coeff (2 ^ n - 2) bz : ℤ) : ZMod 16) = coeff (2 ^ n - 2) b16 := by
      simp [b16, coeff_map]
    rw [hb, coeff_b16_two_pow_sub_two n hn]
  have hsub : (((coeff (2 ^ n - 2) bz - 3 : ℤ)) : ZMod 16) = 0 := by
    simp [Int.cast_sub, h1]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  obtain ⟨z, hz⟩ := hsub
  refine ⟨z, ?_⟩
  have hbq : coeff (2 ^ n - 2) bq = ((coeff (2 ^ n - 2) bz : ℤ) : ℚ) := by
    simp [bq, coeff_map]
  rw [hbq]
  have : coeff (2 ^ n - 2) bz = 16 * z + 3 := by omega
  exact_mod_cast this

end Mod16

end OMA.A365574Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a365574.main := by
  intro A hA
  have heq := OMA.A365574Proof.isGF_unique A hA
  subst heq
  exact ⟨OMA.A365574Proof.bz_parity, OMA.A365574Proof.bz_mod16⟩

