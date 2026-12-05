import OMAStatements.S_oeis_a326925
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Int.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OEIS_A326925

open Polynomial
open scoped QuadraticAlgebra

/-- The quadratic field Q(phi) where phi^2 = 1 + phi. -/
abbrev K := QuadraticAlgebra ℚ 1 1

lemma no_rat_root_phi : ∀ r : ℚ, r ^ 2 ≠ 1 + 1 * r := by
  intro r hr
  have h5 : (2 * r - 1) ^ 2 = 5 := by linarith
  have hnum : (2 * r - 1).num ^ 2 = 5 * ((2 * r - 1).den : ℤ) ^ 2 := by
    have hq : ((2 * r - 1).num : ℚ) ^ 2 = 5 * ((2 * r - 1).den : ℚ) ^ 2 := by
      have h1 : (2 * r - 1) * (2 * r - 1).den = (2 * r - 1).num := Rat.mul_den_eq_num (2 * r - 1)
      calc
        ((2 * r - 1).num : ℚ) ^ 2 = ((2 * r - 1) * (2 * r - 1).den) ^ 2 := by rw [h1]
        _ = (2 * r - 1) ^ 2 * ((2 * r - 1).den : ℚ) ^ 2 := by ring
        _ = 5 * ((2 * r - 1).den : ℚ) ^ 2 := by rw [h5]
    exact_mod_cast hq
  have h5_dvd_sq : (5 : ℤ) ∣ (2 * r - 1).num ^ 2 := ⟨((2 * r - 1).den : ℤ) ^ 2, hnum⟩
  have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have h5_dvd_num : (5 : ℤ) ∣ (2 * r - 1).num := hp5.dvd_of_dvd_pow h5_dvd_sq
  rcases h5_dvd_num with ⟨m, hm⟩
  have h5_dvd_den_sq : (5 : ℤ) ∣ ((2 * r - 1).den : ℤ) ^ 2 := by
    refine ⟨m ^ 2, ?_⟩
    have : 25 * m ^ 2 = 5 * ((2 * r - 1).den : ℤ) ^ 2 := by
      rw [← hnum, hm]; ring
    linarith
  have h5_dvd_den : (5 : ℤ) ∣ ((2 * r - 1).den : ℤ) := hp5.dvd_of_dvd_pow h5_dvd_den_sq
  have h5_dvd_num_nat : 5 ∣ (2 * r - 1).num.natAbs := Int.ofNat_dvd_left.mp ⟨m, hm⟩
  have h5_dvd_den_nat : 5 ∣ (2 * r - 1).den := Int.ofNat_dvd.mp h5_dvd_den
  have hcop : Nat.Coprime (2 * r - 1).num.natAbs (2 * r - 1).den := (2 * r - 1).reduced
  have h5_dvd_1 : 5 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h5_dvd_num_nat h5_dvd_den_nat
  omega

instance : Fact (∀ r : ℚ, r ^ 2 ≠ 1 + 1 * r) := ⟨no_rat_root_phi⟩

/-- Golden ratio phi = omega in K. -/
def phi : K := ⟨0, 1⟩

/-- Conjugate psi = 1 - phi in K. -/
def psi : K := ⟨1, -1⟩

/-- Square root of 5 in K: s5 = phi - psi = 2*phi - 1. -/
def s5 : K := ⟨-1, 2⟩

lemma ratCast_K_re (q : ℚ) : (algebraMap ℚ K q).re = q := rfl
lemma ratCast_K_im (q : ℚ) : (algebraMap ℚ K q).im = 0 := rfl

lemma norm_K_eq (z : K) : QuadraticAlgebra.norm z = z.re * z.re + z.re * z.im - z.im * z.im := by
  simp [QuadraticAlgebra.norm_def]

lemma trace_K_eq (z : K) : QuadraticAlgebra.trace z = 2 * z.re + z.im := by
  simp [QuadraticAlgebra.trace_def]

lemma phi_sq : phi ^ 2 = 1 + phi := by
  ext <;> simp [phi, sq]

lemma psi_eq_star_phi : psi = star phi := by
  ext <;> simp [phi, psi]

lemma star_psi : star psi = phi := by
  ext <;> simp [phi, psi]

lemma phi_add_psi : phi + psi = 1 := by
  ext <;> simp [phi, psi]

lemma phi_mul_psi : phi * psi = -1 := by
  ext <;> simp [phi, psi]

lemma phi_sub_psi : phi - psi = s5 := by
  ext <;> simp [phi, psi, s5]
  ring

lemma s5_sq : s5 ^ 2 = 5 := by
  ext <;> simp [s5, sq]
  all_goals norm_num

lemma star_s5 : star s5 = -s5 := by
  ext <;> simp [s5]
  ring

lemma norm_phi : QuadraticAlgebra.norm phi = -1 := by
  simp [norm_K_eq, phi]

lemma phi_ne_zero : phi ≠ 0 := by
  intro h
  have := congr_arg QuadraticAlgebra.im h
  simp [phi] at this

lemma psi_ne_zero : psi ≠ 0 := by
  intro h
  have := congr_arg QuadraticAlgebra.im h
  simp [psi] at this

lemma s5_ne_zero : s5 ≠ 0 := by
  intro h
  have := congr_arg QuadraticAlgebra.im h
  simp [s5] at this

/-- Galois conjugation on K as a ring homomorphism. -/
def conjHom : K →+* K where
  toFun := star
  map_one' := star_one K
  map_mul' x y := by rw [star_mul, mul_comm]
  map_zero' := star_zero K
  map_add' := star_add

lemma conjHom_algebraMap (q : ℚ) : conjHom (algebraMap ℚ K q) = algebraMap ℚ K q := by
  ext <;> simp [conjHom]

lemma conjHom_invol (z : K) : conjHom (conjHom z) = z := star_star z

lemma conjHom_eq_self_iff (z : K) : conjHom z = z ↔ z.im = 0 := by
  constructor
  · intro h
    have him := congr_arg QuadraticAlgebra.im h
    simp [conjHom] at him
    linarith
  · intro h
    ext <;> simp [conjHom, h]

/-- Real embedding K -> R sending phi to (1 + sqrt 5) / 2. -/
noncomputable def toReal : K →+* ℝ where
  toFun z := (z.re : ℝ) + (z.im : ℝ) * ((1 + Real.sqrt 5) / 2)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    have hphi2 : ((1 + Real.sqrt 5) / 2) ^ 2 = 1 + (1 + Real.sqrt 5) / 2 := by nlinarith
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul, Rat.cast_add,
      Rat.cast_mul]
    linear_combination -((x.im : ℝ) * (y.im : ℝ)) * hphi2

lemma toReal_phi : toReal phi = (1 + Real.sqrt 5) / 2 := by
  simp [toReal, phi]

lemma toReal_psi : toReal psi = (1 - Real.sqrt 5) / 2 := by
  simp [toReal, psi]; ring

lemma toReal_mk (a b : ℚ) :
    toReal (⟨a, b⟩ : K) = (a : ℝ) + (b : ℝ) * ((1 + Real.sqrt 5) / 2) := rfl

lemma toReal_star_mk (a b : ℚ) :
    toReal (star (⟨a, b⟩ : K)) = (a : ℝ) + (b : ℝ) * ((1 - Real.sqrt 5) / 2) := by
  simp [toReal]
  ring

lemma toReal_algebraMap (q : ℚ) : toReal (algebraMap ℚ K q) = (q : ℝ) := by
  simp [toReal]

lemma toReal_phi_gt_one : 1 < toReal phi := by
  rw [toReal_phi]
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma toReal_phi_pos : 0 < toReal phi := by
  linarith [toReal_phi_gt_one]

/-- If z in K is integral over Z, then its coordinates in the Z[phi]-basis are integers. -/
lemma int_coords_of_isIntegral {z : K} (hz : IsIntegral ℤ z) :
    ∃ a b : ℤ, z.re = a ∧ z.im = b := by
  by_cases him : z.im = 0
  · have hq : z = algebraMap ℚ K z.re := by
      ext <;> simp [him]
    have hzq : IsIntegral ℤ z.re := by
      have hinj : Function.Injective (algebraMap ℚ K) := (algebraMap ℚ K).injective
      rcases hz with ⟨p, hpm, hpe⟩
      refine ⟨p, hpm, ?_⟩
      apply hinj
      rw [map_zero, ← hpe]
      rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, ← hq, ← IsScalarTower.algebraMap_apply ℤ ℚ K]
    have hmem : ∃ a : ℤ, (a : ℚ) = z.re := IsIntegrallyClosed.isIntegral_iff.mp hzq
    rcases hmem with ⟨a, ha⟩
    exact ⟨a, 0, ha.symm, by simp [him]⟩
  · let Qpoly : ℚ[X] := X ^ 2 - C (QuadraticAlgebra.trace z) * X + C (QuadraticAlgebra.norm z)
    have hdeg_lin : (C (QuadraticAlgebra.trace z) * X : ℚ[X]).degree < (X ^ 2 : ℚ[X]).degree := by
      calc (C (QuadraticAlgebra.trace z) * X : ℚ[X]).degree
          ≤ (C (QuadraticAlgebra.trace z)).degree + X.degree := degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
        _ < 2 := by decide
        _ = (X ^ 2 : ℚ[X]).degree := by simp
    have hdeg_sub : (X ^ 2 - C (QuadraticAlgebra.trace z) * X : ℚ[X]).degree = 2 := by
      rw [degree_sub_eq_left_of_degree_lt hdeg_lin]; simp
    have hQmon : Qpoly.Monic := by
      have h1 : (X ^ 2 - C (QuadraticAlgebra.trace z) * X : ℚ[X]).Monic :=
        (monic_X_pow 2).sub_of_left hdeg_lin
      refine h1.add_of_left ?_
      calc (C (QuadraticAlgebra.norm z)).degree ≤ 0 := degree_C_le
        _ < 2 := by decide
        _ = (X ^ 2 - C (QuadraticAlgebra.trace z) * X : ℚ[X]).degree := hdeg_sub.symm
    have hQdeg : Qpoly.natDegree = 2 := by
      have hd : Qpoly.degree = 2 := by
        rw [show Qpoly = (X ^ 2 - C (QuadraticAlgebra.trace z) * X) + C (QuadraticAlgebra.norm z) from rfl]
        rw [degree_add_eq_left_of_degree_lt (lt_of_le_of_lt degree_C_le (by rw [hdeg_sub]; decide)),
          hdeg_sub]
      exact natDegree_eq_of_degree_eq_some hd
    have hQroot : aeval z Qpoly = 0 := by
      simp only [Qpoly, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      ext
      · simp [sq, trace_K_eq, norm_K_eq]; ring
      · simp [sq, trace_K_eq, norm_K_eq]; ring
    have hmin_dvd : minpoly ℚ z ∣ Qpoly := minpoly.dvd ℚ z hQroot
    have hzQ : IsIntegral ℚ z := IsIntegral.tower_top hz
    have hmin_deg_ge : 2 ≤ (minpoly ℚ z).natDegree := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < (minpoly ℚ z).natDegree := minpoly.natDegree_pos hzQ
      have hdeg1 : (minpoly ℚ z).natDegree = 1 := by omega
      have hmon := minpoly.monic hzQ
      have heq : minpoly ℚ z = C ((minpoly ℚ z).coeff 0) + X := by
        have hlc : (minpoly ℚ z).coeff 1 = 1 := by rw [← hdeg1]; exact hmon.leadingCoeff
        have hlin := eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
        rw [hlc, map_one, one_mul, add_comm] at hlin
        exact hlin
      have h0 : aeval z (minpoly ℚ z) = 0 := minpoly.aeval ℚ z
      rw [heq, map_add, aeval_X, aeval_C] at h0
      have him0 := congr_arg QuadraticAlgebra.im h0
      simp at him0
      exact him him0
    have hmin_eq : minpoly ℚ z = Qpoly := by
      have hle : (minpoly ℚ z).natDegree ≤ Qpoly.natDegree :=
        natDegree_le_of_dvd hmin_dvd hQmon.ne_zero
      have heqdeg : (minpoly ℚ z).natDegree = Qpoly.natDegree := by omega
      exact eq_of_monic_of_associated (minpoly.monic hzQ) hQmon
        (associated_of_dvd_of_natDegree_le hmin_dvd hQmon.ne_zero (le_of_eq heqdeg.symm))
    have hmp : minpoly ℚ z = (minpoly ℤ z).map (Int.castRingHom ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz
    have htr_int : ∃ t : ℤ, QuadraticAlgebra.trace z = t := by
      refine ⟨-((minpoly ℤ z).coeff 1), ?_⟩
      have h1 := congr_arg (fun p => p.coeff 1) (hmin_eq.symm.trans hmp)
      simp only [Qpoly, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        coeff_map, eq_intCast] at h1
      norm_num at h1
      push_cast
      linarith
    have hnm_int : ∃ n : ℤ, QuadraticAlgebra.norm z = n := by
      refine ⟨(minpoly ℤ z).coeff 0, ?_⟩
      have h0 := congr_arg (fun p => p.coeff 0) (hmin_eq.symm.trans hmp)
      simp only [Qpoly, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        coeff_map, eq_intCast] at h0
      norm_num at h0
      linarith
    rcases htr_int with ⟨t, ht⟩
    rcases hnm_int with ⟨n, hn⟩
    have h5im : 5 * z.im ^ 2 = (t : ℚ) ^ 2 - 4 * (n : ℚ) := by
      have ht' : 2 * z.re + z.im = t := by rw [← trace_K_eq]; exact ht
      have hn' : z.re * z.re + z.re * z.im - z.im * z.im = n := by rw [← norm_K_eq]; exact hn
      rw [← ht', ← hn']
      ring
    have hden1 : z.im.den = 1 := by
      have hq : 5 * (z.im.num : ℚ) ^ 2 = ((t ^ 2 - 4 * n : ℤ) : ℚ) * (z.im.den : ℚ) ^ 2 := by
        have h1 : z.im * z.im.den = z.im.num := Rat.mul_den_eq_num z.im
        calc
          5 * (z.im.num : ℚ) ^ 2 = 5 * (z.im * z.im.den) ^ 2 := by rw [h1]
          _ = (5 * z.im ^ 2) * (z.im.den : ℚ) ^ 2 := by ring
          _ = ((t : ℚ) ^ 2 - 4 * (n : ℚ)) * (z.im.den : ℚ) ^ 2 := by rw [h5im]
          _ = ((t ^ 2 - 4 * n : ℤ) : ℚ) * (z.im.den : ℚ) ^ 2 := by push_cast; ring
      have hzint : 5 * z.im.num ^ 2 = (t ^ 2 - 4 * n) * (z.im.den : ℤ) ^ 2 := by
        exact_mod_cast hq
      have hdvd : ((z.im.den : ℤ) ^ 2) ∣ 5 * z.im.num ^ 2 := ⟨t ^ 2 - 4 * n, by linarith⟩
      have hdvd_nat : z.im.den ^ 2 ∣ 5 * z.im.num.natAbs ^ 2 := by
        have h1 : ((z.im.den ^ 2 : ℕ) : ℤ) ∣ ((5 * z.im.num.natAbs ^ 2 : ℕ) : ℤ) := by
          simpa [sq, Int.natAbs_mul_self'] using hdvd
        exact Int.ofNat_dvd.mp h1
      have hcop : Nat.Coprime (z.im.den ^ 2) (z.im.num.natAbs ^ 2) :=
        (z.im.reduced.symm).pow 2 2
      have hdvd5 : z.im.den ^ 2 ∣ 5 := hcop.dvd_of_dvd_mul_right hdvd_nat
      have hle5 : z.im.den ^ 2 ≤ 5 := Nat.le_of_dvd (by decide) hdvd5
      have hne0 : z.im.den ≠ 0 := z.im.den_nz
      have : z.im.den ≤ 2 := by nlinarith
      interval_cases h : z.im.den
      · omega
      · rfl
      · norm_num at hdvd5
    have him_int : z.im = (z.im.num : ℚ) := by
      have h1 := Rat.mul_den_eq_num z.im
      rw [hden1, Nat.cast_one, mul_one] at h1
      exact h1
    set b : ℤ := z.im.num
    have hpar : 2 ∣ (t - b) := by
      have h5b : 5 * b ^ 2 = t ^ 2 - 4 * n := by
        have : (5 * b ^ 2 : ℚ) = (t ^ 2 - 4 * n : ℚ) := by
          rw [← him_int]; exact h5im
        exact_mod_cast this
      have h2 : (2 : ℤ) ∣ (t ^ 2 - b ^ 2) := ⟨2 * n + 2 * b ^ 2, by linarith⟩
      have h2' : (2 : ℤ) ∣ (t - b) * (t + b) := by
        have : (t - b) * (t + b) = t ^ 2 - b ^ 2 := by ring
        rw [this]; exact h2
      have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      rcases hp2.dvd_or_dvd h2' with h | h
      · exact h
      · rcases h with ⟨k, hk⟩
        exact ⟨k - b, by linarith⟩
    rcases hpar with ⟨a, ha⟩
    refine ⟨a, b, ?_, him_int⟩
    have ht' : 2 * z.re + z.im = t := by rw [← trace_K_eq]; exact ht
    have ha' : (t : ℚ) - (b : ℚ) = 2 * (a : ℚ) := by exact_mod_cast ha
    linarith

/-- Any unit in Z[phi] with real embedding > 1 is at least phi. -/
lemma toReal_ge_phi_of_unit {z : K} (hz : IsIntegral ℤ z)
    (hnorm : QuadraticAlgebra.norm z = 1 ∨ QuadraticAlgebra.norm z = -1)
    (hgt : 1 < toReal z) : toReal phi ≤ toReal z := by
  rcases int_coords_of_isIntegral hz with ⟨a, b, ha, hb⟩
  have hz_mk : z = ⟨(a : ℚ), (b : ℚ)⟩ := by ext <;> simp [ha, hb]
  have hrz : toReal z = (a : ℝ) + (b : ℝ) * ((1 + Real.sqrt 5) / 2) := by
    rw [hz_mk, toReal_mk]; norm_cast
  have hrs : toReal (star z) = (a : ℝ) + (b : ℝ) * ((1 - Real.sqrt 5) / 2) := by
    rw [hz_mk, toReal_star_mk]; norm_cast
  have hprod : toReal z * toReal (star z) = ((QuadraticAlgebra.norm z : ℚ) : ℝ) := by
    have hmul : z * star z = algebraMap ℚ K (QuadraticAlgebra.norm z) := by
      ext <;> simp [norm_K_eq] <;> ring
    rw [← map_mul, hmul, toReal_algebraMap]
  have hs_abs : |toReal (star z)| < 1 := by
    have habs_prod : |toReal z * toReal (star z)| = 1 := by
      rw [hprod]
      rcases hnorm with h | h <;> simp [h]
    rw [abs_mul, abs_of_pos (by linarith : 0 < toReal z)] at habs_prod
    nlinarith [abs_nonneg (toReal (star z))]
  have hs_lo : -1 < toReal (star z) := (abs_lt.mp hs_abs).1
  have hs_hi : toReal (star z) < 1 := (abs_lt.mp hs_abs).2
  have hsum_pos : (0 : ℝ) < (2 * a + b : ℤ) := by
    push_cast
    linarith
  have hsum_ge1 : (1 : ℤ) ≤ 2 * a + b := by
    have : (0 : ℤ) < 2 * a + b := by exact_mod_cast hsum_pos
    omega
  have hdiff_pos : (0 : ℝ) < (b : ℝ) * Real.sqrt 5 := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have hs5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hb_ge1 : (1 : ℤ) ≤ b := by
    have : (0 : ℤ) < b := by exact_mod_cast hb_pos
    omega
  have h1 : (1 : ℝ) ≤ (2 * a + b : ℤ) := by exact_mod_cast hsum_ge1
  have h2 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge1
  have hs5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [toReal_phi, hrz]
  push_cast at h1
  nlinarith

lemma isIntegral_phi : IsIntegral ℤ phi := by
  refine ⟨X ^ 2 - X - 1, ?_, ?_⟩
  · have h1 : (X ^ 2 - X : ℤ[X]).Monic := (monic_X_pow 2).sub_of_left (by simp)
    exact h1.sub_of_left (by
      have hd : (X ^ 2 - X : ℤ[X]).degree = 2 := by
        rw [degree_sub_eq_left_of_degree_lt (by simp : (X : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree)]
        simp
      rw [hd]; simp)
  · simp [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one, phi_sq]

lemma isIntegral_of_pow_eq_phi_pow {z : K} {p k : ℕ} (hp : 0 < p)
    (h : z ^ p = phi ^ k ∨ z ^ p = -(phi ^ k)) : IsIntegral ℤ z := by
  have h1 : IsIntegral ℤ (z ^ p) := by
    rcases h with h | h <;> rw [h]
    · exact isIntegral_phi.pow k
    · exact (isIntegral_phi.pow k).neg
  exact IsIntegral.of_pow hp h1

/-- Key non-power lemma in K: for k in {1, 2, 4} and odd prime p,
    no element z of K satisfies z^p = ± phi^k. -/
lemma pow_ne_phi_pow_of_odd_prime {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 4) (z : K) :
    z ^ p ≠ phi ^ k ∧ z ^ p ≠ -(phi ^ k) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  have hpodd : Odd p := hp.odd_of_ne_two hodd
  suffices ∀ z : K, z ^ p ≠ phi ^ k by
    refine ⟨this z, ?_⟩
    intro h
    apply this (-z)
    rw [Odd.neg_pow hpodd, h, neg_neg]
  intro z hz
  have hint : IsIntegral ℤ z := isIntegral_of_pow_eq_phi_pow hp.pos (Or.inl hz)
  have hnm : QuadraticAlgebra.norm z = 1 ∨ QuadraticAlgebra.norm z = -1 := by
    have h1 : (QuadraticAlgebra.norm z) ^ p = (-1 : ℚ) ^ k := by
      rw [← map_pow, hz, map_pow, norm_phi]
    have h1' : (QuadraticAlgebra.norm z) ^ p = 1 ∨ (QuadraticAlgebra.norm z) ^ p = -1 := by
      rcases hk with rfl | rfl | rfl
      · right; norm_num at h1; exact h1
      · left; norm_num at h1; exact h1
      · left; norm_num at h1; exact h1
    rcases h1' with h | h
    · left
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (QuadraticAlgebra.norm z) ^ p < (1 : ℚ) ^ p := hpodd.strictMono_pow hlt
        rw [one_pow] at this; linarith
      · have : (1 : ℚ) ^ p < (QuadraticAlgebra.norm z) ^ p := hpodd.strictMono_pow hgt
        rw [one_pow] at this; linarith
    · right
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (QuadraticAlgebra.norm z) ^ p < (-1 : ℚ) ^ p := hpodd.strictMono_pow hlt
        rw [hpodd.neg_one_pow] at this; linarith
      · have : (-1 : ℚ) ^ p < (QuadraticAlgebra.norm z) ^ p := hpodd.strictMono_pow hgt
        rw [hpodd.neg_one_pow] at this; linarith
  have hrpow : (toReal z) ^ p = (toReal phi) ^ k := by
    rw [← map_pow, hz, map_pow]
  have hphi1 : 1 < toReal phi := toReal_phi_gt_one
  have hz_gt1 : 1 < toReal z := by
    have hpk : 1 < (toReal phi) ^ k := by
      have hkpos : k ≠ 0 := by rcases hk with rfl | rfl | rfl <;> decide
      exact one_lt_pow₀ hphi1 hkpos
    by_contra hle
    push Not at hle
    have : (toReal z) ^ p ≤ (1 : ℝ) ^ p := hpodd.strictMono_pow.monotone hle
    rw [one_pow] at this
    linarith
  have hge : toReal phi ≤ toReal z := toReal_ge_phi_of_unit hint hnm hz_gt1
  rcases hk with rfl | rfl | rfl
  · have h3 : (toReal phi) ^ 3 ≤ (toReal z) ^ p :=
      calc (toReal phi) ^ 3 ≤ (toReal phi) ^ p := pow_le_pow_right₀ (by linarith) hp3
        _ ≤ (toReal z) ^ p := pow_le_pow_left₀ (by linarith) hge p
    rw [hrpow, pow_one] at h3
    exact not_lt.mpr h3 (by
      have := pow_lt_pow_right₀ hphi1 (by decide : 1 < 3)
      rwa [pow_one] at this)
  · have h3 : (toReal phi) ^ 3 ≤ (toReal z) ^ p :=
      calc (toReal phi) ^ 3 ≤ (toReal phi) ^ p := pow_le_pow_right₀ (by linarith) hp3
        _ ≤ (toReal z) ^ p := pow_le_pow_left₀ (by linarith) hge p
    rw [hrpow] at h3
    exact not_lt.mpr h3 (pow_lt_pow_right₀ hphi1 (by decide : 2 < 3))
  · by_cases hp5 : 5 ≤ p
    · have h5 : (toReal phi) ^ 5 ≤ (toReal z) ^ p :=
        calc (toReal phi) ^ 5 ≤ (toReal phi) ^ p := pow_le_pow_right₀ (by linarith) hp5
          _ ≤ (toReal z) ^ p := pow_le_pow_left₀ (by linarith) hge p
      rw [hrpow] at h5
      exact not_lt.mpr h5 (pow_lt_pow_right₀ hphi1 (by decide : 4 < 5))
    · have hp3eq : p = 3 := by
        have : p = 3 ∨ p = 4 := by omega
        rcases this with rfl | rfl
        · rfl
        · exact absurd hp (by decide)
      subst hp3eq
      let y : K := z * (-psi)
      have hy_int : IsIntegral ℤ y := by
        have hpsi_int : IsIntegral ℤ (-psi) := by
          have : -psi = phi - 1 := by ext <;> simp [phi, psi]
          rw [this]
          exact isIntegral_phi.sub isIntegral_one
        exact hint.mul hpsi_int
      have hy_nm : QuadraticAlgebra.norm y = 1 ∨ QuadraticAlgebra.norm y = -1 := by
        have hnp : QuadraticAlgebra.norm (-psi) = -1 := by
          simp [QuadraticAlgebra.norm_neg, psi_eq_star_phi, QuadraticAlgebra.norm_star, norm_phi]
        rw [show y = z * (-psi) from rfl, map_mul, hnp]
        rcases hnm with h | h <;> rw [h] <;> norm_num
      have hy_mul : toReal y * toReal phi = toReal z := by
        have : y * phi = z := by
          dsimp [y]
          calc z * (-psi) * phi = z * (-(phi * psi)) := by ring
            _ = z * (-(-1)) := by rw [phi_mul_psi]
            _ = z := by ring
        rw [← map_mul, this]
      have hy_gt1 : 1 < toReal y := by
        have h1 : (toReal phi) ^ 3 < (toReal z) ^ 3 := by
          rw [hrpow]; exact pow_lt_pow_right₀ hphi1 (by decide : 3 < 4)
        have hlt : toReal phi < toReal z := by
          by_contra hle; push Not at hle
          have := pow_le_pow_left₀ (by linarith) hle 3
          linarith
        nlinarith [toReal_phi_pos]
      have hy_lt : toReal y < toReal phi := by
        have h1 : (toReal z) ^ 3 < ((toReal phi) ^ 2) ^ 3 := by
          rw [hrpow, ← pow_mul]
          exact pow_lt_pow_right₀ hphi1 (by decide : 4 < 6)
        have hlt : toReal z < (toReal phi) ^ 2 := by
          by_contra hle; push Not at hle
          have := pow_le_pow_left₀ (by positivity) hle 3
          linarith
        nlinarith [toReal_phi_pos]
      have hy_ge : toReal phi ≤ toReal y := toReal_ge_phi_of_unit hy_int hy_nm hy_gt1
      linarith

lemma sq_ne_neg_phi_sq (z : K) : z ^ 2 ≠ -(phi ^ 2) := by
  intro h
  have hr : (toReal z) ^ 2 = -((toReal phi) ^ 2) := by
    rw [← map_pow, h, map_neg, map_pow]
  nlinarith [sq_nonneg (toReal z), toReal_phi_pos]

lemma neg_four_pow_four_ne_neg_phi_sq (z : K) : -4 * z ^ 4 ≠ -(phi ^ 2) := by
  intro h
  have h1 : (2 * z ^ 2) ^ 2 = phi ^ 2 := by linear_combination -h
  have h2 : (2 * z ^ 2 - phi) * (2 * z ^ 2 + phi) = 0 := by linear_combination h1
  have h2nm : QuadraticAlgebra.norm (2 : K) = 4 := by
    simp [norm_K_eq]; norm_num
  rcases mul_eq_zero.mp h2 with hsub | hadd
  · have heq : 2 * z ^ 2 = phi := sub_eq_zero.mp hsub
    have hnm := congr_arg QuadraticAlgebra.norm heq
    rw [map_mul, map_pow, norm_phi, h2nm] at hnm
    nlinarith [sq_nonneg (QuadraticAlgebra.norm z)]
  · have heq : 2 * z ^ 2 = -phi := eq_neg_of_add_eq_zero_left hadd
    have hnm := congr_arg QuadraticAlgebra.norm heq
    rw [map_mul, map_pow, QuadraticAlgebra.norm_neg, norm_phi, h2nm] at hnm
    nlinarith [sq_nonneg (QuadraticAlgebra.norm z)]

lemma sq_ne_pm_phi (z : K) : z ^ 2 ≠ phi ∧ z ^ 2 ≠ -phi := by
  constructor <;> intro h <;> {
    have hnm := congr_arg QuadraticAlgebra.norm h
    rw [map_pow] at hnm
    simp [norm_phi] at hnm
    nlinarith [sq_nonneg (QuadraticAlgebra.norm z)]
  }

lemma neg_four_pow_four_ne_pm_phi (z : K) : -4 * z ^ 4 ≠ phi ∧ -4 * z ^ 4 ≠ -phi := by
  have hnm4 : QuadraticAlgebra.norm (-4 : K) = 16 := by
    simp [norm_K_eq]; norm_num
  constructor <;> intro h <;> {
    have hnm := congr_arg QuadraticAlgebra.norm h
    rw [map_mul, map_pow, hnm4] at hnm
    simp [norm_phi] at hnm
    nlinarith [sq_nonneg (QuadraticAlgebra.norm z ^ 2)]
  }

/-! ### Section 2: Irreducibility of X^n - C a over K -/

/-- Split a polynomial into even and odd parts: P(X) = P_even(X^2) + X * P_odd(X^2). -/
lemma exists_even_odd_split {F : Type*} [CommRing F] (P : F[X]) :
    ∃ P₀ P₁ : F[X], P = P₀.comp (X ^ 2) + X * P₁.comp (X ^ 2) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨p₀, p₁, hp⟩
    rcases hq with ⟨q₀, q₁, hq⟩
    refine ⟨p₀ + q₀, p₁ + q₁, ?_⟩
    rw [hp, hq, add_comp, add_comp]
    ring
  | monomial n c =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · refine ⟨monomial m c, 0, ?_⟩
      simp only [zero_comp, mul_zero, add_zero, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp,
        pow_comp, X_comp, ← pow_mul, mul_comm 2 m]
    · refine ⟨0, monomial m c, ?_⟩
      simp only [zero_comp, zero_add, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp,
        pow_comp, X_comp, mul_comm 2 m, pow_succ]
      ring

/-- Every element of AdjoinRoot f can be written as u + v * root f with u, v in K(root^2). -/
lemma adjoinRoot_mem_span_sq {F : Type*} [Field F] {f : F[X]} [Fact (Irreducible f)]
    (β : AdjoinRoot f) :
    ∃ u v : IntermediateField.adjoin F ({(AdjoinRoot.root f) ^ 2} : Set (AdjoinRoot f)),
      β = (u : AdjoinRoot f) + (v : AdjoinRoot f) * AdjoinRoot.root f := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective β
  obtain ⟨P₀, P₁, hP⟩ := exists_even_odd_split P
  set α : AdjoinRoot f := AdjoinRoot.root f
  set K₁ := IntermediateField.adjoin F ({α ^ 2} : Set (AdjoinRoot f))
  have hmem : ∀ Q : F[X], aeval (α ^ 2) Q ∈ K₁ := by
    intro Q
    rw [Polynomial.aeval_eq_sum_range]
    refine Subalgebra.sum_mem K₁.toSubalgebra fun i _ => ?_
    exact Subalgebra.smul_mem K₁.toSubalgebra
      (Subalgebra.pow_mem K₁.toSubalgebra
        (IntermediateField.subset_adjoin F ({α ^ 2} : Set (AdjoinRoot f)) rfl) i) _
  refine ⟨⟨aeval (α ^ 2) P₀, hmem P₀⟩, ⟨aeval (α ^ 2) P₁, hmem P₁⟩, ?_⟩
  have hmk : AdjoinRoot.mk f P = aeval α P := by
    rw [← AdjoinRoot.aeval_eq]
  rw [hmk, hP, map_add, map_mul, aeval_X, aeval_comp, aeval_comp, map_pow, aeval_X]
  ring

/-- If a in K is not a square and not of the form -4 z^4, then X^(2^e) - C a is irreducible. -/
lemma irreducible_X_pow_two_pow_sub_C {a : K}
    (hsq : ∀ z : K, z ^ 2 ≠ a) (h4 : ∀ z : K, -4 * z ^ 4 ≠ a) :
    ∀ e : ℕ, Irreducible (X ^ (2 ^ e) - C a) := by
  have ha0 : a ≠ 0 := fun h => hsq 0 (by simp [h])
  intro e
  induction e with
  | zero =>
    simpa using Polynomial.irreducible_X_sub_C a
  | succ e ih =>
    -- Let f_e = X^(2^e) - C a (irreducible by ih)
    set f_e : K[X] := X ^ (2 ^ e) - C a
    have : Fact (Irreducible f_e) := ⟨ih⟩
    set L := AdjoinRoot f_e
    set α : L := AdjoinRoot.root f_e
    have hα_pow : α ^ (2 ^ e) = algebraMap K L a := by
      have := root_X_pow_sub_C_pow (2 ^ e) a
      simpa [L, α, f_e, AdjoinRoot.algebraMap_eq] using this
    have hfe_mon : f_e.Monic := monic_X_pow_sub_C a (by positivity)
    have hfe_deg : f_e.natDegree = 2 ^ e := natDegree_X_pow_sub_C
    -- Step 1: No element β of L satisfies β^2 = α
    have hno_sq : ∀ β : L, β ^ 2 ≠ α := by
      intro β hβ
      cases e with
      | zero =>
        -- L = AdjoinRoot (X - C a), α = algebraMap K L a
        have hα_eq : α = algebraMap K L a := by simpa using hα_pow
        have hsurj : Function.Surjective (algebraMap K L) := by
          intro x
          obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
          refine ⟨P.eval a, ?_⟩
          rw [← AdjoinRoot.aeval_eq]
          change algebraMap K L (eval a P) = aeval α P
          rw [hα_eq, Polynomial.aeval_def, eval, Polynomial.hom_eval₂ P (RingHom.id K) (algebraMap K L) a]
          rfl
        obtain ⟨z, rfl⟩ := hsurj β
        apply hsq z
        apply (algebraMap K L).injective
        rw [map_pow, hβ, hα_eq]
      | succ e' =>
        -- e = e' + 1 ≥ 1
        set K₁ := IntermediateField.adjoin K ({α ^ 2} : Set L)
        -- α ∉ K₁
        have hα_not_mem : α ∉ K₁ := by
          intro hmem
          have htop : K₁ = ⊤ := by
            rw [eq_top_iff]
            intro x _
            obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
            rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_eq_sum_range]
            refine Subalgebra.sum_mem K₁.toSubalgebra fun i _ =>
              Subalgebra.smul_mem K₁.toSubalgebra (Subalgebra.pow_mem K₁.toSubalgebra hmem i) _
          have hfinL : Module.finrank K L = 2 ^ (e' + 1) := by
            rw [(AdjoinRoot.powerBasis ih.ne_zero).finrank, AdjoinRoot.powerBasis_dim ih.ne_zero,
              hfe_deg]
          have hfinK1_eq : Module.finrank K K₁ = 2 ^ (e' + 1) := by
            rw [htop, IntermediateField.finrank_top', hfinL]
          have hint_sq : IsIntegral K (α ^ 2) := by
            refine ⟨X ^ (2 ^ e') - C a, monic_X_pow_sub_C a (by positivity), ?_⟩
            simp only [eval₂_sub, eval₂_X_pow, eval₂_C, ← pow_mul, ← pow_succ']
            rw [hα_pow, sub_self]
          have hmin_dvd : minpoly K (α ^ 2) ∣ X ^ (2 ^ e') - C a := by
            refine minpoly.dvd K (α ^ 2) ?_
            simp only [map_sub, map_pow, aeval_X, aeval_C, ← pow_mul, ← pow_succ']
            rw [hα_pow, sub_self]
          have hfinK1_le : Module.finrank K K₁ ≤ 2 ^ e' := by
            rw [IntermediateField.adjoin.finrank hint_sq]
            have hne : (X ^ (2 ^ e') - C a : K[X]) ≠ 0 :=
              X_pow_sub_C_ne_zero (by positivity) a
            calc (minpoly K (α ^ 2)).natDegree
                ≤ (X ^ (2 ^ e') - C a : K[X]).natDegree := natDegree_le_of_dvd hmin_dvd hne
              _ = 2 ^ e' := natDegree_X_pow_sub_C
          have hlt : 2 ^ e' < 2 ^ (e' + 1) :=
            Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self e')
          omega
        -- Write β = u + v * α with u, v ∈ K₁
        obtain ⟨u, v, hβ_eq⟩ := adjoinRoot_mem_span_sq β
        have hβ2 : (u : L) ^ 2 + (v : L) ^ 2 * α ^ 2 + (2 * (u : L) * (v : L)) * α = α := by
          have : ((u : L) + (v : L) * α) ^ 2 = α := by rw [← hβ_eq, hβ]
          linear_combination this
        have huv1 : 2 * (u : L) * (v : L) = 1 := by
          by_contra hne
          have hsub_ne : 2 * (u : L) * (v : L) - 1 ≠ 0 := sub_ne_zero.mpr hne
          have hα_eq : α = -((u : L) ^ 2 + (v : L) ^ 2 * α ^ 2) / (2 * (u : L) * (v : L) - 1) := by
            rw [eq_div_iff hsub_ne]
            linear_combination hβ2
          apply hα_not_mem
          rw [hα_eq]
          have hu : (u : L) ∈ K₁ := u.2
          have hv : (v : L) ∈ K₁ := v.2
          have hsq_mem : α ^ 2 ∈ K₁ :=
            IntermediateField.subset_adjoin K ({α ^ 2} : Set L) rfl
          refine div_mem (neg_mem (add_mem (pow_mem hu 2) (mul_mem (pow_mem hv 2) hsq_mem))) ?_
          exact sub_mem (mul_mem (mul_mem (ofNat_mem K₁ 2) hu) hv) (one_mem K₁)
        have huv0 : (u : L) ^ 2 + (v : L) ^ 2 * α ^ 2 = 0 := by
          linear_combination hβ2 - α * huv1
        cases e' with
        | zero =>
          -- e = 1: K₁ = ⊥ (since α^2 = algebraMap K L a ∈ K)
          have hK1_bot : K₁ = ⊥ := by
            rw [eq_bot_iff]
            intro x hx
            have hsub : K₁ ≤ (⊥ : IntermediateField K L) := by
              rw [IntermediateField.adjoin_le_iff]
              intro y hy
              rw [Set.mem_singleton_iff] at hy
              rw [hy, show α ^ 2 = algebraMap K L a from by simpa using hα_pow]
              exact IntermediateField.algebraMap_mem ⊥ a
            exact hsub hx
          have hu_mem : (u : L) ∈ (⊥ : IntermediateField K L) := by
            rw [← hK1_bot]; exact u.2
          obtain ⟨u₀, hu₀⟩ := IntermediateField.mem_bot.mp hu_mem
          apply h4 u₀
          apply (algebraMap K L).injective
          have hα2_eq : α ^ 2 = algebraMap K L a := by simpa using hα_pow
          rw [map_mul, map_neg, map_ofNat, map_pow, hu₀, ← hα2_eq]
          linear_combination -4 * (u : L) ^ 2 * huv0 + α ^ 2 * (2 * (u : L) * (v : L) + 1) * huv1
        | succ e'' =>
          -- e = e'' + 2 ≥ 2
          -- Compute Algebra.norm K α = -a via PowerBasis
          have hmin_α : minpoly K α = f_e := by
            refine eq_of_monic_of_associated (minpoly.monic (AdjoinRoot.isIntegral_root ih.ne_zero))
              hfe_mon ?_
            have hdvd : minpoly K α ∣ f_e := minpoly.dvd K α (by
              simp only [f_e, map_sub, map_pow, aeval_X, aeval_C, hα_pow, sub_self])
            exact associated_of_dvd_of_natDegree_le hdvd hfe_mon.ne_zero (by
              have h1 := (AdjoinRoot.powerBasis ih.ne_zero).natDegree_minpoly
              have h2 := AdjoinRoot.powerBasis_dim ih.ne_zero
              have hgen : (AdjoinRoot.powerBasis ih.ne_zero).gen = α := rfl
              rw [hgen, h2] at h1
              exact le_of_eq h1.symm)
          have hnorm_α : Algebra.norm K α = -a := by
            have hpb := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis ih.ne_zero)
            have hgen : (AdjoinRoot.powerBasis ih.ne_zero).gen = α := rfl
            rw [hgen, AdjoinRoot.powerBasis_dim ih.ne_zero, hmin_α, hfe_deg] at hpb
            have heven : Even (2 ^ (e'' + 2)) :=
              even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
            rw [heven.neg_one_pow, one_mul] at hpb
            have hcoeff0 : f_e.coeff 0 = -a := by
              have hne0 : (0 : ℕ) ≠ 2 ^ (e'' + 2) := (pow_pos (by decide : 0 < 2) _).ne
              simp [f_e, coeff_X_pow, hne0]
            rw [hcoeff0] at hpb
            exact hpb
          set c : K := Algebra.norm K β
          have hc_sq : c ^ 2 = -a := by
            rw [← map_pow, hβ, hnorm_α]
          have hc_ne : c ≠ 0 := by
            intro hc0; rw [hc0, zero_pow (by decide)] at hc_sq
            exact ha0 (by linear_combination hc_sq)
          -- Construct i = (α^2)^(2^e'') / c in K₁ with i^2 = -1
          set i_el : L := (α ^ 2) ^ (2 ^ e'') / algebraMap K L c
          have hi_mem : i_el ∈ K₁ := by
            refine div_mem (pow_mem (IntermediateField.subset_adjoin K ({α ^ 2} : Set L) rfl) _)
              (IntermediateField.algebraMap_mem K₁ c)
          have hi_sq : i_el ^ 2 = -1 := by
            have hcL_ne : algebraMap K L c ≠ 0 :=
              (map_ne_zero (algebraMap K L)).mpr hc_ne
            dsimp [i_el]
            rw [div_pow, ← pow_mul, ← pow_mul, ← map_pow, hc_sq, map_neg]
            have hexp : 2 * (2 ^ e'' * 2) = 2 ^ (e'' + 2) := by
              rw [pow_add, pow_two]; ring
            rw [hexp, hα_pow]
            have haL_ne : algebraMap K L a ≠ 0 :=
              (map_ne_zero (algebraMap K L)).mpr ha0
            rw [div_eq_iff (neg_ne_zero.mpr haL_ne)]
            ring
          have hv_ne : (v : L) ≠ 0 := by
            intro hv0; rw [hv0, mul_zero] at huv1; exact zero_ne_one huv1
          have hsq_eq : (i_el * (u : L) / (v : L)) ^ 2 = α ^ 2 := by
            have hv2 : (v : L) ^ 2 ≠ 0 := pow_ne_zero 2 hv_ne
            rw [div_pow, mul_pow, hi_sq, div_eq_iff hv2]
            linear_combination -huv0
          have hfac : (α - i_el * (u : L) / (v : L)) * (α + i_el * (u : L) / (v : L)) = 0 := by
            linear_combination -hsq_eq
          have hw_mem : i_el * (u : L) / (v : L) ∈ K₁ :=
            div_mem (mul_mem hi_mem u.2) v.2
          rcases mul_eq_zero.mp hfac with hsub | hadd
          · apply hα_not_mem
            have : α = i_el * (u : L) / (v : L) := sub_eq_zero.mp hsub
            rw [this]; exact hw_mem
          · apply hα_not_mem
            have : α = -(i_el * (u : L) / (v : L)) := eq_neg_of_add_eq_zero_left hadd
            rw [this]; exact neg_mem hw_mem
    -- Step 2: Deduce Irreducible (X^(2^(e+1)) - C a) from hno_sq
    set f_next : K[X] := X ^ (2 ^ (e + 1)) - C a
    have hnot_unit : ¬ IsUnit f_next := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, degree_X_pow_sub_C (by positivity),
        Nat.cast_eq_zero]
      positivity
    have hfnext_ne : f_next ≠ 0 := X_pow_sub_C_ne_zero (by positivity) a
    obtain ⟨g, hg, hgdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hfnext_ne
    suffices g.natDegree = 2 ^ (e + 1) from
      (associated_of_dvd_of_natDegree_le hgdvd hfnext_ne
        (this.trans natDegree_X_pow_sub_C.symm).ge).irreducible hg
    have : Fact (Irreducible g) := ⟨hg⟩
    set E := AdjoinRoot g
    set θ : E := AdjoinRoot.root g
    have hθ_pow : θ ^ (2 ^ (e + 1)) = algebraMap K E a := by
      have h0 : aeval θ f_next = 0 := by
        have hroot : eval₂ (algebraMap K E) θ g = 0 := by
          rw [AdjoinRoot.algebraMap_eq]; exact AdjoinRoot.eval₂_root g
        have h1 := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap K E) θ hgdvd hroot
        simpa [aeval_def] using h1
      simp only [f_next, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h0
      exact h0
    have hθ2_root : aeval (θ ^ 2) f_e = 0 := by
      simp only [f_e, map_sub, map_pow, aeval_X, aeval_C, ← pow_mul, ← pow_succ']
      rw [hθ_pow, sub_self]
    have hθ2_min : minpoly K (θ ^ 2) = f_e := by
      refine eq_of_monic_of_associated
        (minpoly.monic ⟨f_e, hfe_mon, by simpa [aeval_def] using hθ2_root⟩) hfe_mon ?_
      have hdvd : minpoly K (θ ^ 2) ∣ f_e := minpoly.dvd K (θ ^ 2) hθ2_root
      have hmin_irred : Irreducible (minpoly K (θ ^ 2)) :=
        minpoly.irreducible ⟨f_e, hfe_mon, by simpa [aeval_def] using hθ2_root⟩
      rcases ih.dvd_iff.mp hdvd with hu | hassoc
      · exact absurd hu hmin_irred.not_isUnit
      · exact hassoc.symm
    -- Embed L -> E sending α ↦ θ^2
    let emb : L →ₐ[K] E := AdjoinRoot.liftAlgHom f_e (Algebra.ofId K E) (θ ^ 2) (by
      simpa [aeval_def] using hθ2_root)
    have hemb_α : emb α = θ ^ 2 := AdjoinRoot.liftAlgHom_root _ _ _ _
    set K₁ := IntermediateField.adjoin K ({θ ^ 2} : Set E)
    have hθ_not_mem : θ ∉ K₁ := by
      intro hmem
      have hle : K₁ ≤ emb.fieldRange := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        exact ⟨α, by change emb α = y; rw [hemb_α, hy]⟩
      obtain ⟨β, hβ⟩ := hle hmem
      apply hno_sq β
      apply emb.injective
      change emb (β ^ 2) = emb α
      rw [map_pow, hemb_α]
      exact congr_arg (· ^ 2) hβ
    have hfinK1 : Module.finrank K K₁ = 2 ^ e := by
      rw [IntermediateField.adjoin.finrank ⟨f_e, hfe_mon, by simpa [aeval_def] using hθ2_root⟩,
        hθ2_min, hfe_deg]
    have : Module.Finite K E := (AdjoinRoot.powerBasis hg.ne_zero).finite
    have : Module.Finite K₁ E := Module.Finite.of_restrictScalars_finite K K₁ E
    have hfin_ge2 : 2 ≤ Module.finrank K₁ E := by
      have hpos : 0 < Module.finrank K₁ E := Module.finrank_pos
      by_contra hlt
      push Not at hlt
      have h1 : Module.finrank K₁ E = 1 := by omega
      have hfinE : Module.finrank K E = Module.finrank K K₁ := by
        rw [← Module.finrank_mul_finrank K K₁ E, h1, mul_one]
      have htop : K₁.toSubmodule = ⊤ :=
        Submodule.eq_top_of_finrank_eq hfinE.symm
      exact hθ_not_mem (by change θ ∈ K₁.toSubmodule; rw [htop]; trivial)
    have hfinE : Module.finrank K E = g.natDegree := by
      rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim hg.ne_zero]
    have hge : 2 ^ (e + 1) ≤ g.natDegree := by
      rw [← hfinE, ← Module.finrank_mul_finrank K K₁ E, hfinK1, pow_succ]
      exact Nat.mul_le_mul_left (2 ^ e) hfin_ge2
    have hle : g.natDegree ≤ 2 ^ (e + 1) := by
      calc g.natDegree ≤ f_next.natDegree := natDegree_le_of_dvd hgdvd hfnext_ne
        _ = 2 ^ (e + 1) := natDegree_X_pow_sub_C
    omega

/-- In R, x^k = y^k with k > 0 implies x = y or x = -y. -/
lemma eq_or_eq_neg_of_pow_eq_real {x y : ℝ} {k : ℕ} (hk : 0 < k) (h : x ^ k = y ^ k) :
    x = y ∨ x = -y := by
  have habs : |x| ^ k = |y| ^ k := by
    rw [← abs_pow, ← abs_pow, h]
  have heq : |x| = |y| := (pow_left_inj₀ (abs_nonneg x) (abs_nonneg y) hk.ne').mp habs
  exact abs_eq_abs.mp heq

/-- Unified binomial irreducibility over K for n = 2^e * m with Odd m. -/
lemma irreducible_X_pow_sub_C_of_two_pow_mul_odd {a : K} (ha : a ≠ 0) {e m : ℕ}
    (hm : Odd m) (h2e : Irreducible (X ^ (2 ^ e) - C a))
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m → ∀ z : K, z ^ p ≠ a ∧ z ^ p ≠ -a) :
    Irreducible (X ^ (2 ^ e * m) - C a) := by
  have hm_pos : 0 < m := by rcases hm with ⟨k, rfl⟩; omega
  set n := 2 ^ e * m
  have hn_pos : 0 < n := by positivity
  have hnot_unit : ¬ IsUnit (X ^ n - C a) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_X_pow_sub_C hn_pos, Nat.cast_eq_zero]
    exact hn_pos.ne'
  have hfn_ne : (X ^ n - C a : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hn_pos a
  obtain ⟨g, hg, hgdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hfn_ne
  suffices g.natDegree = n from
    (associated_of_dvd_of_natDegree_le hgdvd hfn_ne
      (this.trans natDegree_X_pow_sub_C.symm).ge).irreducible hg
  have : Fact (Irreducible g) := ⟨hg⟩
  set L := AdjoinRoot g
  set α : L := AdjoinRoot.root g
  have hα_pow : α ^ n = algebraMap K L a := by
    have hroot : eval₂ (algebraMap K L) α g = 0 := by
      rw [AdjoinRoot.algebraMap_eq]; exact AdjoinRoot.eval₂_root g
    have h0 := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap K L) α hgdvd hroot
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0
    exact h0
  have hfinL : Module.finrank K L = g.natDegree := by
    rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim hg.ne_zero]
  -- Step 1: 2^e ∣ g.natDegree via β = α^m
  have h2e_dvd : 2 ^ e ∣ g.natDegree := by
    set β : L := α ^ m
    have hβ_pow : β ^ (2 ^ e) = algebraMap K L a := by
      dsimp [β]
      rw [← pow_mul, mul_comm m (2 ^ e)]
      exact hα_pow
    have hfe_mon : (X ^ (2 ^ e) - C a : K[X]).Monic := monic_X_pow_sub_C a (by positivity)
    have hβ_root : aeval β (X ^ (2 ^ e) - C a) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C, hβ_pow, sub_self]
    have hβ_int : IsIntegral K β := ⟨X ^ (2 ^ e) - C a, hfe_mon, by simpa [aeval_def] using hβ_root⟩
    have hmin_β : minpoly K β = X ^ (2 ^ e) - C a := by
      have hdvd := minpoly.dvd K β hβ_root
      rcases h2e.dvd_iff.mp hdvd with hu | hassoc
      · exact absurd hu (minpoly.irreducible hβ_int).not_isUnit
      · exact eq_of_monic_of_associated (minpoly.monic hβ_int) hfe_mon hassoc.symm
    have hfin_adjoin : Module.finrank K (IntermediateField.adjoin K ({β} : Set L)) = 2 ^ e := by
      rw [IntermediateField.adjoin.finrank hβ_int, hmin_β, natDegree_X_pow_sub_C]
    rw [← hfinL, ← Module.finrank_mul_finrank K (IntermediateField.adjoin K ({β} : Set L)) L,
      hfin_adjoin]
    exact dvd_mul_right _ _
  rcases h2e_dvd with ⟨t, ht⟩
  have hdeg_le : g.natDegree ≤ n := by
    calc g.natDegree ≤ (X ^ n - C a : K[X]).natDegree := natDegree_le_of_dvd hgdvd hfn_ne
      _ = n := natDegree_X_pow_sub_C
  have hdeg_pos : 0 < g.natDegree :=
    natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hg)
  have ht_pos : 0 < t := by
    by_contra h0; push Not at h0
    have : t = 0 := by omega
    rw [this, mul_zero] at ht; omega
  have ht_le : t ≤ m := by
    have : 2 ^ e * t ≤ 2 ^ e * m := by rw [← ht]; exact hdeg_le
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  by_contra hne
  have ht_lt : t < m := by
    have : t ≠ m := fun h => hne (by rw [ht, h])
    omega
  -- Step 2: Norm equation c^n = a^(g.natDegree)
  set c : K := Algebra.norm K α
  have hnorm_eq : c ^ n = a ^ g.natDegree := by
    rw [← map_pow, hα_pow, Algebra.norm_algebraMap, hfinL]
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow hn_pos.ne'] at hnorm_eq
    exact pow_ne_zero g.natDegree ha hnorm_eq.symm
  set g₀ := Nat.gcd m t
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left t hm_pos
  set q := m / g₀
  set s := t / g₀
  have hq_mul : q * g₀ = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m t)
  have hs_mul : s * g₀ = t := Nat.div_mul_cancel (Nat.gcd_dvd_right m t)
  have hq_ge2 : 2 ≤ q := by
    have hlt_g0 : g₀ < m := lt_of_le_of_lt (Nat.le_of_dvd ht_pos (Nat.gcd_dvd_right m t)) ht_lt
    have h1 : 1 * g₀ < q * g₀ := by rw [one_mul, hq_mul]; exact hlt_g0
    have hq1 : 1 < q := Nat.lt_of_mul_lt_mul_right h1
    omega
  have hcop : Nat.Coprime q s := Nat.coprime_div_gcd_div_gcd hg₀_pos
  have hpow_g0 : (c ^ q) ^ (2 ^ e * g₀) = (a ^ s) ^ (2 ^ e * g₀) := by
    rw [← pow_mul, ← pow_mul]
    have h1 : q * (2 ^ e * g₀) = n := by dsimp [n]; rw [← hq_mul]; ring
    have h2 : s * (2 ^ e * g₀) = g.natDegree := by rw [ht, ← hs_mul]; ring
    rw [h1, h2, hnorm_eq]
  have hcq_pm : c ^ q = a ^ s ∨ c ^ q = -(a ^ s) := by
    have hreal : (toReal (c ^ q)) ^ (2 ^ e * g₀) = (toReal (a ^ s)) ^ (2 ^ e * g₀) := by
      rw [← toReal.map_pow, ← toReal.map_pow, hpow_g0]
    rcases eq_or_eq_neg_of_pow_eq_real (by positivity) hreal with h1 | h2
    · left; exact toReal.injective h1
    · right; exact toReal.injective (by rw [map_neg]; exact h2)
  -- Step 3: Bezout in Kˣ gives w^q = ± a
  set cu : Kˣ := Units.mk0 c hc_ne
  set au : Kˣ := Units.mk0 a ha
  have hbez : (q : ℤ) * Nat.gcdA q s + (s : ℤ) * Nat.gcdB q s = 1 := by
    have h := Nat.gcd_eq_gcd_ab q s
    rw [hcop.gcd_eq_one] at h
    exact h.symm
  set u : ℤ := Nat.gcdA q s
  set v : ℤ := Nat.gcdB q s
  set wu : Kˣ := cu ^ v * au ^ u
  have hwu_pow : (wu : K) ^ q = a ∨ (wu : K) ^ q = -a := by
    have h1 : cu ^ q = au ^ s ∨ cu ^ q = (-1 : Kˣ) * au ^ s := by
      rcases hcq_pm with h | h
      · left; apply Units.ext; simpa [cu, au] using h
      · right; apply Units.ext; simpa [cu, au] using h
    have hcalc : wu ^ q = (cu ^ q) ^ v * au ^ ((q : ℤ) * u) := by
      dsimp [wu]
      rw [mul_pow, ← zpow_natCast (cu ^ v) q, ← zpow_natCast (au ^ u) q,
        ← zpow_mul, ← zpow_mul, mul_comm v (q : ℤ), zpow_mul, zpow_natCast, mul_comm u (q : ℤ)]
    rcases h1 with h1 | h1
    · left
      have h2 : wu ^ q = au := by
        rw [hcalc, h1, ← zpow_natCast au s, ← zpow_mul, ← zpow_add, add_comm, hbez, zpow_one]
      have := congr_arg (Units.val : Kˣ → K) h2
      simpa [au] using this
    · have h2 : wu ^ q = (-1 : Kˣ) ^ v * au := by
        rw [hcalc, h1, mul_zpow, ← zpow_natCast au s, ← zpow_mul, mul_assoc, ← zpow_add,
          add_comm ((s : ℤ) * v), hbez, zpow_one]
      have hpm : (-1 : Kˣ) ^ v = 1 ∨ (-1 : Kˣ) ^ v = -1 := by
        rcases Int.even_or_odd v with hv | hv
        · left; exact hv.neg_one_zpow
        · right; exact hv.neg_one_zpow
      rcases hpm with hp | hm1
      · left
        rw [hp, one_mul] at h2
        have := congr_arg (Units.val : Kˣ → K) h2
        simpa [au] using this
      · right
        rw [hm1] at h2
        have := congr_arg (Units.val : Kˣ → K) h2
        simpa [au] using this
  -- Step 4: Pick an odd prime p ∣ q ∣ m
  set p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_q : p ∣ q := Nat.minFac_dvd q
  have hq_dvd_m : q ∣ m := ⟨g₀, hq_mul.symm⟩
  have hp_dvd_m : p ∣ m := dvd_trans hp_dvd_q hq_dvd_m
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd_m
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hp_dvd_m)
  rcases hp_dvd_q with ⟨r, hr⟩
  have hz : ((wu : K) ^ r) ^ p = a ∨ ((wu : K) ^ r) ^ p = -a := by
    rw [← pow_mul, mul_comm r p, ← hr]
    exact hwu_pow
  have hcontra := hodd p hp hp_ne2 hp_dvd_m ((wu : K) ^ r)
  rcases hz with h | h
  · exact hcontra.1 h
  · exact hcontra.2 h

/-- Every positive natural number factors as 2^e * m with Odd m. -/
lemma exists_two_pow_mul_odd {n : ℕ} (hn : 0 < n) : ∃ e m : ℕ, Odd m ∧ n = 2 ^ e * m := by
  refine ⟨n.factorization 2, n / 2 ^ (n.factorization 2), ?_, ?_⟩
  · have hndvd : ¬ 2 ∣ n / 2 ^ (n.factorization 2) := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    exact Nat.odd_iff.mpr (by omega)
  · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)).symm

/-- Corollary 1: X^m - C (phi^4) is irreducible over K for every odd m. -/
lemma irreducible_X_pow_sub_phi4 {m : ℕ} (hm : Odd m) :
    Irreducible (X ^ m - C (phi ^ 4)) := by
  have h := irreducible_X_pow_sub_C_of_two_pow_mul_odd (a := phi ^ 4)
    (pow_ne_zero 4 phi_ne_zero) (e := 0) (m := m) hm
    (by rw [pow_zero, pow_one]; exact Polynomial.irreducible_X_sub_C (phi ^ 4))
    (fun p hp hp2 _ z => pow_ne_phi_pow_of_odd_prime hp hp2 (Or.inr (Or.inr rfl)) z)
  rw [pow_zero, one_mul] at h
  exact h

/-- Corollary 2: X^k - C (phi^2) is irreducible over K for every odd k. -/
lemma irreducible_X_pow_sub_phi2_of_odd {k : ℕ} (hk : Odd k) :
    Irreducible (X ^ k - C (phi ^ 2)) := by
  have h := irreducible_X_pow_sub_C_of_two_pow_mul_odd (a := phi ^ 2)
    (pow_ne_zero 2 phi_ne_zero) (e := 0) (m := k) hk
    (by rw [pow_zero, pow_one]; exact Polynomial.irreducible_X_sub_C (phi ^ 2))
    (fun p hp hp2 _ z => pow_ne_phi_pow_of_odd_prime hp hp2 (Or.inr (Or.inl rfl)) z)
  rw [pow_zero, one_mul] at h
  exact h

/-- Corollary 3: X^k - C (-(phi^2)) is irreducible over K for every k > 0. -/
lemma irreducible_X_pow_sub_neg_phi2 {k : ℕ} (hk : 0 < k) :
    Irreducible (X ^ k - C (-(phi ^ 2))) := by
  rcases exists_two_pow_mul_odd hk with ⟨e, m, hm, rfl⟩
  exact irreducible_X_pow_sub_C_of_two_pow_mul_odd (a := -(phi ^ 2))
    (neg_ne_zero.mpr (pow_ne_zero 2 phi_ne_zero)) hm
    (irreducible_X_pow_two_pow_sub_C sq_ne_neg_phi_sq neg_four_pow_four_ne_neg_phi_sq e)
    (fun p hp hp2 _ z => by
      have h := pow_ne_phi_pow_of_odd_prime hp hp2 (Or.inr (Or.inl rfl)) z
      exact ⟨h.2, by rw [neg_neg]; exact h.1⟩)

/-- Corollary 4: X^r - C phi and X^r - C (-phi) are irreducible over K for every r > 0. -/
lemma irreducible_X_pow_sub_phi {r : ℕ} (hr : 0 < r) :
    Irreducible (X ^ r - C phi) := by
  rcases exists_two_pow_mul_odd hr with ⟨e, m, hm, rfl⟩
  exact irreducible_X_pow_sub_C_of_two_pow_mul_odd (a := phi) phi_ne_zero hm
    (irreducible_X_pow_two_pow_sub_C (fun z => (sq_ne_pm_phi z).1)
      (fun z => (neg_four_pow_four_ne_pm_phi z).1) e)
    (fun p hp hp2 _ z => by
      simpa only [pow_one] using pow_ne_phi_pow_of_odd_prime hp hp2 (Or.inl rfl) z)

lemma irreducible_X_pow_sub_neg_phi {r : ℕ} (hr : 0 < r) :
    Irreducible (X ^ r - C (-phi)) := by
  rcases exists_two_pow_mul_odd hr with ⟨e, m, hm, rfl⟩
  exact irreducible_X_pow_sub_C_of_two_pow_mul_odd (a := -phi) (neg_ne_zero.mpr phi_ne_zero) hm
    (irreducible_X_pow_two_pow_sub_C (fun z => (sq_ne_pm_phi z).2)
      (fun z => (neg_four_pow_four_ne_pm_phi z).2) e)
    (fun p hp hp2 _ z => by
      have h := pow_ne_phi_pow_of_odd_prime hp hp2 (Or.inl rfl) z
      rw [pow_one] at h
      exact ⟨h.2, by rw [neg_neg]; exact h.1⟩)

/-! ### Section 3: Mobius transfer and irreducibility of P_n, W1_k, W2_k -/

/-- Affine change of variables X ↦ u * X + v as a ring automorphism of K[X]. -/
noncomputable def affineEquiv (u v : K) (hu : u ≠ 0) : K[X] ≃+* K[X] where
  toFun p := p.comp (C u * X + C v)
  invFun p := p.comp (C u⁻¹ * X + C (-u⁻¹ * v))
  left_inv p := by
    dsimp only
    rw [comp_assoc]
    have h : (C u * X + C v).comp (C u⁻¹ * X + C (-u⁻¹ * v)) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      calc C u * (C u⁻¹ * X + C (-u⁻¹ * v)) + C v
          = C (u * u⁻¹) * X + C (u * (-u⁻¹ * v) + v) := by
            simp only [map_mul, map_add, map_neg]; ring
        _ = C 1 * X + C 0 := by
            rw [mul_inv_cancel₀ hu, show u * (-u⁻¹ * v) + v = -(u * u⁻¹) * v + v by ring,
              mul_inv_cancel₀ hu]; ring_nf
        _ = X := by simp
    rw [h, comp_X]
  right_inv p := by
    dsimp only
    rw [comp_assoc]
    have h : (C u⁻¹ * X + C (-u⁻¹ * v)).comp (C u * X + C v) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      calc C u⁻¹ * (C u * X + C v) + C (-u⁻¹ * v)
          = C (u⁻¹ * u) * X + C (u⁻¹ * v + -u⁻¹ * v) := by
            simp only [map_mul, map_add, map_neg]; ring
        _ = C 1 * X + C 0 := by rw [inv_mul_cancel₀ hu]; ring_nf
        _ = X := by simp
    rw [h, comp_X]
  map_mul' p q := mul_comp p q _
  map_add' _ _ := add_comp

lemma irreducible_of_ringEquiv (e : K[X] ≃+* K[X]) {p : K[X]} (h : Irreducible (e p)) :
    Irreducible p := by
  constructor
  · intro hu
    exact h.not_isUnit (hu.map e.toRingHom)
  · intro a b hab
    have hm : e p = e a * e b := by rw [hab, map_mul]
    rcases h.isUnit_or_isUnit hm with hua | hub
    · left
      have := hua.map e.symm.toRingHom
      simpa using this
    · right
      have := hub.map e.symm.toRingHom
      simpa using this

lemma irreducible_of_reverse {p : K[X]} (hp0 : p.coeff 0 ≠ 0) (hrev : Irreducible p.reverse) :
    Irreducible p := by
  have hp_ne : p ≠ 0 := fun h => hp0 (by simp [h])
  have hnt : p.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hp0)
  have hdeg : p.reverse.natDegree = p.natDegree := by
    rw [Polynomial.reverse_natDegree, hnt, Nat.sub_zero]
  constructor
  · intro hu
    have hd0 : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hrev_ne : p.reverse ≠ 0 := mt Polynomial.reverse_eq_zero.mp hp_ne
    have hrev_deg0 : p.reverse.natDegree = 0 := by rw [hdeg, hd0]
    have hrev_eq : p.reverse = C (p.reverse.coeff 0) := eq_C_of_natDegree_eq_zero hrev_deg0
    have hrev_c0 : p.reverse.coeff 0 ≠ 0 := fun h => hrev_ne (by rw [hrev_eq, h, map_zero])
    exact hrev.not_isUnit (by rw [hrev_eq]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hrev_c0))
  · intro a b hab
    have hmul0 : a.coeff 0 * b.coeff 0 ≠ 0 := by
      rw [← mul_coeff_zero, ← hab]; exact hp0
    have ha0 : a.coeff 0 ≠ 0 := left_ne_zero_of_mul hmul0
    have hb0 : b.coeff 0 ≠ 0 := right_ne_zero_of_mul hmul0
    have hrev_eq : p.reverse = a.reverse * b.reverse := by
      rw [hab, Polynomial.reverse_mul_of_domain]
    rcases hrev.isUnit_or_isUnit hrev_eq with hua | hub
    · left
      have hd0 : a.reverse.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hua
      have hant : a.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr ha0)
      have hadeg : a.natDegree = 0 := by
        have := Polynomial.reverse_natDegree a
        rw [hant, Nat.sub_zero] at this
        omega
      have ha_eq : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero hadeg
      rw [ha_eq]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha0)
    · right
      have hd0 : b.reverse.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hub
      have hbnt : b.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hb0)
      have hbdeg : b.natDegree = 0 := by
        have := Polynomial.reverse_natDegree b
        rw [hbnt, Nat.sub_zero] at this
        omega
      have hb_eq : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero hbdeg
      rw [hb_eq]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb0)

lemma natDegree_X_add_C_pow_sub_C_mul_X_pow {c a : K} {m : ℕ} (ha1 : a ≠ 1) :
    ((X + C c) ^ m - C a * X ^ m).natDegree = m := by
  have hle : ((X + C c) ^ m - C a * X ^ m).natDegree ≤ m := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [natDegree_pow, natDegree_X_add_C, mul_one]
    · exact le_trans (natDegree_C_mul_le a (X ^ m)) (by rw [natDegree_X_pow])
  have hcoeff : ((X + C c) ^ m - C a * X ^ m).coeff m = 1 - a := by
    rw [coeff_sub, coeff_C_mul, coeff_X_pow_self, mul_one]
    have hmon : ((X + C c) ^ m).Monic := (monic_X_add_C c).pow m
    have hdeg : ((X + C c) ^ m).natDegree = m := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
    have hlc : ((X + C c) ^ m).coeff m = 1 := by
      have h := hmon.leadingCoeff
      rwa [leadingCoeff, hdeg] at h
    rw [hlc]
  have hge : m ≤ ((X + C c) ^ m - C a * X ^ m).natDegree :=
    le_natDegree_of_ne_zero (by rw [hcoeff]; exact sub_ne_zero.mpr ha1.symm)
  omega

/-- If two polynomials in K[X] agree at every nonzero element of K, they are equal. -/
lemma poly_eq_of_eval_ne_zero {p q : K[X]} (h : ∀ y : K, y ≠ 0 → p.eval y = q.eval y) :
    p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset K := (Finset.range ((p - q).natDegree + 1)).image (fun i : ℕ => ((i + 1 : ℕ) : K))
  have hcard : S.card = (p - q).natDegree + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro i j hij
      have h1 : ((i + 1 : ℕ) : K) = ((j + 1 : ℕ) : K) := hij
      have h2 : i + 1 = j + 1 := Nat.cast_injective h1
      omega
  have hroots : ∀ y ∈ S, y ∈ (p - q).roots := by
    intro y hy
    rw [mem_roots hsub, IsRoot, eval_sub, sub_eq_zero]
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact h _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))
  have hle : S.card ≤ (p - q).roots.card := by
    have hsub_ms : S.val ≤ (p - q).roots :=
      (Multiset.le_iff_subset S.nodup).mpr (fun y hy => hroots y hy)
    exact Multiset.card_le_card hsub_ms
  have hbound : (p - q).roots.card ≤ (p - q).natDegree := card_roots' (p - q)
  omega

/-- Key Mobius transfer: (X + C phi)^m - C a * (X + C psi)^m has degree m and is irreducible
    whenever X^m - C a is irreducible (for a ≠ 0, a ≠ 1, m > 0). -/
lemma natDegree_binomial_phi_psi {a : K} {m : ℕ} (ha1 : a ≠ 1) :
    ((X + C phi) ^ m - C a * (X + C psi) ^ m).natDegree = m := by
  set F : K[X] := (X + C phi) ^ m - C a * (X + C psi) ^ m
  have hcomp : F.comp (X - C psi) = (X + C s5) ^ m - C a * X ^ m := by
    simp only [F, sub_comp, mul_comp, pow_comp, add_comp, X_comp, C_comp]
    have h1 : X - C psi + C phi = X + C s5 := by
      rw [← phi_sub_psi, map_sub]; ring
    have h2 : X - C psi + C psi = X := by ring
    rw [h1, h2]
  have hdeg_comp : (F.comp (X - C psi)).natDegree = F.natDegree := by
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  rw [← hdeg_comp, hcomp]
  exact natDegree_X_add_C_pow_sub_C_mul_X_pow ha1

lemma irreducible_binomial_phi_psi {a : K} {m : ℕ} (hm : 0 < m) (ha1 : a ≠ 1)
    (hirr : Irreducible (X ^ m - C a)) :
    Irreducible ((X + C phi) ^ m - C a * (X + C psi) ^ m) := by
  set F : K[X] := (X + C phi) ^ m - C a * (X + C psi) ^ m
  set F₁ : K[X] := (X + C s5) ^ m - C a * X ^ m
  have hF1 : affineEquiv 1 (-psi) one_ne_zero F = F₁ := by
    dsimp [affineEquiv, F, F₁]
    simp only [map_one, one_mul, map_neg, ← sub_eq_add_neg, sub_comp, mul_comp, pow_comp,
      add_comp, X_comp, C_comp]
    have h1 : X - C psi + C phi = X + C s5 := by
      rw [← phi_sub_psi, map_sub]; ring
    have h2 : X - C psi + C psi = X := by ring
    rw [h1, h2]
  have hF1_deg : F₁.natDegree = m := natDegree_X_add_C_pow_sub_C_mul_X_pow ha1
  have hF1_c0 : F₁.coeff 0 ≠ 0 := by
    have hc : F₁.coeff 0 = s5 ^ m := by
      rw [show F₁.coeff 0 = F₁.eval 0 from coeff_zero_eq_eval_zero F₁]
      simp [F₁, zero_pow hm.ne']
    rw [hc]
    exact pow_ne_zero m s5_ne_zero
  -- Step 2: F₁.reverse = (C s5 * X + 1)^m - C a
  set G : K[X] := (C s5 * X + 1) ^ m - C a
  have hrev_eq : F₁.reverse = G := by
    apply poly_eq_of_eval_ne_zero
    intro y hy
    have hx_ne : y⁻¹ ≠ 0 := inv_ne_zero hy
    let : Invertible y⁻¹ := invertibleOfNonzero hx_ne
    have hinv_eq : ⅟(y⁻¹) = y := by
      rw [invOf_eq_inv, inv_inv]
    have hev := Polynomial.eval₂_reverse_mul_pow (RingHom.id K) y⁻¹ F₁
    change F₁.reverse.eval (⅟(y⁻¹)) * (y⁻¹) ^ F₁.natDegree = F₁.eval y⁻¹ at hev
    rw [hinv_eq, hF1_deg] at hev
    apply mul_right_cancel₀ (pow_ne_zero m hx_ne)
    rw [hev]
    simp only [F₁, G, eval_sub, eval_pow, eval_add, eval_mul, eval_X, eval_C, eval_one]
    have h1 : (s5 * y + 1) ^ m * (y⁻¹) ^ m = (y⁻¹ + s5) ^ m := by
      rw [← mul_pow]
      congr 1
      field_simp [hy]
      ring
    linear_combination -h1
  -- Step 3: G under affineEquiv s5⁻¹ (-s5⁻¹) is X^m - C a
  have hG_eq : affineEquiv s5⁻¹ (-s5⁻¹) (inv_ne_zero s5_ne_zero) G = X ^ m - C a := by
    dsimp [affineEquiv, G]
    simp only [sub_comp, pow_comp, add_comp, mul_comp, C_comp, X_comp, one_comp]
    have hlin : C s5 * (C s5⁻¹ * X + C (-s5⁻¹)) + 1 = X := by
      calc C s5 * (C s5⁻¹ * X + C (-s5⁻¹)) + 1
          = C (s5 * s5⁻¹) * X + C (s5 * (-s5⁻¹) + 1) := by
            simp only [map_mul, map_add, map_neg, map_one]; ring
        _ = C 1 * X + C 0 := by
            rw [mul_inv_cancel₀ s5_ne_zero, show s5 * (-s5⁻¹) + 1 = -(s5 * s5⁻¹) + 1 by ring,
              mul_inv_cancel₀ s5_ne_zero]; ring_nf
        _ = X := by simp
    rw [hlin]
  have hG_irr : Irreducible G :=
    irreducible_of_ringEquiv (affineEquiv s5⁻¹ (-s5⁻¹) (inv_ne_zero s5_ne_zero)) (by rwa [hG_eq])
  have hF1_irr : Irreducible F₁ := irreducible_of_reverse hF1_c0 (by rwa [hrev_eq])
  exact irreducible_of_ringEquiv (affineEquiv 1 (-psi) one_ne_zero) (by rwa [hF1])

/-- Irreducibility descends from K[X] to Q[X]. -/
lemma irreducible_of_map_K {p : ℚ[X]} (hp : Irreducible (p.map (algebraMap ℚ K))) :
    Irreducible p := by
  have hinj : Function.Injective (algebraMap ℚ K) := (algebraMap ℚ K).injective
  constructor
  · intro hu
    exact hp.not_isUnit (hu.map (Polynomial.mapRingHom (algebraMap ℚ K)))
  · intro a b hab
    have hmap : p.map (algebraMap ℚ K) = a.map (algebraMap ℚ K) * b.map (algebraMap ℚ K) := by
      rw [hab, Polynomial.map_mul]
    rcases hp.isUnit_or_isUnit hmap with hua | hub
    · left
      have ha_ne : a ≠ 0 := by
        intro ha0; rw [ha0, Polynomial.map_zero] at hua; exact not_isUnit_zero hua
      have hadeg : a.natDegree = 0 := by
        have h1 := Polynomial.natDegree_eq_zero_of_isUnit hua
        rwa [Polynomial.natDegree_map_eq_of_injective hinj] at h1
      have ha_eq : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero hadeg
      have ha0 : a.coeff 0 ≠ 0 := fun h => ha_ne (by rw [ha_eq, h, map_zero])
      rw [ha_eq]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha0)
    · right
      have hb_ne : b ≠ 0 := by
        intro hb0; rw [hb0, Polynomial.map_zero] at hub; exact not_isUnit_zero hub
      have hbdeg : b.natDegree = 0 := by
        have h1 := Polynomial.natDegree_eq_zero_of_isUnit hub
        rwa [Polynomial.natDegree_map_eq_of_injective hinj] at h1
      have hb_eq : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero hbdeg
      have hb0 : b.coeff 0 ≠ 0 := fun h => hb_ne (by rw [hb_eq, h, map_zero])
      rw [hb_eq]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb0)

/-- Denominator polynomial D = 1 - X - X^2 in Q[X]. -/
noncomputable def D : ℚ[X] := 1 - X - X ^ 2

/-- Derivative numerator polynomials P_n in Q[X]. -/
noncomputable def P : ℕ → ℚ[X]
  | 0 => 1 - X
  | n + 1 =>
      C (((n + 1 : ℕ) : ℚ)⁻¹) *
        (D * (P n).derivative - C ((n + 1 : ℕ) : ℚ) * D.derivative * P n)

lemma map_D_eq : D.map (algebraMap ℚ K) = -((X + C phi) * (X + C psi)) := by
  simp only [D, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow]
  have h1 : C phi + C psi = (1 : K[X]) := by rw [← map_add, phi_add_psi, map_one]
  have h2 : C phi * C psi = (-1 : K[X]) := by rw [← map_mul, phi_mul_psi, map_neg, map_one]
  linear_combination X * h1 + h2

lemma map_D_deriv_eq : D.derivative.map (algebraMap ℚ K) = -((X + C phi) + (X + C psi)) := by
  have hD' : D.derivative = -1 - 2 * X := by
    simp only [D, derivative_sub, derivative_one, derivative_X, derivative_pow,
      Nat.cast_ofNat, map_ofNat, mul_one]
    ring
  rw [hD']
  simp only [Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_ofNat]
  have h1 : C phi + C psi = (1 : K[X]) := by rw [← map_add, phi_add_psi, map_one]
  linear_combination h1

/-- Exact closed form of P n in K[X]. -/
lemma map_P_eq (n : ℕ) :
    C (s5 * phi ^ 2) * (P n).map (algebraMap ℚ K) =
      (X + C phi) ^ (n + 1) - C (phi ^ 4) * (X + C psi) ^ (n + 1) := by
  induction n with
  | zero =>
    simp only [P, zero_add, pow_one, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
    have h1 : s5 * phi ^ 2 = -(1 - phi ^ 4) := by
      ext <;> simp [phi, s5, pow_succ] <;> norm_num
    have h2 : s5 * phi ^ 2 = phi - phi ^ 4 * psi := by
      ext <;> simp [phi, psi, s5, pow_succ] <;> norm_num
    have hC1 : C (s5 * phi ^ 2) = -(1 - C (phi ^ 4)) := by
      rw [h1, map_neg, map_sub, map_one]
    have hC2 : C (s5 * phi ^ 2) = C phi - C (phi ^ 4) * C psi := by
      rw [h2, map_sub, map_mul]
    calc C (s5 * phi ^ 2) * (1 - X)
        = C (s5 * phi ^ 2) - C (s5 * phi ^ 2) * X := by ring
      _ = (C phi - C (phi ^ 4) * C psi) - (-(1 - C (phi ^ 4))) * X := by rw [← hC2, ← hC1]
      _ = (X + C phi) - C (phi ^ 4) * (X + C psi) := by ring
  | succ n ih =>
    set α : K := s5 * phi ^ 2
    set c₁ : K := ((n + 1 : ℕ) : K)
    have hc1_ne : c₁ ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hC_ne : (C c₁ : K[X]) ≠ 0 := C_ne_zero.mpr hc1_ne
    apply mul_left_cancel₀ hC_ne
    have hstep : C c₁ * (C α * (P (n + 1)).map (algebraMap ℚ K)) =
        D.map (algebraMap ℚ K) * (C α * (P n).map (algebraMap ℚ K)).derivative -
          C c₁ * D.derivative.map (algebraMap ℚ K) * (C α * (P n).map (algebraMap ℚ K)) := by
      have hmap_rec : (P (n + 1)).map (algebraMap ℚ K) =
          C c₁⁻¹ * (D.map (algebraMap ℚ K) * ((P n).map (algebraMap ℚ K)).derivative -
            C c₁ * D.derivative.map (algebraMap ℚ K) * (P n).map (algebraMap ℚ K)) := by
        simp only [P, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C,
          Polynomial.map_natCast, map_inv₀, map_natCast, Polynomial.derivative_map, c₁]
      rw [hmap_rec, derivative_C_mul]
      have hinv : C c₁ * C c₁⁻¹ = (1 : K[X]) := by
        rw [← map_mul, mul_inv_cancel₀ hc1_ne, map_one]
      calc C c₁ * (C α * (C c₁⁻¹ * (D.map (algebraMap ℚ K) * ((P n).map (algebraMap ℚ K)).derivative -
            C c₁ * D.derivative.map (algebraMap ℚ K) * (P n).map (algebraMap ℚ K))))
          = (C c₁ * C c₁⁻¹) * (C α * (D.map (algebraMap ℚ K) * ((P n).map (algebraMap ℚ K)).derivative -
            C c₁ * D.derivative.map (algebraMap ℚ K) * (P n).map (algebraMap ℚ K))) := by ring
        _ = D.map (algebraMap ℚ K) * (C α * ((P n).map (algebraMap ℚ K)).derivative) -
            C c₁ * D.derivative.map (algebraMap ℚ K) * (C α * (P n).map (algebraMap ℚ K)) := by
          rw [hinv]; ring
    rw [hstep, ih, map_D_eq, map_D_deriv_eq]
    have hd1 : ((X + C phi) ^ (n + 1)).derivative = C c₁ * (X + C phi) ^ n := by
      simp [derivative_pow, derivative_X, derivative_C, c₁]
    have hd2 : ((X + C psi) ^ (n + 1)).derivative = C c₁ * (X + C psi) ^ n := by
      simp [derivative_pow, derivative_X, derivative_C, c₁]
    rw [derivative_sub, derivative_C_mul, hd1, hd2, pow_succ (X + C phi), pow_succ (X + C psi),
      pow_succ (X + C phi), pow_succ (X + C psi)]
    set U : K[X] := X + C phi
    set V : K[X] := X + C psi
    set A : K[X] := C (phi ^ 4)
    ring

lemma phi4_ne_one : phi ^ 4 ≠ 1 := by
  intro h
  have := congr_arg QuadraticAlgebra.im h
  simp [phi, pow_succ] at this
  norm_num at this

lemma phi2_ne_one : phi ^ 2 ≠ 1 := by
  intro h
  have := congr_arg QuadraticAlgebra.im h
  simp [phi, pow_succ] at this

lemma neg_phi2_ne_one : -(phi ^ 2) ≠ 1 := by
  intro h
  have := congr_arg QuadraticAlgebra.im h
  simp [phi, pow_succ] at this

lemma phi_ne_one : phi ≠ 1 := by
  intro h
  have := congr_arg QuadraticAlgebra.im h
  simp [phi] at this

lemma neg_phi_ne_one : -phi ≠ 1 := by
  intro h
  have := congr_arg QuadraticAlgebra.im h
  simp [phi] at this

lemma natDegree_P (n : ℕ) : (P n).natDegree = n + 1 := by
  have hsc : s5 * phi ^ 2 ≠ 0 := mul_ne_zero s5_ne_zero (pow_ne_zero 2 phi_ne_zero)
  have h1 := congr_arg Polynomial.natDegree (map_P_eq n)
  rw [natDegree_C_mul hsc, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
    natDegree_binomial_phi_psi phi4_ne_one] at h1
  exact h1

/-- Pull back a Galois-invariant polynomial in K[X] to Q[X]. -/
noncomputable def toRatPoly (Q : K[X]) : ℚ[X] :=
  ∑ i ∈ Q.support, C (Q.coeff i).re * X ^ i

lemma map_toRatPoly_of_conjHom_eq {Q : K[X]} (hQ : Q.map conjHom = Q) :
    (toRatPoly Q).map (algebraMap ℚ K) = Q := by
  have him : ∀ i, (Q.coeff i).im = 0 := by
    intro i
    have hi : conjHom (Q.coeff i) = Q.coeff i := by
      have := congr_arg (fun p => p.coeff i) hQ
      rwa [Polynomial.coeff_map] at this
    exact (conjHom_eq_self_iff _).mp hi
  apply Polynomial.ext
  intro i
  simp only [toRatPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hmem
  · ext <;> simp [him i]
  · rw [Polynomial.notMem_support_iff.mp hmem]

/-- The two factors W1_k and W2_k of P_{2k-1} in K[X] and Q[X]. -/
noncomputable def W1K (k : ℕ) : K[X] :=
  C s5⁻¹ * (C psi * (X + C phi) ^ k - C phi * (X + C psi) ^ k)

noncomputable def W2K (k : ℕ) : K[X] :=
  C psi * (X + C phi) ^ k + C phi * (X + C psi) ^ k

lemma conjHom_W1K (k : ℕ) : (W1K k).map conjHom = W1K k := by
  have hphi : conjHom phi = psi := psi_eq_star_phi.symm
  have hpsi : conjHom psi = phi := star_psi
  have hs5 : conjHom s5 = -s5 := star_s5
  simp only [W1K, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X, map_inv₀, hphi, hpsi, hs5, inv_neg, map_neg]
  ring

lemma conjHom_W2K (k : ℕ) : (W2K k).map conjHom = W2K k := by
  have hphi : conjHom phi = psi := psi_eq_star_phi.symm
  have hpsi : conjHom psi = phi := star_psi
  simp only [W2K, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, hphi, hpsi]
  ring

noncomputable def W1 (k : ℕ) : ℚ[X] := toRatPoly (W1K k)
noncomputable def W2 (k : ℕ) : ℚ[X] := toRatPoly (W2K k)

lemma map_W1 (k : ℕ) : (W1 k).map (algebraMap ℚ K) = W1K k :=
  map_toRatPoly_of_conjHom_eq (conjHom_W1K k)

lemma map_W2 (k : ℕ) : (W2 k).map (algebraMap ℚ K) = W2K k :=
  map_toRatPoly_of_conjHom_eq (conjHom_W2K k)

lemma scale_map_W1 (k : ℕ) :
    C (-s5 * phi) * (W1 k).map (algebraMap ℚ K) =
      (X + C phi) ^ k - C (-(phi ^ 2)) * (X + C psi) ^ k := by
  rw [map_W1]
  dsimp [W1K]
  have h1 : (-s5 * phi) * s5⁻¹ * psi = 1 := by
    calc (-s5 * phi) * s5⁻¹ * psi = -(s5 * s5⁻¹) * (phi * psi) := by ring
      _ = -(1) * (-1) := by rw [mul_inv_cancel₀ s5_ne_zero, phi_mul_psi]
      _ = 1 := by ring
  have h2 : (-s5 * phi) * s5⁻¹ * phi = -(phi ^ 2) := by
    calc (-s5 * phi) * s5⁻¹ * phi = -(s5 * s5⁻¹) * phi ^ 2 := by ring
      _ = -(phi ^ 2) := by rw [mul_inv_cancel₀ s5_ne_zero]; ring
  calc C (-s5 * phi) * (C s5⁻¹ * (C psi * (X + C phi) ^ k - C phi * (X + C psi) ^ k))
      = C ((-s5 * phi) * s5⁻¹ * psi) * (X + C phi) ^ k -
          C ((-s5 * phi) * s5⁻¹ * phi) * (X + C psi) ^ k := by
        simp only [map_mul]; ring
    _ = (X + C phi) ^ k - C (-(phi ^ 2)) * (X + C psi) ^ k := by
        rw [h1, h2, map_one, one_mul]

lemma scale_map_W2 (k : ℕ) :
    C (-phi) * (W2 k).map (algebraMap ℚ K) =
      (X + C phi) ^ k - C (phi ^ 2) * (X + C psi) ^ k := by
  rw [map_W2]
  dsimp [W2K]
  have h1 : (-phi) * psi = 1 := by linear_combination -phi_mul_psi
  calc C (-phi) * (C psi * (X + C phi) ^ k + C phi * (X + C psi) ^ k)
      = C ((-phi) * psi) * (X + C phi) ^ k - C (phi ^ 2) * (X + C psi) ^ k := by
        simp only [map_mul, map_neg, map_pow]; ring
    _ = (X + C phi) ^ k - C (phi ^ 2) * (X + C psi) ^ k := by
        rw [h1, map_one, one_mul]

lemma P_eq_W1_mul_W2 {n k : ℕ} (h : n + 1 = 2 * k) : P n = W1 k * W2 k := by
  apply Polynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  rw [Polynomial.map_mul]
  have hsc : (C (s5 * phi ^ 2) : K[X]) ≠ 0 :=
    C_ne_zero.mpr (mul_ne_zero s5_ne_zero (pow_ne_zero 2 phi_ne_zero))
  apply mul_left_cancel₀ hsc
  rw [map_P_eq n, h]
  have hprod : C (s5 * phi ^ 2) * ((W1 k).map (algebraMap ℚ K) * (W2 k).map (algebraMap ℚ K)) =
      (C (-s5 * phi) * (W1 k).map (algebraMap ℚ K)) * (C (-phi) * (W2 k).map (algebraMap ℚ K)) := by
    have : C (s5 * phi ^ 2) = C (-s5 * phi) * C (-phi) := by
      rw [← map_mul]; congr 1; ring
    rw [this]; ring
  rw [hprod, scale_map_W1, scale_map_W2]
  have hpow1 : (X + C phi) ^ (2 * k) = ((X + C phi) ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
  have hpow2 : (X + C psi) ^ (2 * k) = ((X + C psi) ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
  have hphi4 : C (phi ^ 4) = C (phi ^ 2) ^ 2 := by rw [← map_pow, ← pow_mul]
  rw [hpow1, hpow2, hphi4, map_neg]
  ring

lemma natDegree_W1 (k : ℕ) : (W1 k).natDegree = k := by
  have hsc : -s5 * phi ≠ 0 := mul_ne_zero (neg_ne_zero.mpr s5_ne_zero) phi_ne_zero
  have h1 := congr_arg Polynomial.natDegree (scale_map_W1 k)
  rw [natDegree_C_mul hsc, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
    natDegree_binomial_phi_psi neg_phi2_ne_one] at h1
  exact h1

lemma natDegree_W2 (k : ℕ) : (W2 k).natDegree = k := by
  have hsc : -phi ≠ 0 := neg_ne_zero.mpr phi_ne_zero
  have h1 := congr_arg Polynomial.natDegree (scale_map_W2 k)
  rw [natDegree_C_mul hsc, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
    natDegree_binomial_phi_psi phi2_ne_one] at h1
  exact h1

lemma irreducible_P_of_odd {n : ℕ} (hodd : Odd (n + 1)) : Irreducible (P n) := by
  apply irreducible_of_map_K
  have hpos : 0 < n + 1 := Nat.succ_pos n
  have hirr_bin : Irreducible ((X + C phi) ^ (n + 1) - C (phi ^ 4) * (X + C psi) ^ (n + 1)) :=
    irreducible_binomial_phi_psi hpos phi4_ne_one (irreducible_X_pow_sub_phi4 hodd)
  rw [← map_P_eq n] at hirr_bin
  have hu : IsUnit (C (s5 * phi ^ 2) : K[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero s5_ne_zero (pow_ne_zero 2 phi_ne_zero)))
  exact (associated_unit_mul_left _ _ hu).irreducible_iff.mp hirr_bin

lemma irreducible_W1 {k : ℕ} (hk : 0 < k) : Irreducible (W1 k) := by
  apply irreducible_of_map_K
  have hirr_bin : Irreducible ((X + C phi) ^ k - C (-(phi ^ 2)) * (X + C psi) ^ k) :=
    irreducible_binomial_phi_psi hk neg_phi2_ne_one (irreducible_X_pow_sub_neg_phi2 hk)
  rw [← scale_map_W1 k] at hirr_bin
  have hu : IsUnit (C (-s5 * phi) : K[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr s5_ne_zero) phi_ne_zero))
  exact (associated_unit_mul_left _ _ hu).irreducible_iff.mp hirr_bin

lemma irreducible_W2 {k : ℕ} (hk : 0 < k) : Irreducible (W2 k) := by
  rcases Nat.even_or_odd k with hev | hodd
  · -- k = r + r with r > 0: Galois conjugation swaps the two irreducible factors over K
    rcases hev with ⟨r, rfl⟩
    have hr : 0 < r := by omega
    set G₁ : K[X] := (X + C phi) ^ r - C phi * (X + C psi) ^ r
    set G₂ : K[X] := (X + C phi) ^ r - C (-phi) * (X + C psi) ^ r
    have hG1_irr : Irreducible G₁ :=
      irreducible_binomial_phi_psi hr phi_ne_one (irreducible_X_pow_sub_phi hr)
    have hG2_irr : Irreducible G₂ :=
      irreducible_binomial_phi_psi hr neg_phi_ne_one (irreducible_X_pow_sub_neg_phi hr)
    have hG1_deg : G₁.natDegree = r := natDegree_binomial_phi_psi phi_ne_one
    have hG2_deg : G₂.natDegree = r := natDegree_binomial_phi_psi neg_phi_ne_one
    have hfac : C (-phi) * (W2 (r + r)).map (algebraMap ℚ K) = G₁ * G₂ := by
      rw [scale_map_W2 (r + r)]
      dsimp [G₁, G₂]
      rw [pow_add, pow_add, map_neg, map_pow]
      ring
    have hswap : C phi * G₁.map conjHom = G₂ := by
      have hphi : conjHom phi = psi := psi_eq_star_phi.symm
      have hpsi : conjHom psi = phi := star_psi
      dsimp [G₁, G₂]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
        Polynomial.map_C, Polynomial.map_X, hphi, hpsi, map_neg]
      have hpm : C phi * C psi = (-1 : K[X]) := by rw [← map_mul, phi_mul_psi, map_neg, map_one]
      calc C phi * ((X + C psi) ^ r - C psi * (X + C phi) ^ r)
          = -(C phi * C psi) * (X + C phi) ^ r + C phi * (X + C psi) ^ r := by ring
        _ = (X + C phi) ^ r - -(C phi) * (X + C psi) ^ r := by rw [hpm]; ring
    have hnot_assoc : ¬ Associated G₁ G₂ := by
      rintro ⟨u, hu⟩
      have hu_eq : ∃ c : K, c ≠ 0 ∧ (u : K[X]) = C c := by
        obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
        exact ⟨c, isUnit_iff_ne_zero.mp hc.1, hc.2.symm⟩
      rcases hu_eq with ⟨c, _, huc⟩
      rw [huc] at hu
      have hev1 := congr_arg (Polynomial.eval (-psi)) hu
      simp only [G₁, G₂, eval_mul, eval_sub, eval_pow, eval_add, eval_X, eval_C] at hev1
      have hadd1 : -psi + phi = s5 := by rw [← phi_sub_psi]; ring
      have hadd2 : -psi + psi = 0 := by ring
      rw [hadd1, hadd2, zero_pow hr.ne', mul_zero, sub_zero, mul_zero, sub_zero] at hev1
      have hc1 : c = 1 := by
        have hs5r : s5 ^ r ≠ 0 := pow_ne_zero r s5_ne_zero
        exact mul_left_cancel₀ hs5r (by rw [mul_one]; exact hev1)
      rw [hc1, map_one, mul_one] at hu
      have hev2 := congr_arg (Polynomial.eval (-phi)) hu
      simp only [G₁, G₂, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C] at hev2
      have hadd3 : -phi + phi = 0 := by ring
      have hadd4 : -phi + psi = -s5 := by rw [← phi_sub_psi]; ring
      rw [hadd3, hadd4, zero_pow hr.ne', zero_sub, zero_sub] at hev2
      have h20 : (2 : K) * phi * (-s5) ^ r = 0 := by linear_combination -hev2
      have h2ne : (2 : K) ≠ 0 := by norm_num
      exact mul_ne_zero (mul_ne_zero h2ne phi_ne_zero)
        (pow_ne_zero r (neg_ne_zero.mpr s5_ne_zero)) h20
    have hW2_deg : (W2 (r + r)).natDegree = r + r := natDegree_W2 (r + r)
    have hW2_ne : W2 (r + r) ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hW2_deg; omega
    constructor
    · intro hu
      have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro p q hpq
      by_contra hneither
      push Not at hneither
      rcases hneither with ⟨hnp, hnq⟩
      have hp_ne : p ≠ 0 := fun h => hW2_ne (by rw [hpq, h, zero_mul])
      have hq_ne : q ≠ 0 := fun h => hW2_ne (by rw [hpq, h, mul_zero])
      have hp_pos : 0 < p.natDegree := by
        by_contra h0; push Not at h0
        have hd0 : p.natDegree = 0 := by omega
        have hp_eq : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd0
        have hc0 : p.coeff 0 ≠ 0 := fun h => hp_ne (by rw [hp_eq, h, map_zero])
        exact hnp (by rw [hp_eq]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      have hq_pos : 0 < q.natDegree := by
        by_contra h0; push Not at h0
        have hd0 : q.natDegree = 0 := by omega
        have hq_eq : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hd0
        have hc0 : q.coeff 0 ≠ 0 := fun h => hq_ne (by rw [hq_eq, h, map_zero])
        exact hnq (by rw [hq_eq]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      have hsum_deg : p.natDegree + q.natDegree = r + r := by
        rw [← natDegree_mul hp_ne hq_ne, ← hpq, hW2_deg]
      have hG1_dvd_prod : G₁ ∣ p.map (algebraMap ℚ K) * q.map (algebraMap ℚ K) := by
        have h1 : G₁ ∣ C (-phi) * (p.map (algebraMap ℚ K) * q.map (algebraMap ℚ K)) := by
          rw [← Polynomial.map_mul, ← hpq, hfac]
          exact dvd_mul_right G₁ G₂
        have hu : IsUnit (C (-phi) : K[X]) :=
          isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr phi_ne_zero))
        exact (hu.dvd_mul_left).mp h1
      have hG1_prime : Prime G₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hG1_irr
      have hG1_or : G₁ ∣ p.map (algebraMap ℚ K) ∨ G₁ ∣ q.map (algebraMap ℚ K) :=
        hG1_prime.dvd_or_dvd hG1_dvd_prod
      have hcontra : ∀ h : ℚ[X], h ≠ 0 → h.natDegree < r + r → G₁ ∣ h.map (algebraMap ℚ K) → False := by
        intro h hh_ne hh_lt hG1_dvd
        have hconj_fix : (h.map (algebraMap ℚ K)).map conjHom = h.map (algebraMap ℚ K) := by
          rw [Polynomial.map_map]
          congr 1
          apply RingHom.ext
          intro q
          exact conjHom_algebraMap q
        have hG1c_dvd : G₁.map conjHom ∣ h.map (algebraMap ℚ K) := by
          rcases hG1_dvd with ⟨t, ht⟩
          refine ⟨t.map conjHom, ?_⟩
          have := congr_arg (Polynomial.map conjHom) ht
          rw [hconj_fix, Polynomial.map_mul] at this
          exact this
        have hG2_dvd : G₂ ∣ h.map (algebraMap ℚ K) := by
          rw [← hswap]
          have hu : IsUnit (C phi : K[X]) :=
            isUnit_C.mpr (isUnit_iff_ne_zero.mpr phi_ne_zero)
          exact hu.mul_left_dvd.mpr hG1c_dvd
        have hcop : IsCoprime G₁ G₂ := by
          refine hG1_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
          rcases hG2_irr.dvd_iff.mp hdvd with hdu | hassoc
          · exact hG1_irr.not_isUnit hdu
          · exact hnot_assoc hassoc.symm
        have hmul_dvd : G₁ * G₂ ∣ h.map (algebraMap ℚ K) := hcop.mul_dvd hG1_dvd hG2_dvd
        have hmap_ne : h.map (algebraMap ℚ K) ≠ 0 := by
          rwa [Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective]
        have hdeg_le : (G₁ * G₂).natDegree ≤ (h.map (algebraMap ℚ K)).natDegree :=
          natDegree_le_of_dvd hmul_dvd hmap_ne
        rw [natDegree_mul hG1_irr.ne_zero hG2_irr.ne_zero, hG1_deg, hG2_deg,
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective] at hdeg_le
        omega
      rcases hG1_or with hdvd | hdvd
      · exact hcontra p hp_ne (by omega) hdvd
      · exact hcontra q hq_ne (by omega) hdvd
  · -- k odd: W2 k is already irreducible over K
    apply irreducible_of_map_K
    have hirr_bin : Irreducible ((X + C phi) ^ k - C (phi ^ 2) * (X + C psi) ^ k) :=
      irreducible_binomial_phi_psi hk phi2_ne_one (irreducible_X_pow_sub_phi2_of_odd hodd)
    rw [← scale_map_W2 k] at hirr_bin
    have hu : IsUnit (C (-phi) : K[X]) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr phi_ne_zero))
    exact (associated_unit_mul_left _ _ hu).irreducible_iff.mp hirr_bin

/-! ### Section 4: Connection to OMA.S_oeis_a326925 and final theorem -/

lemma algebraMap_ratFunc_ne_zero {p : ℚ[X]} (hp : p ≠ 0) :
    algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 := by
  intro h
  exact hp ((IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (by rw [h, map_zero]))

lemma derivative_div_eq (p q : ℚ[X]) (hq : q ≠ 0) :
    OMA.S_oeis_a326925.derivative
        (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) =
      algebraMap ℚ[X] (RatFunc ℚ) (p.derivative * q - p * q.derivative) /
        (algebraMap ℚ[X] (RatFunc ℚ) q) ^ 2 := by
  set r : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q
  have hqR : algebraMap ℚ[X] (RatFunc ℚ) q ≠ 0 := algebraMap_ratFunc_ne_zero hq
  have hdR : algebraMap ℚ[X] (RatFunc ℚ) r.denom ≠ 0 :=
    algebraMap_ratFunc_ne_zero (RatFunc.denom_ne_zero r)
  have hcrossR : algebraMap ℚ[X] (RatFunc ℚ) (r.num * q) =
      algebraMap ℚ[X] (RatFunc ℚ) (p * r.denom) := by
    have hnd : algebraMap ℚ[X] (RatFunc ℚ) r.num / algebraMap ℚ[X] (RatFunc ℚ) r.denom =
        algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q :=
      RatFunc.num_div_denom r
    rw [map_mul, map_mul]
    rw [div_eq_div_iff hdR hqR] at hnd
    exact hnd
  have hcross : r.num * q = p * r.denom :=
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ)) hcrossR
  have hderiv := congr_arg Polynomial.derivative hcross
  simp only [derivative_mul] at hderiv
  have hnum_id : (r.num.derivative * r.denom - r.num * r.denom.derivative) * q ^ 2 =
      (p.derivative * q - p * q.derivative) * r.denom ^ 2 := by
    linear_combination
      (q * r.denom) * hderiv - (r.denom.derivative * q + q.derivative * r.denom) * hcross
  dsimp [OMA.S_oeis_a326925.derivative]
  rw [div_eq_div_iff (pow_ne_zero 2 hdR) (pow_ne_zero 2 hqR)]
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, hnum_id]

lemma D_ne_zero : D ≠ 0 := by
  intro h
  have := congr_arg (fun p => p.eval 0) h
  simp [D] at this

lemma iterate_derivative_f (n : ℕ) :
    OMA.S_oeis_a326925.derivative^[n] OMA.S_oeis_a326925.f =
      algebraMap ℚ[X] (RatFunc ℚ) (C (n.factorial : ℚ) * P n) /
        algebraMap ℚ[X] (RatFunc ℚ) (D ^ (n + 1)) := by
  induction n with
  | zero =>
    simp [OMA.S_oeis_a326925.f, P, D]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derivative_div_eq _ _ (pow_ne_zero (n + 1) D_ne_zero)]
    have hnum_eq :
        (C (n.factorial : ℚ) * P n).derivative * D ^ (n + 1) -
          C (n.factorial : ℚ) * P n * (D ^ (n + 1)).derivative =
        (C ((n + 1).factorial : ℚ) * P (n + 1)) * D ^ n := by
      have hn1Q : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simp only [P, derivative_C_mul, derivative_pow, Nat.factorial_succ, Nat.cast_mul, map_mul]
      have hcancel : C ((n + 1 : ℕ) : ℚ) * C (((n + 1 : ℕ) : ℚ)⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hn1Q, map_one]
      calc C (n.factorial : ℚ) * (P n).derivative * D ^ (n + 1) -
            C (n.factorial : ℚ) * P n * (C ((n + 1 : ℕ) : ℚ) * D ^ n * D.derivative)
          = (C ((n + 1 : ℕ) : ℚ) * C (((n + 1 : ℕ) : ℚ)⁻¹)) * C (n.factorial : ℚ) *
              (D * (P n).derivative - C ((n + 1 : ℕ) : ℚ) * D.derivative * P n) * D ^ n := by
            rw [hcancel, pow_succ]; ring
        _ = C ((n + 1 : ℕ) : ℚ) * C (n.factorial : ℚ) *
              (C (((n + 1 : ℕ) : ℚ)⁻¹) *
                (D * (P n).derivative - C ((n + 1 : ℕ) : ℚ) * D.derivative * P n)) * D ^ n := by
            ring
    rw [hnum_eq, map_mul]
    rw [div_eq_div_iff
      (pow_ne_zero 2 (algebraMap_ratFunc_ne_zero (pow_ne_zero (n + 1) D_ne_zero)))
      (algebraMap_ratFunc_ne_zero (pow_ne_zero (n + 2) D_ne_zero))]
    simp only [map_pow]
    ring

lemma irreducible_D : Irreducible D := by
  have hD_deg : D.natDegree = 2 := by
    have h1 : (D.map (algebraMap ℚ K)).natDegree = 2 := by
      rw [map_D_eq, natDegree_neg, natDegree_mul (X_add_C_ne_zero phi) (X_add_C_ne_zero psi),
        natDegree_X_add_C, natDegree_X_add_C]
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective] at h1
  constructor
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hna, hnb⟩
    have ha_ne : a ≠ 0 := fun h => D_ne_zero (by rw [hab, h, zero_mul])
    have hb_ne : b ≠ 0 := fun h => D_ne_zero (by rw [hab, h, mul_zero])
    have ha_pos : 0 < a.natDegree := by
      by_contra h0; push Not at h0
      have hd0 : a.natDegree = 0 := by omega
      have ha_eq : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero hd0
      have hc0 : a.coeff 0 ≠ 0 := fun h => ha_ne (by rw [ha_eq, h, map_zero])
      exact hna (by rw [ha_eq]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    have hb_pos : 0 < b.natDegree := by
      by_contra h0; push Not at h0
      have hd0 : b.natDegree = 0 := by omega
      have hb_eq : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero hd0
      have hc0 : b.coeff 0 ≠ 0 := fun h => hb_ne (by rw [hb_eq, h, map_zero])
      exact hnb (by rw [hb_eq]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha_ne hb_ne, ← hab, hD_deg]
    have ha_deg1 : a.natDegree = 1 := by omega
    have ha_lin : a = C (a.coeff 1) * X + C (a.coeff 0) :=
      eq_X_add_C_of_natDegree_le_one (le_of_eq ha_deg1)
    have ha1_ne : a.coeff 1 ≠ 0 := by
      have : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha_ne
      rwa [leadingCoeff, ha_deg1] at this
    let r : ℚ := -(a.coeff 0) / a.coeff 1
    have ha_root : a.eval r = 0 := by
      rw [ha_lin]
      simp only [eval_add, eval_mul, eval_C, eval_X, r]
      field_simp [ha1_ne]
      ring
    have hD_root : D.eval r = 0 := by
      rw [hab, eval_mul, ha_root, zero_mul]
    simp only [D, eval_sub, eval_one, eval_X, eval_pow] at hD_root
    exact no_rat_root_phi (-r) (by linarith)

lemma isCoprime_P_D (n : ℕ) : IsCoprime (P n) D := by
  refine (irreducible_D.coprime_iff_not_dvd.mpr ?_).symm
  rintro ⟨q, hq⟩
  have hmap := congr_arg (Polynomial.map (algebraMap ℚ K)) hq
  rw [Polynomial.map_mul, map_D_eq] at hmap
  have hev := congr_arg (Polynomial.eval (-psi)) (map_P_eq n)
  rw [hmap] at hev
  simp only [eval_mul, eval_C, eval_neg, eval_add, eval_X, eval_sub, eval_pow] at hev
  have h1 : -psi + psi = 0 := by ring
  have h2 : -psi + phi = s5 := by rw [← phi_sub_psi]; ring
  rw [h1, h2, mul_zero, neg_zero, zero_mul, mul_zero, zero_pow (Nat.succ_ne_zero n),
    mul_zero, sub_zero] at hev
  exact pow_ne_zero (n + 1) s5_ne_zero hev.symm

lemma row_eq_C_mul_P (n : ℕ) : ∃ c : ℚ, c ≠ 0 ∧ OMA.S_oeis_a326925.row n = C c * P n := by
  set r : RatFunc ℚ := OMA.S_oeis_a326925.derivative^[n] OMA.S_oeis_a326925.f
  set A : ℚ[X] := C (n.factorial : ℚ) * P n
  set B : ℚ[X] := D ^ (n + 1)
  have hB_ne : B ≠ 0 := pow_ne_zero (n + 1) D_ne_zero
  have hr_eq : r = algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) B :=
    iterate_derivative_f n
  have hnd : algebraMap ℚ[X] (RatFunc ℚ) r.num / algebraMap ℚ[X] (RatFunc ℚ) r.denom =
      algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) B := by
    rw [RatFunc.num_div_denom r, hr_eq]
  have hdR : algebraMap ℚ[X] (RatFunc ℚ) r.denom ≠ 0 :=
    algebraMap_ratFunc_ne_zero (RatFunc.denom_ne_zero r)
  have hBR : algebraMap ℚ[X] (RatFunc ℚ) B ≠ 0 := algebraMap_ratFunc_ne_zero hB_ne
  rw [div_eq_div_iff hdR hBR, ← map_mul, ← map_mul] at hnd
  have hcross : r.num * B = A * r.denom :=
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ)) hnd
  have hcop_num : IsCoprime r.num r.denom := RatFunc.isCoprime_num_denom r
  have hfact_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcop_AB : IsCoprime A B := by
    have h1 : IsCoprime (P n) B := (isCoprime_P_D n).pow_right
    have hu : IsCoprime (C (n.factorial : ℚ) : ℚ[X]) B :=
      ⟨C (n.factorial : ℚ)⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ hfact_ne, map_one, zero_mul, add_zero]⟩
    exact IsCoprime.mul_left_iff.mpr ⟨hu, h1⟩
  have hdvd1 : r.num ∣ A := hcop_num.dvd_of_dvd_mul_right ⟨B, by rw [← hcross]⟩
  have hdvd2 : A ∣ r.num := hcop_AB.dvd_of_dvd_mul_right ⟨r.denom, by rw [hcross]⟩
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hdvd2 hdvd1
  obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hc_ne : c ≠ 0 := isUnit_iff_ne_zero.mp hc.1
  refine ⟨c, hc_ne, ?_⟩
  dsimp [OMA.S_oeis_a326925.row]
  rw [← hu, ← hc.2]
  dsimp [A]
  calc C ((n.factorial : ℚ)⁻¹) * (C (n.factorial : ℚ) * P n * C c)
      = C ((n.factorial : ℚ)⁻¹ * (n.factorial : ℚ)) * C c * P n := by
        simp only [map_mul]; ring
    _ = C c * P n := by rw [inv_mul_cancel₀ hfact_ne, map_one, one_mul]

lemma natDegree_row (n : ℕ) : (OMA.S_oeis_a326925.row n).natDegree = n + 1 := by
  rcases row_eq_C_mul_P n with ⟨c, hc, hrow⟩
  rw [hrow, natDegree_C_mul hc, natDegree_P]

end OEIS_A326925

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a326925.main := by
  constructor
  · intro n hodd
    rw [OEIS_A326925.natDegree_row n] at hodd
    rcases OEIS_A326925.row_eq_C_mul_P n with ⟨c, hc, hrow⟩
    rw [hrow]
    have hu : IsUnit (C c : ℚ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    exact (associated_unit_mul_left _ _ hu).irreducible_iff.mpr (OEIS_A326925.irreducible_P_of_odd hodd)
  · intro n k hk hdeg
    rw [OEIS_A326925.natDegree_row n] at hdeg
    rcases OEIS_A326925.row_eq_C_mul_P n with ⟨c, hc, hrow⟩
    refine ⟨C c * OEIS_A326925.W1 k, OEIS_A326925.W2 k, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrow, OEIS_A326925.P_eq_W1_mul_W2 hdeg, mul_assoc]
    · have hu : IsUnit (C c : ℚ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
      exact (associated_unit_mul_left _ _ hu).irreducible_iff.mpr (OEIS_A326925.irreducible_W1 hk)
    · exact OEIS_A326925.irreducible_W2 hk
    · rw [natDegree_C_mul hc, OEIS_A326925.natDegree_W1 k]
    · exact OEIS_A326925.natDegree_W2 k
