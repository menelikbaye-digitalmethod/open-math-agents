import OMAStatements.S_oeis_a328610
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith

namespace OEIS_A328610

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

lemma star_s5 : star s5 = -s5 := by
  ext <;> simp [s5]
  ring

lemma phi_ne_zero : phi ≠ 0 := by
  intro h
  have := congr_arg QuadraticAlgebra.im h
  simp [phi] at this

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

lemma conjHom_eq_self_iff (z : K) : conjHom z = z ↔ z.im = 0 := by
  constructor
  · intro h
    have him := congr_arg QuadraticAlgebra.im h
    simp [conjHom] at him
    linarith
  · intro h
    ext <;> simp [conjHom, h]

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

lemma phi2_ne_one : phi ^ 2 ≠ 1 := by
  intro h
  have := congr_arg QuadraticAlgebra.im h
  simp [phi, pow_succ] at this

lemma neg_phi2_ne_one : -(phi ^ 2) ≠ 1 := by
  intro h
  have := congr_arg QuadraticAlgebra.im h
  simp [phi, pow_succ] at this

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

lemma algebraMap_ratFunc_ne_zero {p : ℚ[X]} (hp : p ≠ 0) :
    algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 := by
  intro h
  exact hp ((IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (by rw [h, map_zero]))

lemma derivative_div_eq (p q : ℚ[X]) (hq : q ≠ 0) :
    OMA.S_oeis_a328610.derivative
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
  dsimp [OMA.S_oeis_a328610.derivative]
  rw [div_eq_div_iff (pow_ne_zero 2 hdR) (pow_ne_zero 2 hqR)]
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, hnum_id]

lemma D_ne_zero : D ≠ 0 := by
  intro h
  have := congr_arg (fun p => p.eval 0) h
  simp [D] at this

lemma iterate_derivative_f (n : ℕ) :
    OMA.S_oeis_a328610.derivative^[n] OMA.S_oeis_a328610.f =
      algebraMap ℚ[X] (RatFunc ℚ) (C (n.factorial : ℚ) * P n) /
        algebraMap ℚ[X] (RatFunc ℚ) (D ^ (n + 1)) := by
  induction n with
  | zero =>
    simp [OMA.S_oeis_a328610.f, P, D]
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

lemma row_eq_C_mul_P (n : ℕ) : ∃ c : ℚ, c ≠ 0 ∧ OMA.S_oeis_a328610.row n = C c * P n := by
  set r : RatFunc ℚ := OMA.S_oeis_a328610.derivative^[n] OMA.S_oeis_a328610.f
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
  dsimp [OMA.S_oeis_a328610.row]
  rw [← hu, ← hc.2]
  dsimp [A]
  calc C ((n.factorial : ℚ)⁻¹) * (C (n.factorial : ℚ) * P n * C c)
      = C ((n.factorial : ℚ)⁻¹ * (n.factorial : ℚ)) * C c * P n := by
        simp only [map_mul]; ring
    _ = C c * P n := by rw [inv_mul_cancel₀ hfact_ne, map_one, one_mul]

end OEIS_A328610

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a328610.main := by
  intro k hk
  rcases OEIS_A328610.row_eq_C_mul_P (2 * k - 1) with ⟨c, hc, hrow⟩
  have hk_eq : (2 * k - 1) + 1 = 2 * k := by omega
  refine ⟨C c * OEIS_A328610.W1 k, OEIS_A328610.W2 k, ?_, ?_, ?_⟩
  · rw [hrow, OEIS_A328610.P_eq_W1_mul_W2 hk_eq, mul_assoc]
  · rw [natDegree_C_mul hc, OEIS_A328610.natDegree_W1 k]
  · exact OEIS_A328610.natDegree_W2 k
