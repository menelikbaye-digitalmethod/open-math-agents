import OMAStatements.S_oeis_a119370
import Mathlib

/-!
# OEIS A119370: A = 1 + x*exp(Sum_n g(n,x) x^n/n) for the series with A = 1 + xA^2 + x^2(A^2 - A)

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. With indeterminates u, t put g_n(u) = sum_k binomial(n,k)^2 u^k, alpha = 1+u, beta = (1-u)^2 and D =
1 - 2 alpha t + beta t^2. (1) sum_n g_n(u) t^n = D^(-1/2) (constant-term extraction of
((1+z)(1+u/z))^n and the central binomial series). (2) E = exp(sum_{n>=1} g_n(u) t^n/n) has E'/E =
(D^(-1/2) - 1)/t and E(0) = 1; with S the square root of D with constant term 1, E_0 = 2/(1 - alpha
t + S) satisfies the same equation, so E = E_0. (3) Substituting S = 2/E - 1 + alpha t into S^2 = D
gives E = 1 + alpha t E + u t^2 E^2. (4) At u = 1+x, t = x and B = 1 + xE this becomes B = 1 + xB^2
+ x^2(B^2 - B) with B(0) = 1, the equation that determines A; hence B = A.
-/

open OMA.S_oeis_a119370

namespace OMA.A119370Proof

open PowerSeries

lemma exp_constant {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : PowerSeries R} (hf : constantCoeff f = 0) :
    constantCoeff (subst f (exp R)) = 1 := by
  have hh : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  change MvPowerSeries.constantCoeff (subst f (exp R)) = 1
  rw [constantCoeff_subst hh]
  rw [finsum_eq_single _ 0]
  · simp
  · intro n hn
    change coeff n (exp R) • constantCoeff (f ^ n) = 0
    simp [hf, hn]

lemma exp_derivative {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : PowerSeries R} (hf : constantCoeff f = 0) :
    derivative R (subst f (exp R)) = derivative R f * subst f (exp R) := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp, mul_comm]

lemma equation_unique {A B : PowerSeries ℚ}
    (hA : A = 1 + X * A ^ 2 + X ^ 2 * (A ^ 2 - A))
    (hB : B = 1 + X * B ^ 2 + X ^ 2 * (B ^ 2 - B)) : A = B := by
  have ha : A = 1 + X * (A ^ 2 + X * (A ^ 2 - A)) := hA.trans (by ring)
  have hb : B = 1 + X * (B ^ 2 + X * (B ^ 2 - B)) := hB.trans (by ring)
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hca := congrArg constantCoeff hA
      have hcb := congrArg constantCoeff hB
      simp only [map_add, map_mul, map_pow, map_sub, constantCoeff_one,
        constantCoeff_X, zero_mul, zero_pow (by omega : 2 ≠ 0), add_zero] at hca hcb
      simpa only [coeff_zero_eq_constantCoeff] using hca.trans hcb.symm
    | succ n =>
      have hs (m : ℕ) (hm : m ≤ n) : coeff m (A ^ 2) = coeff m (B ^ 2) := by
        simp only [pow_two, coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' : p.1 + p.2 = m := by simpa using hp
        rw [ih p.1 (by omega), ih p.2 (by omega)]
      have hca := congrArg (coeff (n + 1)) ha
      have hcb := congrArg (coeff (n + 1)) hb
      simp only [map_add, coeff_one, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, ite_false, zero_add, coeff_succ_X_mul] at hca hcb
      rw [hca, hcb, hs n le_rfl]
      congr 1
      cases n with
      | zero => simp
      | succ n => simp only [coeff_succ_X_mul, map_sub, hs n (by omega), ih n (by omega)]

section Parameter

variable {R : Type*} [CommRing R]

noncomputable abbrev disc (u : R) : PowerSeries R :=
  1 - C (2 * (1 + u)) * X + C ((1 - u) ^ 2) * X ^ 2

lemma disc_derivative (u : R) :
    derivative R (disc u) = -C (2 * (1 + u)) + 2 * C ((1 - u) ^ 2) * X := by
  simp [disc, Derivation.leibniz, smul_eq_mul]
  ring

variable [IsAddTorsionFree R]

lemma square_identity (u : R) (G : PowerSeries R)
    (hc : constantCoeff G = 1)
    (hd : disc u * derivative R G = (C (1 + u) - C ((1 - u) ^ 2) * X) * G) :
    disc u * G ^ 2 = 1 := by
  apply derivative.ext
  · simp only [Derivation.leibniz, smul_eq_mul, derivative_pow, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, derivative_one, disc_derivative, map_mul, map_ofNat]
    simp only [disc, map_mul, map_ofNat] at hd
    linear_combination (norm := skip) 2 * G * hd
    simp only [disc, map_mul, map_ofNat]
    ring
  · simp [disc, hc]

variable [IsDomain R] [Algebra ℚ R] [CharZero R]

lemma exponential_quadratic (u : R) (G f : PowerSeries R)
    (hcG : constantCoeff G = 1) (hcf : constantCoeff f = 0)
    (hlog : X * derivative R f = G - 1)
    (hd : disc u * derivative R G = (C (1 + u) - C ((1 - u) ^ 2) * X) * G) :
    subst f (exp R) = 1 + C (1 + u) * X * subst f (exp R) +
      C u * X ^ 2 * subst f (exp R) ^ 2 := by
  let E : PowerSeries R := subst f (exp R)
  let S : PowerSeries R := disc u * G
  have hG : disc u * G ^ 2 = 1 := square_identity u G hcG hd
  have hS : S ^ 2 = disc u := by
    dsimp [S]
    linear_combination disc u * hG
  have hdS : derivative R S = (-C (1 + u) + C ((1 - u) ^ 2) * X) * G := by
    dsimp [S]
    rw [Derivation.leibniz, disc_derivative]
    simp only [smul_eq_mul, map_mul, map_ofNat]
    linear_combination hd
  have hdE : X * derivative R E = (G - 1) * E := by
    dsimp [E]
    rw [exp_derivative hcf, ← mul_assoc, hlog]
  have hprod : E * (1 - C (1 + u) * X + S) = 2 := by
    apply derivative.ext
    · apply X_mul_injective
      simp only [Derivation.leibniz, map_add, map_sub, derivative_one,
        derivative_C, derivative_X, smul_eq_mul, mul_zero, mul_one, add_zero,
        zero_sub, hdS]
      have htwo : derivative R (2 : PowerSeries R) = 0 := by
        rw [show (2 : PowerSeries R) = 1 + 1 from by ring, map_add, derivative_one, add_zero]
      rw [htwo, mul_zero]
      dsimp [S]
      simp only [disc, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at hG ⊢
      linear_combination (norm := skip)
        (1 - C (1 + u) * X + disc u * G) * hdE + E * hG
      simp only [disc, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
      ring
    · dsimp [E, S]
      simp [disc, exp_constant hcf, hcG, ← one_add_one_eq_two]
  have hsqr : (E * (1 - C (1 + u) * X + S)) ^ 2 = 4 := by rw [hprod]; ring
  have hh : (4 : PowerSeries R) *
      (E - 1 - C (1 + u) * X * E - C u * X ^ 2 * E ^ 2) = 0 := by
    have hC : C ((1 - u) ^ 2) = (1 - C u) ^ 2 := by simp
    have hC' : C (1 + u) = 1 + C u := by simp
    have hC'' : C (2 * (1 + u)) = 2 * (1 + C u) := by simp [map_ofNat]
    dsimp [disc] at hS
    rw [hC, hC''] at hS
    rw [hC'] at hprod hsqr ⊢
    linear_combination hsqr - E ^ 2 * hS -
      2 * (E - (1 + C u) * X * E) * hprod
  have hfour : (4 : PowerSeries R) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp only [map_ofNat, map_zero] at h'
    exact (Nat.cast_ne_zero.mpr (by decide : (4 : ℕ) ≠ 0)) h'
  have hh' := (mul_eq_zero.mp hh).resolve_left hfour
  dsimp [E] at hh'
  linear_combination hh'

end Parameter

noncomputable def P (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k ((n.choose k : ℚ) ^ 2)

lemma P_coeff (n k : ℕ) : (P n).coeff k = (n.choose k : ℚ) ^ 2 := by
  classical
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases h : k < n + 1
  · simp [h]
  · simp [h, Nat.choose_eq_zero_of_lt (by omega : n < k)]

lemma choose_square_rec (n k : ℕ) :
    (n + 2 : ℚ) * ((n + 2).choose (k + 2) : ℚ) ^ 2 =
      (2 * n + 3 : ℚ) * (((n + 1).choose (k + 2) : ℚ) ^ 2 +
        ((n + 1).choose (k + 1) : ℚ) ^ 2) -
      (n + 1 : ℚ) * ((n.choose (k + 2) : ℚ) ^ 2 -
        2 * (n.choose (k + 1) : ℚ) ^ 2 + (n.choose k : ℚ) ^ 2) := by
  have h₁ : (n + 1 : ℚ) * (n.choose k : ℚ) =
      ((n.choose k : ℚ) + (n.choose (k + 1) : ℚ)) * (k + 1 : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have h₂ : (n + 1 : ℚ) * (n.choose (k + 1) : ℚ) =
      ((n.choose (k + 1) : ℚ) + (n.choose (k + 2) : ℚ)) * (k + 2 : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n (k + 1)
  simp only [show n + 2 = (n + 1) + 1 from rfl,
    show k + 2 = (k + 1) + 1 from rfl, Nat.choose_succ_succ, Nat.cast_add]
  linear_combination
    2 * ((n.choose (k + 1) : ℚ) + (n.choose (k + 2) : ℚ)) * h₁ -
    2 * ((n.choose k : ℚ) + (n.choose (k + 1) : ℚ)) * h₂

lemma P_rec (n : ℕ) :
    Polynomial.C (n + 2 : ℚ) * P (n + 2) =
      Polynomial.C (2 * n + 3 : ℚ) * (1 + Polynomial.X) * P (n + 1) -
      Polynomial.C (n + 1 : ℚ) * (1 - Polynomial.X) ^ 2 * P n := by
  have h (n : ℕ) : (1 - Polynomial.X) ^ 2 * P n =
      P n - Polynomial.C 2 * (Polynomial.X * P n) + Polynomial.X ^ 2 * P n := by
    simp only [map_ofNat]; ring
  have h' (n : ℕ) : (1 + Polynomial.X) * P n = P n + Polynomial.X * P n := by ring
  rw [mul_assoc, mul_assoc, h, h']
  ext k
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_add]
  cases k with
  | zero => simp [P_coeff]; ring
  | succ k =>
    cases k with
    | zero => simp [P_coeff, pow_two, mul_assoc, Polynomial.coeff_X_mul]; ring
    | succ k =>
      simp only [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul, P_coeff]
      exact choose_square_rec n k

open PowerSeries OMA.S_oeis_a119370

lemma g_eq_P (n : ℕ) : g n = (P n).comp (1 + Polynomial.X) := by
  simp [g, P, Polynomial.sum_comp]

lemma g_rec (n : ℕ) :
    Polynomial.C (n + 2 : ℚ) * g (n + 2) =
      Polynomial.C (2 * n + 3 : ℚ) * (2 + Polynomial.X) * g (n + 1) -
      Polynomial.C (n + 1 : ℚ) * Polynomial.X ^ 2 * g n := by
  have h := congrArg (fun p : Polynomial ℚ => p.comp (1 + Polynomial.X)) (P_rec n)
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
    Polynomial.pow_comp, ← g_eq_P] at h
  convert h using 1
  ring

lemma g_zero : g 0 = 1 := by norm_num [g]
lemma g_one : g 1 = 2 + Polynomial.X := by norm_num [g, Finset.sum_range_succ]; ring

noncomputable def GS : PowerSeries (Polynomial ℚ) := mk g
noncomputable def LS : PowerSeries (Polynomial ℚ) :=
  mk fun n => (1 / (n : ℚ)) • g n

lemma GS_constant : constantCoeff GS = 1 := by simpa [GS] using g_zero
lemma LS_constant : constantCoeff LS = 0 := by simp [LS]

lemma theta_coeff {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) :
    coeff n (X * derivative R F) = n * coeff n F := by
  cases n with
  | zero => simp
  | succ n => simp [coeff_derivative, mul_comm]

lemma LS_derivative : X * derivative (Polynomial ℚ) LS = GS - 1 := by
  apply PowerSeries.ext
  intro n
  rw [theta_coeff]
  cases n with
  | zero => simp [GS, g_zero]
  | succ n =>
    simp only [LS, coeff_mk, map_sub, GS, coeff_one, Nat.succ_ne_zero,
      ite_false, sub_zero]
    rw [← nsmul_eq_mul]
    have h : (n + 1) • (1 / ((n + 1 : ℕ) : ℚ)) = 1 := by
      rw [nsmul_eq_mul, mul_one_div_cancel (by positivity)]
    rw [← smul_assoc, h, one_smul]

noncomputable abbrev DS : PowerSeries (Polynomial ℚ) :=
  1 - C (2 * (2 + Polynomial.X)) * X + C (Polynomial.X ^ 2) * X ^ 2

lemma GS_derivative : DS * derivative (Polynomial ℚ) GS =
    (C (2 + Polynomial.X) - C (Polynomial.X ^ 2) * X) * GS := by
  have he : DS * derivative (Polynomial ℚ) GS =
      derivative (Polynomial ℚ) GS - C (2 * (2 + Polynomial.X)) *
        (X * derivative (Polynomial ℚ) GS) +
      C (Polynomial.X ^ 2) * (X * (X * derivative (Polynomial ℚ) GS)) := by
    dsimp [DS]; ring
  rw [he, sub_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  simp only [map_add (coeff n), map_sub (coeff n), coeff_C_mul, theta_coeff]
  cases n with
  | zero =>
    simp [coeff_derivative, GS, g_zero, g_one]
  | succ n =>
    simp only [coeff_derivative, coeff_succ_X_mul, theta_coeff, GS, coeff_mk]
    have h := g_rec n
    simp only [map_add, map_mul, map_ofNat, map_natCast, map_one] at h
    push_cast
    linear_combination h
open PowerSeries OMA.S_oeis_a119370
open scoped PowerSeries.WithPiTopology

local instance rationalUniform : UniformSpace ℚ := ⊥
local instance rationalDiscrete : DiscreteUniformity ℚ := ⟨rfl⟩
local instance polynomialUniform : UniformSpace (Polynomial ℚ) := ⊥
local instance polynomialDiscrete : DiscreteUniformity (Polynomial ℚ) := ⟨rfl⟩

noncomputable def diagonal : PowerSeries (Polynomial ℚ) →+* PowerSeries ℚ :=
  eval₂Hom (φ := algebraMap (Polynomial ℚ) (PowerSeries ℚ))
    continuous_of_discreteTopology HasEval.X

lemma diagonal_apply (f : PowerSeries (Polynomial ℚ)) :
    diagonal f = eval₂ (algebraMap (Polynomial ℚ) (PowerSeries ℚ)) X f := by
  exact congr_fun (coe_eval₂Hom continuous_of_discreteTopology HasEval.X) f

lemma diagonal_C (p : Polynomial ℚ) : diagonal (C p) = (p : PowerSeries ℚ) := by
  simp [diagonal, coe_eval₂Hom, algebraMap_apply']

lemma diagonal_X : diagonal X = X := by simp [diagonal, coe_eval₂Hom]

lemma diagonal_coeff (f : PowerSeries (Polynomial ℚ)) (m : ℕ) :
    coeff m (diagonal f) = ∑ n ∈ Finset.range (m + 1), (coeff n f).coeff (m - n) := by
  rw [diagonal_apply]
  have hs := hasSum_eval₂ (φ := algebraMap (Polynomial ℚ) (PowerSeries ℚ))
    continuous_of_discreteTopology HasEval.X f
  have hc := (WithPiTopology.hasSum_iff_hasSum_coeff ℚ).mp hs m
  simp only [coeff_mul_X_pow', algebraMap_apply', coeff_map,
    Algebra.algebraMap_self, RingHom.id_apply] at hc
  rw [← hc.tsum_eq]
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · apply Finset.sum_congr rfl
    intro n hn
    simp [show n ≤ m from by simpa using hn]
  · intro n hn
    simp [show ¬ n ≤ m from by simpa using hn]

lemma diagonal_LS : diagonal LS = L := by
  ext m
  rw [diagonal_coeff]
  simp only [LS, coeff_mk, Polynomial.coeff_smul, smul_eq_mul,
    one_div_mul_eq_div, L]
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
    omega
  · intro n hn hn'
    have hz : n = 0 := by
      simp only [Finset.mem_Icc, Finset.mem_range] at hn hn'
      omega
    simp [hz]

lemma exp_extend {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : PowerSeries R} (hf : HasSubst f) :
    subst f (exp R) = subst f (exp ℚ) := by
  rw [← map_exp (algebraMap ℚ R)]
  change subst f (map (algebraMap ℚ R) (exp ℚ)) = _
  rw [map_algebraMap_eq_subst_X, subst_comp_subst_apply HasSubst.X' hf, subst_X hf]

lemma diagonal_exp {f : PowerSeries (Polynomial ℚ)}
    (hf : constantCoeff f = 0) :
    diagonal (subst f (exp (Polynomial ℚ))) = subst (diagonal f) (exp ℚ) := by
  rw [exp_extend (HasSubst.of_constantCoeff_zero' hf)]
  simp only [diagonal_apply]
  change MvPowerSeries.eval₂ (algebraMap (Polynomial ℚ) (PowerSeries ℚ))
    (fun _ : Unit => (X : PowerSeries ℚ)) (MvPowerSeries.subst (fun _ : Unit => f) (exp ℚ)) = _
  rw [MvPowerSeries.eval₂_subst (HasSubst.const (HasSubst.of_constantCoeff_zero' hf))
    (PowerSeries.hasEval HasEval.X)]
  change MvPowerSeries.eval₂ (algebraMap ℚ (PowerSeries ℚ))
    (fun _ : Unit => eval₂ (algebraMap (Polynomial ℚ) (PowerSeries ℚ)) X f) (exp ℚ) = _
  change _ = MvPowerSeries.subst
    (fun _ : Unit => eval₂ (algebraMap (Polynomial ℚ) (PowerSeries ℚ)) X f) (exp ℚ)
  rw [MvPowerSeries.subst_eq_eval₂]
lemma specialized_quadratic :
    subst L (exp ℚ) = 1 + (2 + X) * X * subst L (exp ℚ) +
      (1 + X) * X ^ 2 * subst L (exp ℚ) ^ 2 := by
  have hα : (1 : Polynomial ℚ) + (1 + Polynomial.X) = 2 + Polynomial.X := by ring
  have hβ : (1 - (1 + Polynomial.X : Polynomial ℚ)) ^ 2 = Polynomial.X ^ 2 := by ring
  have hd : disc (1 + Polynomial.X) * derivative (Polynomial ℚ) GS =
      (C (1 + (1 + Polynomial.X)) - C ((1 - (1 + Polynomial.X)) ^ 2) * X) * GS := by
    simpa only [disc, DS, hα, hβ] using GS_derivative
  have hq := exponential_quadratic (1 + Polynomial.X) GS LS GS_constant LS_constant
    LS_derivative hd
  have he : diagonal (subst LS (exp (Polynomial ℚ))) = subst L (exp ℚ) := by
    rw [diagonal_exp LS_constant, diagonal_LS]
  have h := congrArg diagonal hq
  simp only [map_add, map_mul, map_pow, map_one, diagonal_C, diagonal_X, he,
    Polynomial.coe_X] at h
  convert h using 1
  ring

lemma expression_equation :
    1 + X * subst L (exp ℚ) =
      1 + X * (1 + X * subst L (exp ℚ)) ^ 2 +
        X ^ 2 * ((1 + X * subst L (exp ℚ)) ^ 2 - (1 + X * subst L (exp ℚ))) := by
  linear_combination X * specialized_quadratic

end OMA.A119370Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a119370.main := by
  intro A hA
  exact OMA.A119370Proof.equation_unique hA OMA.A119370Proof.expression_equation
