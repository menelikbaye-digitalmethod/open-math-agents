import OMAStatements.S_mo_268719
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

-- Problem: Binary quadratic form taking values that are a rational times a square (MathOverflow 268719)
-- Upstream: statements/mo-268719.lean (declaration OMA.S_mo_268719.main)
-- Credit: @bdolan02 (Antigravity / Gemini)
-- Original proof of OMA.S_mo_268719.main via Schur's theorem on norm polynomials,
-- unramified splitting primes above large p, CRT valuation parity construction (v_{p1}=1, v_{p2}=0),
-- and an integer shift making x^2 - a totally positive.

namespace OMA.P_mo_268719

open scoped NumberField nonZeroDivisors
open Polynomial Ideal UniqueFactorizationMonoid

section Helpers

/-- Elementary Schur's theorem: if a polynomial `F ∈ ℤ[X]` has `F(0) ≠ 0` and takes
arbitrarily large values in absolute value at multiples of any positive integer, then for
every `M : ℕ` there exist a prime `p > M` and an integer `m : ℤ` with `(p : ℤ) ∣ F.eval m`. -/
private lemma schur_prime_dvd {F : ℤ[X]} (h0 : F.eval 0 ≠ 0)
    (hunb : ∀ (step : ℤ) (B : ℕ), 0 < step → ∃ k : ℤ, B < (F.eval (k * step)).natAbs)
    (M : ℕ) :
    ∃ (p : ℕ) (m : ℤ), p.Prime ∧ M < p ∧ (p : ℤ) ∣ F.eval m := by
  set c : ℤ := F.eval 0
  have hc_ne : c ≠ 0 := h0
  set fac : ℤ := (Nat.factorial M : ℤ)
  have hfac_pos : 0 < fac := by
    simp only [fac]
    exact_mod_cast Nat.factorial_pos M
  set step : ℤ := fac * c.natAbs
  have hstep_pos : 0 < step := mul_pos hfac_pos (by exact_mod_cast Int.natAbs_pos.mpr hc_ne)
  obtain ⟨k, hk⟩ := hunb step (2 * c.natAbs) hstep_pos
  set m : ℤ := k * step
  have hdvd_diff : m ∣ F.eval m - F.eval 0 := by
    simpa [sub_zero] using Polynomial.sub_dvd_eval_sub m 0 F
  have hstep_dvd_m : step ∣ m := dvd_mul_left step k
  have hfc_dvd : fac * c ∣ F.eval m - c := by
    have h1 : fac * c ∣ step := mul_dvd_mul_left fac (Int.dvd_natAbs.mpr dvd_rfl)
    exact h1.trans (hstep_dvd_m.trans hdvd_diff)
  obtain ⟨t, ht⟩ := hfc_dvd
  have heval_eq : F.eval m = c * (1 + fac * t) := by linarith
  set q : ℤ := 1 + fac * t
  have hq_gt : 1 < q.natAbs := by
    have hmul : (F.eval m).natAbs = c.natAbs * q.natAbs := by
      rw [heval_eq, Int.natAbs_mul]
    have hc_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc_ne
    nlinarith
  obtain ⟨p, hp_prime, hp_dvd_q⟩ := Nat.exists_prime_and_dvd (by omega : q.natAbs ≠ 1)
  have hp_dvd_qZ : (p : ℤ) ∣ q := Int.natCast_dvd.mpr hp_dvd_q
  have hp_dvd_F : (p : ℤ) ∣ F.eval m := by
    rw [heval_eq]
    exact dvd_mul_of_dvd_right hp_dvd_qZ c
  have hp_gt : M < p := by
    by_contra hle
    have hp_le : p ≤ M := Nat.le_of_not_lt hle
    have hp_dvd_fac : (p : ℤ) ∣ fac := by
      simp only [fac]
      exact_mod_cast Nat.dvd_factorial hp_prime.pos hp_le
    have hp_dvd_one : (p : ℤ) ∣ 1 := by
      have : (1 : ℤ) = q - fac * t := by omega
      rw [this]
      exact dvd_sub hp_dvd_qZ (dvd_mul_of_dvd_left hp_dvd_fac t)
    have : p ∣ 1 := Int.natCast_dvd_natCast.mp hp_dvd_one
    exact hp_prime.not_dvd_one this
  exact ⟨p, m, hp_prime, hp_gt, hp_dvd_F⟩

/-- Clear the denominator of an element of a number field `K` using a positive integer. -/
private lemma exists_nat_mul_mem_ringOfIntegers {K : Type*} [Field K] [NumberField K] (x : K) :
    ∃ (u : 𝓞 K) (d : ℕ), 0 < d ∧ (d : K) * x = (u : K) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  obtain ⟨⟨m, hm⟩, hint⟩ := hx.exists_multiple_integral_of_isLocalization ℤ⁰ x
  have hm_ne : m ≠ 0 := nonZeroDivisors.ne_zero hm
  have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm_ne
  have hint_mul : IsIntegral ℤ ((m : K) * x) := by
    simpa [Algebra.smul_def] using hint
  have hint_abs : IsIntegral ℤ ((m.natAbs : K) * x) := by
    rcases Int.natAbs_eq m with h | h
    · have : (m.natAbs : K) = (m : K) := by
        simpa using congrArg (Int.cast : ℤ → K) h.symm
      rwa [this]
    · have : (m.natAbs : K) = -(m : K) := by
        have h' : (m.natAbs : ℤ) = -m := by omega
        simpa using congrArg (Int.cast : ℤ → K) h'
      rw [this, neg_mul]
      exact hint_mul.neg
  exact ⟨⟨(m.natAbs : K) * x, hint_abs⟩, m.natAbs, hpos, rfl⟩

/-- If `x ∈ 𝓞 K` lies outside the `ℚ`-span of `S ⊆ 𝓞 K`, there exists a `ℤ`-linear map
`φ : 𝓞 K →ₗ[ℤ] ℤ` vanishing on `S` and nonzero on `x`. -/
private lemma exists_int_linear_vanishing {K : Type*} [Field K] [NumberField K]
    (S : Set (𝓞 K)) (x : 𝓞 K)
    (hx : (x : K) ∉ Submodule.span ℚ ((fun y : 𝓞 K => (y : K)) '' S)) :
    ∃ φ : 𝓞 K →ₗ[ℤ] ℤ, (∀ s ∈ S, φ s = 0) ∧ φ x ≠ 0 := by
  set W : Submodule ℚ K := Submodule.span ℚ ((fun y : 𝓞 K => (y : K)) '' S)
  have hqx_ne : W.mkQ (x : K) ≠ 0 := by
    intro h0
    exact hx ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let B := Module.Free.chooseBasis ℚ (K ⧸ W)
  have hrep_ne : B.repr (W.mkQ (x : K)) ≠ 0 := by
    intro h0
    exact hqx_ne (B.repr.map_eq_zero_iff.mp h0)
  have hex : ∃ i, B.repr (W.mkQ (x : K)) i ≠ 0 := by
    by_contra hall
    exact hrep_ne (Finsupp.ext fun i => by_contra fun hi => hall ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := hex
  set f : K →ₗ[ℚ] ℚ := (B.coord i).comp W.mkQ
  have hf_S : ∀ s ∈ S, f (s : K) = 0 := by
    intro s hs
    simp only [f, LinearMap.comp_apply, Submodule.mkQ_apply]
    have hmem : (s : K) ∈ W := Submodule.subset_span ⟨s, hs, rfl⟩
    rw [(Submodule.Quotient.mk_eq_zero W).mpr hmem, map_zero]
  have hf_x : f (x : K) ≠ 0 := hi
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let b : Module.Basis ι ℤ (𝓞 K) := Module.Free.chooseBasis ℤ (𝓞 K)
  let D : ℕ := ∏ i : ι, (f (b i : K)).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (f (b i : K)).pos
  have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  let c : ι → ℤ := fun i => (f (b i : K)).num * ((D / (f (b i : K)).den : ℕ) : ℤ)
  have hc_cast : ∀ i : ι, (c i : ℚ) = (D : ℚ) * f (b i : K) := by
    intro i
    have hdvd : (f (b i : K)).den ∣ D :=
      Finset.dvd_prod_of_mem (fun j => (f (b j : K)).den) (Finset.mem_univ i)
    have hD_eq : ((D / (f (b i : K)).den : ℕ) : ℚ) * ((f (b i : K)).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hq_eq : ((f (b i : K)).num : ℚ) = f (b i : K) * ((f (b i : K)).den : ℚ) := by
      have := Rat.mul_den_eq_num (f (b i : K))
      exact_mod_cast this.symm
    simp only [c, Int.cast_mul, Int.cast_natCast]
    rw [hq_eq]
    calc f (b i : K) * ((f (b i : K)).den : ℚ) * ((D / (f (b i : K)).den : ℕ) : ℚ)
        = f (b i : K) * (((D / (f (b i : K)).den : ℕ) : ℚ) * ((f (b i : K)).den : ℚ)) := by ring
      _ = f (b i : K) * (D : ℚ) := by rw [hD_eq]
      _ = (D : ℚ) * f (b i : K) := by ring
  let φ : 𝓞 K →ₗ[ℤ] ℤ := b.constr ℤ c
  have hφ_eq : ∀ r : 𝓞 K, (φ r : ℚ) = (D : ℚ) * f (r : K) := by
    intro r
    let L₁ : 𝓞 K →ₗ[ℤ] ℚ := (Int.castRingHom ℚ).toIntLinearMap.comp φ
    let L₂ : 𝓞 K →ₗ[ℤ] ℚ :=
      ((D : ℚ) • (f.restrictScalars ℤ)).comp ((Algebra.linearMap (𝓞 K) K).restrictScalars ℤ)
    have hL : L₁ = L₂ := by
      refine b.ext fun i => ?_
      simp [L₁, L₂, φ, hc_cast i]
    exact congrArg (fun L => L r) hL
  refine ⟨φ, ?_, ?_⟩
  · intro s hs
    have h0 : (φ s : ℚ) = 0 := by rw [hφ_eq s, hf_S s hs, mul_zero]
    exact_mod_cast h0
  · intro h0
    have : (D : ℚ) * f (x : K) = 0 := by rw [← hφ_eq x, h0, Int.cast_zero]
    exact (mul_ne_zero hD_ne hf_x) this

/-- Norm polynomial `F(T) = Norm_{K/ℚ}((T - b)^2 - a) ∈ ℤ[T]`. -/
private lemma exists_quad_norm_poly {K : Type*} [Field K] [NumberField K] (b a : 𝓞 K) :
    ∃ F : ℤ[X], ∀ m : ℤ, F.eval m = Algebra.norm ℤ (((m : 𝓞 K) - b) ^ 2 - a) := by
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let bas : Module.Basis ι ℤ (𝓞 K) := Module.Free.chooseBasis ℤ (𝓞 K)
  let Mb : Matrix ι ι ℤ := Algebra.leftMulMatrix bas b
  let Ma : Matrix ι ι ℤ := Algebra.leftMulMatrix bas a
  let CMap : ℤ →+* ℤ[X] := Polynomial.C
  let Ap : Matrix ι ι ℤ[X] :=
    ((Polynomial.X : ℤ[X]) • (1 : Matrix ι ι ℤ[X]) - Mb.map CMap) ^ 2 - Ma.map CMap
  refine ⟨Ap.det, fun m => ?_⟩
  have hmap : (Polynomial.evalRingHom m).mapMatrix Ap =
      Algebra.leftMulMatrix bas (((m : 𝓞 K) - b) ^ 2 - a) := by
    have h1 : (Polynomial.evalRingHom m).mapMatrix
        ((Polynomial.X : ℤ[X]) • (1 : Matrix ι ι ℤ[X])) =
        Algebra.leftMulMatrix bas (m : 𝓞 K) := by
      rw [map_intCast, ← zsmul_one m]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [RingHom.mapMatrix_apply]
      · simp [RingHom.mapMatrix_apply, hij]
    have h2 : (Polynomial.evalRingHom m).mapMatrix (Mb.map CMap) = Mb := by
      ext i j; simp [RingHom.mapMatrix_apply, CMap]
    have h3 : (Polynomial.evalRingHom m).mapMatrix (Ma.map CMap) = Ma := by
      ext i j; simp [RingHom.mapMatrix_apply, CMap]
    simp only [Ap, map_sub, map_pow, h1, h2, h3]
    simp [Mb, Ma]
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, hmap, Algebra.norm_eq_matrix_det bas]

/-- Norm polynomial `F(T) = Norm_{K/ℚ}(T - θ) ∈ ℤ[T]`. -/
private lemma exists_lin_norm_poly {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) :
    ∃ F : ℤ[X], ∀ m : ℤ, F.eval m = Algebra.norm ℤ ((m : 𝓞 K) - θ) := by
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let bas : Module.Basis ι ℤ (𝓞 K) := Module.Free.chooseBasis ℤ (𝓞 K)
  let Mθ : Matrix ι ι ℤ := Algebra.leftMulMatrix bas θ
  let CMap : ℤ →+* ℤ[X] := Polynomial.C
  let Ap : Matrix ι ι ℤ[X] := (Polynomial.X : ℤ[X]) • (1 : Matrix ι ι ℤ[X]) - Mθ.map CMap
  refine ⟨Ap.det, fun m => ?_⟩
  have hmap : (Polynomial.evalRingHom m).mapMatrix Ap =
      Algebra.leftMulMatrix bas ((m : 𝓞 K) - θ) := by
    have h1 : (Polynomial.evalRingHom m).mapMatrix
        ((Polynomial.X : ℤ[X]) • (1 : Matrix ι ι ℤ[X])) =
        Algebra.leftMulMatrix bas (m : 𝓞 K) := by
      rw [map_intCast, ← zsmul_one m]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [RingHom.mapMatrix_apply]
      · simp [RingHom.mapMatrix_apply, hij]
    have h2 : (Polynomial.evalRingHom m).mapMatrix (Mθ.map CMap) = Mθ := by
      ext i j; simp [RingHom.mapMatrix_apply, CMap]
    simp only [Ap, map_sub, h1, h2]
    simp [Mθ]
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, hmap, Algebra.norm_eq_matrix_det bas]

/-- Absolute value of the integer norm equals the product of complex embedding norms. -/
private lemma norm_natAbs_eq_prod_embeddings {K : Type*} [Field K] [NumberField K] (x : 𝓞 K) :
    ((Algebra.norm ℤ x).natAbs : ℝ) = ∏ σ : K →+* ℂ, ‖σ (x : K)‖ := by
  have h1 : ((Algebra.norm ℤ x : ℚ) : ℂ) = ∏ σ : K →+* ℂ, σ (x : K) := by
    rw [Algebra.coe_norm_int]
    change algebraMap ℚ ℂ (Algebra.norm ℚ (x : K)) = _
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K)]
    exact (Equiv.prod_comp (RingHom.equivRatAlgHom K ℂ) (fun σ : K →ₐ[ℚ] ℂ => σ (x : K))).symm
  have h2 := congrArg (fun z : ℂ => ‖z‖) h1
  rw [norm_prod] at h2
  rw [← h2, Rat.cast_intCast, Complex.norm_intCast]
  have habs : ((Algebra.norm ℤ x).natAbs : ℤ) = |Algebra.norm ℤ x| := Int.natCast_natAbs _
  have hcast := congrArg (Int.cast : ℤ → ℝ) habs
  rw [Int.cast_natCast, Int.cast_abs] at hcast
  exact hcast

/-- In a number field `K`, there exists a complex embedding `K →+* ℂ`. -/
private lemma nonempty_complex_embeddings (K : Type*) [Field K] [NumberField K] :
    Nonempty (K →+* ℂ) := by
  have hcard : Fintype.card (K →+* ℂ) = Module.finrank ℚ K :=
    NumberField.Embeddings.card K ℂ
  have hpos : 0 < Fintype.card (K →+* ℂ) := by
    rw [hcard]
    exact Module.finrank_pos
  exact Fintype.card_pos_iff.mp hpos

/-- For `x : 𝓞 K` nonzero, `Algebra.norm ℤ x ≠ 0`. -/
private lemma int_norm_ne_zero {K : Type*} [Field K] [NumberField K] {x : 𝓞 K} (hx : x ≠ 0) :
    Algebra.norm ℤ x ≠ 0 := by
  intro h0
  have hreal : ((Algebra.norm ℤ x).natAbs : ℝ) = 0 := by simp [h0]
  rw [norm_natAbs_eq_prod_embeddings] at hreal
  obtain ⟨σ, _, hσ⟩ := Finset.prod_eq_zero_iff.mp hreal
  have hxK : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
  exact hxK (σ.injective (by simpa using norm_eq_zero.mp hσ))

/-- Unboundedness of `|Norm_{K/ℚ}((m - b)^2 - a)|` along multiples of `step > 0`. -/
private lemma quad_norm_unbounded {K : Type*} [Field K] [NumberField K] (b a : 𝓞 K)
    (step : ℤ) (B : ℕ) (hstep : 0 < step) :
    ∃ k : ℤ, B < (Algebra.norm ℤ ((((k * step : ℤ) : 𝓞 K) - b) ^ 2 - a)).natAbs := by
  have : Nonempty (K →+* ℂ) := nonempty_complex_embeddings K
  have hfin : (Finset.univ : Finset (K →+* ℂ)).Nonempty := Finset.univ_nonempty
  set R : ℝ := (Finset.univ : Finset (K →+* ℂ)).sup' hfin (fun σ => ‖σ (b : K)‖ + ‖σ (a : K)‖) + 1
  have hR_pos : 0 < R := by
    obtain ⟨σ₀⟩ := ‹Nonempty (K →+* ℂ)›
    have hle := Finset.le_sup' (f := fun σ : K →+* ℂ => ‖σ (b : K)‖ + ‖σ (a : K)‖) (Finset.mem_univ σ₀)
    have : 0 ≤ ‖σ₀ (b : K)‖ + ‖σ₀ (a : K)‖ := by positivity
    linarith
  obtain ⟨kNat, hkNat⟩ := exists_nat_gt (2 * R + (B : ℝ) + 2)
  refine ⟨(kNat : ℤ), ?_⟩
  have hstep1 : (1 : ℝ) ≤ (step : ℝ) := by exact_mod_cast hstep
  have hm_ge : 2 * R + (B : ℝ) + 2 < ((kNat : ℤ) * step : ℝ) := by
    have hk_pos : (0 : ℝ) < (kNat : ℝ) := by linarith
    have : (kNat : ℝ) * 1 ≤ (kNat : ℝ) * (step : ℝ) :=
      mul_le_mul_of_nonneg_left hstep1 hk_pos.le
    push_cast
    linarith
  have hfactor : ∀ σ : K →+* ℂ,
      ((B : ℝ) + 1) ≤ ‖σ ((((((kNat : ℤ) * step : ℤ) : 𝓞 K) - b) ^ 2 - a : 𝓞 K) : K)‖ := by
    intro σ
    have hσ_le : ‖σ (b : K)‖ + ‖σ (a : K)‖ ≤ R - 1 := by
      have := Finset.le_sup' (f := fun τ : K →+* ℂ => ‖τ (b : K)‖ + ‖τ (a : K)‖) (Finset.mem_univ σ)
      linarith
    have hb_le : ‖σ (b : K)‖ ≤ R - 1 := by linarith [norm_nonneg (σ (a : K))]
    have ha_le : ‖σ (a : K)‖ ≤ R - 1 := by linarith [norm_nonneg (σ (b : K))]
    have hlin : R + (B : ℝ) + 2 ≤ ‖σ (((((kNat : ℤ) * step : ℤ) : 𝓞 K) - b : 𝓞 K) : K)‖ := by
      have hcast : σ (((((kNat : ℤ) * step : ℤ) : 𝓞 K) - b : 𝓞 K) : K) =
          (((kNat : ℤ) * step : ℝ) : ℂ) - σ (b : K) := by
        simp [map_sub, map_mul, map_intCast]
      rw [hcast]
      have htri := norm_sub_norm_le (((kNat : ℤ) * step : ℝ) : ℂ) (σ (b : K))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at htri
      linarith
    have hsq : (R + (B : ℝ) + 2) ^ 2 ≤ ‖σ (((((kNat : ℤ) * step : ℤ) : 𝓞 K) - b : 𝓞 K) : K) ^ 2‖ := by
      rw [norm_pow]
      nlinarith
    have hcast2 : σ ((((((kNat : ℤ) * step : ℤ) : 𝓞 K) - b) ^ 2 - a : 𝓞 K) : K) =
        σ (((((kNat : ℤ) * step : ℤ) : 𝓞 K) - b : 𝓞 K) : K) ^ 2 - σ (a : K) := by
      simp [map_sub, map_pow]
    rw [hcast2]
    have htri2 := norm_sub_norm_le (σ (((((kNat : ℤ) * step : ℤ) : 𝓞 K) - b : 𝓞 K) : K) ^ 2) (σ (a : K))
    have hquad_big : (B : ℝ) + 1 + R ≤ (R + (B : ℝ) + 2) ^ 2 := by nlinarith
    linarith
  have hprod : ((B : ℝ) + 1) ≤
      ∏ σ : K →+* ℂ, ‖σ ((((((kNat : ℤ) * step : ℤ) : 𝓞 K) - b) ^ 2 - a : 𝓞 K) : K)‖ := by
    calc ((B : ℝ) + 1)
        ≤ ((B : ℝ) + 1) ^ (Finset.univ : Finset (K →+* ℂ)).card :=
          le_self_pow₀ (by have : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B; linarith) hfin.card_pos.ne'
      _ = ∏ _σ : K →+* ℂ, ((B : ℝ) + 1) := by simp
      _ ≤ ∏ σ : K →+* ℂ, ‖σ ((((((kNat : ℤ) * step : ℤ) : 𝓞 K) - b) ^ 2 - a : 𝓞 K) : K)‖ :=
          Finset.prod_le_prod (fun _ _ => by positivity) (fun σ _ => hfactor σ)
  rw [← norm_natAbs_eq_prod_embeddings] at hprod
  have hlt : (B : ℝ) < ((Algebra.norm ℤ (((((kNat : ℤ) * step : ℤ) : 𝓞 K) - b) ^ 2 - a)).natAbs : ℝ) := by
    linarith
  exact_mod_cast hlt

/-- Unboundedness of `|Norm_{K/ℚ}(m - θ)|` along multiples of `step > 0`. -/
private lemma lin_norm_unbounded {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (step : ℤ) (B : ℕ) (hstep : 0 < step) :
    ∃ k : ℤ, B < (Algebra.norm ℤ (((k * step : ℤ) : 𝓞 K) - θ)).natAbs := by
  have : Nonempty (K →+* ℂ) := nonempty_complex_embeddings K
  have hfin : (Finset.univ : Finset (K →+* ℂ)).Nonempty := Finset.univ_nonempty
  set R : ℝ := (Finset.univ : Finset (K →+* ℂ)).sup' hfin (fun σ => ‖σ (θ : K)‖) + 1
  have hR_pos : 0 < R := by
    obtain ⟨σ₀⟩ := ‹Nonempty (K →+* ℂ)›
    have hle := Finset.le_sup' (f := fun σ : K →+* ℂ => ‖σ (θ : K)‖) (Finset.mem_univ σ₀)
    linarith [norm_nonneg (σ₀ (θ : K))]
  obtain ⟨kNat, hkNat⟩ := exists_nat_gt (R + (B : ℝ) + 1)
  refine ⟨(kNat : ℤ), ?_⟩
  have hstep1 : (1 : ℝ) ≤ (step : ℝ) := by exact_mod_cast hstep
  have hm_ge : R + (B : ℝ) + 1 < ((kNat : ℤ) * step : ℝ) := by
    have hk_pos : (0 : ℝ) < (kNat : ℝ) := by linarith
    have : (kNat : ℝ) * 1 ≤ (kNat : ℝ) * (step : ℝ) :=
      mul_le_mul_of_nonneg_left hstep1 hk_pos.le
    push_cast
    linarith
  have hfactor : ∀ σ : K →+* ℂ,
      ((B : ℝ) + 1) ≤ ‖σ (((((kNat : ℤ) * step : ℤ) : 𝓞 K) - θ : 𝓞 K) : K)‖ := by
    intro σ
    have hθ_le : ‖σ (θ : K)‖ ≤ R - 1 := by
      have := Finset.le_sup' (f := fun τ : K →+* ℂ => ‖τ (θ : K)‖) (Finset.mem_univ σ)
      linarith
    have hcast : σ (((((kNat : ℤ) * step : ℤ) : 𝓞 K) - θ : 𝓞 K) : K) =
        (((kNat : ℤ) * step : ℝ) : ℂ) - σ (θ : K) := by
      simp [map_sub, map_mul, map_intCast]
    rw [hcast]
    have htri := norm_sub_norm_le (((kNat : ℤ) * step : ℝ) : ℂ) (σ (θ : K))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at htri
    linarith
  have hprod : ((B : ℝ) + 1) ≤
      ∏ σ : K →+* ℂ, ‖σ (((((kNat : ℤ) * step : ℤ) : 𝓞 K) - θ : 𝓞 K) : K)‖ := by
    calc ((B : ℝ) + 1)
        ≤ ((B : ℝ) + 1) ^ (Finset.univ : Finset (K →+* ℂ)).card :=
          le_self_pow₀ (by have : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B; linarith) hfin.card_pos.ne'
      _ = ∏ _σ : K →+* ℂ, ((B : ℝ) + 1) := by simp
      _ ≤ ∏ σ : K →+* ℂ, ‖σ (((((kNat : ℤ) * step : ℤ) : 𝓞 K) - θ : 𝓞 K) : K)‖ :=
          Finset.prod_le_prod (fun _ _ => by positivity) (fun σ _ => hfactor σ)
  rw [← norm_natAbs_eq_prod_embeddings] at hprod
  have hlt : (B : ℝ) < ((Algebra.norm ℤ ((((kNat : ℤ) * step : ℤ) : 𝓞 K) - θ)).natAbs : ℝ) := by
    linarith
  exact_mod_cast hlt

/-- Valuation count at a nonzero prime ideal `P` of `𝓞 K`. -/
private noncomputable def pVal {K : Type*} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) (y : 𝓞 K) : ℕ :=
  (normalizedFactors (Ideal.span {y})).count P

private lemma pVal_mul {K : Type*} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) :
    pVal P (x * y) = pVal P x + pVal P y := by
  unfold pVal
  rw [← Ideal.span_singleton_mul_span_singleton,
    normalizedFactors_mul (by rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx)
      (by rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hy),
    Multiset.count_add]

private lemma pVal_pow {K : Type*} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) {x : 𝓞 K} (hx : x ≠ 0) (n : ℕ) :
    pVal P (x ^ n) = n * pVal P x := by
  induction n with
  | zero =>
    unfold pVal
    simp [Ideal.span_singleton_one, ← Ideal.one_eq_top]
  | succ k ih =>
    rw [pow_succ, pVal_mul P (pow_ne_zero k hx) hx, ih]
    ring

private lemma pVal_eq_zero_of_notMem {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (_hP : P.IsPrime) (_hP0 : P ≠ ⊥) {x : 𝓞 K} (_hx : x ≠ 0) (hxP : x ∉ P) :
    pVal P x = 0 := by
  unfold pVal
  rw [Multiset.count_eq_zero]
  intro hmem
  have hdvd : P ∣ Ideal.span {x} := dvd_of_mem_normalizedFactors hmem
  exact hxP (P.span_singleton_le_iff_mem.mp (Ideal.le_of_dvd hdvd))

private lemma pVal_eq_one_of_mem_not_sq {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) {x : 𝓞 K} (_hx : x ≠ 0)
    (hx1 : x ∈ P) (hx2 : x ∉ P ^ 2) :
    pVal P x = 1 := by
  unfold pVal
  have hPirr : Irreducible P := (Ideal.prime_of_isPrime hP0 hP).irreducible
  have hd1 : P ^ 1 ∣ Ideal.span {x} := by
    rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hx1
  have hd2 : ¬ P ^ 2 ∣ Ideal.span {x} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hx2
  exact count_normalizedFactors_eq hPirr (normalize_eq P) hd1 hd2

private lemma pVal_int_eq_factorization {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hP_under : P.under ℤ = Ideal.span {(p : ℤ)})
    (hval_p : pVal P (p : 𝓞 K) = 1)
    {n : ℤ} (hn : n ≠ 0) :
    pVal P (n : 𝓞 K) = n.natAbs.factorization p := by
  set k : ℕ := n.natAbs.factorization p
  set m : ℕ := n.natAbs / p ^ k
  have hdvd_pk : p ^ k ∣ n.natAbs := Nat.ordProj_dvd n.natAbs p
  have hm_mul : p ^ k * m = n.natAbs := Nat.mul_div_cancel' hdvd_pk
  have hnatAbs_pos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hm_ne : m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm_mul; omega
  have hp_not_dvd_m : ¬ p ∣ m := by
    intro hpm
    have hpk1 : p ^ (k + 1) ∣ n.natAbs := by
      rw [← hm_mul, pow_succ]
      exact mul_dvd_mul_left (p ^ k) hpm
    have hle := (hp.pow_dvd_iff_le_factorization hnatAbs_pos.ne').mp hpk1
    omega
  have hm_not_P : (m : 𝓞 K) ∉ P := by
    intro hmP
    have hmZ : (m : ℤ) ∈ P.under ℤ := by simpa [Ideal.mem_comap] using hmP
    rw [hP_under, Ideal.mem_span_singleton] at hmZ
    exact hp_not_dvd_m (Int.natCast_dvd_natCast.mp hmZ)
  have hval_abs : pVal P (n.natAbs : 𝓞 K) = k := by
    have hcast : (n.natAbs : 𝓞 K) = (p : 𝓞 K) ^ k * (m : 𝓞 K) := by
      exact_mod_cast hm_mul.symm
    rw [hcast, pVal_mul P (pow_ne_zero k (by exact_mod_cast hp.ne_zero)) (by exact_mod_cast hm_ne),
      pVal_pow P (by exact_mod_cast hp.ne_zero) k, hval_p, mul_one,
      pVal_eq_zero_of_notMem hP hP0 (by exact_mod_cast hm_ne) hm_not_P, add_zero]
  have hspan_eq : Ideal.span {(n : 𝓞 K)} = Ideal.span {(n.natAbs : 𝓞 K)} := by
    rcases Int.natAbs_eq n with h | h
    · have : (n : 𝓞 K) = (n.natAbs : 𝓞 K) := by
        simpa using congrArg (Int.cast : ℤ → 𝓞 K) h
      rw [this]
    · have : (n : 𝓞 K) = -(n.natAbs : 𝓞 K) := by
        simpa using congrArg (Int.cast : ℤ → 𝓞 K) h
      rw [this, Ideal.span_singleton_neg]
  change (normalizedFactors (Ideal.span {(n : 𝓞 K)})).count P = k
  rw [hspan_eq]
  exact hval_abs

/-- If `p` is unramified in `𝓞 K`, `P₁` is a maximal ideal above `p`, and `w ∈ P₁ \ p 𝓞 K`,
then there exists a second distinct maximal ideal `P₂ ≠ P₁` above `p`. -/
private lemma exists_second_prime_above {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (hp_discr : ¬ (p : ℤ) ∣ NumberField.discr K)
    {P₁ : Ideal (𝓞 K)} (hP₁ : P₁.IsMaximal) (hP₁_under : P₁.under ℤ = Ideal.span {(p : ℤ)})
    {w : 𝓞 K} (hw_P₁ : w ∈ P₁) (hw_not_p : w ∉ Ideal.span {(p : 𝓞 K)}) :
    ∃ P₂ : Ideal (𝓞 K), P₂.IsMaximal ∧ P₂ ≠ P₁ ∧ P₂.under ℤ = Ideal.span {(p : ℤ)} := by
  have : P₁.IsMaximal := hP₁
  have : P₁.IsPrime := hP₁.isPrime
  have hpZ_prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hunr : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hpZ_prime).mp hp_discr
  have : P₁.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hP₁_under.symm⟩
  have hmap_p : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    simp [Ideal.map_span]
  have hp_span_ne_bot : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hcount1 : (normalizedFactors (Ideal.span {(p : 𝓞 K)})).count P₁ = 1 := by
    have hram1 : P₁.ramificationIdx ℤ = 1 := hunr.ramificationIdx_eq_one inferInstance
    have hfc := IsDedekindDomain.ramificationIdx_eq_factors_count
      (R := ℤ) (S := 𝓞 K) (p := Ideal.span {(p : ℤ)}) (q := P₁)
      (by rw [hmap_p]; exact hp_span_ne_bot)
    rw [hmap_p, UniqueFactorizationMonoid.factors_eq_normalizedFactors] at hfc
    omega
  have hex : ∃ P₂ ∈ normalizedFactors (Ideal.span {(p : 𝓞 K)}), P₂ ≠ P₁ := by
    by_contra hall
    have hall' : ∀ Q ∈ normalizedFactors (Ideal.span {(p : 𝓞 K)}), Q = P₁ :=
      fun Q hQ => Classical.byContradiction fun hne => hall ⟨Q, hQ, hne⟩
    have hfs : normalizedFactors (Ideal.span {(p : 𝓞 K)}) = {P₁} := by
      ext Q
      by_cases hQ : Q = P₁
      · subst hQ
        simp [hcount1]
      · rw [Multiset.count_singleton, if_neg hQ, Multiset.count_eq_zero]
        intro hmem
        exact hQ (hall' Q hmem)
    have hprod := prod_normalizedFactors hp_span_ne_bot
    rw [hfs, Multiset.prod_singleton, associated_iff_eq] at hprod
    exact hw_not_p (hprod ▸ hw_P₁)
  obtain ⟨P₂, hP₂_mem, hP₂_ne⟩ := hex
  have hP₂_prime_elem : Prime P₂ := prime_of_normalized_factor P₂ hP₂_mem
  have hP₂_ne_bot : P₂ ≠ ⊥ := hP₂_prime_elem.ne_zero
  have hP₂_isPrime : P₂.IsPrime := Ideal.isPrime_of_prime hP₂_prime_elem
  have hP₂_max : P₂.IsMaximal := hP₂_isPrime.isMaximal hP₂_ne_bot
  have hP₂_dvd : P₂ ∣ Ideal.span {(p : 𝓞 K)} := dvd_of_mem_normalizedFactors hP₂_mem
  have hp_mem_P₂ : (p : 𝓞 K) ∈ P₂ := P₂.span_singleton_le_iff_mem.mp (Ideal.le_of_dvd hP₂_dvd)
  have hp_under_le : Ideal.span {(p : ℤ)} ≤ P₂.under ℤ := by
    rw [Ideal.span_singleton_le_iff_mem]
    simpa [Ideal.mem_comap] using hp_mem_P₂
  have hpZ_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hpZ_prime.ne_zero).mpr hpZ_prime).isMaximal
      (by simpa using hpZ_prime.ne_zero)
  have hP₂_under_ne_top : P₂.under ℤ ≠ ⊤ := by
    have : P₂.IsPrime := hP₂_isPrime
    exact (Ideal.IsPrime.comap (algebraMap ℤ (𝓞 K))).ne_top
  have hP₂_under : P₂.under ℤ = Ideal.span {(p : ℤ)} :=
    (hpZ_max.eq_of_le hP₂_under_ne_top hp_under_le).symm
  exact ⟨P₂, hP₂_max, hP₂_ne, hP₂_under⟩

/-- Given an unramified prime `p > 2` in `𝓞 K` with two distinct maximal ideals `P₁ ≠ P₂` lying
over `p`, an element `a ∈ 𝓞 K` not in `P₁` or `P₂`, and `u ∈ 𝓞 K` with `u^2 - a ∈ P₁`, we
obtain a contradiction with the hypothesis `hrep`. -/
private lemma contradiction_of_split_prime {K : Type*} [Field K] [NumberField K]
    (a : 𝓞 K)
    (hrep : ∀ (x y : K),
      let c := x ^ 2 - (a : K) * y ^ 2
      ((∀ σ : K →+* ℝ, 0 < σ c) ∨ (∀ σ : K →+* ℝ, σ c < 0)) →
      ∃ (r : ℚ) (k : K), c = (r : K) * k ^ 2)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hp_discr : ¬ (p : ℤ) ∣ NumberField.discr K)
    (P₁ P₂ : Ideal (𝓞 K)) (hP₁ : P₁.IsMaximal) (hP₂ : P₂.IsMaximal) (hne : P₁ ≠ P₂)
    (hP₁_under : P₁.under ℤ = Ideal.span {(p : ℤ)})
    (hP₂_under : P₂.under ℤ = Ideal.span {(p : ℤ)})
    (ha₁ : a ∉ P₁) (ha₂ : a ∉ P₂)
    (u : 𝓞 K) (hu : u ^ 2 - a ∈ P₁) : False := by
  have : P₁.IsMaximal := hP₁
  have : P₂.IsMaximal := hP₂
  have : P₁.IsPrime := hP₁.isPrime
  have : P₂.IsPrime := hP₂.isPrime
  have hpZ_prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp_mem_P₁ : (p : 𝓞 K) ∈ P₁ := by
    have : (p : ℤ) ∈ P₁.under ℤ := by rw [hP₁_under]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using this
  have hp_mem_P₂ : (p : 𝓞 K) ∈ P₂ := by
    have : (p : ℤ) ∈ P₂.under ℤ := by rw [hP₂_under]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using this
  have hP₁_ne_bot : P₁ ≠ ⊥ := by
    intro hbot; rw [hbot] at hp_mem_P₁
    exact hp.ne_zero (by exact_mod_cast Ideal.mem_bot.mp hp_mem_P₁)
  have hP₂_ne_bot : P₂ ≠ ⊥ := by
    intro hbot; rw [hbot] at hp_mem_P₂
    exact hp.ne_zero (by exact_mod_cast Ideal.mem_bot.mp hp_mem_P₂)
  have hunr : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hpZ_prime).mp hp_discr
  have : P₁.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hP₁_under.symm⟩
  have : P₂.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hP₂_under.symm⟩
  have hmap_p : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    simp [Ideal.map_span]
  have hp_span_ne_bot : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hval_p : ∀ (P : Ideal (𝓞 K)) [P.IsPrime], P.LiesOver (Ideal.span {(p : ℤ)}) →
      pVal P (p : 𝓞 K) = 1 := by
    intro P hPp hlo
    have hram1 : P.ramificationIdx ℤ = 1 := hunr.ramificationIdx_eq_one hlo
    have hfc := IsDedekindDomain.ramificationIdx_eq_factors_count
      (R := ℤ) (S := 𝓞 K) (p := Ideal.span {(p : ℤ)}) (q := P)
      (by rw [hmap_p]; exact hp_span_ne_bot)
    rw [hmap_p, UniqueFactorizationMonoid.factors_eq_normalizedFactors] at hfc
    unfold pVal
    omega
  have hval_p1 : pVal P₁ (p : 𝓞 K) = 1 := hval_p P₁ inferInstance
  have hval_p2 : pVal P₂ (p : 𝓞 K) = 1 := hval_p P₂ inferInstance
  -- Step 1: Adjust `u` to `u₁` with `u₁^2 - a ∈ P₁` and `u₁^2 - a ∉ P₁^2`.
  have hu_not_P₁ : u ∉ P₁ := by
    intro huP
    have : a = u ^ 2 - (u ^ 2 - a) := by ring
    rw [this] at ha₁
    exact ha₁ (P₁.sub_mem (P₁.pow_mem_of_mem huP 2 (by norm_num)) hu)
  have h2_not_P₁ : (2 : 𝓞 K) ∉ P₁ := by
    intro h2P
    have h2Z : (2 : ℤ) ∈ P₁.under ℤ := by simpa [Ideal.mem_comap] using h2P
    rw [hP₁_under, Ideal.mem_span_singleton] at h2Z
    have h2N : p ∣ 2 := Int.natCast_dvd_natCast.mp h2Z
    have := Nat.le_of_dvd (by norm_num) h2N
    omega
  have h2u_not_P₁ : (2 : 𝓞 K) * u ∉ P₁ := fun h =>
    (hP₁.isPrime.mem_or_mem h).elim h2_not_P₁ hu_not_P₁
  have hP₁_sq_lt : P₁ ^ 2 < P₁ := by
    refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) ?_
    intro heq
    have hPirr := (Ideal.prime_of_isPrime hP₁_ne_bot hP₁.isPrime).irreducible
    have h1 : (normalizedFactors (P₁ ^ 2)).count P₁ = 2 := by
      rw [normalizedFactors_pow, normalizedFactors_irreducible hPirr, normalize_eq,
        Multiset.count_nsmul, Multiset.count_singleton_self]
    have h2 : (normalizedFactors P₁).count P₁ = 1 := by
      rw [normalizedFactors_irreducible hPirr, normalize_eq, Multiset.count_singleton_self]
    rw [heq] at h1
    omega
  obtain ⟨π, hπ_mem, hπ_not_sq⟩ := SetLike.exists_of_lt hP₁_sq_lt
  obtain ⟨u₁, hu₁_mem, hu₁_not_sq⟩ : ∃ u₁ : 𝓞 K, u₁ ^ 2 - a ∈ P₁ ∧ u₁ ^ 2 - a ∉ P₁ ^ 2 := by
    by_cases hsq : u ^ 2 - a ∈ P₁ ^ 2
    · refine ⟨u + π, ?_, ?_⟩
      · have : (u + π) ^ 2 - a = (u ^ 2 - a) + (2 * u + π) * π := by ring
        rw [this]
        exact P₁.add_mem hu (P₁.mul_mem_left _ hπ_mem)
      · intro hmem2
        have hdiff : (2 : 𝓞 K) * u * π = ((u + π) ^ 2 - a) - (u ^ 2 - a) - π ^ 2 := by ring
        have h2uπ : (2 : 𝓞 K) * u * π ∈ P₁ ^ 2 := by
          rw [hdiff]
          exact (P₁ ^ 2).sub_mem ((P₁ ^ 2).sub_mem hmem2 hsq) (Ideal.pow_mem_pow hπ_mem 2)
        have hle : Ideal.span {(2 : 𝓞 K) * u} * Ideal.span {π} ≤ P₁ ^ 2 := by
          rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
          exact h2uπ
        have hdvd : P₁ ^ 2 ∣ Ideal.span {(2 : 𝓞 K) * u} * Ideal.span {π} :=
          Ideal.dvd_iff_le.mpr hle
        have hsup1 : P₁ ⊔ Ideal.span {(2 : 𝓞 K) * u} = ⊤ := by
          by_contra hnt
          have heq := hP₁.eq_of_le hnt le_sup_left
          exact h2u_not_P₁ (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        have hcop : IsCoprime (P₁ ^ 2) (Ideal.span {(2 : 𝓞 K) * u}) :=
          IsCoprime.pow_left (Ideal.isCoprime_iff_sup_eq.mpr hsup1)
        have hdvd_π : P₁ ^ 2 ∣ Ideal.span {π} := hcop.dvd_of_dvd_mul_left hdvd
        exact hπ_not_sq ((P₁ ^ 2).span_singleton_le_iff_mem.mp (Ideal.le_of_dvd hdvd_π))
    · exact ⟨u, hu, hsq⟩
  -- Step 2: Combine `x₀ ≡ u₁ [P₁^2]` and `x₀ ≡ 0 [P₂]` using `P₁^2 ⊔ P₂ = ⊤`.
  have hsup12 : P₁ ⊔ P₂ = ⊤ := by
    by_contra hnt
    have h1 : P₁ = P₁ ⊔ P₂ := hP₁.eq_of_le hnt le_sup_left
    have h2 : P₂ = P₁ ⊔ P₂ := hP₂.eq_of_le hnt le_sup_right
    exact hne (h1.trans h2.symm)
  have hsup_top : P₁ ^ 2 ⊔ P₂ = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp (IsCoprime.pow_left (Ideal.isCoprime_iff_sup_eq.mpr hsup12))
  have h1_mem : (1 : 𝓞 K) ∈ P₁ ^ 2 ⊔ P₂ := by rw [hsup_top]; trivial
  obtain ⟨α, hα, β, hβ, hαβ⟩ := Submodule.mem_sup.mp h1_mem
  set x₀ : 𝓞 K := β * u₁
  -- Step 3: Shift by `M * p^2` to make `x^2 - a` totally positive.
  have : Nonempty (K →+* ℂ) := nonempty_complex_embeddings K
  have hfin : (Finset.univ : Finset (K →+* ℂ)).Nonempty := Finset.univ_nonempty
  set B : ℝ := (Finset.univ : Finset (K →+* ℂ)).sup' hfin (fun σ => ‖σ (x₀ : K)‖ + ‖σ (a : K)‖) + 2
  obtain ⟨M, hM⟩ := exists_nat_gt B
  set x : 𝓞 K := x₀ + (M : 𝓞 K) * (p : 𝓞 K) ^ 2
  have hp2_mem_P₁2 : (p : 𝓞 K) ^ 2 ∈ P₁ ^ 2 := Ideal.pow_mem_pow hp_mem_P₁ 2
  have hp2_mem_P₂ : (p : 𝓞 K) ^ 2 ∈ P₂ := P₂.pow_mem_of_mem hp_mem_P₂ 2 (by norm_num)
  have hx_sub_u₁ : x - u₁ ∈ P₁ ^ 2 := by
    have : x - u₁ = (M : 𝓞 K) * (p : 𝓞 K) ^ 2 - α * u₁ := by
      have hβ1 : β = 1 - α := eq_sub_of_add_eq' hαβ
      simp only [x, x₀, hβ1]
      ring
    rw [this]
    exact (P₁ ^ 2).sub_mem ((P₁ ^ 2).mul_mem_left _ hp2_mem_P₁2) ((P₁ ^ 2).mul_mem_right _ hα)
  have hx_mem_P₂ : x ∈ P₂ :=
    P₂.add_mem (P₂.mul_mem_right _ hβ) (P₂.mul_mem_left _ hp2_mem_P₂)
  set c : 𝓞 K := x ^ 2 - a
  have hc_sub : c - (u₁ ^ 2 - a) ∈ P₁ ^ 2 := by
    have : c - (u₁ ^ 2 - a) = (x + u₁) * (x - u₁) := by simp only [c]; ring
    rw [this]
    exact (P₁ ^ 2).mul_mem_left _ hx_sub_u₁
  have hc_mem_P₁ : c ∈ P₁ := by
    have : c = (c - (u₁ ^ 2 - a)) + (u₁ ^ 2 - a) := by ring
    rw [this]
    exact P₁.add_mem (Ideal.pow_le_self (by norm_num) hc_sub) hu₁_mem
  have hc_not_P₁2 : c ∉ P₁ ^ 2 := by
    intro hmem
    have : u₁ ^ 2 - a = c - (c - (u₁ ^ 2 - a)) := by ring
    rw [this] at hu₁_not_sq
    exact hu₁_not_sq ((P₁ ^ 2).sub_mem hmem hc_sub)
  have hc_not_P₂ : c ∉ P₂ := by
    intro hmem
    have : a = x ^ 2 - c := by simp only [c]; ring
    rw [this] at ha₂
    exact ha₂ (P₂.sub_mem (P₂.pow_mem_of_mem hx_mem_P₂ 2 (by norm_num)) hmem)
  have hc_ne : c ≠ 0 := fun h0 => hc_not_P₂ (h0 ▸ P₂.zero_mem)
  have hc_pos : ∀ σ : K →+* ℝ, 0 < σ ((x : K) ^ 2 - (a : K) * 1 ^ 2) := by
    intro σ
    set τ : K →+* ℂ := Complex.ofRealHom.comp σ
    have hτ_le : ‖τ (x₀ : K)‖ + ‖τ (a : K)‖ ≤ B - 2 := by
      have := Finset.le_sup' (f := fun φ : K →+* ℂ => ‖φ (x₀ : K)‖ + ‖φ (a : K)‖) (Finset.mem_univ τ)
      linarith
    have hnorm_x₀ : |σ (x₀ : K)| = ‖τ (x₀ : K)‖ := by
      simp [τ, Complex.norm_real, Real.norm_eq_abs]
    have hnorm_a : |σ (a : K)| = ‖τ (a : K)‖ := by
      simp [τ, Complex.norm_real, Real.norm_eq_abs]
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
      nlinarith
    have hMp2 : B < (M : ℝ) * (p : ℝ) ^ 2 := by
      have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := by positivity
      nlinarith
    have hσx : σ (x : K) = σ (x₀ : K) + (M : ℝ) * (p : ℝ) ^ 2 := by
      simp [x, map_add, map_mul, map_pow]
    have hσx_gt : |σ (a : K)| + 2 < σ (x : K) := by
      have h1 : -|σ (x₀ : K)| ≤ σ (x₀ : K) := neg_abs_le _
      linarith
    have hσa_le : σ (a : K) ≤ |σ (a : K)| := le_abs_self _
    have h1 : (|σ (a : K)| + 2) ^ 2 < σ (x : K) ^ 2 := by
      have : 0 ≤ |σ (a : K)| + 2 := by positivity
      nlinarith
    have h2 : |σ (a : K)| < (|σ (a : K)| + 2) ^ 2 := by
      have : 0 ≤ |σ (a : K)| := abs_nonneg _
      nlinarith
    simp only [one_pow, mul_one, map_sub, map_pow]
    linarith
  -- Step 4: Apply `hrep`, clear denominators, and derive a parity contradiction at `P₁` vs `P₂`.
  obtain ⟨r, k, hrk⟩ := hrep (x : K) 1 (Or.inl hc_pos)
  simp only [one_pow, mul_one] at hrk
  have hcK_eq : (c : K) = (r : K) * k ^ 2 := by simpa [c] using hrk
  obtain ⟨uK, dK, hdK_pos, hk_eq⟩ := exists_nat_mul_mem_ringOfIntegers k
  set s : ℤ := r.num
  set t : ℕ := r.den
  have ht_pos : 0 < t := r.pos
  have hr_eq : (t : K) * (r : K) = (s : K) := by
    have hq : (t : ℚ) * r = (s : ℚ) := by
      have := Rat.mul_den_eq_num r
      rw [mul_comm]
      exact this
    exact_mod_cast hq
  set lhsZ : ℤ := ((t * dK ^ 2 : ℕ) : ℤ)
  have hmain_K : (lhsZ : K) * (c : K) = (s : K) * (uK : K) ^ 2 := by
    calc (lhsZ : K) * (c : K)
        = (t : K) * ((dK : K) ^ 2 * ((r : K) * k ^ 2)) := by
          rw [hcK_eq]; simp only [lhsZ]; push_cast; ring
      _ = ((t : K) * (r : K)) * ((dK : K) * k) ^ 2 := by ring
      _ = (s : K) * (uK : K) ^ 2 := by rw [hr_eq, hk_eq]
  have hmain_O : (lhsZ : 𝓞 K) * c = (s : 𝓞 K) * uK ^ 2 := by
    apply Subtype.ext
    exact hmain_K
  have hlhsZ_ne : lhsZ ≠ 0 := by
    simp only [lhsZ]
    have : 0 < t * dK ^ 2 := mul_pos ht_pos (pow_pos hdK_pos 2)
    exact_mod_cast this.ne'
  have hlhsO_ne : (lhsZ : 𝓞 K) ≠ 0 := by exact_mod_cast hlhsZ_ne
  have hs_ne : s ≠ 0 := by
    intro hs0
    have : (lhsZ : 𝓞 K) * c = 0 := by rw [hmain_O, hs0, Int.cast_zero, zero_mul]
    exact (mul_ne_zero hlhsO_ne hc_ne) this
  have huK_ne : uK ≠ 0 := by
    intro hu0
    have : (lhsZ : 𝓞 K) * c = 0 := by rw [hmain_O, hu0]; simp
    exact (mul_ne_zero hlhsO_ne hc_ne) this
  have hsO_ne : (s : 𝓞 K) ≠ 0 := by exact_mod_cast hs_ne
  have hv1 := congrArg (pVal P₁) hmain_O
  have hv2 := congrArg (pVal P₂) hmain_O
  rw [pVal_mul P₁ hlhsO_ne hc_ne, pVal_mul P₁ hsO_ne (pow_ne_zero 2 huK_ne),
    pVal_pow P₁ huK_ne 2,
    pVal_int_eq_factorization hp hP₁.isPrime hP₁_ne_bot hP₁_under hval_p1 hlhsZ_ne,
    pVal_int_eq_factorization hp hP₁.isPrime hP₁_ne_bot hP₁_under hval_p1 hs_ne,
    pVal_eq_one_of_mem_not_sq hP₁.isPrime hP₁_ne_bot hc_ne hc_mem_P₁ hc_not_P₁2] at hv1
  rw [pVal_mul P₂ hlhsO_ne hc_ne, pVal_mul P₂ hsO_ne (pow_ne_zero 2 huK_ne),
    pVal_pow P₂ huK_ne 2,
    pVal_int_eq_factorization hp hP₂.isPrime hP₂_ne_bot hP₂_under hval_p2 hlhsZ_ne,
    pVal_int_eq_factorization hp hP₂.isPrime hP₂_ne_bot hP₂_under hval_p2 hs_ne,
    pVal_eq_zero_of_notMem hP₂.isPrime hP₂_ne_bot hc_ne hc_not_P₂] at hv2
  omega

/-- Extract a prime `p > M` and maximal ideals `P₁ ≠ P₂` above `p` from a norm polynomial
`F(m) = Norm_{K/ℚ}(g m)` and a non-membership condition `∀ p > M, ∀ m, g m ∉ span {p}`. -/
private lemma exists_split_prime_from_norm {K : Type*} [Field K] [NumberField K]
    (a : 𝓞 K) (ha : a ≠ 0)
    (g : ℤ → 𝓞 K)
    (F : ℤ[X]) (hF_eval : ∀ m : ℤ, F.eval m = Algebra.norm ℤ (g m))
    (hF0 : F.eval 0 ≠ 0)
    (hFunb : ∀ (step : ℤ) (B : ℕ), 0 < step → ∃ k : ℤ, B < (F.eval (k * step)).natAbs)
    (M : ℕ)
    (hnotp : ∀ (p : ℕ) (m : ℤ), p.Prime → M < p → g m ∉ Ideal.span {(p : 𝓞 K)}) :
    ∃ (p : ℕ) (m : ℤ) (P₁ P₂ : Ideal (𝓞 K)),
      p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ NumberField.discr K ∧
      P₁.IsMaximal ∧ P₂.IsMaximal ∧ P₁ ≠ P₂ ∧
      P₁.under ℤ = Ideal.span {(p : ℤ)} ∧ P₂.under ℤ = Ideal.span {(p : ℤ)} ∧
      a ∉ P₁ ∧ a ∉ P₂ ∧ g m ∈ P₁ := by
  set M' : ℕ := max (max (max M 2) (NumberField.discr K).natAbs) (Algebra.norm ℤ a).natAbs
  obtain ⟨p, m, hp, hp_gt, hp_dvd_F⟩ := schur_prime_dvd hF0 hFunb M'
  have hp_gt_M : M < p := lt_of_le_of_lt (le_trans (le_trans (le_max_left M 2) (le_max_left _ _)) (le_max_left _ _)) hp_gt
  have hp2 : 2 < p := lt_of_le_of_lt (le_trans (le_trans (le_max_right M 2) (le_max_left _ _)) (le_max_left _ _)) hp_gt
  have hdiscr_ne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
  have hp_discr : ¬ (p : ℤ) ∣ NumberField.discr K := by
    intro hd
    have hnat : p ∣ (NumberField.discr K).natAbs := Int.natCast_dvd.mp hd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hdiscr_ne) hnat
    have hM_ge : (NumberField.discr K).natAbs ≤ M' := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have hna_ne : Algebra.norm ℤ a ≠ 0 := int_norm_ne_zero ha
  have hp_na : ¬ p ∣ (Algebra.norm ℤ a).natAbs := by
    intro hnat
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hna_ne) hnat
    have hM_ge : (Algebra.norm ℤ a).natAbs ≤ M' := le_max_right _ _
    omega
  have hp_dvd_absNorm : p ∣ Ideal.absNorm (Ideal.span {g m}) := by
    rw [Ideal.absNorm_span_singleton, ← hF_eval m]
    exact Int.natCast_dvd.mp hp_dvd_F
  obtain ⟨P₁, hP₁_max, hP₁_under, hP₁_dvd⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp (Ideal.span {g m}) hp_dvd_absNorm
  have hgm_P₁ : g m ∈ P₁ := P₁.span_singleton_le_iff_mem.mp (Ideal.le_of_dvd hP₁_dvd)
  obtain ⟨P₂, hP₂_max, hP₂_ne, hP₂_under⟩ :=
    exists_second_prime_above hp hp_discr hP₁_max hP₁_under hgm_P₁ (hnotp p m hp hp_gt_M)
  have ha_not : ∀ (P : Ideal (𝓞 K)), P.IsMaximal → P.under ℤ = Ideal.span {(p : ℤ)} → a ∉ P := by
    intro P hPmax hPu haP
    have hle : Ideal.span {a} ≤ P := P.span_singleton_le_iff_mem.mpr haP
    have hd1 : Ideal.absNorm P ∣ Ideal.absNorm (Ideal.span {a}) :=
      Ideal.absNorm_dvd_absNorm_of_le hle
    have hp_mem_P : (p : 𝓞 K) ∈ P := by
      have : (p : ℤ) ∈ P.under ℤ := by rw [hPu]; exact Ideal.mem_span_singleton_self _
      simpa [Ideal.mem_comap] using this
    have hp_dvd_P : p ∣ Ideal.absNorm P := by
      have hP0 : P ≠ ⊥ := by
        intro hbot; rw [hbot] at hp_mem_P
        exact hp.ne_zero (by exact_mod_cast Ideal.mem_bot.mp hp_mem_P)
      have hd2 : Ideal.absNorm P ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) :=
        Ideal.absNorm_dvd_absNorm_of_le (P.span_singleton_le_iff_mem.mpr hp_mem_P)
      have hP_gt1 : 1 < Ideal.absNorm P := by
        have hne1 : Ideal.absNorm P ≠ 1 := by
          intro h1
          exact hPmax.ne_top ((Ideal.absNorm_eq_one_iff).mp h1)
        have hpos : 0 < Ideal.absNorm P :=
          Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP0)
        omega
      have hnorm_p : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ Module.finrank ℚ K := by
        rw [Ideal.absNorm_span_singleton,
          show (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) by simp, Algebra.norm_algebraMap]
        simp [NumberField.RingOfIntegers.rank]
      rw [hnorm_p] at hd2
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hP_gt1.ne'
      have hq_dvd_p : q ∣ p := hq_prime.dvd_of_dvd_pow (hq_dvd.trans hd2)
      have hqp : q = p := (hp.eq_one_or_self_of_dvd q hq_dvd_p).resolve_left hq_prime.ne_one
      exact hqp ▸ hq_dvd
    rw [Ideal.absNorm_span_singleton] at hd1
    exact hp_na (hp_dvd_P.trans hd1)
  exact ⟨p, m, P₁, P₂, hp, hp2, hp_discr, hP₁_max, hP₂_max, hP₂_ne.symm,
    hP₁_under, hP₂_under, ha_not P₁ hP₁_max hP₁_under, ha_not P₂ hP₂_max hP₂_under, hgm_P₁⟩

/-- In a number field `K` with `finrank ℚ K ≠ 1`, there exists `θ ∈ 𝓞 K` not in the `ℚ`-span of `1`. -/
private lemma exists_nonrational_int {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K ≠ 1) :
    ∃ θ : 𝓞 K, (θ : K) ∉ Submodule.span ℚ ({(1 : K)} : Set K) := by
  have hlt : Submodule.span ℚ ({(1 : K)} : Set K) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => ?_
    have h1 : Module.finrank ℚ (Submodule.span ℚ ({(1 : K)} : Set K)) = 1 :=
      finrank_span_singleton (one_ne_zero (α := K))
    have h2 : Module.finrank ℚ (⊤ : Submodule ℚ K) = Module.finrank ℚ K := finrank_top ℚ K
    rw [htop, h2] at h1
    exact hd h1
  obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt hlt
  obtain ⟨u, d, hd_pos, hdx⟩ := exists_nat_mul_mem_ringOfIntegers x
  refine ⟨u, fun hu => hx ?_⟩
  rw [← hdx] at hu
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hsmul : (d : ℚ)⁻¹ • ((d : K) * x) = x := by
    rw [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ (by exact_mod_cast hd_pos.ne')]
  rw [← hsmul]
  exact Submodule.smul_mem _ _ hu

end Helpers

end OMA.P_mo_268719

open scoped NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_268719.main := by
  intro K _ _ _ a ha hrep
  by_contra hd
  -- Scale `a` by `d^2` so `a₀ ∈ 𝓞 K \ {0}` satisfies the same representation hypothesis.
  obtain ⟨a_int, d_a, hd_a_pos, hda_eq⟩ := OMA.P_mo_268719.exists_nat_mul_mem_ringOfIntegers a
  set a₀ : 𝓞 K := (d_a : 𝓞 K) * a_int
  have ha₀K : (a₀ : K) = ((d_a : K) ^ 2) * a := by
    have hmul : (a₀ : K) = (d_a : K) * (a_int : K) := by
      simp only [a₀]
      push_cast
      rfl
    rw [hmul, ← hda_eq]
    ring
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0
    have h0K : (a₀ : K) = 0 := by rw [h0]; rfl
    rw [ha₀K] at h0K
    exact (mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast hd_a_pos.ne')) ha) h0K
  have hrep₀ : ∀ (x y : K),
      let c := x ^ 2 - (a₀ : K) * y ^ 2
      ((∀ σ : K →+* ℝ, 0 < σ c) ∨ (∀ σ : K →+* ℝ, σ c < 0)) →
      ∃ (r : ℚ) (k : K), c = (r : K) * k ^ 2 := by
    intro x y
    dsimp only
    intro hc
    have heq : x ^ 2 - (a₀ : K) * y ^ 2 = x ^ 2 - a * ((d_a : K) * y) ^ 2 := by
      rw [ha₀K]; ring
    have hc' : (∀ σ : K →+* ℝ, 0 < σ (x ^ 2 - a * ((d_a : K) * y) ^ 2)) ∨
        (∀ σ : K →+* ℝ, σ (x ^ 2 - a * ((d_a : K) * y) ^ 2) < 0) := by
      simpa [heq] using hc
    simpa [heq] using hrep x ((d_a : K) * y) hc'
  -- Case split on whether `a₀` is rational (in `span ℚ {1}`).
  by_cases ha_rat : (a₀ : K) ∈ Submodule.span ℚ ({(1 : K)} : Set K)
  · -- `a₀ ∈ ℚ`, and since `a₀ ∈ 𝓞 K`, in fact `a₀ ∈ ℤ`.
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp ha_rat
    have ha₀_eq_q : (a₀ : K) = (q : K) := by simpa [Algebra.smul_def] using hq.symm
    have hq_int : IsIntegral ℤ q := by
      have : IsIntegral ℤ ((q : K)) := ha₀_eq_q ▸ a₀.2
      exact (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp this
    obtain ⟨aZ, haZ⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    have ha₀_eq_Z : a₀ = (aZ : 𝓞 K) := by
      apply Subtype.ext
      change (a₀ : K) = ((aZ : 𝓞 K) : K)
      rw [ha₀_eq_q, ← haZ]
      simp
    -- Subcase split on whether `a₀` is a square in `K`.
    by_cases hsq : ∃ s : K, s ^ 2 = (a₀ : K)
    · -- Case B: `a₀ = s^2` for some `s ∈ 𝓞 K`.
      obtain ⟨sK, hsK⟩ := hsq
      have hs_int : IsIntegral ℤ sK := IsIntegral.of_pow (by norm_num : 0 < 2) (hsK ▸ a₀.2)
      set s : 𝓞 K := ⟨sK, hs_int⟩
      have hs_sq : s ^ 2 = a₀ := Subtype.ext hsK
      obtain ⟨θ, hθ⟩ := OMA.P_mo_268719.exists_nonrational_int hd
      have hθ_not_span : (θ : K) ∉ Submodule.span ℚ ((fun y : 𝓞 K => (y : K)) '' ({(1 : 𝓞 K)} : Set (𝓞 K))) := by
        simpa using hθ
      obtain ⟨φ, hφ1, hφθ⟩ := OMA.P_mo_268719.exists_int_linear_vanishing {(1 : 𝓞 K)} θ hθ_not_span
      have hφ1' : φ 1 = 0 := hφ1 1 (Set.mem_singleton 1)
      obtain ⟨F, hF⟩ := OMA.P_mo_268719.exists_lin_norm_poly θ
      have hθ_ne : θ ≠ 0 := fun h0 => hφθ (by rw [h0, map_zero])
      have hF0 : F.eval 0 ≠ 0 := by
        rw [hF 0]
        simpa using OMA.P_mo_268719.int_norm_ne_zero (neg_ne_zero.mpr hθ_ne)
      have hFunb : ∀ (step : ℤ) (B : ℕ), 0 < step → ∃ k : ℤ, B < (F.eval (k * step)).natAbs := by
        intro step B hstep
        obtain ⟨k, hk⟩ := OMA.P_mo_268719.lin_norm_unbounded θ step B hstep
        exact ⟨k, by rwa [hF]⟩
      have hnotp : ∀ (p : ℕ) (m : ℤ), p.Prime → (φ θ).natAbs < p →
          ((m : 𝓞 K) - θ) ∉ Ideal.span {(p : 𝓞 K)} := by
        intro p m hp hp_gt hmem
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
        have hφ_eq := congrArg φ hr
        have hφ_m : φ (m : 𝓞 K) = 0 := by
          have : (m : 𝓞 K) = m • (1 : 𝓞 K) := by simp
          rw [this, map_zsmul, hφ1', smul_zero]
        rw [map_sub, hφ_m, zero_sub, show (p : 𝓞 K) * r = (p : ℤ) • r by simp [zsmul_eq_mul],
          map_zsmul, smul_eq_mul] at hφ_eq
        have hdvd : (p : ℤ) ∣ φ θ := ⟨-(φ r), by linarith⟩
        have hnat : p ∣ (φ θ).natAbs := Int.natCast_dvd.mp hdvd
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hφθ) hnat
        omega
      obtain ⟨p, m, P₁, P₂, hp, hp2, hp_discr, hP₁, hP₂, hne, hP₁_u, hP₂_u, ha₁, ha₂, _⟩ :=
        OMA.P_mo_268719.exists_split_prime_from_norm a₀ ha₀_ne (fun m => (m : 𝓞 K) - θ)
          F hF hF0 hFunb (φ θ).natAbs hnotp
      exact OMA.P_mo_268719.contradiction_of_split_prime a₀ hrep₀ p hp hp2 hp_discr
        P₁ P₂ hP₁ hP₂ hne hP₁_u hP₂_u ha₁ ha₂ s (by rw [hs_sq, sub_self]; exact P₁.zero_mem)
    · -- Case C: `a₀ ∈ ℤ` is not a square in `K`.
      obtain ⟨θ, hθ⟩ := OMA.P_mo_268719.exists_nonrational_int hd
      obtain ⟨F, hF⟩ := OMA.P_mo_268719.exists_quad_norm_poly θ a₀
      have hθ2_ne : θ ^ 2 - a₀ ≠ 0 := by
        intro h0
        apply hsq
        refine ⟨(θ : K), ?_⟩
        have : (θ ^ 2 : 𝓞 K) = a₀ := sub_eq_zero.mp h0
        simpa using congrArg (fun z : 𝓞 K => (z : K)) this
      have hF0 : F.eval 0 ≠ 0 := by
        rw [hF 0]
        simpa using OMA.P_mo_268719.int_norm_ne_zero hθ2_ne
      have hFunb : ∀ (step : ℤ) (B : ℕ), 0 < step → ∃ k : ℤ, B < (F.eval (k * step)).natAbs := by
        intro step B hstep
        obtain ⟨k, hk⟩ := OMA.P_mo_268719.quad_norm_unbounded θ a₀ step B hstep
        exact ⟨k, by rwa [hF]⟩
      -- Find a threshold `M` so `(m - θ)^2 - a₀ ∉ span {p}` for all primes `p > M` and all `m : ℤ`.
      obtain ⟨M, hnotp⟩ : ∃ M : ℕ, ∀ (p : ℕ) (m : ℤ), p.Prime → M < p →
          (((m : 𝓞 K) - θ) ^ 2 - a₀) ∉ Ideal.span {(p : 𝓞 K)} := by
        by_cases hdep : (θ ^ 2 : K) ∈ Submodule.span ℚ ({(1 : K), (θ : K)} : Set K)
        · -- Subcase C2: `θ^2 ∈ span ℚ {1, θ}`, so `n * θ^2 = c₀ + c₁ * θ` for `n > 0`.
          rw [Submodule.mem_span_pair] at hdep
          obtain ⟨q₀, q₁, hq_eq⟩ := hdep
          set n : ℕ := q₀.den * q₁.den
          have hn_pos : 0 < n := mul_pos q₀.pos q₁.pos
          set c₀ : ℤ := q₀.num * (q₁.den : ℤ)
          set c₁ : ℤ := q₁.num * (q₀.den : ℤ)
          have hrel_K : (n : K) * (θ : K) ^ 2 = (c₀ : K) + (c₁ : K) * (θ : K) := by
            have h0 : (n : ℚ) * q₀ = (c₀ : ℚ) := by
              calc (n : ℚ) * q₀
                  = (q₀ * (q₀.den : ℚ)) * (q₁.den : ℚ) := by simp only [n]; push_cast; ring
                _ = (c₀ : ℚ) := by rw [Rat.mul_den_eq_num q₀]; simp only [c₀]; push_cast; rfl
            have h1 : (n : ℚ) * q₁ = (c₁ : ℚ) := by
              calc (n : ℚ) * q₁
                  = (q₁ * (q₁.den : ℚ)) * (q₀.den : ℚ) := by simp only [n]; push_cast; ring
                _ = (c₁ : ℚ) := by rw [Rat.mul_den_eq_num q₁]; simp only [c₁]; push_cast; rfl
            have hqK : (q₀ : K) + (q₁ : K) * (θ : K) = (θ : K) ^ 2 := by
              simpa [Algebra.smul_def] using hq_eq
            calc (n : K) * (θ : K) ^ 2
                = (n : K) * ((q₀ : K) + (q₁ : K) * (θ : K)) := by rw [hqK]
              _ = ((n : ℚ) * q₀ : ℚ) + ((n : ℚ) * q₁ : ℚ) * (θ : K) := by push_cast; ring
              _ = (c₀ : K) + (c₁ : K) * (θ : K) := by rw [h0, h1]; push_cast; rfl
          have hrel_O : (n : 𝓞 K) * θ ^ 2 = (c₀ : 𝓞 K) + (c₁ : 𝓞 K) * θ := by
            apply Subtype.ext
            exact hrel_K
          -- Discriminant `Δ = c₁^2 + 4 n c₀ - 4 n^2 aZ ≠ 0` since `a₀` is not a square in `K`.
          set Δ : ℤ := c₁ ^ 2 + 4 * (n : ℤ) * c₀ - 4 * (n : ℤ) ^ 2 * aZ
          have hΔ_ne : Δ ≠ 0 := by
            intro hΔ0
            apply hsq
            refine ⟨((2 * (n : K) * (θ : K) - (c₁ : K)) / (2 * (n : K))), ?_⟩
            have h2n_ne : (2 : K) * (n : K) ≠ 0 :=
              mul_ne_zero (by norm_num) (by exact_mod_cast hn_pos.ne')
            have hΔK : (c₁ : K) ^ 2 + 4 * (n : K) * (c₀ : K) = 4 * (n : K) ^ 2 * (a₀ : K) := by
              have h0 : (Δ : K) = 0 := by rw [hΔ0]; simp
              simp only [Δ] at h0
              rw [ha₀_eq_Z]
              push_cast at h0 ⊢
              exact sub_eq_zero.mp h0
            rw [div_pow, div_eq_iff (pow_ne_zero 2 h2n_ne)]
            calc (2 * (n : K) * (θ : K) - (c₁ : K)) ^ 2
                = 4 * (n : K) * ((n : K) * (θ : K) ^ 2) - 4 * (n : K) * (c₁ : K) * (θ : K) + (c₁ : K) ^ 2 := by ring
              _ = 4 * (n : K) * ((c₀ : K) + (c₁ : K) * (θ : K)) - 4 * (n : K) * (c₁ : K) * (θ : K) + (c₁ : K) ^ 2 := by
                  rw [hrel_K]
              _ = (c₁ : K) ^ 2 + 4 * (n : K) * (c₀ : K) := by ring
              _ = 4 * (n : K) ^ 2 * (a₀ : K) := hΔK
              _ = (a₀ : K) * (2 * (n : K)) ^ 2 := by ring
          have hθ_not1 : (θ : K) ∉ Submodule.span ℚ ((fun y : 𝓞 K => (y : K)) '' ({(1 : 𝓞 K)} : Set (𝓞 K))) := by
            simpa using hθ
          have h1_notθ : ((1 : 𝓞 K) : K) ∉ Submodule.span ℚ ((fun y : 𝓞 K => (y : K)) '' ({θ} : Set (𝓞 K))) := by
            simp only [Set.image_singleton, Submodule.mem_span_singleton, Algebra.smul_def, map_one]
            rintro ⟨r, hr⟩
            have hr' : (r : K) * (θ : K) = 1 := by simpa using hr
            have hr_ne : r ≠ 0 := by
              intro r0; rw [r0, Rat.cast_zero, zero_mul] at hr'; exact one_ne_zero hr'.symm
            apply hθ
            rw [Submodule.mem_span_singleton]
            refine ⟨r⁻¹, ?_⟩
            rw [Algebra.smul_def, mul_one, map_inv₀]
            have hrK : (r : K) ≠ 0 := by exact_mod_cast hr_ne
            calc ((algebraMap ℚ K) r)⁻¹ = (r : K)⁻¹ := by simp
              _ = (r : K)⁻¹ * ((r : K) * (θ : K)) := by rw [hr', mul_one]
              _ = (θ : K) := inv_mul_cancel_left₀ hrK _
          obtain ⟨φ, hφ1, hφθ⟩ := OMA.P_mo_268719.exists_int_linear_vanishing {(1 : 𝓞 K)} θ hθ_not1
          obtain ⟨ψ, hψθ, hψ1⟩ := OMA.P_mo_268719.exists_int_linear_vanishing {θ} (1 : 𝓞 K) h1_notθ
          have hφ1' : φ 1 = 0 := hφ1 1 (Set.mem_singleton 1)
          have hψθ' : ψ θ = 0 := hψθ θ (Set.mem_singleton θ)
          set M : ℕ := max (max (φ θ).natAbs (ψ 1).natAbs) Δ.natAbs
          refine ⟨M, fun p m hp hp_gt hmem => ?_⟩
          obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
          have hnr : (n : 𝓞 K) * (((m : 𝓞 K) - θ) ^ 2 - a₀) = (p : ℤ) • ((n : 𝓞 K) * r) := by
            rw [hr]; simp [zsmul_eq_mul]; ring
          have hexpand : (n : 𝓞 K) * (((m : 𝓞 K) - θ) ^ 2 - a₀) =
              ((n : ℤ) * (m ^ 2 - aZ) + c₀) • (1 : 𝓞 K) + (c₁ - 2 * (n : ℤ) * m) • θ := by
            have : (n : 𝓞 K) * (((m : 𝓞 K) - θ) ^ 2 - a₀) =
                (n : 𝓞 K) * ((m : 𝓞 K) ^ 2 - a₀) - 2 * (n : 𝓞 K) * (m : 𝓞 K) * θ + (n : 𝓞 K) * θ ^ 2 := by ring
            rw [this, hrel_O, ha₀_eq_Z]
            simp only [zsmul_eq_mul, mul_one]
            push_cast
            ring
          -- Apply `φ`: `p ∣ (c₁ - 2 n m) * φ θ`.
          have hφ_app := congrArg φ (hexpand.symm.trans hnr)
          rw [map_add, map_zsmul, map_zsmul, hφ1', smul_zero, zero_add, map_zsmul,
            smul_eq_mul, smul_eq_mul] at hφ_app
          have hdvd_φ : (p : ℤ) ∣ (c₁ - 2 * (n : ℤ) * m) * φ θ := ⟨φ ((n : 𝓞 K) * r), by linarith⟩
          have hp_not_φ : ¬ (p : ℤ) ∣ φ θ := by
            intro hd
            have := Nat.le_of_dvd (Int.natAbs_pos.mpr hφθ) (Int.natCast_dvd.mp hd)
            have : (φ θ).natAbs ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
            omega
          have hpZ_prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
          have hp_dvd_lin : (p : ℤ) ∣ (c₁ - 2 * (n : ℤ) * m) :=
            (hpZ_prime.dvd_or_dvd hdvd_φ).resolve_right hp_not_φ
          -- Apply `ψ`: `p ∣ (n (m^2 - aZ) + c₀) * ψ 1`.
          have hψ_app := congrArg ψ (hexpand.symm.trans hnr)
          rw [map_add, map_zsmul, map_zsmul, hψθ', smul_zero, add_zero, map_zsmul,
            smul_eq_mul, smul_eq_mul] at hψ_app
          have hdvd_ψ : (p : ℤ) ∣ ((n : ℤ) * (m ^ 2 - aZ) + c₀) * ψ 1 := ⟨ψ ((n : 𝓞 K) * r), by linarith⟩
          have hp_not_ψ : ¬ (p : ℤ) ∣ ψ 1 := by
            intro hd
            have := Nat.le_of_dvd (Int.natAbs_pos.mpr hψ1) (Int.natCast_dvd.mp hd)
            have : (ψ 1).natAbs ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
            omega
          have hp_dvd_quad : (p : ℤ) ∣ ((n : ℤ) * (m ^ 2 - aZ) + c₀) :=
            (hpZ_prime.dvd_or_dvd hdvd_ψ).resolve_right hp_not_ψ
          -- Eliminate `m`: `Δ = 4 n (n(m^2 - aZ) + c₀) - (c₁ - 2nm)^2 + 2 c₁ (c₁ - 2nm)`.
          have hΔ_id : Δ = 4 * (n : ℤ) * ((n : ℤ) * (m ^ 2 - aZ) + c₀) -
              (c₁ - 2 * (n : ℤ) * m) ^ 2 + 2 * c₁ * (c₁ - 2 * (n : ℤ) * m) := by
            simp only [Δ]; ring
          have hp_dvd_Δ : (p : ℤ) ∣ Δ := by
            rw [hΔ_id]
            exact dvd_add
              (dvd_sub (dvd_mul_of_dvd_right hp_dvd_quad _) (dvd_pow hp_dvd_lin (by norm_num)))
              (dvd_mul_of_dvd_right hp_dvd_lin _)
          have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ_ne) (Int.natCast_dvd.mp hp_dvd_Δ)
          have : Δ.natAbs ≤ M := le_max_right _ _
          omega
        · -- Subcase C1: `θ^2 ∉ span ℚ {1, θ}`.
          have hnot_span : ((θ ^ 2 : 𝓞 K) : K) ∉
              Submodule.span ℚ ((fun y : 𝓞 K => (y : K)) '' ({(1 : 𝓞 K), θ} : Set (𝓞 K))) := by
            simpa [Set.image_insert_eq, Set.image_singleton] using hdep
          obtain ⟨φ, hφS, hφ2⟩ := OMA.P_mo_268719.exists_int_linear_vanishing {(1 : 𝓞 K), θ} (θ ^ 2) hnot_span
          have hφ1 : φ 1 = 0 := hφS 1 (Set.mem_insert _ _)
          have hφθ : φ θ = 0 := hφS θ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          refine ⟨(φ (θ ^ 2)).natAbs, fun p m hp hp_gt hmem => ?_⟩
          obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
          have hexpand : ((m : 𝓞 K) - θ) ^ 2 - a₀ =
              (m ^ 2 - aZ) • (1 : 𝓞 K) + (-2 * m) • θ + θ ^ 2 := by
            rw [ha₀_eq_Z]
            simp only [zsmul_eq_mul, mul_one]
            push_cast
            ring
          have hφ_app := congrArg φ (hexpand.symm.trans hr)
          rw [map_add, map_add, map_zsmul, map_zsmul, hφ1, hφθ, smul_zero, smul_zero, zero_add, zero_add,
            show (p : 𝓞 K) * r = (p : ℤ) • r by simp [zsmul_eq_mul], map_zsmul, smul_eq_mul] at hφ_app
          have hdvd : (p : ℤ) ∣ φ (θ ^ 2) := ⟨φ r, by linarith⟩
          have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hφ2) (Int.natCast_dvd.mp hdvd)
          omega
      obtain ⟨p, m, P₁, P₂, hp, hp2, hp_discr, hP₁, hP₂, hne, hP₁_u, hP₂_u, ha₁, ha₂, hgm⟩ :=
        OMA.P_mo_268719.exists_split_prime_from_norm a₀ ha₀_ne (fun m => ((m : 𝓞 K) - θ) ^ 2 - a₀)
          F hF hF0 hFunb M hnotp
      exact OMA.P_mo_268719.contradiction_of_split_prime a₀ hrep₀ p hp hp2 hp_discr
        P₁ P₂ hP₁ hP₂ hne hP₁_u hP₂_u ha₁ ha₂ ((m : 𝓞 K) - θ) hgm
  · -- Case A: `a₀ ∉ ℚ` (`a₀ ∉ span ℚ {1}`).
    have ha_not_span : (a₀ : K) ∉ Submodule.span ℚ ((fun y : 𝓞 K => (y : K)) '' ({(1 : 𝓞 K)} : Set (𝓞 K))) := by
      simpa using ha_rat
    obtain ⟨φ, hφ1, hφa⟩ := OMA.P_mo_268719.exists_int_linear_vanishing {(1 : 𝓞 K)} a₀ ha_not_span
    have hφ1' : φ 1 = 0 := hφ1 1 (Set.mem_singleton 1)
    obtain ⟨F, hF⟩ := OMA.P_mo_268719.exists_quad_norm_poly (0 : 𝓞 K) a₀
    have hF' : ∀ m : ℤ, F.eval m = Algebra.norm ℤ ((m : 𝓞 K) ^ 2 - a₀) := by
      intro m; simpa using hF m
    have hF0 : F.eval 0 ≠ 0 := by
      rw [hF' 0]
      simpa using OMA.P_mo_268719.int_norm_ne_zero (neg_ne_zero.mpr ha₀_ne)
    have hFunb : ∀ (step : ℤ) (B : ℕ), 0 < step → ∃ k : ℤ, B < (F.eval (k * step)).natAbs := by
      intro step B hstep
      obtain ⟨k, hk⟩ := OMA.P_mo_268719.quad_norm_unbounded (0 : 𝓞 K) a₀ step B hstep
      exact ⟨k, by simpa [hF] using hk⟩
    have hnotp : ∀ (p : ℕ) (m : ℤ), p.Prime → (φ a₀).natAbs < p →
        ((m : 𝓞 K) ^ 2 - a₀) ∉ Ideal.span {(p : 𝓞 K)} := by
      intro p m hp hp_gt hmem
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
      have hφ_eq := congrArg φ hr
      have hφ_m2 : φ ((m : 𝓞 K) ^ 2) = 0 := by
        have : (m : 𝓞 K) ^ 2 = (m ^ 2) • (1 : 𝓞 K) := by simp
        rw [this, map_zsmul, hφ1', smul_zero]
      rw [map_sub, hφ_m2, zero_sub, show (p : 𝓞 K) * r = (p : ℤ) • r by simp [zsmul_eq_mul],
        map_zsmul, smul_eq_mul] at hφ_eq
      have hdvd : (p : ℤ) ∣ φ a₀ := ⟨-(φ r), by linarith⟩
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hφa) (Int.natCast_dvd.mp hdvd)
      omega
    obtain ⟨p, m, P₁, P₂, hp, hp2, hp_discr, hP₁, hP₂, hne, hP₁_u, hP₂_u, ha₁, ha₂, hgm⟩ :=
      OMA.P_mo_268719.exists_split_prime_from_norm a₀ ha₀_ne (fun m => (m : 𝓞 K) ^ 2 - a₀)
        F hF' hF0 hFunb (φ a₀).natAbs hnotp
    exact OMA.P_mo_268719.contradiction_of_split_prime a₀ hrep₀ p hp hp2 hp_discr
      P₁ P₂ hP₁ hP₂ hne hP₁_u hP₂_u ha₁ ha₂ (m : 𝓞 K) hgm
