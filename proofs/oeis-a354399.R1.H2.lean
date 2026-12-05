import OMAReductions.R_oeis_a354399_R1
import Mathlib

/-!
# Fejér asymptotics for the rescaled generating function

The generating function factors as `A(z) exp(2/(z-1))`, with `A` analytic near the
closed unit disk and `A(1) > 0`. Cauchy's formula and a Gaussian calculation at
each of the two saddle points give the coefficient asymptotics. Multiplication
by `1-z` gives the generating function of the first differences.
-/

namespace OMA.A354399Proof

open OMA.S_oeis_a354399
open Filter Topology Set Complex PowerSeries MeasureTheory Asymptotics
open scoped BigOperators

private noncomputable def taylor (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / n.factorial

/-- An absolutely convergent power series represents a holomorphic germ.
The product argument is adapted from `proofs/oeis-a141459.lean`. -/
private def Represents (p : PowerSeries ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝 0, HasSum (fun n => z ^ n * PowerSeries.coeff n p) (f z)

private theorem represents_iff {p : PowerSeries ℂ} {f : ℂ → ℂ} :
    Represents p f ↔
      HasFPowerSeriesAt f (.ofScalars ℂ fun n => PowerSeries.coeff n p) 0 := by
  rw [hasFPowerSeriesAt_iff]
  simp only [Represents, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add]

private theorem taylor_rep {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) : Represents (taylor f) f := by
  apply represents_iff.mpr
  simpa only [taylor, PowerSeries.coeff_mk] using h.hasFPowerSeriesAt

private theorem taylor_eq {p : PowerSeries ℂ} {f : ℂ → ℂ} (h : Represents p f) :
    taylor f = p := by
  have H := represents_iff.mp h
  have E := H.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries H
  ext n
  simpa only [taylor, PowerSeries.coeff_mk, FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff n) E

private theorem Represents.congr {p : PowerSeries ℂ} {f h : ℂ → ℂ}
    (hf : Represents p f) (he : f =ᶠ[𝓝 0] h) : Represents p h := by
  filter_upwards [hf, he] with z hz hze
  exact hze ▸ hz

private theorem Represents.mul {p q : PowerSeries ℂ} {f h : ℂ → ℂ}
    (hp : Represents p f) (hq : Represents q h) :
    Represents (p * q) (fun z => f z * h z) := by
  filter_upwards [hp, hq] with z hz hw
  let a := fun n => z ^ n * PowerSeries.coeff n p
  let b := fun n => z ^ n * PowerSeries.coeff n q
  have ha : Summable (fun n => ‖a n‖) := hz.summable.norm
  have hb : Summable (fun n => ‖b n‖) := hw.summable.norm
  have he : f z * h z =
      ∑' n : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, a ij.1 * b ij.2 := by
    rw [← hz.tsum_eq, ← hw.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb
  rw [he]
  apply (summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb).of_norm.hasSum.congr_fun
  intro n
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  dsimp [a, b]
  rw [← hh, pow_add]
  ring

private theorem rep_const (c : ℂ) : Represents (PowerSeries.C c) (fun _ => c) := by
  apply Eventually.of_forall
  intro z
  apply (hasSum_ite_eq (0 : ℕ) c).congr_fun
  intro n
  by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C, hn]

private theorem rep_X : Represents PowerSeries.X (fun z : ℂ => z) := by
  apply Eventually.of_forall
  intro z
  apply (hasSum_ite_eq (1 : ℕ) z).congr_fun
  intro n
  by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hn]

private theorem Represents.pow {p : PowerSeries ℂ} {f : ℂ → ℂ}
    (hp : Represents p f) (m : ℕ) : Represents (p ^ m) (fun z => f z ^ m) := by
  induction m with
  | zero => simpa using rep_const 1
  | succ m ih => simpa only [pow_succ] using ih.mul hp

private theorem rep_sum {ι : Type*} (s : Finset ι) {p : ι → PowerSeries ℂ} {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, Represents (p i) (f i)) :
    Represents (∑ i ∈ s, p i) (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards with z; simp [hasSum_zero]
  | insert i s hi ih =>
    filter_upwards [h i (Finset.mem_insert_self _ _), ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]
      with z h1 h2
    simpa only [Finset.sum_insert hi, map_add, mul_add] using h1.add h2

/-- The even and odd series are combined as in `proofs/oeis-a003881.lean`
(@astralisxx). -/
private theorem rep_sinh :
    Represents (PowerSeries.map (Rat.castHom ℂ) sinhS) Complex.sinh := by
  apply Eventually.of_forall
  intro z
  have he : HasSum (fun k : ℕ => z ^ (2 * k) *
      PowerSeries.coeff (2 * k) (PowerSeries.map (Rat.castHom ℂ) sinhS)) 0 := by
    refine (hasSum_zero (α := ℂ) (β := ℕ)).congr_fun fun k => ?_
    simp only [sinhS, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      if_neg (Nat.not_odd_iff_even.mpr (even_two_mul k)), map_zero, mul_zero]
  have ho : HasSum (fun k : ℕ => z ^ (2 * k + 1) *
      PowerSeries.coeff (2 * k + 1) (PowerSeries.map (Rat.castHom ℂ) sinhS)) (Complex.sinh z) := by
    refine (Complex.hasSum_sinh z).congr_fun fun k => ?_
    simp only [sinhS, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      if_pos (odd_two_mul_add_one k), Rat.coe_castHom, Rat.cast_natCast, Rat.cast_inv,
      div_eq_mul_inv, one_mul]
  have H := HasSum.even_add_odd (f := fun n => z ^ n *
    PowerSeries.coeff n (PowerSeries.map (Rat.castHom ℂ) sinhS)) he ho
  simpa only [zero_add] using H

private theorem rep_cosh :
    Represents (PowerSeries.map (Rat.castHom ℂ) coshS) Complex.cosh := by
  apply Eventually.of_forall
  intro z
  have he : HasSum (fun k : ℕ => z ^ (2 * k) *
      PowerSeries.coeff (2 * k) (PowerSeries.map (Rat.castHom ℂ) coshS)) (Complex.cosh z) := by
    refine (Complex.hasSum_cosh z).congr_fun fun k => ?_
    simp only [coshS, PowerSeries.coeff_map, PowerSeries.coeff_mk, if_pos (even_two_mul k),
      Rat.coe_castHom, Rat.cast_natCast, Rat.cast_inv, div_eq_mul_inv, one_mul]
  have ho : HasSum (fun k : ℕ => z ^ (2 * k + 1) *
      PowerSeries.coeff (2 * k + 1) (PowerSeries.map (Rat.castHom ℂ) coshS)) 0 := by
    refine (hasSum_zero (α := ℂ) (β := ℕ)).congr_fun fun k => ?_
    simp only [coshS, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      if_neg (Nat.not_even_two_mul_add_one k), map_zero, mul_zero]
  have H := HasSum.even_add_odd (f := fun n => z ^ n *
    PowerSeries.coeff n (PowerSeries.map (Rat.castHom ℂ) coshS)) he ho
  simpa only [add_zero] using H

private noncomputable def exponent (z : ℂ) : ℂ :=
  z * (Complex.sinh z / Complex.cosh z)

private theorem exponent_analytic : AnalyticAt ℂ exponent 0 := by
  exact analyticAt_id.fun_mul (Complex.analyticAt_sinh.div Complex.analyticAt_cosh (by simp))

private theorem taylor_exponent : taylor exponent = PowerSeries.map (Rat.castHom ℂ) g := by
  let c := PowerSeries.map (Rat.castHom ℂ) coshS
  have hc : PowerSeries.constantCoeff coshS = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    norm_num [coshS]
  have hci : c * PowerSeries.map (Rat.castHom ℂ) coshS⁻¹ = 1 := by
    change PowerSeries.map (Rat.castHom ℂ) coshS * PowerSeries.map (Rat.castHom ℂ) coshS⁻¹ = 1
    rw [← map_mul, PowerSeries.mul_inv_cancel _ (by simp [hc]), map_one]
  have hclaim : taylor exponent * c =
      PowerSeries.X * PowerSeries.map (Rat.castHom ℂ) sinhS := by
    have H := (taylor_rep exponent_analytic).mul rep_cosh
    have E : (fun z => exponent z * Complex.cosh z) =ᶠ[𝓝 0] (fun z => z * Complex.sinh z) := by
      have h := Complex.continuous_cosh.continuousAt.eventually_ne (y := 0) (by simp : Complex.cosh 0 ≠ 0)
      filter_upwards [h] with z hz
      simp only [exponent, mul_assoc, div_mul_cancel₀ _ hz]
    exact (taylor_eq (H.congr E)).symm.trans (taylor_eq (rep_X.mul rep_sinh))
  calc
    taylor exponent = taylor exponent * (c * PowerSeries.map (Rat.castHom ℂ) coshS⁻¹) := by
      rw [hci, mul_one]
    _ = PowerSeries.map (Rat.castHom ℂ) g := by
      rw [← mul_assoc, hclaim]
      simp only [g, map_mul, PowerSeries.map_X, mul_assoc]

private theorem rep_exp : Represents (PowerSeries.exp ℂ) Complex.exp := by
  apply Eventually.of_forall
  intro z
  simpa [PowerSeries.coeff_exp, Complex.exp_eq_exp_ℂ, div_eq_mul_inv] using
    NormedSpace.expSeries_div_hasSum_exp z

private theorem taylor_exp_coeff (h : ℂ → ℂ) (ha : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (n : ℕ) :
    PowerSeries.coeff n (taylor (fun z => Complex.exp (h z))) =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n ((taylor h) ^ m) / (m.factorial : ℂ) := by
  have he : AnalyticAt ℂ Complex.exp 0 := by fun_prop
  obtain ⟨G, hG, eG⟩ := he.exists_eq_sum_add_pow_mul (n + 1)
  have heq (m : ℕ) :
      iteratedDeriv m Complex.exp 0 / (m.factorial : ℂ) = (m.factorial : ℂ)⁻¹ := by
    have H := congrArg (PowerSeries.coeff m) (taylor_eq rep_exp)
    simpa [taylor, PowerSeries.coeff_exp] using H
  have hfn (z : ℂ) : Complex.exp (h z) =
      (∑ m ∈ Finset.range (n + 1), ((m.factorial : ℂ)⁻¹ * (h z) ^ m)) +
        (h z) ^ (n + 1) * G (h z) := by
    rw [eG (h z)]
    simp only [smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [div_mul_eq_mul_div, mul_comm ((h z) ^ m), ← div_mul_eq_mul_div, heq]
  have hcomp : AnalyticAt ℂ (fun z => G (h z)) 0 :=
    (show AnalyticAt ℂ G (h 0) by rw [h0]; exact hG).comp ha
  have hsum : Represents
      (∑ m ∈ Finset.range (n + 1), PowerSeries.C ((m.factorial : ℂ)⁻¹) * (taylor h) ^ m)
      (fun z => ∑ m ∈ Finset.range (n + 1), (m.factorial : ℂ)⁻¹ * (h z) ^ m) :=
    rep_sum _ fun m _ => (rep_const _).mul ((taylor_rep ha).pow m)
  have htail := ((taylor_rep ha).pow (n + 1)).mul (taylor_rep hcomp)
  have hrep : Represents
      ((∑ m ∈ Finset.range (n + 1), PowerSeries.C ((m.factorial : ℂ)⁻¹) * (taylor h) ^ m) +
        (taylor h) ^ (n + 1) * taylor (fun z => G (h z)))
      (fun z => Complex.exp (h z)) := by
    filter_upwards [hsum, htail] with z hz ht
    simpa only [map_add, mul_add, hfn] using hz.add ht
  have hz : (taylor h).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [taylor, h0]
  have ho : (↑n : ℕ∞) < ((taylor h) ^ (n + 1)).order :=
    (by exact_mod_cast Nat.lt_succ_self n : (↑n : ℕ∞) < ↑(n + 1 : ℕ)).trans_le
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero (n + 1) hz)
  rw [taylor_eq hrep, map_add, mul_comm ((taylor h) ^ (n + 1)),
    PowerSeries.coeff_mul_of_lt_order ho, add_zero, map_sum]
  simp only [PowerSeries.coeff_C_mul, div_eq_inv_mul]

private noncomputable def originalGenerating (z : ℂ) : ℂ :=
  Complex.exp (exponent z)

private theorem taylor_original (n : ℕ) :
    PowerSeries.coeff (2 * n) (taylor originalGenerating) =
      (A009273 n : ℂ) / ((2 * n).factorial : ℂ) := by
  unfold originalGenerating
  rw [taylor_exp_coeff exponent exponent_analytic (by simp [exponent]),
    taylor_exponent]
  have hfac : ((2 * n).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * n)
  push_cast [A009273]
  simp only [← map_pow, PowerSeries.coeff_map, Rat.coe_castHom]
  rw [mul_comm ((2 * n).factorial : ℂ), mul_div_cancel_right₀ _ hfac]

private theorem Represents.scale {p : PowerSeries ℂ} {f : ℂ → ℂ} (h : Represents p f) (a : ℂ) :
    Represents (PowerSeries.mk fun n => a ^ n * PowerSeries.coeff n p) (fun z => f (a * z)) := by
  have ht : Tendsto (fun z : ℂ => a * z) (𝓝 0) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => a * z) := by fun_prop
    simpa using H.continuousAt.tendsto (x := (0 : ℂ))
  filter_upwards [ht.eventually h] with z hz
  refine hz.congr_fun fun n => ?_
  simp only [PowerSeries.coeff_mk, mul_pow]
  ring

private theorem Represents.square {p : PowerSeries ℂ} {f : ℂ → ℂ} (h : Represents p f) :
    Represents (PowerSeries.mk fun n => if Even n then PowerSeries.coeff (n / 2) p else 0)
      (fun z => f (z ^ 2)) := by
  have ht : Tendsto (fun z : ℂ => z ^ 2) (𝓝 0) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => z ^ 2) := by fun_prop
    simpa using H.continuousAt.tendsto (x := (0 : ℂ))
  filter_upwards [ht.eventually h] with z hz
  let a := fun n : ℕ => z ^ n * (if Even n then PowerSeries.coeff (n / 2) p else 0)
  have he : HasSum (fun k : ℕ => a (2 * k)) (f (z ^ 2)) := by
    refine hz.congr_fun fun k => ?_
    have hk : 2 * k / 2 = k := by omega
    simp [a, hk, pow_mul]
  have ho : HasSum (fun k : ℕ => a (2 * k + 1)) 0 := by
    refine (hasSum_zero (α := ℂ) (β := ℕ)).congr_fun fun k => ?_
    simp [a]
  simpa [a] using he.even_add_odd ho

private noncomputable def scale : ℂ := (Real.pi : ℂ) / 2
private noncomputable def coefficient (n : ℕ) : ℝ :=
  (-1) ^ n * (A009273 n : ℝ) *
    ((Real.pi / 2) ^ (2 * n) / ((2 * n).factorial : ℝ))

private theorem taylor_rescale {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (h : ∀ z, F (z ^ 2) = originalGenerating ((scale * Complex.I) * z)) (n : ℕ) :
    PowerSeries.coeff n (taylor F) = (coefficient n : ℂ) := by
  have H := taylor_eq ((taylor_rep hF).square.congr (Eventually.of_forall h))
  have E := taylor_eq ((taylor_rep (show AnalyticAt ℂ originalGenerating 0 by
    unfold originalGenerating
    exact (by fun_prop : AnalyticAt ℂ Complex.exp (exponent 0)).comp exponent_analytic)).scale
      (scale * Complex.I))
  have he := congrArg (PowerSeries.coeff (2 * n)) (H.symm.trans E)
  have hn : 2 * n / 2 = n := by omega
  simp only [PowerSeries.coeff_mk, even_two_mul, if_true, hn, taylor_original] at he
  rw [he, mul_pow, pow_mul Complex.I, Complex.I_sq]
  unfold coefficient scale
  push_cast
  ring

/-- The two entire functions obtained by removing the square root from the even
Taylor series of cosine and of the normalized sine. -/
private noncomputable def cosTerm (n : ℕ) : ℂ :=
  (-1) ^ n * scale ^ (2 * n) / ((2 * n).factorial : ℂ)

private noncomputable def sinTerm (n : ℕ) : ℂ :=
  (-1) ^ n * scale ^ (2 * n) / ((2 * n + 1).factorial : ℂ)

private noncomputable def cosine (z : ℂ) : ℂ := ∑' n, cosTerm n * z ^ n
private noncomputable def sine (z : ℂ) : ℂ := ∑' n, sinTerm n * z ^ n
private noncomputable def numerator (z : ℂ) : ℂ := z * scale ^ 2 * sine z
private noncomputable def generating (z : ℂ) : ℂ := Complex.exp (-numerator z / cosine z)

private theorem entire_series (a : ℕ → ℂ) (hs : ∀ z : ℂ, Summable (fun n => a n * z ^ n)) :
    ∀ z, AnalyticAt ℂ (fun z : ℂ => ∑' n, a n * z ^ n) z := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hr : p.radius = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using
      (hs ((r : ℝ) : ℂ)).norm
  have hp := p.hasFPowerSeriesOnBall (show 0 < p.radius by simp [hr])
  rw [hr] at hp
  intro z
  have H := hp.analyticOnNhd z (by simp)
  change AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum a) z at H
  simpa only [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul] using H

private theorem cos_hasSum (w : ℂ) :
    HasSum (fun n => cosTerm n * (w ^ 2) ^ n) (Complex.cos (scale * w)) := by
  refine (Complex.hasSum_cos (scale * w)).congr_fun fun n => ?_
  simp only [cosTerm, mul_pow, pow_mul]
  ring

private theorem sin_hasSum (w : ℂ) (hw : scale * w ≠ 0) :
    HasSum (fun n => sinTerm n * (w ^ 2) ^ n) (Complex.sin (scale * w) / (scale * w)) := by
  refine ((Complex.hasSum_sin (scale * w)).div_const (scale * w)).congr_fun fun n => ?_
  rw [pow_add, pow_one, mul_pow, pow_mul]
  unfold sinTerm
  field_simp [(mul_ne_zero_iff.mp hw).1, (mul_ne_zero_iff.mp hw).2]
  ring

private theorem scale_ne_zero : scale ≠ 0 := by
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)

private theorem cosine_analytic (z : ℂ) : AnalyticAt ℂ cosine z := by
  apply entire_series
  intro v
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq v (show 0 < 2 by decide)
  exact (cos_hasSum w).summable

private theorem sine_analytic (z : ℂ) : AnalyticAt ℂ sine z := by
  apply entire_series
  intro v
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq v (show 0 < 2 by decide)
  by_cases hw : w = 0
  · subst w
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [zero_pow hn]
  · exact (sin_hasSum w (mul_ne_zero scale_ne_zero hw)).summable

private theorem cosine_sq (w : ℂ) : cosine (w ^ 2) = Complex.cos (scale * w) :=
  (cos_hasSum w).tsum_eq

private theorem numerator_sq (w : ℂ) : numerator (w ^ 2) = (scale * w) * Complex.sin (scale * w) := by
  by_cases hw : w = 0
  · simp [hw, numerator]
  · have hs : sine (w ^ 2) = Complex.sin (scale * w) / (scale * w) :=
      (sin_hasSum w (mul_ne_zero scale_ne_zero hw)).tsum_eq
    rw [numerator, hs]
    field_simp [scale_ne_zero]

private theorem generating_sq (w : ℂ) :
    generating (w ^ 2) = originalGenerating ((scale * Complex.I) * w) := by
  rw [generating, cosine_sq, numerator_sq]
  unfold originalGenerating exponent
  rw [show scale * I * w = scale * w * I by ring, Complex.cosh_mul_I, Complex.sinh_mul_I]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    -((scale * w) * Complex.sin (scale * w)) * (Complex.cos (scale * w))⁻¹ =
        ((scale * w) * Complex.sin (scale * w) * I ^ 2) * (Complex.cos (scale * w))⁻¹ := by
      rw [Complex.I_sq]
      ring
    _ = _ := by ring

private theorem cosine_ne {z : ℂ} (hz : ‖z‖ < 9) (h1 : z ≠ 1) : cosine z ≠ 0 := by
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
  rw [cosine_sq]
  intro hv
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hv
  have hw : w = 2 * (k : ℂ) + 1 := by
    apply mul_left_cancel₀ scale_ne_zero
    rw [hk]
    unfold scale
    ring
  have hp : ‖w‖ < 3 := by
    rw [norm_pow] at hz
    nlinarith [norm_nonneg w]
  have hwr : w = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; exact hw
  rw [hwr, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hp
  have hkl : (-2 : ℝ) < k := by linarith [hp.1]
  have hku : (k : ℝ) < 1 := by linarith [hp.2]
  have hkl' : (-2 : ℤ) < k := by exact_mod_cast hkl
  have hku' : k < (1 : ℤ) := by exact_mod_cast hku
  have hcases : k = -1 ∨ k = 0 := by omega
  rcases hcases with h | h <;> norm_num [h, hw] at h1

private theorem cosine_one : cosine 1 = 0 := by
  simpa [scale, ← Complex.ofReal_div] using cosine_sq (1 : ℂ)

private theorem numerator_one : numerator 1 = scale := by
  simpa [scale, ← Complex.ofReal_div] using numerator_sq (1 : ℂ)

private theorem cosine_deriv_one : deriv cosine 1 = -scale / 2 := by
  have hd : HasDerivAt (fun w : ℂ => cosine (w ^ 2))
      (deriv cosine 1 * 2) 1 := by
    have H := (cosine_analytic 1).differentiableAt.hasDerivAt
    have P : HasDerivAt (fun w : ℂ => w ^ 2) 2 1 := by
      have H : HasDerivAt (fun w : ℂ => w) 1 1 := hasDerivAt_id 1
      simpa [Pi.pow_def] using H.pow 2
    simpa [Function.comp_def] using
      (show HasDerivAt cosine (deriv cosine 1) ((1 : ℂ) ^ 2) by simpa using H).comp 1 P
  have hc : HasDerivAt (fun w : ℂ => Complex.cos (scale * w)) (-scale) 1 := by
    have h := (Complex.hasDerivAt_cos (scale * 1)).comp 1
      ((hasDerivAt_id (1 : ℂ)).const_mul scale)
    simpa [Function.comp_def, scale, ← Complex.ofReal_div] using h
  have he : deriv cosine 1 * 2 = -scale := by
    rw [← hd.deriv, ← hc.deriv]
    congr 1
    funext w
    exact cosine_sq w
  linear_combination he / 2

private theorem generating_analytic : AnalyticAt ℂ generating 0 := by
  have hs : AnalyticAt ℂ numerator 0 := by
    unfold numerator
    exact (show AnalyticAt ℂ (fun z : ℂ => z * scale ^ 2) 0 by fun_prop).fun_mul (sine_analytic 0)
  have hc : cosine 0 ≠ 0 := cosine_ne (by simp) (by norm_num)
  exact (show AnalyticAt ℂ Complex.exp _ by fun_prop).comp (hs.neg.div (cosine_analytic 0) hc)

private theorem generating_coeff (n : ℕ) :
    PowerSeries.coeff n (taylor generating) = (coefficient n : ℂ) :=
  taylor_rescale generating_analytic generating_sq n

private theorem numerator_analytic (z : ℂ) : AnalyticAt ℂ numerator z := by
  unfold numerator
  exact (show AnalyticAt ℂ (fun w : ℂ => w * scale ^ 2) z by fun_prop).fun_mul (sine_analytic z)

private theorem analytic_divide {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (h0 : f c = 0) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q c ∧ q c = deriv f c ∧ ∀ z, f z = (z - c) * q z := by
  have H : AnalyticAt ℂ (fun z : ℂ => f (c + z)) 0 :=
    hf.comp_of_eq (by fun_prop) (by simp)
  obtain ⟨Q, hQ, eQ⟩ := H.exists_eq_sum_add_pow_mul 1
  let q := fun z : ℂ => Q (z - c)
  have hq : AnalyticAt ℂ q c := hQ.comp_of_eq (by fun_prop) (sub_self c)
  have eq (z : ℂ) : f z = (z - c) * q z := by
    have e := eQ (z - c)
    simpa [q, h0, smul_eq_mul] using e
  have hd : HasDerivAt f (q c) c := by
    have hd₀ := ((hasDerivAt_id c).sub_const c).mul hq.differentiableAt.hasDerivAt
    change HasDerivAt (fun z => (z - c) * q z) (1 * q c + (c - c) * deriv q c) c at hd₀
    simpa [show (fun z => (z - c) * q z) = f from funext fun z => (eq z).symm] using hd₀
  exact ⟨q, hq, hd.deriv.symm, eq⟩

private theorem analytic_divide_at {f q : ℂ → ℂ} {c z : ℂ}
    (hf : AnalyticAt ℂ f z) (he : ∀ w, f w = (w - c) * q w) (hz : z ≠ c) :
    AnalyticAt ℂ q z := by
  apply (hf.div (show AnalyticAt ℂ (fun w : ℂ => w - c) z by fun_prop) (sub_ne_zero.mpr hz)).congr
  have hh : ∀ᶠ w in 𝓝 z, w ≠ c := isOpen_compl_singleton.mem_nhds hz
  filter_upwards [hh] with w hw
  change f w / (w - c) = q w
  rw [he, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hw)]

private theorem real_cosine {x : ℝ} (hx : 0 ≤ x) :
    cosine (x : ℂ) = (Real.cos (Real.pi / 2 * Real.sqrt x) : ℂ) := by
  have e : (((Real.sqrt x : ℝ) : ℂ) ^ 2) = (x : ℂ) := by exact_mod_cast Real.sq_sqrt hx
  rw [← e, cosine_sq, Complex.ofReal_cos]
  push_cast [scale]
  ring

private theorem real_numerator {x : ℝ} (hx : 0 ≤ x) :
    numerator (x : ℂ) =
      ((Real.pi / 2 * Real.sqrt x) * Real.sin (Real.pi / 2 * Real.sqrt x) : ℝ) := by
  have e : (((Real.sqrt x : ℝ) : ℂ) ^ 2) = (x : ℂ) := by exact_mod_cast Real.sq_sqrt hx
  rw [← e, numerator_sq]
  push_cast [scale]
  ring

/-- The polar part of the exponent at one is `2/(z-1)`. The regular part
exponentiates to an analytic factor with positive value at one. -/
private theorem singular_factor :
    ∃ A : ℂ → ℂ, (∀ z, ‖z‖ < 9 → AnalyticAt ℂ A z) ∧
      (∃ a : ℝ, 0 < a ∧ A 1 = a) ∧
      ∀ z, ‖z‖ < 9 → z ≠ 1 → generating z = A z * Complex.exp (2 / (z - 1)) := by
  obtain ⟨q, hq, hq1, eq⟩ := analytic_divide (cosine_analytic 1) cosine_one
  have hq_at (z : ℂ) : AnalyticAt ℂ q z := by
    by_cases hz : z = 1
    · simpa [hz] using hq
    · exact analytic_divide_at (cosine_analytic z) eq hz
  rw [cosine_deriv_one] at hq1
  have hq_ne (z : ℂ) (hz : ‖z‖ < 9) : q z ≠ 0 := by
    by_cases h : z = 1
    · rw [h, hq1]
      exact div_ne_zero (neg_ne_zero.mpr scale_ne_zero) (by norm_num)
    · exact fun hzq => (cosine_ne hz h) (by rw [eq, hzq, mul_zero])
  let N := fun z : ℂ => -numerator z / q z - 2
  have han (z : ℂ) (hz : ‖z‖ < 9) : AnalyticAt ℂ N z := by
    exact ((numerator_analytic z).neg.div (hq_at z) (hq_ne z hz)).sub analyticAt_const
  have hn : N 1 = 0 := by
    dsimp [N]
    rw [numerator_one, hq1]
    field_simp [scale_ne_zero]
    ring
  obtain ⟨u, hu, _, eu⟩ := analytic_divide (han 1 (by simp)) hn
  have hu_at (z : ℂ) (hz : ‖z‖ < 9) : AnalyticAt ℂ u z := by
    by_cases h : z = 1
    · simpa [h] using hu
    · exact analytic_divide_at (han z hz) eu h
  have hu_formula (z : ℂ) (hz : z ≠ 1) : u z = N z / (z - 1) := by
    rw [eu z, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hz)]
  have hreal (x : ℝ) (hx : 0 ≤ x) (h1 : x ≠ 1) : (u (x : ℂ)).im = 0 := by
    have hx1 : (x : ℂ) ≠ 1 := by exact_mod_cast h1
    have eq_q : q (x : ℂ) = cosine (x : ℂ) / ((x : ℂ) - 1) := by
      rw [eq (x : ℂ), mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx1)]
    have e : u (x : ℂ) =
        (((-(Real.pi / 2 * Real.sqrt x * Real.sin (Real.pi / 2 * Real.sqrt x)) /
          (Real.cos (Real.pi / 2 * Real.sqrt x) / (x - 1)) - 2) / (x - 1) : ℝ) : ℂ) := by
      rw [hu_formula _ hx1]
      unfold N
      rw [eq_q, real_cosine hx, real_numerator hx]
      push_cast
      rfl
    rw [e, Complex.ofReal_im]
  have him : (u 1).im = 0 := by
    have hc₁ : ContinuousAt (fun x : ℝ => u (x : ℂ)) 1 :=
      hu.continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
    have hc : ContinuousAt (fun x : ℝ => (u (x : ℂ)).im) 1 :=
      Complex.continuous_im.continuousAt.comp hc₁
    have H := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1} : Set ℝ)ᶜ))
    have he : (fun x : ℝ => (u (x : ℂ)).im) =ᶠ[𝓝[≠] (1 : ℝ)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_ge_nhds (show (0 : ℝ) < 1 by norm_num))] with x h1 h0
      exact hreal x h0 h1
    exact tendsto_nhds_unique_of_eventuallyEq H tendsto_const_nhds he
  have hu_eq : u 1 = ((u 1).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  refine ⟨fun z => Complex.exp (u z), fun z hz => ?_, ⟨Real.exp (u 1).re, Real.exp_pos _, ?_⟩,
    fun z hz h1 => ?_⟩
  · exact (show AnalyticAt ℂ Complex.exp (u z) by fun_prop).comp (hu_at z hz)
  · rw [Complex.ofReal_exp, ← hu_eq]
  · unfold generating
    rw [← Complex.exp_add]
    congr 1
    rw [hu_formula _ h1, eq z]
    unfold N
    field_simp [sub_ne_zero.mpr h1, hq_ne z hz]
    ring

private theorem circle_inv_pow_succ {r : ℝ} (hr : 0 ≤ r)
    (hne : ∀ z ∈ Metric.sphere (1 : ℂ) r, z ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    (∮ z in C(1, r), (z ^ (k + 1))⁻¹) = 0 := by
  let f := fun z : ℂ => (z ^ (- (k : ℤ))) / (-(k : ℂ))
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hf {z : ℂ} (hz : z ≠ 0) : HasDerivAt f ((z ^ (k + 1))⁻¹) z := by
    have H := (hasDerivAt_zpow (-(k : ℤ)) z (Or.inl hz)).div_const (-(k : ℂ))
    push_cast at H
    rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, mul_div_cancel_left₀ _ (neg_ne_zero.mpr hkC)] at H
    exact H
  have hcz (θ : ℝ) : circleMap (1 : ℂ) r θ ≠ 0 := hne _ (circleMap_mem_sphere _ hr _)
  let g := fun t : ℝ => f (circleMap 1 r t)
  have hg (θ : ℝ) :
      HasDerivAt g
        (circleMap 0 r θ * I * ((circleMap 1 r θ) ^ (k + 1))⁻¹) θ := by
    simpa only [g, Function.comp_def, smul_eq_mul] using (hf (hcz θ)).scomp θ (hasDerivAt_circleMap 1 r θ)
  have hc : Continuous (fun t : ℝ => circleMap 0 r t * I * ((circleMap 1 r t) ^ (k + 1))⁻¹) :=
    ((continuous_circleMap 0 r).mul continuous_const).mul
      (((continuous_circleMap 1 r).pow _).inv₀ fun x => pow_ne_zero _ (hcz x))
  rw [circleIntegral]
  simp only [deriv_circleMap, smul_eq_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
    (hc.intervalIntegrable _ _)]
  simp [g, show circleMap 1 r (2 * Real.pi) = circleMap 1 r 0 by
    simpa using periodic_circleMap 1 r 0]

private theorem circle_inv_large :
    (∮ z in C((1 : ℂ), (3 : ℝ)), z⁻¹) = 2 * (Real.pi : ℂ) * I := by
  simpa only [sub_zero, smul_eq_mul, mul_one] using
    (Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (f := fun _ : ℂ => (1 : ℂ)) Set.countable_empty
      (show (0 : ℂ) ∈ Metric.ball 1 3 by norm_num [Metric.mem_ball, dist_eq_norm])
      continuous_const.continuousOn (fun _ _ => differentiableAt_const _))

private theorem norm_sub_one_lt_nine {z : ℂ} (hz : ‖z - 1‖ ≤ 3) : ‖z‖ < 9 := by
  calc
    ‖z‖ = ‖(z - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ < 9 := by simp; linarith

/-- Deform Cauchy's coefficient integral past the isolated singularity at one.
Subtract the Taylor polynomial to remove the pole at zero before applying
Cauchy's theorem on the annulus. -/
private theorem coefficient_circle_diff (f : ℂ → ℂ) (n : ℕ) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (hf : ∀ z, ‖z‖ < 9 → z ≠ 1 → AnalyticAt ℂ f z) :
    (2 * (Real.pi : ℂ) * I) * PowerSeries.coeff n (taylor f) =
      (∮ z in C(1, 3), (z ^ (n + 1))⁻¹ * f z) -
        (∮ z in C(1, r), (z ^ (n + 1))⁻¹ * f z) := by
  let a := fun k => PowerSeries.coeff k (taylor f)
  let p := fun z : ℂ => ∑ i ∈ Finset.range (n + 1), a i * z ^ i
  have hf0 : AnalyticAt ℂ f 0 := hf 0 (by simp) (by norm_num)
  obtain ⟨q, hq, heq⟩ := hf0.exists_eq_sum_add_pow_mul (n + 1)
  have e (z : ℂ) : f z = p z + z ^ (n + 1) * q z := by
    convert heq z using 1
    simp only [p, a, taylor, PowerSeries.coeff_mk, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hp (z : ℂ) : AnalyticAt ℂ p z := by
    unfold p
    exact Finset.analyticAt_fun_sum _ fun i _ => by fun_prop
  have ha (z : ℂ) (hz : ‖z‖ < 9) (hz1 : z ≠ 1) : AnalyticAt ℂ q z := by
    by_cases hz0 : z = 0
    · simpa [hz0] using hq
    · apply (((hf z hz hz1).sub (hp z)).div
        (show AnalyticAt ℂ (fun w : ℂ => w ^ (n + 1)) z by fun_prop)
        (pow_ne_zero _ hz0)).congr
      have hh : ∀ᶠ w in 𝓝 z, w ≠ 0 := isOpen_compl_singleton.mem_nhds hz0
      filter_upwards [hh] with w hw
      change (f w - p w) / w ^ (n + 1) = q w
      rw [e, add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hw)]
  have hq_eq : (∮ z in C(1, 3), q z) = ∮ z in C(1, r), q z := by
    apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr (by linarith)
      Set.countable_empty
    · intro z hz
      have h9 := norm_sub_one_lt_nine (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.1)
      have h1 : z ≠ 1 := fun hh => hz.2 (hh ▸ Metric.mem_ball_self hr)
      exact (ha z h9 h1).continuousAt.continuousWithinAt
    · intro z hz
      have h9 := norm_sub_one_lt_nine (by
        have h := hz.1.1
        rw [Metric.mem_ball, dist_eq_norm] at h
        exact h.le)
      have h1 : z ≠ 1 := fun hh => hz.1.2 (hh ▸ Metric.mem_closedBall_self hr.le)
      exact (ha z h9 h1).differentiableAt
  have zero_off {R : ℝ} (hR : R ≠ 1) (z : ℂ) (hz : z ∈ Metric.sphere (1 : ℂ) R) : z ≠ 0 := by
    intro h
    have H : (1 : ℝ) = R := by simpa [h, Metric.mem_sphere, dist_eq_norm] using hz
    exact hR H.symm
  have hRlarge : (3 : ℝ) ≠ 1 := by norm_num
  have hRsmall : r ≠ 1 := ne_of_lt hr1
  let pf := fun z : ℂ => (z ^ (n + 1))⁻¹ * p z
  have hpf (z : ℂ) (hz0 : z ≠ 0) : AnalyticAt ℂ pf z :=
    ((show AnalyticAt ℂ (fun w : ℂ => w ^ (n + 1)) z by fun_prop).inv
      (pow_ne_zero _ hz0)).fun_mul (hp z)
  have hsum {R : ℝ} (hR : 0 < R) (hR3 : R ≤ 3) (hR1 : R ≠ 1) :
      (∮ z in C(1, R), (z ^ (n + 1))⁻¹ * f z) =
        (∮ z in C(1, R), q z) + (∮ z in C(1, R), pf z) := by
    have hqc : CircleIntegrable q 1 R := ContinuousOn.circleIntegrable hR.le (fun z hz => by
      have hzR : ‖z - 1‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hz1 : z ≠ 1 := by rintro rfl; simp at hzR; linarith
      exact (ha z (norm_sub_one_lt_nine (hzR.le.trans hR3)) hz1).continuousAt.continuousWithinAt)
    have hpc : CircleIntegrable pf 1 R := ContinuousOn.circleIntegrable hR.le
      (fun z hz => (hpf z (zero_off hR1 z hz)).continuousAt.continuousWithinAt)
    rw [← circleIntegral.integral_add hqc hpc]
    apply circleIntegral.integral_congr hR.le
    intro z hz
    dsimp [pf]
    rw [e, mul_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (zero_off hR1 z hz)), one_mul, add_comm]
  have hsmall : (∮ z in C(1, r), pf z) = 0 := by
    have hne (z : ℂ) (hz : z ∈ Metric.closedBall (1 : ℂ) r) : z ≠ 0 := by
      rintro rfl
      have h : 1 ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      exact hr1.not_ge h
    apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le Set.countable_empty
    · exact fun z hz => (hpf z (hne z hz)).continuousAt.continuousWithinAt
    · exact fun z hz => (hpf z (hne z (Metric.ball_subset_closedBall hz.1))).differentiableAt
  have hlarge : (∮ z in C(1, 3), pf z) = (2 * (Real.pi : ℂ) * I) * a n := by
    let term := fun (i : ℕ) (z : ℂ) => (z ^ (n + 1))⁻¹ * (a i * z ^ i)
    have hterm (i : ℕ) : CircleIntegrable (term i) 1 3 := by
      apply ContinuousOn.circleIntegrable (by norm_num)
      intro z hz
      unfold term
      have H : ContinuousAt (fun z : ℂ => (z ^ (n + 1))⁻¹) z :=
        (continuousAt_id.pow _).inv₀ (pow_ne_zero _ (zero_off hRlarge z hz))
      exact (H.mul (continuousAt_const.mul (continuousAt_id.pow _))).continuousWithinAt
    have integral_term (i : ℕ) (hi : i ≤ n) :
        (∮ z in C(1, 3), term i z) = if i = n then a n * (2 * (Real.pi : ℂ) * I) else 0 := by
      have E :
          (∮ z in C(1, 3), term i z) = ∮ z in C(1, 3), a i * (z ^ ((n - i) + 1))⁻¹ := by
        apply circleIntegral.integral_congr (by norm_num)
        intro z hz
        have en : n + 1 = (n - i + 1) + i := by omega
        have hz0 := zero_off hRlarge z hz
        unfold term
        rw [en, pow_add, mul_inv_rev, mul_comm (a i), ← mul_assoc]
        rw [mul_assoc ((z ^ i)⁻¹), mul_comm ((z ^ (n - i + 1))⁻¹), ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ hz0), one_mul, mul_comm]
      rw [E, circleIntegral.integral_const_mul]
      by_cases h : i = n
      · subst i; simp [circle_inv_large]
      · rw [if_neg h, circle_inv_pow_succ (by norm_num) (zero_off hRlarge) (by omega), mul_zero]
    have hcs (s : Finset ℕ) :
        (∮ z in C((1 : ℂ), (3 : ℝ)), ∑ i ∈ s, term i z) =
          ∑ i ∈ s, ∮ z in C(1, 3), term i z := by
      unfold circleIntegral
      simp only [Finset.smul_sum]
      exact intervalIntegral.integral_finsetSum fun i _ => (hterm i).out
    have E : pf = (fun z => ∑ i ∈ Finset.range (n + 1), term i z) := by
      funext z
      simp only [pf, p, term, Finset.mul_sum]
    rw [E, hcs]
    rw [Finset.sum_congr rfl (fun i hi => integral_term i (by simpa using hi))]
    simp
    ring
  rw [hsum (by norm_num) le_rfl hRlarge, hsum hr (by linarith) hRsmall,
    hq_eq, hsmall, hlarge, add_zero, add_sub_cancel_left]

/-- Gaussian scaling on a fixed interval. The real-part bound supplies an
integrable majorant after the change of variables. -/
private theorem gaussian_scaling {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {A φ L : ℝ → ℂ} (hA : Continuous A) (hφ : Continuous φ)
    (hL : ContinuousAt L 0) (hL0 : L 0 = -1)
    (hφL : ∀ t : ℝ, φ t = (t : ℂ) ^ 2 * L t)
    (hB : ∀ t ∈ Icc (-b) b, (φ t).re ≤ -c * t ^ 2) :
    Tendsto (fun lam : ℝ => (Real.sqrt lam : ℂ) *
      ∫ t in (-b)..b, A t * Complex.exp ((lam : ℂ) * φ t)) atTop
      (𝓝 (A 0 * (Real.sqrt Real.pi : ℂ))) := by
  let F := fun (lam x : ℝ) =>
    (Ioc (-b * Real.sqrt lam) (b * Real.sqrt lam)).indicator
      (fun x => A (x / Real.sqrt lam) * Complex.exp ((lam : ℂ) * φ (x / Real.sqrt lam))) x
  have hs : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have small (x : ℝ) : Tendsto (fun lam : ℝ => x / Real.sqrt lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn hA.continuousOn
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM 0 ⟨by linarith, hb.le⟩)
  have sq_scale {lam x : ℝ} (hlam : 0 < lam) :
      lam * (x / Real.sqrt lam) ^ 2 = x ^ 2 := by
    rw [div_pow, Real.sq_sqrt hlam.le, mul_div_cancel₀ _ hlam.ne']
  have hbound : ∀ᶠ lam : ℝ in atTop, ∀ᵐ x : ℝ, ‖F lam x‖ ≤ M * Real.exp (-c * x ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with lam hlam
    apply ae_of_all
    intro x
    have hpos := Real.sqrt_pos.2 hlam
    by_cases h : x ∈ Ioc (-b * Real.sqrt lam) (b * Real.sqrt lam)
    · have hI : x / Real.sqrt lam ∈ Icc (-b) b :=
        ⟨(le_div_iff₀ hpos).2 h.1.le, (div_le_iff₀ hpos).2 h.2⟩
      have hR : ((lam : ℂ) * φ (x / Real.sqrt lam)).re ≤ -c * x ^ 2 := by
        rw [Complex.re_ofReal_mul]
        calc
          _ ≤ lam * (-c * (x / Real.sqrt lam) ^ 2) :=
            mul_le_mul_of_nonneg_left (hB _ hI) hlam.le
          _ = _ := by rw [mul_left_comm lam, sq_scale hlam]
      simp only [F, indicator_of_mem h, norm_mul, Complex.norm_exp]
      exact mul_le_mul (hM _ hI) (Real.exp_le_exp.mpr hR) (Real.exp_pos _).le hM0
    · simp only [F, indicator_of_notMem h, norm_zero]
      exact mul_nonneg hM0 (Real.exp_pos _).le
  have hlim : ∀ᵐ x : ℝ, Tendsto (fun lam : ℝ => F lam x) atTop
      (𝓝 (A 0 * Complex.exp (-((x : ℂ) ^ 2)))) := by
    apply ae_of_all
    intro x
    have hm : ∀ᶠ lam : ℝ in atTop, x / Real.sqrt lam ∈ Ioo (-b) b :=
      (small x).eventually (Ioo_mem_nhds (by linarith) hb)
    have hLs := (hL.tendsto.comp (small x))
    rw [hL0] at hLs
    have hprod := tendsto_const_nhds (x := (x : ℂ) ^ 2) |>.mul hLs
    have he := (hA.continuousAt.tendsto.comp (small x)).mul
      (Complex.continuous_exp.continuousAt.tendsto.comp hprod)
    simp only [mul_neg, mul_one] at he
    apply he.congr'
    filter_upwards [hm, eventually_gt_atTop 0] with lam hI hlam
    have hp := Real.sqrt_pos.2 hlam
    have hmem : x ∈ Ioc (-b * Real.sqrt lam) (b * Real.sqrt lam) :=
      ⟨(lt_div_iff₀ hp).mp hI.1, (div_le_iff₀ hp).mp hI.2.le⟩
    dsimp only [F]
    rw [indicator_of_mem hmem, hφL, ← mul_assoc, show (lam : ℂ) *
        ((x / Real.sqrt lam : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 by exact_mod_cast sq_scale hlam]
    rfl
  have hmeas : ∀ᶠ lam : ℝ in atTop, AEStronglyMeasurable (F lam) volume := by
    apply Eventually.of_forall
    intro lam
    have h : Continuous (fun x : ℝ => A (x / Real.sqrt lam) *
        Complex.exp ((lam : ℂ) * φ (x / Real.sqrt lam))) := by fun_prop
    exact h.aestronglyMeasurable.indicator measurableSet_Ioc
  have H := MeasureTheory.tendsto_integral_filter_of_dominated_convergence _
    hmeas hbound ((integrable_exp_neg_mul_sq hc).const_mul M) hlim
  have hG : (∫ x : ℝ, A 0 * Complex.exp (-((x : ℂ) ^ 2))) =
      A 0 * (Real.sqrt Real.pi : ℂ) := by
    rw [MeasureTheory.integral_const_mul]
    have hg := integral_gaussian_complex (b := 1) (by norm_num)
    simp only [neg_mul, one_mul, div_one] at hg
    rw [hg, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  rw [hG] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  have hp := Real.sqrt_pos.2 hlam
  let f := fun t : ℝ => A t * Complex.exp ((lam : ℂ) * φ t)
  change (∫ x : ℝ, (Ioc (-b * Real.sqrt lam) (b * Real.sqrt lam)).indicator
      (fun x => f (x / Real.sqrt lam)) x) = _
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by nlinarith [mul_pos hb hp] :
      -b * Real.sqrt lam ≤ b * Real.sqrt lam),
    intervalIntegral.integral_comp_div (f := f) hp.ne',
    mul_div_cancel_right₀ _ hp.ne', mul_div_cancel_right₀ _ hp.ne']
  rfl

private noncomputable def unitExp (z : ℂ) : ℂ := Complex.exp (z * I)
private noncomputable def amplitude (j : ℕ) (z : ℂ) : ℂ :=
  unitExp z ^ (j + 1) * Complex.exp (unitExp z ^ 2)
private noncomputable def saddlePath (t : ℝ) : ℂ := (t : ℂ) - (Real.cos t : ℂ) * I
private noncomputable def saddleDerivative (t : ℝ) : ℂ := 1 + (Real.sin t : ℂ) * I

private theorem saddlePath_derivative (t : ℝ) : HasDerivAt saddlePath (saddleDerivative t) t := by
  have H := (hasDerivAt_id t).ofReal_comp.sub ((Real.hasDerivAt_cos t).ofReal_comp.mul_const I)
  change HasDerivAt saddlePath ((1 : ℂ) - ((-Real.sin t : ℝ) : ℂ) * I) t at H
  simpa [saddleDerivative, sub_eq_add_neg] using H

private noncomputable def wave (j : ℕ) (lam : ℝ) (z : ℂ) : ℂ :=
  amplitude j z * Complex.exp (-(lam : ℂ) * I * Complex.sin z)

private theorem wave_deform (j : ℕ) (lam : ℝ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), wave j lam (t : ℂ)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), saddleDerivative t * wave j lam (saddlePath t) := by
  let f := wave j lam
  have hf : Differentiable ℂ f := by unfold f wave amplitude unitExp; fun_prop
  obtain ⟨F, hF⟩ := hf.isExactOn_univ
  have hFD (z : ℂ) : HasDerivAt F (f z) z := hF z (mem_univ _)
  let T : ℂ := 2 * (Real.pi : ℂ)
  have hper (z : ℂ) : f (z + T) = f z := by
    have hE : unitExp (z + T) = unitExp z := by
      unfold unitExp
      rw [add_mul]
      exact Complex.exp_periodic (z * I)
    unfold f wave amplitude
    rw [hE, show T = 2 * (Real.pi : ℂ) by rfl, Complex.sin_add_two_pi]
  have hzero (z : ℂ) : HasDerivAt (fun z : ℂ => F (z + T) - F z) 0 z := by
    have g := ((hFD (z + T)).comp z ((hasDerivAt_id z).add_const T)).sub (hFD z)
    change HasDerivAt (fun w : ℂ => F (w + T) - F w) (f (z + T) * 1 - f z) z at g
    simpa [hper] using g
  have hconst := is_const_of_deriv_eq_zero (fun z => (hzero z).differentiableAt)
    (fun z => (hzero z).deriv) (-I) 0
  have hreal (t : ℝ) : HasDerivAt (fun t : ℝ => F (t : ℂ)) (f t) t := by
    simpa [Function.comp_def] using
      (hFD (t : ℂ)).scomp t (hasDerivAt_id t).ofReal_comp
  have hpath (t : ℝ) : HasDerivAt (fun t => F (saddlePath t))
      (saddleDerivative t * f (saddlePath t)) t := by
    simpa only [smul_eq_mul, Function.comp_def] using
      (hFD (saddlePath t)).scomp t (saddlePath_derivative t)
  have hrc : Continuous (fun t : ℝ => f (t : ℂ)) := hf.continuous.comp continuous_ofReal
  have hpc : Continuous (fun t : ℝ => saddleDerivative t * f (saddlePath t)) := by
    have hc : Continuous saddlePath := by unfold saddlePath; fun_prop
    have hd : Continuous saddleDerivative := by unfold saddleDerivative; fun_prop
    exact hd.mul (hf.continuous.comp hc)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hreal t) (hrc.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hpath t) (hpc.intervalIntegrable _ _)]
  simpa [saddlePath, T, show 2 * (Real.pi : ℂ) - I = -I + 2 * (Real.pi : ℂ) by ring] using hconst.symm

private noncomputable def centeredPhase (σ : ℝ) (x : ℝ) : ℂ :=
  (σ : ℂ) * I * (1 - Complex.cos ((x : ℂ) + (σ * Real.sin x : ℝ) * I))

private theorem centeredPhase_taylor {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ L : ℝ → ℂ, ContinuousAt L 0 ∧ L 0 = -1 ∧
      ∀ x : ℝ, centeredPhase σ x = (x : ℂ) ^ 2 * L x := by
  let B := fun z : ℂ => Complex.sin ((z + (σ : ℂ) * Complex.sin z * I) / 2)
  have ha : AnalyticAt ℂ B 0 := by unfold B; fun_prop
  have h0 : B 0 = 0 := by simp [B]
  obtain ⟨q, hq, hq0, eq⟩ := analytic_divide ha h0
  have hd : HasDerivAt B ((1 + (σ : ℂ) * I) / 2) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).add
      (((Complex.hasDerivAt_sin 0).const_mul (σ : ℂ)).mul_const I)).div_const (2 : ℂ)
    simpa [B, Function.comp_def] using
      (Complex.hasDerivAt_sin ((0 + (σ : ℂ) * Complex.sin 0 * I) / 2)).comp 0 h
  rw [hd.deriv] at hq0
  refine ⟨fun x => 2 * (σ : ℂ) * I * q x ^ 2, ?_, ?_, fun x => ?_⟩
  · have H : ContinuousAt (fun x : ℝ => q (x : ℂ)) 0 :=
      hq.continuousAt.comp_of_eq continuous_ofReal.continuousAt (by simp)
    exact continuousAt_const.mul (H.pow 2)
  · simp only [Complex.ofReal_zero, hq0]
    rcases hσ with rfl | rfl
    · norm_num
      linear_combination Complex.I_sq * (1 + I / 2)
    · simp only [Complex.ofReal_neg, Complex.ofReal_one]
      rw [div_pow, show (1 + -1 * I) ^ 2 = -2 * I by linear_combination Complex.I_sq]
      linear_combination Complex.I_sq
  · have H (z : ℂ) : 1 - Complex.cos z = 2 * Complex.sin (z / 2) ^ 2 := by
      have E : Complex.cos z = 2 * Complex.cos (z / 2) ^ 2 - 1 := by
        simpa only [show (2 : ℂ) * (z / 2) = z by ring] using Complex.cos_two_mul (z / 2)
      rw [E, Complex.sin_sq]
      ring
    rw [centeredPhase, H]
    rw [show ((σ * Real.sin x : ℝ) : ℂ) = (σ : ℂ) * Complex.sin (x : ℂ) by
      rw [Complex.ofReal_mul, Complex.ofReal_sin]]
    change (σ : ℂ) * I * (2 * B x ^ 2) = _
    rw [eq]
    ring

private theorem centeredPhase_bound {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x : ℝ)
    (hx : x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    (centeredPhase σ x).re ≤ -(2 / Real.pi) ^ 2 * x ^ 2 := by
  have hR : (centeredPhase σ x).re = -(Real.sin x * Real.sinh (Real.sin x)) := by
    rcases hσ with rfl | rfl <;>
      simp [centeredPhase, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
        ← Complex.ofReal_cosh, Complex.mul_re, Complex.mul_im, Complex.sub_im, Complex.sub_re]
  have hs (y : ℝ) : y ^ 2 ≤ y * Real.sinh y := by
    rcases le_total 0 y with h | h
    · simpa [pow_two] using mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr h) h
    · simpa [pow_two] using mul_le_mul_of_nonpos_left (Real.sinh_le_self_iff.mpr h) h
  have hl := Real.mul_abs_le_abs_sin (abs_le.mpr hx)
  have hp : (2 / Real.pi * |x|) ^ 2 ≤ |Real.sin x| ^ 2 :=
    pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow, sq_abs, sq_abs] at hp
  rw [hR]
  linarith only [hp, hs (Real.sin x)]

private theorem tendsto_mul_unit_zero {α : Type*} {l : Filter α} {f u : α → ℂ}
    (h : Tendsto f l (𝓝 0)) (hu : ∀ x, ‖u x‖ = 1) :
    Tendsto (fun x => u x * f x) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  simpa only [dist_zero_right, norm_mul, hu, one_mul] using (Metric.tendsto_nhds.mp h) ε hε

private theorem saddle_arc (j : ℕ) {s σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hs : Real.sin s = σ) (hc : Real.cos s = 0) :
    Tendsto (fun lam : ℝ => (Real.sqrt lam : ℂ) *
      (∫ t in (s - Real.pi / 2)..(s + Real.pi / 2),
        saddleDerivative t * wave j lam (saddlePath t)) -
      Complex.exp (-(lam : ℂ) * I * (σ : ℂ)) *
        (saddleDerivative s * amplitude j (s : ℂ) * (Real.sqrt Real.pi : ℂ)))
      atTop (𝓝 0) := by
  let b := Real.pi / 2
  let A := fun x : ℝ => saddleDerivative (x + s) * amplitude j (saddlePath (x + s))
  have hA : Continuous A := by unfold A saddleDerivative amplitude saddlePath unitExp; fun_prop
  have hφ : Continuous (centeredPhase σ) := by unfold centeredPhase; fun_prop
  obtain ⟨L, hL, hL0, hE⟩ := centeredPhase_taylor hσ
  have H := gaussian_scaling Real.pi_div_two_pos (by positivity : 0 < (2 / Real.pi) ^ 2)
    hA hφ hL hL0 hE (centeredPhase_bound hσ)
  let rot := fun lam : ℝ => Complex.exp (-(lam : ℂ) * I * (σ : ℂ))
  have hrot (lam : ℝ) : ‖rot lam‖ = 1 := by
    unfold rot
    rw [show -(lam : ℂ) * I * (σ : ℂ) = ((-lam * σ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have HE : Tendsto (fun lam : ℝ => (Real.sqrt lam : ℂ) *
      (∫ t in (-b)..b, A t * Complex.exp ((lam : ℂ) * centeredPhase σ t)) -
        A 0 * (Real.sqrt Real.pi : ℂ)) atTop (𝓝 0) := by
    simpa [b] using H.sub (tendsto_const_nhds (x := A 0 * (Real.sqrt Real.pi : ℂ)))
  apply (tendsto_mul_unit_zero HE hrot).congr
  intro lam
  have hsin (x : ℝ) : Complex.sin (saddlePath (x + s)) =
      (σ : ℂ) * Complex.cos ((x : ℂ) + (σ * Real.sin x : ℝ) * I) := by
    have e : saddlePath (x + s) = (x : ℂ) + (σ * Real.sin x : ℝ) * I + (s : ℂ) := by
      unfold saddlePath
      rw [Real.cos_add, hs, hc]
      push_cast
      ring
    rw [e, Complex.sin_add, ← Complex.ofReal_sin, ← Complex.ofReal_cos, hs, hc]
    simp [mul_comm]
  have hw (x : ℝ) :
      saddleDerivative (x + s) * wave j lam (saddlePath (x + s)) =
        rot lam * (A x * Complex.exp ((lam : ℂ) * centeredPhase σ x)) := by
    unfold wave A
    rw [hsin]
    have eqexp : Complex.exp (-(lam : ℂ) * I * ((σ : ℂ) *
        Complex.cos ((x : ℂ) + (σ * Real.sin x : ℝ) * I))) =
        rot lam * Complex.exp ((lam : ℂ) * centeredPhase σ x) := by
      unfold rot centeredPhase
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [eqexp]
    ring
  have hshift :
      (∫ t in (s - b)..(s + b), saddleDerivative t * wave j lam (saddlePath t)) =
      ∫ x in (-b)..b, saddleDerivative (x + s) * wave j lam (saddlePath (x + s)) := by
    have H := intervalIntegral.integral_comp_add_right
      (f := fun t => saddleDerivative t * wave j lam (saddlePath t))
      (a := -b) (b := b) s
    simpa only [show -b + s = s - b by ring, add_comm b s] using H.symm
  have hAs : A 0 = saddleDerivative s * amplitude j (s : ℂ) := by
    simp only [A, zero_add, saddlePath, hc, Complex.ofReal_zero, zero_mul, sub_zero]
  change _ = (Real.sqrt lam : ℂ) *
    (∫ t in (s - b)..(s + b), saddleDerivative t * wave j lam (saddlePath t)) - _
  rw [hshift]
  simp_rw [hw]
  rw [intervalIntegral.integral_const_mul, hAs]
  ring

private noncomputable def saddleValue (j : ℕ) (lam : ℝ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) * Complex.exp (-1) *
    ((1 + I) * I ^ (j + 1) * Complex.exp (-(lam : ℂ) * I) +
     (1 - I) * (-I) ^ (j + 1) * Complex.exp ((lam : ℂ) * I))

/-- The two saddles occur at `π/2` and `3π/2`. A deformation of the circle
parameter gives a real Gaussian at each saddle. -/
private theorem wave_asymptotic (j : ℕ) :
    Tendsto (fun lam : ℝ => (Real.sqrt lam : ℂ) *
      (∫ t in (0 : ℝ)..(2 * Real.pi), wave j lam t) - saddleValue j lam) atTop (𝓝 0) := by
  have H₁ := saddle_arc j (s := Real.pi / 2) (σ := 1) (Or.inl rfl)
    Real.sin_pi_div_two Real.cos_pi_div_two
  have hs : Real.sin (Real.pi + Real.pi / 2) = -1 := by
    rw [add_comm, Real.sin_add_pi, Real.sin_pi_div_two]
  have hc : Real.cos (Real.pi + Real.pi / 2) = 0 := by
    rw [add_comm, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have H₂ := saddle_arc j (s := Real.pi + Real.pi / 2) (σ := -1) (Or.inr rfl) hs hc
  have E₁ : unitExp ((Real.pi / 2 : ℝ) : ℂ) = I := by
    unfold unitExp
    rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    simp
  have E₂ : unitExp ((Real.pi + Real.pi / 2 : ℝ) : ℂ) = -I := by
    unfold unitExp
    rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, hs, hc]
    simp
  have H := H₁.add H₂
  rw [add_zero] at H
  apply H.congr
  intro lam
  have hD₁ : saddleDerivative (Real.pi / 2) = 1 + I := by
    simp only [saddleDerivative, Real.sin_pi_div_two, Complex.ofReal_one, one_mul]
  have hD₂ : saddleDerivative (Real.pi + Real.pi / 2) = 1 - I := by
    simp only [saddleDerivative, hs, Complex.ofReal_neg, Complex.ofReal_one,
      neg_mul, one_mul, sub_eq_add_neg]
  simp only [hD₁, hD₂, amplitude, E₁, E₂, Complex.ofReal_one, Complex.ofReal_neg,
    mul_one, mul_neg, neg_mul, neg_neg, sub_self, Complex.I_sq, neg_sq,
    show Real.pi / 2 + Real.pi / 2 = Real.pi by ring,
    show Real.pi + Real.pi / 2 - Real.pi / 2 = Real.pi by ring,
    show Real.pi + Real.pi / 2 + Real.pi / 2 = 2 * Real.pi by ring]
  rw [wave_deform]
  have hC : Continuous (fun t => saddleDerivative t * wave j lam (saddlePath t)) := by
    unfold saddleDerivative wave amplitude saddlePath unitExp
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable 0 Real.pi) (hC.intervalIntegrable Real.pi (2 * Real.pi))]
  unfold saddleValue
  ring_nf

private noncomputable def saddleRadius (n : ℕ) : ℝ := Real.sqrt (2 / (n : ℝ))
private noncomputable def saddleFrequency (n : ℕ) : ℝ := Real.sqrt (8 * (n : ℝ))
private noncomputable def displacement (n : ℕ) (t : ℝ) : ℂ :=
  (saddleRadius n : ℂ) * unitExp t

private theorem saddleRadius_pos {n : ℕ} (hn : 0 < n) : 0 < saddleRadius n := by
  unfold saddleRadius
  positivity

private theorem saddleRadius_sq {n : ℕ} (hn : 0 < n) : (n : ℝ) * saddleRadius n ^ 2 = 2 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [saddleRadius, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hnR]

private theorem saddleRadius_limit : Tendsto saddleRadius atTop (𝓝 0) := by
  have H := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  unfold saddleRadius
  simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp H

private theorem saddleFrequency_limit : Tendsto saddleFrequency atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 8 by norm_num))

private theorem sqrt_frequency_mul_radius :
    Tendsto (fun n => Real.sqrt (saddleFrequency n) * saddleRadius n) atTop (𝓝 0) := by
  have H := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have E := H.const_mul ((8 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2)
  rw [mul_zero] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold saddleFrequency saddleRadius
  rw [Real.sqrt_eq_rpow (Real.sqrt _), ← Real.rpow_div_two_eq_sqrt _ (by positivity)]
  rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, Real.mul_rpow (by norm_num) np.le,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow (n : ℝ)]
  change (8 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 2 * (n : ℝ) ^ (-(1 / 4) : ℝ) = _
  have hx : (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) =
      (n : ℝ) ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_sub np]
    congr 1
    norm_num
  rw [← hx]
  ring

private noncomputable def exponentError (n : ℕ) (w : ℂ) : ℂ :=
  -((n : ℂ) + 1) * (Complex.log (1 + w) - (w - w ^ 2 / 2)) - w + w ^ 2 / 2

private theorem displacement_norm (n : ℕ) (t : ℝ) : ‖displacement n t‖ = saddleRadius n := by
  rw [displacement, unitExp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  exact abs_of_nonneg (Real.sqrt_nonneg _)

private theorem exponentError_bound {n : ℕ} (hn : 0 < n) (hr : saddleRadius n ≤ 1 / 2)
    (t : ℝ) : ‖exponentError n (displacement n t)‖ ≤ 5 * saddleRadius n := by
  let r := saddleRadius n
  let w := displacement n t
  have hwr : ‖w‖ = r := displacement_norm n t
  have hp : 0 < r := saddleRadius_pos hn
  have hnr : (n : ℝ) * r ^ 2 = 2 := saddleRadius_sq hn
  have hlt : ‖w‖ < 1 := by rw [hwr]; linarith
  have hlog := Complex.norm_log_sub_logTaylor_le 2 hlt
  have eq_log : Complex.logTaylor 3 w = w - w ^ 2 / 2 := by
    norm_num [Complex.logTaylor, Finset.sum_range_succ]
    ring
  rw [eq_log, hwr] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have h_inv : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - r)]
    linarith
  have hlog' : ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖ ≤ r ^ 3 := by
    apply hlog.trans
    have H := mul_le_mul_of_nonneg_left h_inv (show 0 ≤ r ^ 3 by positivity)
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).2
    linarith [show 0 ≤ r ^ 3 by positivity]
  have h3 : ((n : ℝ) + 1) * r ^ 3 ≤ 3 * r := by
    have H : (r ^ 2 : ℝ) ≤ 1 := by nlinarith
    have e : ((n : ℝ) + 1) * r ^ 3 = r * (2 + r ^ 2) := by
      linear_combination r * hnr
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (show 2 + r ^ 2 ≤ 3 by linarith) hp.le]
  have hq : r ^ 2 / 2 ≤ r := by nlinarith
  change ‖exponentError n w‖ ≤ 5 * r
  unfold exponentError
  apply (norm_add_le _ _).trans
  refine (add_le_add (b := 4 * r) (d := r) ?_ ?_).trans (by ring_nf; rfl)
  · apply (norm_sub_le _ _).trans
    have e : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [norm_mul, norm_neg, hwr, e]
    calc
      _ ≤ ((n : ℝ) + 1) * r ^ 3 + r := by gcongr
      _ ≤ 4 * r := by linarith
  · rw [norm_div, norm_pow, hwr, show ‖(2 : ℂ)‖ = 2 by simp]
    convert hq using 1

private theorem logarithm_phase {n : ℕ} (hn : 0 < n)
    (t : ℝ) :
    2 / displacement n t - ((n : ℂ) + 1) * Complex.log (1 + displacement n t) =
      -(saddleFrequency n : ℂ) * I * (Real.sin t : ℂ) +
        unitExp t ^ 2 + exponentError n (displacement n t) := by
  let r := saddleRadius n
  let u := unitExp t
  have hp : 0 < r := saddleRadius_pos hn
  have hRc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hnR : (n : ℝ) * r ^ 2 = 2 := saddleRadius_sq hn
  have hnC : (n : ℂ) * (r : ℂ) ^ 2 = 2 := by exact_mod_cast hnR
  have hfr : saddleFrequency n = 2 * (n : ℝ) * r := by
    have hx : 0 ≤ 2 * (n : ℝ) * r := by positivity
    unfold saddleFrequency
    have e : (2 * (n : ℝ) * r) ^ 2 = 8 * (n : ℝ) := by
      linear_combination (4 * (n : ℝ)) * hnR
    rw [← e, Real.sqrt_sq hx]
  have hfrC : (saddleFrequency n : ℂ) = 2 * (n : ℂ) * (r : ℂ) := by exact_mod_cast hfr
  have hinv : u⁻¹ - u = -2 * I * (Real.sin t : ℂ) := by
    unfold u unitExp
    rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.sin_neg, Complex.cos_neg, ← Complex.ofReal_sin]
    ring
  have hnr : (n : ℂ) * (r : ℂ) = 2 / (r : ℂ) := by
    apply (eq_div_iff hRc).2
    linear_combination hnC
  change _ = _ + u ^ 2 + _
  rw [hfrC, exponentError]
  change 2 / ((r : ℂ) * u) - _ = _
  have he : (2 : ℂ) / ((r : ℂ) * u) = (n : ℂ) * (r : ℂ) * u⁻¹ := by
    rw [div_mul_eq_div_mul_one_div, ← hnr, one_div]
  rw [he]
  have he' : (n : ℂ) * (r : ℂ) * u⁻¹ =
      (n : ℂ) * (r : ℂ) * (u - 2 * I * (Real.sin t : ℂ)) := by
    congr 1
    linear_combination hinv
  rw [he']
  unfold displacement
  change _ = -(2 * (n : ℂ) * (r : ℂ)) * I * _ + u ^ 2 +
    (-((n : ℂ) + 1) * (Complex.log (1 + (r : ℂ) * u) -
      ((r : ℂ) * u - ((r : ℂ) * u) ^ 2 / 2)) - (r : ℂ) * u + ((r : ℂ) * u) ^ 2 / 2)
  linear_combination (u ^ 2 / 2) * hnC

private noncomputable def localFactor (A : ℂ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  A (1 + displacement n t) * Complex.exp (exponentError n (displacement n t))

private theorem localFactor_bound {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      ‖localFactor A n t - A 1‖ ≤ B * saddleRadius n := by
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp hA.differentiableAt.hasDerivAt.isBigO_sub
  obtain ⟨δ, hδ, hAδ⟩ := Metric.eventually_nhds_iff.mp hK
  refine ⟨Real.exp 1 * max K 0 + 10 * ‖A 1‖, by positivity, ?_⟩
  have hδr : ∀ᶠ n in atTop, saddleRadius n < δ :=
    saddleRadius_limit.eventually (gt_mem_nhds hδ)
  have hr : ∀ᶠ n in atTop, saddleRadius n < 1 / 5 :=
    saddleRadius_limit.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hδr, hr, eventually_gt_atTop 0] with n hnδ hn hn0 t
  let w := displacement n t
  let E := exponentError n w
  have hR : ‖w‖ = saddleRadius n := displacement_norm n t
  have hpos := saddleRadius_pos hn0
  have hAd : ‖A (1 + w) - A 1‖ ≤ max K 0 * saddleRadius n := by
    have H := hAδ (show dist (1 + w) 1 < δ by simpa [dist_eq_norm, hR] using hnδ)
    simp only [add_sub_cancel_left, hR] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
  have hE := exponentError_bound hn0 (by linarith) t
  have hE1 : ‖E‖ ≤ 1 := hE.trans (by linarith)
  have he : ‖Complex.exp E‖ ≤ Real.exp 1 :=
    (Complex.norm_exp_le_exp_norm E).trans (Real.exp_le_exp.mpr hE1)
  have hd : ‖Complex.exp E - 1‖ ≤ 10 * saddleRadius n :=
    (Complex.norm_exp_sub_one_le hE1).trans (by linarith)
  have eq : localFactor A n t - A 1 =
      (A (1 + w) - A 1) * Complex.exp E + A 1 * (Complex.exp E - 1) := by
    unfold localFactor w E
    ring
  rw [eq]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ (max K 0 * saddleRadius n) * Real.exp 1 + ‖A 1‖ * (10 * saddleRadius n) := by
      rw [norm_mul, norm_mul]
      gcongr
    _ = _ := by ring

private theorem tendsto_zero_of_norm_bound {α : Type*} {l : Filter α} {f : α → ℂ} {g : α → ℝ}
    (hg : Tendsto g l (𝓝 0)) (h : ∀ᶠ n in l, ‖f n‖ ≤ g n) : Tendsto f l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, hg.eventually (gt_mem_nhds hε)] with n hn hng
  simpa only [dist_zero_right] using hn.trans_lt hng

private theorem factor_continuous {A : ℂ → ℂ}
    (hA : ∀ z, ‖z‖ < 9 → AnalyticAt ℂ A z) {n : ℕ} (hr : saddleRadius n < 1) :
    Continuous (localFactor A n) := by
  have hw : Continuous (displacement n) := by unfold displacement unitExp; fun_prop
  have hAc : Continuous (fun t => A (1 + displacement n t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have H : ‖1 + displacement n t‖ < 9 :=
      (norm_add_le _ _).trans_lt (by rw [norm_one, displacement_norm]; linarith)
    have E : ContinuousAt (fun t : ℝ => (1 : ℂ) + displacement n t) t := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (1 : ℂ) + displacement n t)
      (x := t) (hA _ H).continuousAt E
  have hl : Continuous (fun t => Complex.log (1 + displacement n t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have h := Complex.mem_slitPlane_of_norm_lt_one (show ‖displacement n t‖ < 1 by
      rwa [displacement_norm])
    have E : ContinuousAt (fun t : ℝ => (1 : ℂ) + displacement n t) t := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (1 : ℂ) + displacement n t)
      (x := t) (continuousAt_clog h) E
  have he : Continuous (fun t => exponentError n (displacement n t)) := by
    unfold exponentError
    fun_prop
  unfold localFactor
  exact hAc.mul (Complex.continuous_exp.comp he)

private theorem inner_circle {A f : ℂ → ℂ} (j n : ℕ) (hn : 0 < n) (hr : saddleRadius n < 1)
    (hf : ∀ z, ‖z‖ < 9 → z ≠ 1 → f z = (1 - z) ^ j * A z * Complex.exp (2 / (z - 1))) :
    (∮ z in C(1, saddleRadius n), (z ^ (n + 1))⁻¹ * f z) =
      I * (-1) ^ j * (saddleRadius n : ℂ) ^ (j + 1) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), localFactor A n t * wave j (saddleFrequency n) t := by
  let r := saddleRadius n
  rw [circleIntegral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have e0 : circleMap 0 r t = displacement n t := by rw [circleMap_zero, displacement, unitExp]
  have e1 : circleMap 1 r t = 1 + displacement n t := by
    rw [← e0]
    simp [circleMap]
  have hrw : 0 < ‖displacement n t‖ := by
    rw [displacement_norm]
    exact saddleRadius_pos hn
  have h9 : ‖1 + displacement n t‖ < 9 :=
    (norm_add_le _ _).trans_lt (by rw [norm_one, displacement_norm]; linarith)
  have h1 : (1 : ℂ) + displacement n t ≠ 1 := by
    simpa using (norm_pos_iff.mp hrw)
  have hz : (1 : ℂ) + displacement n t ≠ 0 :=
    Complex.slitPlane_ne_zero
      (Complex.mem_slitPlane_of_norm_lt_one (show ‖displacement n t‖ < 1 by rwa [displacement_norm]))
  have hpw : (((1 : ℂ) + displacement n t) ^ (n + 1))⁻¹ =
      Complex.exp (-((n : ℂ) + 1) * Complex.log (1 + displacement n t)) := by
    rw [neg_mul, Complex.exp_neg, ← Nat.cast_succ, Complex.exp_nat_mul, Complex.exp_log hz]
  change deriv (circleMap 1 r) t • (((circleMap 1 r t) ^ (n + 1))⁻¹ * f (circleMap 1 r t)) = _
  rw [deriv_circleMap, e0, e1, smul_eq_mul, hf _ h9 h1, hpw]
  rw [show (1 : ℂ) - (1 + displacement n t) = -displacement n t by ring, add_sub_cancel_left]
  calc
    _ = displacement n t * I * (-displacement n t) ^ j * A (1 + displacement n t) *
        Complex.exp (2 / displacement n t - ((n : ℂ) + 1) * Complex.log (1 + displacement n t)) := by
      rw [sub_eq_add_neg, ← neg_mul, Complex.exp_add]
      ring
    _ = _ := by
      rw [logarithm_phase hn t, Complex.exp_add, Complex.exp_add]
      unfold wave amplitude localFactor
      simp only [← Complex.ofReal_sin, displacement]
      rw [show -((saddleRadius n : ℂ) * unitExp t) =
        (-1 : ℂ) * (saddleRadius n : ℂ) * unitExp t by ring]
      rw [mul_pow, mul_pow, pow_succ (saddleRadius n : ℂ), pow_succ (unitExp t)]
      ring

private theorem wave_norm (j : ℕ) (y t : ℝ) : ‖wave j y (t : ℂ)‖ ≤ Real.exp 1 := by
  have hu : ‖unitExp (t : ℂ)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have he : ‖Complex.exp (-(y : ℂ) * I * Complex.sin (t : ℂ))‖ = 1 := by
    rw [← Complex.ofReal_sin, show -(y : ℂ) * I * (Real.sin t : ℂ) =
      ((-y * Real.sin t : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [wave, amplitude, norm_mul, norm_mul, norm_pow, hu, one_pow, one_mul, he, mul_one]
  have H := Complex.norm_exp_le_exp_norm (unitExp (t : ℂ) ^ (2 : ℕ))
  rw [norm_pow, hu, one_pow] at H
  exact H

private theorem local_wave_asymptotic {A : ℂ → ℂ}
    (hA : ∀ z, ‖z‖ < 9 → AnalyticAt ℂ A z) (j : ℕ) :
    Tendsto (fun n : ℕ => (Real.sqrt (saddleFrequency n) : ℂ) *
      (∫ t in (0 : ℝ)..(2 * Real.pi), localFactor A n t * wave j (saddleFrequency n) t) -
        A 1 * saddleValue j (saddleFrequency n)) atTop (𝓝 0) := by
  obtain ⟨B, hB, heB⟩ := localFactor_bound (hA 1 (by simp))
  let D := fun n : ℕ =>
    (Real.sqrt (saddleFrequency n) : ℂ) *
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (localFactor A n t - A 1) * wave j (saddleFrequency n) t
  have hD : Tendsto D atTop (𝓝 0) := by
    have HT := sqrt_frequency_mul_radius.const_mul (B * Real.exp 1 * (2 * Real.pi))
    rw [mul_zero] at HT
    apply tendsto_zero_of_norm_bound HT
    filter_upwards [heB] with n hn
    dsimp [D]
    have V : ‖∫ t in (0 : ℝ)..(2 * Real.pi),
        (localFactor A n t - A 1) * wave j (saddleFrequency n) t‖ ≤
        (B * saddleRadius n * Real.exp 1) * (2 * Real.pi) := by
      have H := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := 2 * Real.pi) (C := B * saddleRadius n * Real.exp 1)
        (f := fun t => (localFactor A n t - A 1) * wave j (saddleFrequency n) t)
        (fun t _ => by
          rw [norm_mul]
          exact mul_le_mul (hn t) (wave_norm j _ t) (norm_nonneg _)
            (mul_nonneg hB (Real.sqrt_nonneg _)))
      simpa only [sub_zero, abs_of_nonneg Real.two_pi_pos.le] using H
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt (saddleFrequency n) * (B * saddleRadius n * Real.exp 1 * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left V (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hw := (wave_asymptotic j).comp saddleFrequency_limit
  have H := hD.add (hw.const_mul (A 1))
  rw [mul_zero, add_zero] at H
  apply H.congr'
  have er : ∀ᶠ n in atTop, saddleRadius n < 1 := saddleRadius_limit.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [er] with n hr
  have hwc : Continuous (fun t : ℝ => wave j (saddleFrequency n) (t : ℂ)) := by
    unfold wave amplitude unitExp
    fun_prop
  have HC : Continuous (fun t : ℝ => localFactor A n t * wave j (saddleFrequency n) t) :=
    (factor_continuous hA hr).mul hwc
  have HD : Continuous (fun t : ℝ => A 1 * wave j (saddleFrequency n) t) :=
    continuous_const.mul hwc
  dsimp only [D, Function.comp_apply]
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (HC.intervalIntegrable _ _) (HD.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  ring

private theorem outer_circle_small (f : ℂ → ℂ) (s : ℝ)
    (hf : ∀ z, ‖z‖ < 9 → z ≠ 1 → AnalyticAt ℂ f z) :
    Tendsto (fun n : ℕ => Complex.ofReal ((n : ℝ) ^ s) *
      (∮ z in C(1, 3), (z ^ (n + 1))⁻¹ * f z)) atTop (𝓝 0) := by
  have H : ContinuousOn f (Metric.sphere (1 : ℂ) 3) := by
    intro z hz
    have hz' : ‖z - 1‖ = 3 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz'
    exact (hf z (norm_sub_one_lt_nine hz'.le) hz1).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (1 : ℂ) 3).exists_bound_of_continuousOn H
  have hT := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (Real.log 2)
    (Real.log_pos (by norm_num))).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have HT := hT.const_mul (2 * Real.pi * 3 * max C 0)
  rw [mul_zero] at HT
  apply tendsto_zero_of_norm_bound HT
  apply Eventually.of_forall
  intro n
  have e_exp : ((2 : ℝ) ^ n)⁻¹ = Real.exp (-(Real.log 2) * (n : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg, neg_mul]
  have Hn := circleIntegral.norm_integral_le_of_norm_le_const (f := fun z : ℂ =>
    (z ^ (n + 1))⁻¹ * f z) (c := 1) (show (0 : ℝ) ≤ 3 by norm_num)
    (C := Real.exp (-(Real.log 2) * (n : ℝ)) * max C 0) (fun z hz => by
      have hz' : ‖z - 1‖ = 3 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hz2 : 2 ≤ ‖z‖ := by linarith [norm_sub_le z (1 : ℂ), norm_one (α := ℂ)]
      have invle : ‖z‖⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hz2
      have hp : ‖z‖⁻¹ ≤ 1 := invle.trans (by norm_num)
      rw [norm_mul, norm_inv, norm_pow, ← inv_pow, pow_succ, ← e_exp, ← inv_pow]
      exact mul_le_mul
        ((mul_le_mul_of_nonneg_left hp (by positivity)).trans (by
          rw [mul_one]
          exact pow_le_pow_left₀ (by positivity) invle _))
        ((hC z hz).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc
    _ ≤ (n : ℝ) ^ s * (2 * Real.pi * 3 * (Real.exp (-(Real.log 2) * (n : ℝ)) * max C 0)) :=
      mul_le_mul_of_nonneg_left Hn (by positivity)
    _ = _ := by simp only [Function.comp_apply]; ring

private noncomputable def powerExponent (j : ℕ) : ℝ := (j : ℝ) / 2 + 3 / 4
private noncomputable def coefficientScale (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (((j : ℝ) + 1) / 2) / ((8 : ℝ) ^ (1 / 4 : ℝ) * (2 * Real.pi))

private theorem coefficientScale_pos (j : ℕ) : 0 < coefficientScale j := by
  unfold coefficientScale
  positivity

private theorem scale_identity {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (n : ℝ) ^ powerExponent j * saddleRadius n ^ (j + 1) =
      (2 * Real.pi) * coefficientScale j * Real.sqrt (saddleFrequency n) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold saddleRadius saddleFrequency coefficientScale
  rw [Real.sqrt_eq_rpow (2 / (n : ℝ)), ← Real.rpow_mul_natCast (by positivity)]
  rw [show (1 / 2 : ℝ) * ((j + 1 : ℕ) : ℝ) = ((j : ℝ) + 1) / 2 by push_cast; ring]
  rw [Real.div_rpow (by norm_num) hnR.le,
    Real.sqrt_eq_rpow (Real.sqrt _), ← Real.rpow_div_two_eq_sqrt _ (by positivity),
    show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
    Real.mul_rpow (by norm_num) hnR.le]
  have e : (n : ℝ) ^ powerExponent j / (n : ℝ) ^ (((j : ℝ) + 1) / 2) =
      (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_sub hnR]
    congr 1
    unfold powerExponent
    ring
  rw [show (n : ℝ) ^ powerExponent j *
      ((2 : ℝ) ^ (((j : ℝ) + 1) / 2) / (n : ℝ) ^ (((j : ℝ) + 1) / 2)) =
      (2 : ℝ) ^ (((j : ℝ) + 1) / 2) *
        ((n : ℝ) ^ powerExponent j / (n : ℝ) ^ (((j : ℝ) + 1) / 2)) by ring, e]
  field_simp

private theorem coefficient_asymptotic {A f : ℂ → ℂ} (j : ℕ)
    (hA : ∀ z, ‖z‖ < 9 → AnalyticAt ℂ A z)
    (hF : ∀ z, ‖z‖ < 9 → z ≠ 1 → AnalyticAt ℂ f z)
    (hf : ∀ z, ‖z‖ < 9 → z ≠ 1 → f z = (1 - z) ^ j * A z * Complex.exp (2 / (z - 1))) :
    Tendsto (fun n : ℕ => Complex.ofReal ((n : ℝ) ^ powerExponent j) * PowerSeries.coeff n (taylor f) -
      ((-1 : ℂ) ^ (j + 1) * (coefficientScale j : ℂ)) * A 1 * saddleValue j (saddleFrequency n))
      atTop (𝓝 0) := by
  let den : ℂ := 2 * (Real.pi : ℂ) * I
  have hd : den ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  let K : ℂ := (-1 : ℂ) ^ (j + 1) * (coefficientScale j : ℂ)
  have ho := (outer_circle_small f (powerExponent j) hF).div_const den
  rw [zero_div] at ho
  have hi := (local_wave_asymptotic hA j).const_mul K
  rw [mul_zero] at hi
  have H := ho.add hi
  rw [add_zero] at H
  apply H.congr'
  have hr : ∀ᶠ n in atTop, saddleRadius n < 1 := saddleRadius_limit.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hr, eventually_gt_atTop 0] with n hn hn0
  let W : ℂ := Complex.ofReal ((n : ℝ) ^ powerExponent j)
  let O : ℂ := ∮ z in C(1, 3), (z ^ (n + 1))⁻¹ * f z
  let J : ℂ := ∫ t in (0 : ℝ)..(2 * Real.pi), localFactor A n t * wave j (saddleFrequency n) t
  let V : ℂ := (Real.sqrt (saddleFrequency n) : ℂ)
  let S : ℂ := saddleValue j (saddleFrequency n)
  let a := PowerSeries.coeff n (taylor f)
  change W * O / den + K * (V * J - A 1 * S) = W * a - K * A 1 * S
  have he := coefficient_circle_diff f n (saddleRadius_pos hn0) hn hF
  rw [inner_circle j n hn0 hn hf] at he
  change den * a = O - I * (-1) ^ j * (saddleRadius n : ℂ) ^ (j + 1) * J at he
  have hs : W * (saddleRadius n : ℂ) ^ (j + 1) =
      (2 * (Real.pi : ℂ)) * (coefficientScale j : ℂ) * V := by
    unfold W V
    exact_mod_cast scale_identity hn0 j
  have hin : W * (I * (-1 : ℂ) ^ j * (saddleRadius n : ℂ) ^ (j + 1) * J) =
      -(den * K * V * J) := by
    calc
      _ = I * (-1 : ℂ) ^ j * (W * (saddleRadius n : ℂ) ^ (j + 1)) * J := by ring
      _ = _ := by rw [hs]; unfold den K; rw [pow_succ]; ring
  have hwa : W * a = W * O / den + K * V * J := by
    apply mul_right_cancel₀ hd
    rw [add_mul, div_mul_cancel₀ _ hd, mul_assoc W, mul_comm a den, he, mul_sub, hin]
    ring
  rw [hwa]
  ring

private noncomputable def weightedGenerating (j : ℕ) (z : ℂ) : ℂ :=
  (1 - z) ^ j * generating z

private theorem weightedGenerating_analytic (j : ℕ) (z : ℂ) (hz : ‖z‖ < 9) (h1 : z ≠ 1) :
    AnalyticAt ℂ (weightedGenerating j) z := by
  have hg : AnalyticAt ℂ generating z :=
    (show AnalyticAt ℂ Complex.exp _ by fun_prop).comp
      ((numerator_analytic z).neg.div (cosine_analytic z) (cosine_ne hz h1))
  exact (show AnalyticAt ℂ (fun w : ℂ => (1 - w) ^ j) z by fun_prop).fun_mul hg

private theorem weightedGenerating_zero (n : ℕ) :
    PowerSeries.coeff n (taylor (weightedGenerating 0)) = (coefficient n : ℂ) := by
  have h : weightedGenerating 0 = generating := by
    funext z
    simp [weightedGenerating]
  rw [h, generating_coeff]

private theorem weightedGenerating_one {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n (taylor (weightedGenerating 1)) =
      ((coefficient n - coefficient (n - 1) : ℝ) : ℂ) := by
  have hR : Represents (1 - PowerSeries.X) (fun z : ℂ => 1 - z) := by
    have H : Represents (1 : PowerSeries ℂ) (fun _ => 1) := by simpa using rep_const 1
    filter_upwards [H, rep_X] with z h1 hX
    simpa only [map_sub, mul_sub] using h1.sub hX
  have hE : (fun z => (1 - z) * generating z) =ᶠ[𝓝 0] weightedGenerating 1 :=
    Eventually.of_forall fun z => by simp [weightedGenerating]
  have he := taylor_eq ((hR.mul (taylor_rep generating_analytic)).congr hE)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [he, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, generating_coeff, generating_coeff]
  simp

private theorem saddleValue_re (x : ℝ) :
    (saddleValue 0 x).re =
      -(2 * Real.sqrt 2 * Real.sqrt Real.pi * Real.exp (-1)) * Real.cos (x + Real.pi / 4) ∧
    (saddleValue 1 x).re =
      -(2 * Real.sqrt 2 * Real.sqrt Real.pi * Real.exp (-1)) * Real.sin (x + Real.pi / 4) := by
  have hp : Complex.exp ((x : ℂ) * I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * I := by
    rw [Complex.exp_mul_I, Complex.ofReal_sin, Complex.ofReal_cos]
  have hn : Complex.exp (-(x : ℂ) * I) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * I := by
    rw [Complex.exp_mul_I, Complex.sin_neg, Complex.cos_neg, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    ring
  have he : Complex.exp (-1) = (Real.exp (-1) : ℂ) := by
    rw [Complex.ofReal_exp]
    norm_num
  constructor <;>
    simp only [saddleValue, hp, hn, he, pow_one, Nat.reduceAdd, neg_sq, Complex.I_sq,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.neg_re, Complex.neg_im, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
    ring_nf <;> norm_num [Real.sq_sqrt]

private theorem coefficient_limits :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ) * coefficient n -
        c * Real.cos (saddleFrequency n + Real.pi / 4)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (5 / 4 : ℝ) * (coefficient n - coefficient (n - 1)) +
        d * Real.sin (saddleFrequency n + Real.pi / 4)) atTop (𝓝 0) := by
  obtain ⟨A, hA, ⟨a, ha, haA⟩, hF⟩ := singular_factor
  have h (j : ℕ) := coefficient_asymptotic (A := A) (f := weightedGenerating j) j hA
    (weightedGenerating_analytic j) (fun z hz h1 => by rw [weightedGenerating, hF z hz h1, mul_assoc])
  let B := 2 * Real.sqrt 2 * Real.sqrt Real.pi * Real.exp (-1)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨coefficientScale 0 * a * B, coefficientScale 1 * a * B,
    mul_pos (mul_pos (coefficientScale_pos _) ha) hB,
    mul_pos (mul_pos (coefficientScale_pos _) ha) hB, ?_, ?_⟩
  · have H := Complex.continuous_re.continuousAt.tendsto.comp (h 0)
    rw [Complex.zero_re] at H
    apply H.congr
    intro n
    dsimp only [Function.comp_apply]
    rw [weightedGenerating_zero, haA, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    have e : ((-1 : ℂ) ^ ((0 : ℕ) + 1) * (coefficientScale 0 : ℂ)) * (a : ℂ) =
        ((-(coefficientScale 0 * a) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.re_ofReal_mul, (saddleValue_re _).1]
    norm_num [powerExponent]
    unfold B
    ring
  · have H := Complex.continuous_re.continuousAt.tendsto.comp (h 1)
    rw [Complex.zero_re] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply]
    rw [weightedGenerating_one hn, haA, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    have e : ((-1 : ℂ) ^ ((1 : ℕ) + 1) * (coefficientScale 1 : ℂ)) * (a : ℂ) =
        ((coefficientScale 1 * a : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.re_ofReal_mul, (saddleValue_re _).2]
    norm_num [powerExponent]
    unfold B
    ring

end OMA.A354399Proof

theorem OMA.solution : OMA.R_oeis_a354399_R1.H2 := by
  exact OMA.A354399Proof.coefficient_limits
