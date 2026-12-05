import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R1
import Mathlib

/-!
# Integer certificates for the Davies polynomial bound

Credit: @masmt555

James Davies, arXiv:2610.12301, Theorems 2.1 and 8.1 and Appendix A, relates a
polynomial minorant of the spherical kernel to finite distance-avoidance certificates.
We prove the periodic density estimate by smoothing and Fourier expansion. For the
reverse certificate bound we separate on the compactified frequency line, remove the
atom at infinity by replicating rational sites, and periodize the resulting kernel.
Using DeCorte, de Oliveira Filho and Vallentin, arXiv:1804.09099, §§5–6, we round
continuous completely positive kernels by mixtures of nonnegative functions. The
spherical autocorrelation is weakly continuous on the positive L² unit ball. Its zero
set gives a compact independent set via density points. Finally a common denominator
maps the finite rational configuration into the integer lattice.

The spherical moment calculations build on @masmt555's PRs #113334 and #115319.
The one-dimensional cosine-decay argument is adapted from @AlfredMelson's PR #33849
(commit fe06bf6cc7699d9ff32acb069182a5568febb445).
-/

section

section


open Finset
namespace DaviesCert

noncomputable def omegaD (d : ℕ) (t : ℝ) : ℝ :=
  (∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
  (∫ u in (-1:ℝ)..1, (1-u^2)^(((d:ℝ)-3)/2))

end DaviesCert

/- Coordinate moments and the spherical cosine marginal for invariant sphere measures. -/

open MeasureTheory Finset Polynomial
open scoped InnerProductSpace

namespace DaviesSphereMoment

private theorem choose_second (k : ℕ) :
    ((2*(k+1)).choose 2 : ℝ) = (k+1:ℝ)*(2*k+1) := by
  have h : (2*(k+1)).choose 2 = (k+1)*(2*k+1) := by
    rw [Nat.choose_two_right, show 2*(k+1)-1=2*k+1 by omega]
    have h' : 2*(k+1)*(2*k+1) = (k+1)*(2*k+1)*2 := by ring
    rw [h',Nat.mul_div_cancel]
    decide
  exact_mod_cast h

private theorem mixed_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a b : Ω → ℝ) (k : ℕ)
    (hi : ∀ u v : ℕ, Integrable (fun x ↦ b x^u*a x^v) μ)
    (rad : ∀ t : ℝ, (∫ x, (a x+t*b x)^(2*(k+1)) ∂μ) =
      (1+t^2)^(k+1) * ∫ x, a x^(2*(k+1)) ∂μ) :
    (2*k+1:ℝ) * (∫ x, a x^(2*k)*b x^2 ∂μ) = ∫ x, a x^(2*(k+1)) ∂μ := by
  let m := 2*(k+1)
  let A := ∫ x, a x^m ∂μ
  let I (i : ℕ) := ∫ x, b x^i*a x^(m-i) ∂μ
  let P : ℝ[X] := ∑ i ∈ range (m+1), C ((m.choose i:ℝ)*I i)*X^i
  let Q : ℝ[X] := ∑ i ∈ range (k+2), C (((k+1).choose i:ℝ)*A)*X^(2*i)
  have heval (t : ℝ) : P.eval t = ∫ x, (a x+t*b x)^m ∂μ := by
    have hfun : (fun x ↦ (a x+t*b x)^m) = fun x ↦ ∑ i ∈ range (m+1),
          (((m.choose i:ℝ)*t^i)*(b x^i*a x^(m-i))) := by
      funext x
      rw [add_comm (a x), add_pow]
      apply sum_congr rfl
      intro i _
      rw [mul_pow]
      ring
    rw [hfun, integral_finsetSum _ (fun i _ ↦ (hi i _).const_mul _)]
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, integral_const_mul]
    apply sum_congr rfl
    intro i _
    dsimp [I]
    ring
  have hq (t : ℝ) : Q.eval t = (1+t^2)^(k+1)*A := by
    rw [add_comm 1, add_pow, sum_mul]
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    apply sum_congr rfl
    intro i _
    rw [pow_mul]
    ring
  have he : P = Q := Polynomial.funext fun t ↦ (heval t).trans ((rad t).trans (hq t).symm)
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 2) he
  simp only [P,Q,finsetSum_coeff,coeff_C_mul,coeff_X_pow, mul_ite, mul_one, mul_zero] at hc
  have hp2 : (∑ i ∈ range (m+1), if 2=i then (m.choose i:ℝ)*I i else 0) =
      (m.choose 2:ℝ)*I 2 := by simp [m]
  have hq2 : (∑ i ∈ range (k+2), if 2=2*i then ((k+1).choose i:ℝ)*A else 0) =
      (k+1:ℝ)*A := by
    simp only [show ∀ i : ℕ, (2=2*i) ↔ i=1 by intro i; omega]
    simp
  rw [hp2,hq2] at hc
  dsimp [m,I,A] at hc ⊢
  rw [choose_second, show 2*(k+1)-2 = 2*k by omega] at hc
  rw [show (fun x ↦ b x^2*a x^(2*k)) = fun x ↦ a x^(2*k)*b x^2 by funext x; ring] at hc
  nlinarith [show 0 < (k:ℝ)+1 by positivity]

theorem sphere_moment_recurrence {d : ℕ} (j : Fin d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hinv : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      MeasurePreserving e μ μ) (k : ℕ) :
    ((d:ℝ)+2*k) * (∫ x, (x j)^(2*(k+1)) ∂μ) =
      (2*k+1:ℝ) * ∫ x, (x j)^(2*k) ∂μ := by
  let M := ∫ x, (x j)^(2*(k+1)) ∂μ
  let L (i : Fin d) := ∫ x, (x j)^(2*k)*(x i)^2 ∂μ
  have unit_coord {x : (EuclideanSpace ℝ (Fin d))} (hx : ‖x‖=1) (i : Fin d) : |x i| ≤ 1 := by
    simpa [Real.norm_eq_abs,hx] using PiLp.norm_apply_le x i
  have integrable_coords (i i' : Fin d) (u v : ℕ) :
      Integrable (fun x : (EuclideanSpace ℝ (Fin d)) ↦ (x i)^u*(x i')^v) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (by fun_prop)
    filter_upwards [hsphere] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (unit_coord hx _))
      (by positivity) (pow_le_one₀ (abs_nonneg _) (unit_coord hx _))
  have hL (i : Fin d) (hij : i ≠ j) : (2*k+1:ℝ)*L i = M := by
    apply mixed_moment μ (fun x : (EuclideanSpace ℝ (Fin d)) ↦ x j) (fun x : (EuclideanSpace ℝ (Fin d)) ↦ x i) k (integrable_coords i j)
    intro t
    let v : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single j 1 + t • EuclideanSpace.single i 1
    let w : (EuclideanSpace ℝ (Fin d)) := ‖v‖ • EuclideanSpace.single j 1
    have he : ‖v‖ = ‖w‖ := by simp [w,norm_smul,EuclideanSpace.single, PiLp.norm_single]
    let g := (ℝ ∙ (v-w))ᗮ.reflection
    have hg : g v = w := Submodule.reflection_sub he
    have hv (x : (EuclideanSpace ℝ (Fin d))) : inner ℝ v x = x j+t*x i := by
      simp [v, inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left]
    have hw (x : (EuclideanSpace ℝ (Fin d))) : inner ℝ w x = ‖v‖*x j := by
      simp [w,real_inner_smul_left,EuclideanSpace.inner_single_left]
    have hnorm : ‖v‖^2 = 1+t^2 := by
      rw [← real_inner_self_eq_norm_sq, hv]
      simp [v,EuclideanSpace.single,PiLp.add_apply, PiLp.smul_apply,hij,hij.symm]
      ring
    have hmap := (hinv g).integral_comp g.toHomeomorph.measurableEmbedding
      (fun x : (EuclideanSpace ℝ (Fin d)) ↦ (inner ℝ w x)^(2*(k+1)))
    simp only [← hg,g.inner_map_map] at hmap
    calc (∫ x, (x j+t*x i)^(2*(k+1)) ∂μ) =
          ∫ x, (inner ℝ v x)^(2*(k+1)) ∂μ := by simp_rw [hv]
         _ = ∫ x, (inner ℝ w x)^(2*(k+1)) ∂μ := by simpa only [hg] using hmap
         _ = (1+t^2)^(k+1) * ∫ x, (x j)^(2*(k+1)) ∂μ := by
           simp_rw [hw, mul_pow]
           rw [integral_const_mul, pow_mul ‖v‖, hnorm]
  have hself : L j = M := by
    dsimp [L,M]
    simp_rw [← pow_add, show 2*k+2=2*(k+1) by omega]
  have hsum : ∑ i, L i = ∫ x, (x j)^(2*k) ∂μ := by
    dsimp [L]
    rw [← integral_finsetSum _ (fun i _ ↦ integrable_coords j i (2*k) 2)]
    apply integral_congr_ae
    filter_upwards [hsphere] with x hx
    rw [← mul_sum, ← EuclideanSpace.real_norm_sq_eq, hx]
    ring
  have hsum' : (∑ i ∈ (univ.erase j), (2*k+1:ℝ)*L i) = (d-1:ℕ)*M := by
    calc _ = ∑ _i ∈ (univ.erase j), M := by
            apply sum_congr rfl
            exact fun i hi ↦ hL i (mem_erase.mp hi).1
         _ = _ := by simp
  have heq := sum_erase_add univ (fun i ↦ (2*k+1:ℝ)*L i) (mem_univ j)
  rw [hsum',hself,← mul_sum,hsum] at heq
  have hd : 1 ≤ d := by have := j.isLt; omega
  rw [Nat.cast_sub hd, Nat.cast_one] at heq
  change ((d:ℝ)+2*k)*M = _
  linarith

theorem sphere_moment_of_recurrence {d : ℕ} (j : Fin d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hinv : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      MeasurePreserving e μ μ) (W : ℕ → ℝ)
    (hW : ∀ k : ℕ, ((d:ℝ)+2*k) * W (k+1) = (2*k+1:ℝ)*W k) (k : ℕ) :
    (∫ x, (x j)^(2*k) ∂μ)*W 0 = W k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := sphere_moment_recurrence j μ hsphere hinv k
    have hdn : 0 < d := by have := j.isLt; omega
    have hd : (d:ℝ)+2*k ≠ 0 := by positivity
    apply mul_left_cancel₀ hd
    calc ((d:ℝ)+2*k) * ((∫ x, (x j)^(2*(k+1)) ∂μ)*W 0) =
          (2*k+1) * ((∫ x, (x j)^(2*k) ∂μ)*W 0) := by
            rw [← mul_assoc, h, mul_assoc]
         _ = ((d:ℝ)+2*k)*W (k+1) := by rw [ih,hW]

end DaviesSphereMoment

open MeasureTheory Set Finset Filter
open scoped InnerProductSpace
namespace DaviesSphereMoment

private theorem coordinate_cos_series {d : ℕ} (j : Fin d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖=1) (t : ℝ) :
    HasSum (fun n : ℕ ↦ ((-1:ℝ)^n*t^(2*n)/(2*n).factorial) * ∫ x, (x j)^(2*n) ∂μ)
      (∫ x, Real.cos (t*x j) ∂μ) := by
  let F (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) := (-1:ℝ)^n*(t*x j)^(2*n)/(2*n).factorial
  let B (n : ℕ) := |t|^(2*n)/(2*n).factorial
  have hB : HasSum B (Real.cosh |t|) := Real.hasSum_cosh |t|
  have hsum : HasSum (fun n ↦ ∫ x, F n x ∂μ) (∫ x, Real.cos (t*x j) ∂μ) := by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence (fun n _ ↦ B n)
    · intro n
      dsimp [F]
      fun_prop
    · intro n
      filter_upwards [hsphere] with x hx
      have hcoord : |x j| ≤ 1 := by simpa [Real.norm_eq_abs,hx] using PiLp.norm_apply_le x j
      simp only [F,B,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _) hcoord
    · exact Eventually.of_forall (fun _ ↦ hB.summable)
    · simp only [hB.tsum_eq]
      exact integrable_const _
    · exact Eventually.of_forall (fun x ↦ Real.hasSum_cos (t*x j))
  convert hsum using 1
  funext n
  dsimp only [F]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_pow]
  ring

set_option maxHeartbeats 1500000 in
theorem sphere_cosine_marginal {d : ℕ} (j : Fin d) (hd : 3 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖=1)
    (hinv : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      MeasurePreserving e μ μ) (t : ℝ) :
    (∫ x, Real.cos (t*x j) ∂μ) =
      (∫ u in (-1:ℝ)..1, Real.cos (t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1, (1-u^2)^(((d:ℝ)-3)/2)) := by
  let moment (a : ℝ) (n : ℕ) : ℝ :=
    ∫ u in (-1:ℝ)..1, u^(2*n) * (1-u^2)^a

  have moment_recurrence (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
      (2*n+2*a+3) * moment a (n+1) = (2*n+1) * moment a n := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w :=
      (Real.continuous_rpow_const ha).comp (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    let f (u : ℝ) := u^(2*n+1)*(1-u^2)^(a+1)
    let df (u : ℝ) := (2*(n:ℝ)+1)*(u^(2*n)*w u) -
      (2*(n:ℝ)+2*a+3)*(u^(2*(n+1))*w u)
    have fc : Continuous f := by
      exact (continuous_id.pow _).mul ((Real.continuous_rpow_const (by linarith : 0 ≤ a+1)).comp
        (by fun_prop : Continuous (fun u : ℝ => 1-u^2)))
    have deriv (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) : HasDerivAt f (df u) u := by
      have hu' : 0 < 1-u^2 := by nlinarith [hu.1,hu.2,mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      have hbase := (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 2 u)
      have hpow := (Real.hasDerivAt_rpow_const (Or.inl hu'.ne') (p:=a+1)).comp u hbase
      convert (hasDerivAt_pow (2*n+1) u).mul hpow using 1
      all_goals try rfl
      simp only [df,w,Function.comp_apply,Pi.sub_apply]
      rw [show a+1-1=a by ring, Real.rpow_add_one hu'.ne']
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
        pow_add,pow_one,Nat.reduceSub, zero_sub,Nat.mul_add,Nat.mul_one]
      ring
    have dc : Continuous df := by dsimp [df]; fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
      fc.continuousOn deriv (dc.intervalIntegrable _ _)
    have zero : f 1 - f (-1) = 0 := by
      have hp : a+1 ≠ 0 := by linarith
      simp [f,Real.zero_rpow hp]
    rw [zero] at h
    dsimp only [df] at h
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at h
    · exact (sub_eq_zero.mp h).symm
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _



  have mass_positive (a : ℝ) (ha : 0 ≤ a) : 0 < moment a 0 := by
    simp only [moment,mul_zero,pow_zero,one_mul]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact ((Real.continuous_rpow_const ha).comp
        (by fun_prop : Continuous (fun u : ℝ => 1-u^2))).intervalIntegrable _ _
    · intro u hu
      apply Real.rpow_pos_of_pos
      nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
    · norm_num



  have cosine_moments (a x : ℝ) (ha : 0 ≤ a) :
      HasSum (fun n : ℕ => ((-1:ℝ)^n*x^(2*n)/(2*n).factorial)*moment a n)
        (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a) := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (Real.continuous_rpow_const ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    let F (n : ℕ) (u : ℝ) := ((-1:ℝ)^n*(x*u)^(2*n)/(2*n).factorial)*w u
    let b (n : ℕ) (u : ℝ) := (|x|^(2*n)/(2*n).factorial)*w u
    have hb (u : ℝ) : HasSum (fun n => b n u) (Real.cosh |x| * w u) :=
      (Real.hasSum_cosh |x|).mul_right _
    have hsum : HasSum (fun n => ∫ u in (-1:ℝ)..1, F n u)
        (∫ u in (-1:ℝ)..1, Real.cos (x*u)*w u) := by
      apply intervalIntegral.hasSum_integral_of_dominated_convergence b
      · intro n
        exact (by dsimp [F]; fun_prop : Continuous (F n)).aestronglyMeasurable
      · intro n
        filter_upwards [] with u hu
        rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
        have hu' : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le,hu.2⟩
        have hbase : 0 ≤ 1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
        have hw : 0 ≤ w u := Real.rpow_nonneg hbase _
        simp only [F,b,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_of_nonneg hw,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2*n).factorial)]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) hu'
      · exact Filter.Eventually.of_forall (fun u _ => (hb u).summable)
      · convert (wc.intervalIntegrable (μ:=volume) (-1:ℝ) 1).const_mul (Real.cosh |x|) using 1
        exact funext (fun u => (hb u).tsum_eq)
      · exact Filter.Eventually.of_forall (fun u _ => (Real.hasSum_cos (x*u)).mul_right (w u))
    convert hsum using 1
    funext n
    dsimp only [F,moment]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    dsimp [w]
    rw [mul_pow]
    ring


  let a := ((d:ℝ)-3)/2
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hw := (cosine_moments a t ha).div_const (moment a 0)
  have hc := coordinate_cos_series j μ hsphere t
  have hm (k : ℕ) : (∫ x, (x j)^(2*k) ∂μ) = moment a k / moment a 0 := by
    apply (eq_div_iff (mass_positive a ha).ne').mpr
    apply sphere_moment_of_recurrence j μ hsphere hinv
    intro n
    rw [show (d:ℝ)+2*(n:ℝ) = 2*n+2*a+3 by dsimp [a]; ring]
    exact moment_recurrence a ha n
  have hx : HasSum (fun n : ℕ ↦ ((-1:ℝ)^n*t^(2*n)/(2*n).factorial * moment a n) / moment a 0)
      (∫ x, Real.cos (t*x j) ∂μ) := by
    convert hc using 1
    funext n
    rw [hm, mul_div_assoc]
  simpa [moment,a] using hx.unique hw

theorem sphere_cosine_projection {d : ℕ} (j : Fin d) (hd : 3 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖=1)
    (hinv : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      MeasurePreserving e μ μ) (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ x, Real.cos (t*inner ℝ v x) ∂μ) =
      (∫ u in (-1:ℝ)..1, Real.cos ((t*‖v‖)*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1, (1-u^2)^(((d:ℝ)-3)/2)) := by
  let w : EuclideanSpace ℝ (Fin d) := ‖v‖ • EuclideanSpace.single j 1
  have he : ‖v‖ = ‖w‖ := by simp [w,norm_smul,EuclideanSpace.single,PiLp.norm_single]
  let g := (ℝ ∙ (v-w))ᗮ.reflection
  have hg : g v = w := Submodule.reflection_sub he
  have hmap := (hinv g).integral_comp g.toHomeomorph.measurableEmbedding
    (fun x ↦ Real.cos (t*inner ℝ w x))
  simp only [← hg,g.inner_map_map] at hmap
  calc (∫ x, Real.cos (t*inner ℝ v x) ∂μ) = ∫ x, Real.cos (t*inner ℝ w x) ∂μ := by
         simpa only [hg] using hmap
       _ = ∫ x, Real.cos ((t*‖v‖)*x j) ∂μ := by
         simp [w,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_assoc]
       _ = _ := sphere_cosine_marginal j hd μ hsphere hinv _

end DaviesSphereMoment

open Matrix Set Filter Topology Submodule EuclideanSpace WithLp
open scoped InnerProductSpace

namespace DaviesRadial

private abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Ortho (d : ℕ) := Matrix.unitaryGroup (Fin d) ℝ

private noncomputable def matrixRepresentation (d : ℕ) : (Eucl d ≃ₗᵢ[ℝ] Eucl d) ≃* Ortho d :=
  let h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).symm
  let s : (Eucl d →L[ℝ] Eucl d) ≃⋆* Matrix (Fin d) (Fin d) ℝ :=
    { h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star' := fun x => h.map_star' x }
  Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv s).toMulEquiv

private theorem representation_apply (d : ℕ) (e : Eucl d ≃ₗᵢ[ℝ] Eucl d) (x : Eucl d) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((matrixRepresentation d e).val) x = e x := by
  let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
  change h (h.symm _) x = _
  rw [StarAlgEquiv.apply_symm_apply]
  rfl


open MeasureTheory

theorem haar_orbit_law (d : ℕ) [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)]
    [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    let orbit := fun A : Matrix.unitaryGroup (Fin d) ℝ => Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
    let ν := μ.map orbit
    IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, ‖x‖ = 1) ∧
      ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), MeasurePreserving e ν ν := by
  let orbit (A : Ortho d) := Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
  change IsProbabilityMeasure (μ.map orbit) ∧ _ ∧ _
  have hc : Continuous orbit :=
    (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
  have hm := hc.measurable
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
  · apply (ae_map_iff hm.aemeasurable (by exact measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr
    apply ae_of_all
    intro A
    obtain ⟨e,rfl⟩ := (matrixRepresentation d).surjective A
    change ‖Matrix.toEuclideanCLM (𝕜:=ℝ) _ u‖ = 1
    rw [representation_apply, e.norm_map, hu]
  · intro e
    let A := matrixRepresentation d e
    have equivariant (B : Ortho d) : e (orbit B) = orbit (A*B) := by
      change e _ = Matrix.toEuclideanCLM (𝕜:=ℝ) (A.val*B.val) u
      rw [map_mul]
      change e _ = Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (orbit B)
      exact (representation_apply d e _).symm
    refine ⟨e.continuous.measurable, ?_⟩
    change Measure.map e (Measure.map orbit μ) = Measure.map orbit μ
    rw [Measure.map_map e.continuous.measurable hm]
    have hfun : (e ∘ orbit) = orbit ∘ (fun B => A * B) := funext equivariant
    rw [hfun, ← Measure.map_map hm (by fun_prop), map_mul_left_eq_self]

end DaviesRadial

open MeasureTheory Finset WithLp
open scoped InnerProductSpace
namespace DaviesCert

theorem unit_sphere_law {d : ℕ} (j : Fin d) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, ‖x‖=1) ∧ ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        MeasurePreserving e μ μ := by
  let G := Matrix.unitaryGroup (Fin d) ℝ
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  let : CompactSpace G := by
    apply isCompact_iff_compactSpace.mp
    apply (isCompact_Icc (a := (-1:ℝ)) (b := 1)).matrix.of_isClosed_subset
    · exact isClosed_unitary
    · intro M hM i k
      exact abs_le.mp (by simpa [Real.norm_eq_abs] using entry_norm_bound_of_unitary hM i k)
  let H : Measure G := Measure.haarMeasure ⊤
  let : IsProbabilityMeasure H := ⟨Measure.haarMeasure_self⟩
  let u := EuclideanSpace.single j (1:ℝ)
  have hu : ‖u‖=1 := by simp [u,EuclideanSpace.single,PiLp.norm_single]
  exact ⟨_,DaviesRadial.haar_orbit_law d H u hu⟩

theorem radial_series_vanishes {ι : Type*} [Countable ι] {d : ℕ} (hd : 3 ≤ d)
    (a : ι → ℝ) (v : ι → Fin d → ℝ) (ha : Summable (fun i => |a i|))
    (hzero : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖=1 →
      (∑' i,a i*Real.cos (∑ j,v i j*x j))=0) :
    Summable (fun i => a i*omegaD d (‖(toLp 2 (v i):EuclideanSpace ℝ (Fin d))‖/(2*Real.pi))) ∧
    (∑' i,a i*omegaD d (‖(toLp 2 (v i):EuclideanSpace ℝ (Fin d))‖/(2*Real.pi)))=0 := by
  let j : Fin d := ⟨0,by omega⟩
  obtain ⟨μ,hμ,hS,hI⟩ := unit_sphere_law j
  let : IsProbabilityMeasure μ := hμ
  let f (i : ι) (x : EuclideanSpace ℝ (Fin d)) := a i*Real.cos (∑ j,v i j*x j)
  have bound i x : ‖f i x‖ ≤ |a i| := by
    rw [Real.norm_eq_abs,abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg (a i))
  have intf (i : ι) : Integrable (f i) μ :=
    (integrable_const (|a i|)).mono' (by unfold f; fun_prop) (ae_of_all _ (bound i))
  have intsum : Summable (fun i => ∫ x, ‖f i x‖ ∂μ) := by
    apply ha.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
    intro i
    simpa using
      integral_mono (intf i).norm (integrable_const (|a i|)) (bound i)
  have evaluation (i : ι) : (∫ x, f i x ∂μ) =
      a i * omegaD d (‖(toLp 2 (v i):EuclideanSpace ℝ (Fin d))‖/(2*Real.pi)) := by
    let y : EuclideanSpace ℝ (Fin d) := toLp 2 (v i)
    have h := DaviesSphereMoment.sphere_cosine_projection j hd μ hS hI 1 y
    have dot (x : EuclideanSpace ℝ (Fin d)) : inner ℝ y x = ∑ k,v i k*x k := by
      simp [y,PiLp.inner_apply, mul_comm]
    simp only [one_mul,dot] at h
    rw [show (∫ x, f i x ∂μ)= a i * ∫ x,Real.cos (∑ k,v i k*x k) ∂μ from integral_const_mul _ _,h]
    unfold omegaD
    rw [show 2*Real.pi*(‖y‖/(2*Real.pi))=‖y‖ by field_simp]
  have sum := hasSum_integral_of_summable_integral_norm intf intsum
  simp_rw [evaluation] at sum
  have zero : (∫ x, ∑' i,f i x ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    exact hS.mono (fun x hx => hzero x hx)
  exact ⟨sum.summable,sum.tsum_eq.trans zero⟩

end DaviesCert


open Finset MeasureTheory
namespace DaviesCert

theorem spectral_density_bound {ι : Type*} (o : ι) (w H : ι → ℝ) (δ B : ℝ)
    (hδ : 0 ≤ δ) (hB : 0 < B) (hw : ∀ i, 0 ≤ w i) (ho : w o=δ^2)
    (hwS : Summable w) (hs : ∑' i,w i ≤ δ) (hH : H o=1) (hl : ∀ i,-B ≤ H i)
    (hprod : Summable (fun i => w i*H i)) (hz : (∑' i, w i*H i) = 0) :
    δ ≤ B/(1+B) := by
  have S := hprod.add (hwS.mul_right B)
  have hn (i : ι) : 0 ≤ w i * H i + w i*B := by nlinarith [mul_nonneg (hw i) (show 0 ≤ H i+B by linarith [hl i])]
  have h := S.le_tsum o (fun i _ => hn i)
  rw [ho,hH,mul_one,hprod.tsum_add (hwS.mul_right B),hz,zero_add,tsum_mul_right] at h
  apply (le_div_iff₀ (by linarith : 0 < 1+B)).mpr
  rcases hδ.eq_or_lt with rfl|hδ
  · simp [hB.le]
  · have he := mul_le_mul_of_nonneg_right hs hB.le
    by_contra! hh
    nlinarith [mul_pos hδ (sub_pos.mpr hh)]

end DaviesCert

/- Local annihilation of a rapidly convergent trigonometric series by radial
polynomial frequency multipliers. Coordinates absorb the angular factor 2π. -/

open Finset Filter
open scoped Topology

namespace DaviesSpectral

private theorem trig_summable {κ : Type*} (a f : κ → ℝ) (ha : Summable (fun k => |a k|))
    (hf : ∀ k, |f k| ≤ 1) : Summable (fun k => a k * f k) :=
  ha.of_norm_bounded (fun k => by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hf k) (abs_nonneg _)).trans_eq (mul_one _))

/-- Differentiate a real Fourier series twice along a line on which it vanishes locally. -/
theorem second_frequency_moment {κ : Type*} (a b φ : κ → ℝ)
    (ha : Summable (fun k => |a k|)) (hb : Summable (fun k => |a k * b k|))
    (hc : Summable (fun k => |a k * (b k)^2|))
    (h : (fun t : ℝ => ∑' k, a k * Real.cos (φ k + t*b k)) =ᶠ[𝓝 0] 0) :
    (∑' k, a k * (b k)^2 * Real.cos (φ k)) = 0 := by
  let g (k : κ) (t : ℝ) := a k * Real.cos (φ k + t*b k)
  let f (k : κ) (t : ℝ) := -(a k*b k) * Real.sin (φ k + t*b k)
  let d (k : κ) (t : ℝ) := -(a k*(b k)^2) * Real.cos (φ k + t*b k)
  have angle (k : κ) (t : ℝ) : HasDerivAt (fun t => φ k + t*b k) (b k) t := by
    simpa using ((hasDerivAt_id t).mul_const (b k)).const_add (φ k)
  have hg (k : κ) (t : ℝ) : HasDerivAt (g k) (f k t) t := by
    convert ((angle k t).cos.const_mul (a k)) using 1 <;> first | rfl | ring
  have hf (k : κ) (t : ℝ) : HasDerivAt (f k) (d k t) t := by
    convert ((angle k t).sin.const_mul (-(a k*b k))) using 1 <;> first | rfl | ring
  have hfbound (k : κ) (t : ℝ) : ‖f k t‖ ≤ |a k*b k| := by
    simp only [f,Real.norm_eq_abs,abs_mul,abs_neg]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.abs_sin_le_one (φ k+t*b k)) (mul_nonneg (abs_nonneg (a k)) (abs_nonneg (b k)))
  have hdbound (k : κ) (t : ℝ) : ‖d k t‖ ≤ |a k*(b k)^2| := by
    simp only [d,Real.norm_eq_abs,abs_mul,abs_neg]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.abs_cos_le_one (φ k+t*b k)) (mul_nonneg (abs_nonneg (a k)) (abs_nonneg ((b k)^2)))
  have hs0 : Summable (fun k => g k 0) := trig_summable a _ ha (fun _ => Real.abs_cos_le_one _)
  have hs1 : Summable (fun k => f k 0) := hb.of_norm_bounded (fun k => hfbound k 0)
  have first (t : ℝ) := hasDerivAt_tsum hb hg hfbound hs0 t
  have second := hasDerivAt_tsum hc hf hdbound hs1 0
  change (fun t => ∑' k, g k t) =ᶠ[𝓝 0] 0 at h
  have hfirst : (fun t => ∑' k, f k t) =ᶠ[𝓝 0] 0 := by
    filter_upwards [h.deriv] with t ht
    simpa only [(first t).deriv,deriv_zero,Pi.zero_apply] using ht
  have hsecond := hfirst.deriv_eq
  rw [second.deriv,deriv_zero] at hsecond
  simpa [d,neg_mul,tsum_neg] using hsecond

/-- The negative Laplacian multiplies each Fourier coefficient by the squared
frequency, while preserving vanishing on the original open set. -/
theorem local_laplacian_step {ι κ : Type*} [Fintype ι]
    (a : κ → ℝ) (v : κ → ι → ℝ) (U : Set (ι → ℝ)) (hU : IsOpen U)
    (ha : Summable (fun k => |a k|))
    (hb : ∀ j, Summable (fun k => |a k * v k j|))
    (hc : ∀ j, Summable (fun k => |a k * (v k j)^2|))
    (h : ∀ x ∈ U, (∑' k, a k * Real.cos (∑ i, v k i*x i)) = 0) :
    ∀ x ∈ U, (∑' k, a k * (∑ i, (v k i)^2) * Real.cos (∑ i, v k i*x i)) = 0 := by
  classical
  intro x hx
  let φ (k : κ) := ∑ i, v k i * x i
  have coord (j : ι) : (∑' k, a k * (v k j)^2 * Real.cos (φ k)) = 0 := by
    let line (t : ℝ) (i : ι) := x i + if i=j then t else 0
    have hl : Continuous line := by
      apply continuous_pi
      intro i
      by_cases e : i=j <;> simp [line,e] <;> fun_prop
    have hzero : line 0 = x := by ext; simp [line]
    have hnear : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ U :=
      hl.continuousAt.eventually_mem (hU.mem_nhds (hzero ▸ hx))
    apply second_frequency_moment a (fun k => v k j) φ ha (hb j) (hc j)
    filter_upwards [hnear] with t ht
    have dot (k : κ) : (∑ i, v k i * line t i) = φ k+t*v k j := by
      simp [line,mul_add,Finset.sum_add_distrib,mul_ite,φ,mul_comm t]
    simpa only [dot,Pi.zero_apply] using h (line t) ht
  have hs (j : ι) : Summable (fun k => a k * (v k j)^2 * Real.cos (φ k)) :=
    trig_summable _ _ (hc j) (fun _ => Real.abs_cos_le_one _)
  calc
    _ = ∑' k, ∑ j, a k*(v k j)^2*Real.cos (φ k) := by
      apply tsum_congr
      intro k
      simp only [φ,Finset.mul_sum,Finset.sum_mul]
    _ = ∑ j, ∑' k, a k*(v k j)^2*Real.cos (φ k) := Summable.tsum_finsetSum (fun j _ => hs j)
    _ = 0 := by simp only [coord,sum_const_zero]

/-- A rapidly decreasing cosine expansion that vanishes on an open set still vanishes
there after multiplying by any polynomial in the squared angular frequency. -/
theorem polynomial_multiplier {ι κ : Type*} [Fintype ι]
    (a : κ → ℝ) (v : κ → ι → ℝ) (U : Set (ι → ℝ)) (hU : IsOpen U)
    (rapid : ∀ m : ℕ, Summable (fun k => |a k| * (1+∑ i, (v k i)^2)^m))
    (zero : ∀ x ∈ U, (∑' k, a k*Real.cos (∑ i, v k i*x i)) = 0)
    (P : Polynomial ℝ) (x : ι → ℝ) (hx : x ∈ U) :
    (∑' k, a k * P.eval (∑ i, (v k i)^2) * Real.cos (∑ i, v k i*x i)) = 0 := by
  classical
  let R (k : κ) := ∑ i, (v k i)^2
  have hr (k : κ) : 0 ≤ R k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpow (m : ℕ) (k : κ) : |a k*R k^m| ≤ |a k| *(1+R k)^m := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg (hr k) _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr k) (by linarith) m) (abs_nonneg _)
  have sm (m : ℕ) : Summable (fun k => |a k*R k^m|) :=
    (rapid m).of_norm_bounded fun k => by simpa only [Real.norm_eq_abs,abs_abs] using hpow m k
  have hs (m : ℕ) (b : κ → ℝ) (hb : ∀ k, |b k| ≤ 1+R k) :
      Summable (fun k => |(a k*R k^m)*b k|) := by
    apply (rapid (m+1)).of_norm_bounded
    intro k
    simp only [Real.norm_eq_abs,abs_abs]
    rw [abs_mul,pow_succ,← mul_assoc]
    exact mul_le_mul (hpow m k) (hb k) (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [hr k]) _))
  have one (j : ι) (k : κ) : (v k j)^2 ≤ R k :=
    Finset.single_le_sum (s:=univ) (fun i _ => sq_nonneg (v k i)) (mem_univ j)
  have mon (m : ℕ) : ∀ y ∈ U,
      (∑' k, (a k*R k^m)*Real.cos (∑ i, v k i*y i))=0 := by
    induction m with
    | zero => simpa only [pow_zero,mul_one] using zero
    | succ m ih =>
      have a1 (j : ι) : Summable (fun k => |a k*R k^m*v k j|) := by
        apply hs m
        intro k
        nlinarith [sq_nonneg (|v k j| - 1),sq_abs (v k j),one j k,hr k]
      have a2 (j : ι) : Summable (fun k => |a k*R k^m*(v k j)^2|) := by
        apply hs m
        intro k
        rw [abs_of_nonneg (sq_nonneg _)]
        linarith [one j k]
      simpa only [pow_succ,mul_assoc,R] using
        local_laplacian_step (fun k => a k*R k^m) v U hU (sm m) a1 a2 ih
  let c (k : κ) := Real.cos (∑ i, v k i*x i)
  have hc (m : ℕ) : Summable (fun k => (a k*R k^m)*c k) :=
    trig_summable _ c (sm m) fun _ => Real.abs_cos_le_one _
  calc
    _ = ∑' k, ∑ m ∈ range (P.natDegree+1), P.coeff m*((a k*R k^m)*c k) := by
      apply tsum_congr
      intro k
      change a k*P.eval (R k)*c k = _
      rw [Polynomial.eval_eq_sum_range,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ = ∑ m ∈ range (P.natDegree+1), ∑' k, P.coeff m*((a k*R k^m)*c k) :=
      Summable.tsum_finsetSum (fun m _ => (hc m).mul_left _)
    _ = 0 := by
      simp only [tsum_mul_left,c,mon _ x hx,mul_zero,Finset.sum_const_zero]

end DaviesSpectral

/- Absolute summability after polynomial frequency weighting. -/
namespace DaviesSpectral
theorem polynomial_summable {κ : Type*} (a R : κ → ℝ) (hR : ∀ k, 0 ≤ R k)
    (h : ∀ m : ℕ, Summable (fun k => |a k| * (1+R k)^m)) (P : Polynomial ℝ) :
    Summable (fun k => |a k*P.eval (R k)|) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    apply (hp.add hq).of_norm_bounded
    intro k
    simp only [Polynomial.eval_add, mul_add, Real.norm_eq_abs, abs_abs]
    exact abs_add_le _ _
  | monomial m c =>
    apply ((h m).mul_left |c|).of_norm_bounded
    intro k
    simp only [Polynomial.eval_monomial,Real.norm_eq_abs,abs_abs,abs_mul,
      abs_of_nonneg (pow_nonneg (hR k) m)]
    have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hR k) (show R k ≤ 1+R k by linarith) m)
      (mul_nonneg (abs_nonneg c) (abs_nonneg (a k)))
    linarith only [hp]
end DaviesSpectral
open Finset WithLp MeasureTheory
namespace DaviesCert

theorem omega_zero {d : ℕ} (hd : 3 ≤ d) : omegaD d 0=1 := by
  let j : Fin d := ⟨0,by omega⟩
  obtain ⟨μ,hμ,hS,hI⟩ := unit_sphere_law j
  let : IsProbabilityMeasure μ := hμ
  have e := DaviesSphereMoment.sphere_cosine_projection j hd μ hS hI 0 0
  simpa [omegaD] using e.symm

/-- A rapidly decreasing autocorrelation spectrum vanishing near all unit
displacements certifies the density bound of Theorem 8.1. -/
theorem spectrum_bound {ι : Type*} [Countable ι] (o : ι) {d : ℕ} (hd : 3 ≤ d)
    (w : ι → ℝ) (v : ι → Fin d → ℝ) (δ B : ℝ) (P : Polynomial ℝ)
    (hδ : 0 ≤ δ) (hB : 0 < B) (hP : P.eval 0=1)
    (hc : ∀ s : ℝ, 0 ≤ s → -B ≤ P.eval (s^2)*omegaD d (s/(2*Real.pi)))
    (wp : ∀ k,0 ≤ w k) (wo : w o=δ^2) (vo : v o=0)
    (wm : ∑' k,w k ≤ δ)
    (rapid : ∀ m : ℕ, Summable (fun k => |w k| *(1+∑ i,(v k i)^2)^m))
    (U : Set (Fin d → ℝ)) (hU : IsOpen U) (sphere : ∀ x,(∑ i,(x i)^2)=1 → x ∈ U)
    (vanish : ∀ x ∈ U,(∑' k,w k*Real.cos (∑ i,v k i*x i))=0) :
    δ ≤ B/(1+B) := by
  let R (k : ι) := ∑ i,(v k i)^2
  let s (k : ι) := ‖(toLp 2 (v k):EuclideanSpace ℝ (Fin d))‖
  have ss (k : ι) : (s k)^2=R k := EuclideanSpace.real_norm_sq_eq _
  let H (k : ι) := P.eval (R k)*omegaD d (s k/(2*Real.pi))
  have sw : Summable w := by
    simpa [abs_of_nonneg,wp] using rapid 0
  have lr (k : ι) : 0 ≤ R k := sum_nonneg fun _ _ => sq_nonneg _
  have a := DaviesSpectral.polynomial_summable w R lr rapid P
  have az (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖=1) :
      (∑' k,(w k * P.eval (R k))*Real.cos (∑ i,v k i*x i))=0 := by
    have hxx : (∑ i,(x i)^2)=1 := by rw [← EuclideanSpace.real_norm_sq_eq,hx]; norm_num
    exact DaviesSpectral.polynomial_multiplier w v U hU rapid vanish P x.ofLp (sphere x.ofLp hxx)
  obtain ⟨sum,zero⟩ := radial_series_vanishes hd _ v a az
  have lo (k : ι) : -B ≤ H k := by simpa only [H,ss k] using hc (s k) (norm_nonneg _)
  have ho : H o = 1 := by simp [H,R,s,vo,hP,omega_zero hd]
  apply spectral_density_bound o w H δ B hδ hB wp wo sw wm ho lo
  · simpa only [H,s,mul_assoc] using sum
  · simpa only [H,s,mul_assoc] using zero

end DaviesCert

open Set MeasureTheory Function
open scoped Topology ContDiff Manifold
namespace DaviesCert

/-- A compact distance-avoiding configuration and the compact set of forbidden
displacements have product neighbourhoods on which avoidance still holds. -/
theorem separated_neighborhoods {T E : Type*} [TopologicalSpace T] [TopologicalSpace E]
    [T2Space T] [AddGroup T] [IsTopologicalAddGroup T]
    (K : Set T) (D : Set E) (p : E → T) (pcont : Continuous p)
    (hK : IsCompact K) (hD : IsCompact D)
    (avoid : ∀ k ∈ K, ∀ l ∈ K, ∀ x ∈ D,k+p x≠l) :
    ∃ V : Set T, IsOpen V ∧ K ⊆ V ∧ ∃ U : Set E, IsOpen U ∧ D ⊆ U ∧
      ∀ k ∈ V, ∀ l ∈ V, ∀ x ∈ U,k+p x≠l := by
  let B : Set ((T×T)×E) := {z | z.1.1+p z.2 ≠ z.1.2}
  have hop : IsOpen B := (isClosed_eq
    ((continuous_fst.comp continuous_fst).add (pcont.comp continuous_snd))
    (continuous_snd.comp continuous_fst)).isOpen_compl
  obtain ⟨W,U,hW,hU,hKK,hDU,hWU⟩ := generalized_tube_lemma (hK.prod hK) hD hop
    (fun z hz => avoid z.1.1 hz.1.1 z.1.2 hz.1.2 z.2 hz.2)
  obtain ⟨V,V',hV,hV',hKV,hKV',hpair⟩ := generalized_tube_lemma hK hK hW hKK
  exact ⟨V ∩ V',hV.inter hV',subset_inter hKV hKV',U,hU,hDU,fun k hk l hl x hx =>
    hWU (show ((k,l),x) ∈ W ×ˢ U from ⟨hpair (show (k,l) ∈ V ×ˢ V' from ⟨hk.1,hl.2⟩),hx⟩)⟩

abbrev Torus (d : ℕ) := Fin d → UnitAddCircle
noncomputable def torusShift {d : ℕ} (L : ℝ) (x : Fin d → ℝ) : Torus d :=
  fun i => ((x i/L:ℝ):UnitAddCircle)

theorem smooth_majorant {d : ℕ} (K V : Set (Torus d)) (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ g : Torus d → ℝ, Continuous g ∧
      ContDiff ℝ ∞ (fun x : Fin d → ℝ => g (fun i => (x i:UnitAddCircle))) ∧
      (∀ z, 0 ≤ g z ∧ g z ≤ 1) ∧ (∀ z ∈ K,g z=1) ∧ support g ⊆ V := by
  classical
  let emb (z : Torus d) : Fin d → ℂ := fun i => (AddCircle.toCircle (z i):ℂ)
  have ec : Continuous emb := continuous_pi fun i =>
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply i))
  have ei : Injective emb := by
    intro z w h
    funext i
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    exact congrFun h i
  let W := (emb '' Vᶜ)ᶜ
  have hW : IsOpen W := ((hV.isClosed_compl.isCompact.image ec).isClosed).isOpen_compl
  have hsub : emb '' K ⊆ W := by
    rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,he⟩
    exact hy ((ei he).symm ▸ hKV hz)
  obtain ⟨F,hF,hFr,hFs,hFo⟩ := exists_contMDiff_support_eq_eq_one_iff
    (n:=(⊤ : ℕ∞)) (𝓘(ℝ,Fin d → ℂ)) hW (hK.image ec).isClosed hsub
  have sm : ContDiff ℝ ∞ F := hF.contDiff
  refine ⟨F ∘ emb,sm.continuous.comp ec,?_,fun z => hFr ⟨_,rfl⟩,
    fun z hz => (hFo _).mp ⟨_,hz,rfl⟩,?_⟩
  · apply sm.comp
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ ∞ (fun x : Fin d → ℝ => (AddCircle.toCircle ((x i:ℝ):UnitAddCircle):ℂ))
    simp only [AddCircle.toCircle_apply_mk,Circle.coe_exp]
    apply (Complex.contDiff_exp (𝕜:=ℝ)).comp
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_apply ℝ ℝ i))).mul contDiff_const
  · intro z hz
    by_contra hz'
    have ht : emb z ∈ W := hFs ▸ (show emb z ∈ support F from hz)
    exact ht ⟨z,hz',rfl⟩

theorem smooth_avoiding {d : ℕ} (L : ℝ) (K : Set (Torus d)) (hK : IsCompact K)
    (avoid : ∀ k ∈ K, ∀ l ∈ K, ∀ x : Fin d → ℝ, (∑ i,(x i)^2)=1 → k+torusShift L x≠l) :
    ∃ (g : Torus d → ℝ) (U : Set (Fin d → ℝ)), Continuous g ∧
      ContDiff ℝ ∞ (fun x : Fin d → ℝ => g (fun i => (x i:UnitAddCircle))) ∧
      (∀ z, 0 ≤ g z ∧ g z ≤ 1) ∧ (∀ z ∈ K,g z=1) ∧ IsOpen U ∧
      (∀ x : Fin d → ℝ,(∑ i,(x i)^2)=1 → x ∈ U) ∧
      ∀ x ∈ U,∀ z,g z * g (z+torusShift L x)=0 := by
  let D : Set (Fin d → ℝ) := {x | (∑ i,(x i)^2)=1}
  let E := EuclideanSpace ℝ (Fin d)
  have hD : IsCompact D := by
    convert (isCompact_sphere (0:E) 1).image (PiLp.continuous_ofLp 2 _) using 1
    ext x
    simp only [D,mem_ofPred_eq,mem_image,Metric.mem_sphere,dist_zero_right]
    constructor
    · intro hx
      have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
      exact ⟨_,by nlinarith only [h,hx,norm_nonneg (WithLp.toLp 2 x)],rfl⟩
    · rintro ⟨y,hy,rfl⟩
      rw [← EuclideanSpace.real_norm_sq_eq,hy]
      norm_num
  have pc : Continuous (torusShift (d:=d) L) := continuous_pi (fun i =>
    (AddCircle.continuous_mk' (1:ℝ)).comp ((continuous_apply i : Continuous (fun x : Fin d → ℝ => x i)).div_const L))
  obtain ⟨V,hV,hKV,U,hU,hDU,h⟩ := separated_neighborhoods K D _ pc hK hD avoid
  obtain ⟨g,gc,gs,gr,gK,gV⟩ := smooth_majorant K V hK hV hKV
  refine ⟨g,U,gc,gs,gr,gK,hU,fun _ => @hDU _,fun x hx z => ?_⟩
  by_contra! hh
  have hz := (mul_ne_zero_iff.mp hh)
  exact h z (gV hz.1) _ (gV hz.2) x hx rfl

end DaviesCert

/- Translation and correlation for the exact Fourier basis of the continuous torus. -/

open MeasureTheory Finset Complex UnitAddTorus
open scoped ComplexConjugate Real

namespace DaviesSpectral

theorem torus_volume {ι : Type*} [Fintype ι] : (volume : Measure (UnitAddTorus ι)) =
    Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  change Measure.pi _ = Measure.pi _
  congr 1
  funext i
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

private theorem mFourier_add_point {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (x y : UnitAddTorus ι) : mFourier n (x+y) = mFourier n x*mFourier n y := by
  simp [mFourier,AddCircle.toCircle_add,Finset.prod_mul_distrib]

theorem torus_translate_coeff {ι : Type*} [Fintype ι] (g : UnitAddTorus ι → ℂ)
    (x : UnitAddTorus ι) (n : ι → ℤ) :
    mFourierCoeff (fun t => g (t+x)) n = mFourier n x * mFourierCoeff g n := by
  have inv : mFourier n x * mFourier (-n) x = 1 := by
    rw [← mFourier_add,add_neg_cancel,mFourier_zero,ContinuousMap.one_apply]
  have eq (t : UnitAddTorus ι) :
      mFourier (-n) t * g (t+x) = mFourier n x * (mFourier (-n) (t+x)*g (t+x)) := by
    rw [mFourier_add_point]
    calc
      _ = (mFourier n x * mFourier (-n) x) * (mFourier (-n) t*g (t+x)) := by rw [inv,one_mul]
      _ = _ := by ring
  simp only [mFourierCoeff,smul_eq_mul,eq,integral_const_mul]
  let μ := Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  change (mFourier n) x * (∫ t, (mFourier (-n)) (t+x)*g (t+x) ∂μ) =
    (mFourier n) x * (∫ t, (mFourier (-n)) t*g t ∂μ)
  exact congrArg _ (integral_add_right_eq_self (μ:=μ) (fun t => mFourier (-n) t * g t) x)

theorem torus_complex_autocorrelation {ι : Type*} [Fintype ι] (g : C(UnitAddTorus ι,ℂ))
    (x : UnitAddTorus ι) :
    HasSum (fun n => ((‖mFourierCoeff g n‖^2:ℝ):ℂ)*mFourier n x)
      (∫ t, conj (g t)*g (t+x)) := by
  rw [torus_volume]
  let μ := Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  let G : C(UnitAddTorus ι,ℂ) := ⟨fun t => g (t+x),g.continuous.comp (continuous_id.add continuous_const)⟩
  have h := hasSum_prod_mFourierCoeff (g.toLp 2 μ ℂ) (G.toLp 2 μ ℂ)
  have hm : (∫ t, conj ((g.toLp 2 μ ℂ) t) * (G.toLp 2 μ ℂ) t ∂μ) =
      ∫ t, conj (g t)*g (t+x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [g.coeFn_toLp (p:=2) (𝕜:=ℂ) μ,G.coeFn_toLp (p:=2) (𝕜:=ℂ) μ]
      with t hg hG
    rw [hg,hG]
    rfl
  change HasSum _ (∫ t, conj (g t)*g (t+x) ∂μ)
  rw [← hm]
  apply h.congr_fun
  intro n
  have co (f : C(UnitAddTorus ι,ℂ)) :
      mFourierCoeff (f.toLp 2 μ ℂ) n = mFourierCoeff f n := mFourierCoeff_toLp f n
  rw [co g, co G]
  symm
  change conj (mFourierCoeff g n) * mFourierCoeff (fun t => g (t+x)) n = _
  rw [torus_translate_coeff]
  rw [show conj (mFourierCoeff g n) * (mFourier n x * mFourierCoeff g n) =
    (conj (mFourierCoeff g n) * mFourierCoeff g n) * mFourier n x by ring]
  rw [Complex.conj_mul',Complex.ofReal_pow]

theorem torus_character_lift {ι : Type*} [Fintype ι] (n : ι → ℤ) (x : ι → ℝ) :
    mFourier n (fun i => (x i : UnitAddCircle)) = Complex.exp ((↑(∑ i,2*π*(n i:ℝ)*x i):ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,fourier_coe_apply,Complex.ofReal_one,div_one]
  rw [← Complex.exp_sum, Complex.ofReal_sum,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem torus_real_autocorrelation {ι : Type*} [Fintype ι] (g : C(UnitAddTorus ι,ℝ))
    (L : ℝ) (x : ι → ℝ) :
    HasSum (fun n => ‖mFourierCoeff (fun t => (g t:ℂ)) n‖^2 *
      Real.cos (∑ i, (2*π*(n i:ℝ)/L)*x i))
      (∫ t, g t * g (t + fun i => ((x i / L:ℝ):UnitAddCircle))) := by
  let G : C(UnitAddTorus ι,ℂ) := ⟨fun t => (g t:ℂ),Complex.continuous_ofReal.comp g.continuous⟩
  let u : UnitAddTorus ι := fun i => ((x i/L:ℝ):UnitAddCircle)
  have h := RCLike.hasSum_re ℂ (torus_complex_autocorrelation G u)
  have hm : (∫ t, conj (G t)*G (t+u)) = (↑(∫ t, g t*g (t+u)) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by simp [G])
  change HasSum (fun n => ((↑(‖mFourierCoeff G n‖^2:ℝ):ℂ)*mFourier n u).re)
      (∫ t, conj (G t)*G (t+u)).re at h
  rw [hm,Complex.ofReal_re] at h
  apply h.congr_fun
  intro n
  change ‖mFourierCoeff G n‖^2 * _ = _
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [show mFourier n u = _ from torus_character_lift n (fun i => x i/L),Complex.exp_ofReal_mul_I_re]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

end DaviesSpectral

/- Smooth coordinate derivatives descend from a smooth periodic lift to the unit torus. -/

open Filter
open scoped Topology ContDiff

namespace DaviesSpectral

theorem torus_smooth_direction {ι : Type*} [Fintype ι] (g : UnitAddTorus ι → ℂ)
    (smooth : ContDiff ℝ ∞ (fun y : ι → ℝ => g (fun i => (y i : UnitAddCircle)))) (w : ι → ℝ) :
    ∃ G : C(UnitAddTorus ι,ℂ),
      ContDiff ℝ ∞ (fun y : ι → ℝ => G (fun i => (y i : UnitAddCircle))) ∧
      ∀ (x : UnitAddTorus ι) (t : ℝ),
        HasDerivAt (fun s : ℝ => g (x + fun i => ((s*w i : ℝ) : UnitAddCircle)))
          (G (x + fun i => ((t*w i : ℝ) : UnitAddCircle))) t := by
  let projectTorus (y : ι → ℝ) : UnitAddTorus ι := fun i => (y i:UnitAddCircle)
  let f := g ∘ projectTorus
  let G (x : UnitAddTorus ι) := deriv (fun s : ℝ => g (x+projectTorus (s • w))) 0
  have hquot : IsOpenQuotientMap projectTorus :=
    IsOpenQuotientMap.piMap (fun _ : ι => QuotientAddGroup.isOpenQuotientMap_mk)
  have add (y z : ι → ℝ) : projectTorus (y+z)=projectTorus y+projectTorus z := by rfl
  have diff (y : ι → ℝ) (t : ℝ) : HasDerivAt (fun s : ℝ => g (projectTorus y + projectTorus (s • w)))
      (fderiv ℝ f (y+t • w) w) t := by
    have inner : HasDerivAt (fun s : ℝ => y+s • w) w t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add y
    exact ((smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t inner)
  have eval (y : ι → ℝ) : G (projectTorus y) = fderiv ℝ f y w := by
    simpa only [G,zero_smul,add_zero] using (diff y 0).deriv
  have hsm : ContDiff ℝ ∞ (G ∘ projectTorus) := by
    have hh : ContDiff ℝ ∞ (fun y => fderiv ℝ f y w) :=
      (smooth.fderiv_right (by simp)).clm_apply contDiff_const
    simpa only [Function.comp_def,eval] using hh
  have hcont : Continuous G := hquot.continuous_comp_iff.mp hsm.continuous
  refine ⟨⟨G,hcont⟩,hsm,?_⟩
  intro x t
  obtain ⟨y,rfl⟩ := hquot.surjective x
  change HasDerivAt (fun s : ℝ => g (projectTorus y + projectTorus (s • w))) (G (projectTorus y + projectTorus (t • w))) t
  rw [← add,eval]
  exact diff y t

end DaviesSpectral

open Finset MeasureTheory UnitAddTorus Complex
open scoped Topology ContDiff Real

namespace DaviesSpectral

/-- The Fourier coefficient of the torus derivative in the real direction w. -/
theorem torus_direction_coeff {ι : Type*} [Fintype ι] (g G : C(UnitAddTorus ι,ℂ))
    (w : ι → ℝ) (hG : ∀ (x : UnitAddTorus ι) (t : ℝ),
      HasDerivAt (fun s : ℝ => g (x + fun i => ((s*w i:ℝ):UnitAddCircle)))
        (G (x + fun i => ((t*w i:ℝ):UnitAddCircle))) t) (n : ι → ℤ) :
    mFourierCoeff G n = (↑(∑ i, 2*π*(n i:ℝ)*w i):ℂ) * Complex.I * mFourierCoeff g n := by
  let μ := Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  let u (s : ℝ) : UnitAddTorus ι := fun i => ((s*w i:ℝ):UnitAddCircle)
  let f (s : ℝ) (x : UnitAddTorus ι) := mFourier (-n) x * g (x+u s)
  let d (s : ℝ) (x : UnitAddTorus ι) := mFourier (-n) x * G (x+u s)
  have fcont (s : ℝ) : Continuous (f s) :=
    (mFourier (-n)).continuous.mul (g.continuous.comp (continuous_id.add continuous_const))
  have dcont (s : ℝ) : Continuous (d s) :=
    (mFourier (-n)).continuous.mul (G.continuous.comp (continuous_id.add continuous_const))
  have dbound (s : ℝ) (x : UnitAddTorus ι) : ‖d s x‖ ≤ ‖G‖ := by
    have unit : ‖mFourier (-n) x‖ = 1 := by simp [mFourier,Circle.norm_coe]
    simpa only [d,norm_mul,unit,one_mul] using G.norm_coe_le_norm (x+u s)
  have df := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    (F:=f) (F':=d) (x₀:=(0:ℝ)) (s:=Set.univ) (bound:=fun _ => ‖G‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (fcont s).aestronglyMeasurable)
    ((fcont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (dcont 0).aestronglyMeasurable (ae_of_all _ (fun x s _ => dbound s x))
    (integrable_const _) (ae_of_all _ (fun x s _ => (hG x s).const_mul _))).2
  let b : ℝ := ∑ i, 2*π*(n i:ℝ)*w i
  have shift (s : ℝ) : (∫ x, f s x ∂μ) =
      Complex.exp ((s:ℂ)*((b:ℂ)*Complex.I)) * mFourierCoeff g n := by
    change mFourierCoeff (fun x => g (x+u s)) n = _
    rw [torus_translate_coeff,torus_character_lift n (fun i => s*w i)]
    congr 2
    have e : (∑ i, 2*π*(n i:ℝ)*(s*w i))=s*b := by
      rw [show s*b = ∑ i,s*(2*π*(n i:ℝ)*w i) by simp only [b,Finset.mul_sum]]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [e,Complex.ofReal_mul,mul_assoc]
  have du : u 0 = 0 := by ext i; simp [u]
  have at0 : (∫ x, d 0 x ∂μ) = mFourierCoeff G n := by
    simp only [d,du,add_zero,mFourierCoeff,smul_eq_mul]
    rfl
  rw [at0] at df
  simp_rw [shift] at df
  have ex : HasDerivAt (fun s : ℝ => Complex.exp ((s:ℂ)*((b:ℂ)*Complex.I))*mFourierCoeff g n)
      ((b:ℂ)*Complex.I*mFourierCoeff g n) 0 := by
    have realD : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 (0:ℝ) := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ)))
    simpa using ((realD.mul_const ((b:ℂ)*Complex.I)).cexp.mul_const (mFourierCoeff g n))
  exact df.unique ex

end DaviesSpectral

open MeasureTheory Finset UnitAddTorus
open scoped ContDiff Real

namespace DaviesSpectral

theorem torus_parseval_summable {ι : Type*} [Fintype ι] (g : C(UnitAddTorus ι,ℂ)) :
    Summable (fun n => ‖mFourierCoeff g n‖^2) := by
  let μ := Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  apply (hasSum_sq_mFourierCoeff (g.toLp 2 μ ℂ)).summable.congr
  intro n
  exact congrArg (fun z : ℂ => ‖z‖^2) (mFourierCoeff_toLp g n)

/-- All frequency moments of the squared Fourier coefficients of a smooth periodic function
are summable. The proof applies Parseval to successive coordinate derivatives. -/
theorem torus_rapid_complex {ι : Type*} [Fintype ι] (L : ℝ) (g : C(UnitAddTorus ι,ℂ))
    (smooth : ContDiff ℝ ∞ (fun y : ι → ℝ => g (fun i => (y i : UnitAddCircle)))) (m : ℕ) :
    Summable (fun n => ‖mFourierCoeff g n‖^2 * (1+∑ i,(2*π*(n i:ℝ)/L)^2)^m) := by
  classical
  induction m generalizing g with
  | zero => simpa using torus_parseval_summable g
  | succ m ih =>
    choose G hs der using fun j : ι => torus_smooth_direction g smooth (Pi.single j (1/L))
    have weight (j : ι) (n : ι → ℤ) :
        ‖mFourierCoeff (G j) n‖^2 = ‖mFourierCoeff g n‖^2*(2*π*(n j:ℝ)/L)^2 := by
      have hh := torus_direction_coeff g (G j) (Pi.single j (1/L)) (der j) n
      have e : (∑ i, 2*π*(n i:ℝ)*((Pi.single j (1/L):ι → ℝ) i)) = 2*π*(n j:ℝ)/L := by
        rw [Finset.sum_eq_single j]
        · simp [div_eq_mul_inv]
        · intro i _ h
          simp [Pi.single_eq_of_ne h]
        · simp
      rw [e] at hh
      rw [hh]
      simp only [norm_mul,Complex.norm_real,Complex.norm_I,Real.norm_eq_abs,mul_one,mul_pow,sq_abs]
      ring
    let R (n : ι → ℤ) := ∑ i,(2*π*(n i:ℝ)/L)^2
    have sumD (S : Finset ι) : Summable (fun n => ∑ j ∈ S, ‖mFourierCoeff (G j) n‖^2 * (1+R n)^m) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj hi =>
        simpa only [Finset.sum_insert hj] using (ih (G j) (hs j)).add hi
    apply ((ih g smooth).add (sumD Finset.univ)).congr
    intro n
    simp only [weight]
    change _ + (∑ j, ‖mFourierCoeff g n‖^2 * (2*π*(n j:ℝ)/L)^2 * (1+R n)^m) =
      ‖mFourierCoeff g n‖^2 * (1+R n)^(m+1)
    rw [← Finset.sum_mul,← Finset.mul_sum]
    change ‖mFourierCoeff g n‖^2*(1+R n)^m+‖mFourierCoeff g n‖^2*R n*(1+R n)^m = _
    ring

theorem torus_rapid {ι : Type*} [Fintype ι] (L : ℝ) (g : C(UnitAddTorus ι,ℝ))
    (smooth : ContDiff ℝ ∞ (fun y : ι → ℝ => g (fun i => (y i : UnitAddCircle)))) (m : ℕ) :
    Summable (fun n => |‖mFourierCoeff (fun t => (g t:ℂ)) n‖^2| *
      (1+∑ i,(2*π*(n i:ℝ)/L)^2)^m) := by
  let G : C(UnitAddTorus ι,ℂ) := ⟨fun t => (g t:ℂ),Complex.continuous_ofReal.comp g.continuous⟩
  have h : ContDiff ℝ ∞ (fun y : ι → ℝ => G (fun i => (y i : UnitAddCircle))) :=
    Complex.ofRealCLM.contDiff.comp smooth
  apply (torus_rapid_complex L G h m).congr
  intro n
  rw [abs_of_nonneg (sq_nonneg (‖mFourierCoeff (fun t => (g t:ℂ)) n‖))]
  rfl

end DaviesSpectral

open MeasureTheory UnitAddTorus
open scoped Real ContDiff

namespace DaviesCert

/-- The polynomial certificate bounds the normalized volume of every compact
periodic configuration avoiding unit distances, for every choice of positive period. -/
theorem periodic_compact_bound {d : ℕ} (hd : 3 ≤ d) (L B : ℝ) (P : Polynomial ℝ)
    (hB : 0 < B) (hP : P.eval 0=1)
    (hc : ∀ s : ℝ, 0 ≤ s → -B ≤ P.eval (s^2)*omegaD d (s/(2*π)))
    (K : Set (Torus d)) (hK : IsCompact K)
    (avoid : ∀ k ∈ K, ∀ l ∈ K, ∀ x : Fin d → ℝ, (∑ i,(x i)^2)=1 → k+torusShift L x ≠ l) :
    volume.real K ≤ B/(1+B) := by
  classical
  obtain ⟨g,U,gc,gs,g01,gK,hU,sphere,off⟩ := smooth_avoiding L K hK avoid
  let G : C(UnitAddTorus (Fin d),ℝ) := ⟨g,gc⟩
  let w (n : Fin d → ℤ) := ‖mFourierCoeff (fun t => (g t:ℂ)) n‖^2
  let v (n : Fin d → ℤ) (i : Fin d) := 2*π*(n i:ℝ)/L
  let δ : ℝ := ∫ t, g t
  have gpos (t) := (g01 t).1
  have gI : Integrable g := gc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mass : volume.real K ≤ δ := by
    rw [← integral_indicator_one hK.measurableSet]
    apply integral_mono ((integrable_const (1:ℝ)).indicator hK.measurableSet) gI
    intro t
    by_cases ht : t ∈ K
    · simp [ht,gK t ht]
    · simp [ht,gpos]
  apply mass.trans
  apply spectrum_bound (0:Fin d → ℤ) hd w v δ B P (integral_nonneg gpos) hB hP hc
    (fun n => sq_nonneg _) _ _ _ (DaviesSpectral.torus_rapid L G gs) U hU sphere
  · intro x hx
    have h := (DaviesSpectral.torus_real_autocorrelation G L x).tsum_eq
    have z : (∫ t, g t * g (t+torusShift L x)) = 0 := by simp_rw [off x hx]; simp
    exact h.trans z
  · have coeff : mFourierCoeff (fun t => (g t:ℂ)) (0 : Fin d → ℤ) = (δ:ℂ) := by
      simp only [mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul]
      change (∫ t, (g t : ℂ) ∂Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))) = _
      rw [← DaviesSpectral.torus_volume,integral_complex_ofReal]
    change ‖mFourierCoeff (fun t => (g t:ℂ)) (0 : Fin d → ℤ)‖^2=δ^2
    rw [coeff,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · ext i
    simp [v]
  · have h := (DaviesSpectral.torus_real_autocorrelation G L 0).tsum_eq
    have z : (∑' n,w n) = ∫ t,g t*g t := by
      simpa [w,G,show (fun _ : Fin d => (0:UnitAddCircle)) = 0 from rfl] using h
    rw [z]
    apply integral_mono ((gc.mul gc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) gI
    exact fun t => mul_le_of_le_one_right (g01 t).1 (g01 t).2

end DaviesCert

open MeasureTheory
namespace DaviesCert

/-- Inner regularity extends the periodic bound to arbitrary measurable avoiding sets. -/
theorem periodic_measurable_bound {d : ℕ} (hd : 3 ≤ d) (L B : ℝ) (P : Polynomial ℝ)
    (hB : 0 < B) (hP : P.eval 0=1)
    (hc : ∀ s : ℝ, 0 ≤ s → -B ≤ P.eval (s^2)*omegaD d (s/(2*Real.pi)))
    (A : Set (Torus d)) (hA : MeasurableSet A)
    (avoid : ∀ k ∈ A, ∀ l ∈ A, ∀ x : Fin d → ℝ, (∑ i,(x i)^2)=1 → k+torusShift L x ≠ l) :
    volume.real A ≤ B/(1+B) := by
  by_contra! bad
  have nn : 0 ≤ B/(1+B) := by positivity
  have hh := (ENNReal.ofReal_lt_iff_lt_toReal nn (measure_ne_top volume A)).mpr bad
  obtain ⟨K,sub,compact,hK⟩ := hA.exists_lt_isCompact_of_ne_top (measure_ne_top volume A) hh
  have strict := (ENNReal.ofReal_lt_iff_lt_toReal nn (measure_ne_top volume K)).mp hK
  exact strict.not_ge (periodic_compact_bound hd L B P hB hP hc K compact
    (fun k hk l hl => avoid k (sub hk) l (sub hl)))

end DaviesCert

end

section
open Filter Set MeasureTheory
open scoped Topology FourierTransform Real

namespace DaviesCert

/-- Real cosine form of the Riemann–Lebesgue lemma.
Adapted from Alfred Melson (@AlfredMelson), theorem `decay` in
`reductions/Erdos704.erdos_704.variants.davies_lower.R1.H3.R1.lean`, commit
fe06bf6cc7699d9ff32acb069182a5568febb445, lines 88–117. -/
private theorem cosine_weight_decay (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun t : ℝ => ∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u)*g u) atTop (𝓝 0) := by
  classical
  let S := Ioc (-1:ℝ) 1
  let f : ℝ → ℂ := S.indicator fun u => (g u : ℂ)
  have hm : MeasurableSet S := measurableSet_Ioc
  have h := (Real.tendsto_integral_exp_smul_cocompact f).mono_left atTop_le_cocompact
  have hr := (Complex.continuous_re.tendsto 0).comp h
  change Tendsto _ atTop (𝓝 (0:ℝ)) at hr
  convert hr using 1
  funext t
  change _ = (∫ u : ℝ, Real.fourierChar (-(u*t)) • f u).re
  have eq : (fun u : ℝ => Real.fourierChar (-(u*t)) • f u) =
      S.indicator (fun u => (Complex.exp ((2*Real.pi*(-(u*t)):ℝ)*Complex.I)) * (g u : ℂ)) := by
    funext u
    by_cases hu : u ∈ S <;> simp [f,hu,Circle.smul_def,Real.fourierChar_apply]
  rw [eq,integral_indicator hm, intervalIntegral.integral_of_le (by norm_num)]
  let b (u : ℝ) := Complex.exp ((2*Real.pi*(-(u*t)):ℝ)*Complex.I) * (g u : ℂ)
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hi : IntegrableOn b S := hb.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change _ = (∫ u in S, b u).re
  change _ = RCLike.re (∫ u in S, b u)
  rw [← integral_re hi]
  apply setIntegral_congr_fun hm
  intro u _
  change _ = (Complex.exp (↑(2*Real.pi*(-(u*t))) * Complex.I) * (g u : ℂ)).re
  rw [Complex.mul_re,Complex.exp_re]
  simp [mul_left_comm,mul_comm,mul_assoc]

/-- Analytic data for the unit-sphere radial Fourier transform on the real line. -/
theorem omega_analytic_data {d : ℕ} (hd : 3 ≤ d) :
    Continuous (omegaD d) ∧ (∀ t : ℝ, |omegaD d t| ≤ 1) ∧
      Tendsto (omegaD d) atTop (𝓝 0) := by
  let a : ℝ := ((d:ℝ)-3)/2
  have ha : 0 ≤ a := by
    dsimp [a]
    have h : (3:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    linarith
  let g (u : ℝ) := (1-u^2)^a
  have cg : Continuous g :=
    (Real.continuous_rpow_const ha).comp (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
  let D := ∫ u in (-1:ℝ)..1, g u
  have pd : 0 < D := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (cg.intervalIntegrable _ _)
    · intro u hu
      apply Real.rpow_pos_of_pos
      nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0<u+1 by linarith [hu.1])]
    · norm_num
  let F (t u : ℝ) := Real.cos (2*π*t*u)*g u
  have atF (t : ℝ) : omegaD d t = (∫ u in (-1:ℝ)..1, F t u)/D := rfl
  refine ⟨?_,?_,?_⟩
  · change Continuous (fun t => (∫ u in (-1:ℝ)..1, F t u)/D)
    apply Continuous.div_const
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun z : ℝ×ℝ => Real.cos (2*π*z.1*z.2)*g z.2)
    fun_prop
  · intro t
    rw [atF t,abs_div,abs_of_pos pd,div_le_one pd, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (ae_of_all _ fun u hu => ?_) (cg.intervalIntegrable _ _)
    have wg : 0 ≤ g u := Real.rpow_nonneg
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0≤u+1 by linarith [hu.1])]) _
    simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg wg]
    exact mul_le_of_le_one_left wg (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  · change Tendsto (fun t : ℝ => (∫ u in (-1:ℝ)..1, Real.cos (2*π*t*u)*g u)/D) atTop (𝓝 0)
    simpa only [zero_div] using (cosine_weight_decay g cg).div_const D

end DaviesCert
end

section
open Finset
namespace DaviesCert

noncomputable def ratDist {d : ℕ} (u v : Fin d → ℚ) : ℝ :=
  Real.sqrt (∑ i, ((v i:ℝ)-(u i:ℝ))^2)

def RatCertificate (d : ℕ) (Ω : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ (ℓ : ℕ) (U : Fin ℓ → Finset (Fin d → ℚ))
    (Z : Fin ℓ → (Fin d → ℚ) → (Fin d → ℚ) → ℝ) (z a : ℝ),
    z < b ∧
    (∀ q (S : Finset (Fin d → ℚ)), S ⊆ U q → 0 ≤ ∑ u ∈ S, ∑ v ∈ S, Z q u v) ∧
    1 ≤ z+a-∑ q,∑ u ∈ U q,∑ v ∈ U q,Z q u v ∧
    ∀ t : ℝ, 0 ≤ t →
      0 ≤ z-(∑ q,∑ u ∈ U q,Z q u u)+a*Ω t-
        ∑ q,∑ u ∈ U q,∑ v ∈ (U q).erase u,Z q u v*Ω (ratDist u v*t)

def IntCertificate (d : ℕ) (Ω : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ (m ℓ : ℕ) (U : Fin ℓ → Finset (Fin d → ℤ))
    (Z : Fin ℓ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (z a : ℝ),
    0 < m ∧ z < b ∧
    (∀ q (S : Finset (Fin d → ℤ)), S ⊆ U q → 0 ≤ ∑ u ∈ S, ∑ v ∈ S, Z q u v) ∧
    1 ≤ z+a-∑ q,∑ u ∈ U q,∑ v ∈ U q,Z q u v ∧
    ∀ t : ℝ, 0 ≤ t →
      0 ≤ z-(∑ q,∑ u ∈ U q,Z q u u)+a*Ω (m*t)-
        ∑ q,∑ u ∈ U q,∑ v ∈ (U q).erase u,
          Z q u v*Ω (Real.sqrt (∑ i,((v i-u i:ℤ):ℝ)^2)*t)

theorem common_den {ι : Type*} [Fintype ι] (r : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ v : ι → ℤ, ∀ i, (v i:ℚ) = D * r i := by
  classical
  let D := ∏ i, (r i).den
  have hp : 0 < D := Finset.prod_pos (fun i _ => (r i).pos)
  refine ⟨D,hp,fun i => (r i).num * (D/(r i).den:ℕ),?_⟩
  intro i
  have hdvd : (r i).den ∣ D := Finset.dvd_prod_of_mem _ (mem_univ i)
  have he : (D/(r i).den:ℕ)*(r i).den = D := Nat.div_mul_cancel hdvd
  have hnum := Rat.num_div_den (r i)
  change (↑((r i).num * ((D / (r i).den:ℕ):ℤ)):ℚ) = D*r i
  simp only [Int.cast_mul,Int.cast_natCast]
  have eQ : ((D/(r i).den:ℕ):ℚ)*((r i).den:ℚ) = D := by exact_mod_cast he
  have ne : ((r i).den:ℚ) ≠ 0 := by exact_mod_cast (r i).den_nz
  calc
    _ = (D:ℚ) * (((r i).num:ℚ)/(r i).den) := by field_simp; linear_combination (r i).num * eQ
    _ = _ := congrArg (fun x : ℚ => D*x) hnum

theorem scale_config {d ℓ : ℕ} (U : Fin ℓ → Finset (Fin d → ℚ)) :
    ∃ (m : ℕ) (F : (Fin d → ℚ) → (Fin d → ℤ)), 0 < m ∧
      ∀ q u, u ∈ U q → ∀ i, (F u i:ℚ)=m*u i := by
  classical
  let W := univ.biUnion U
  obtain ⟨m,hm,v,hv⟩ := common_den (fun j : W × Fin d => j.1.val j.2)
  refine ⟨m,fun u i => if h : u ∈ W then v (⟨u,h⟩,i) else 0,hm,?_⟩
  intro q u hu i
  have hW : u ∈ W := mem_biUnion.mpr ⟨q,mem_univ _,hu⟩
  simpa [hW] using hv (⟨u,hW⟩,i)

theorem erase_image_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → β) (inj : Set.InjOn F A) {x : α} (hx : x ∈ A) :
    (A.image F).erase (F x) = (A.erase x).image F := by
  ext y
  simp only [mem_erase,mem_image]
  constructor
  · rintro ⟨hy,z,hz,rfl⟩
    exact ⟨z,⟨fun eq => hy (congrArg F eq),hz⟩,rfl⟩
  · rintro ⟨z,⟨hne,hz⟩,rfl⟩
    exact ⟨fun h => hne (inj hz hx h),z,hz,rfl⟩

theorem int_of_rat {d : ℕ} {Ω : ℝ → ℝ} {b : ℝ}
    (h : RatCertificate d Ω b) : IntCertificate d Ω b := by
  classical
  obtain ⟨ℓ,U,Z,z,a,hb,hpos,hnorm,hrad⟩ := h
  obtain ⟨m,F,hm,hF⟩ := scale_config U
  let G (v : Fin d → ℤ) (i : Fin d) : ℚ := (v i:ℚ)/m
  have hmq : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have gf q u (hu : u ∈ U q) : G (F u)=u := by
    funext i
    simp [G,hF q u hu i,hmq]
  have inj q : Set.InjOn F (U q) := by
    intro u hu v hv h
    simpa only [gf q u hu,gf q v hv] using congrArg G h
  have fg q v (hv : v ∈ (U q).image F) : F (G v)=v := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    rw [gf q u hu]
  have distance q u (hu : u ∈ U q) v (hv : v ∈ U q) :
      Real.sqrt (∑ i, (((F v i-F u i):ℤ):ℝ)^2) = (m:ℝ)*ratDist u v := by
    have eq (i : Fin d) :
        (((F v i-F u i):ℤ):ℝ)= (m:ℝ)*((v i:ℝ)-(u i:ℝ)) := by
      have h1 : (F v i:ℝ) = (m:ℝ)*(v i:ℝ) := by exact_mod_cast hF q v hv i
      have h2 : (F u i:ℝ) = (m:ℝ)*(u i:ℝ) := by exact_mod_cast hF q u hu i
      rw [Int.cast_sub,h1,h2,mul_sub]
    simp only [eq, mul_pow,← mul_sum,ratDist,Real.sqrt_mul (sq_nonneg (m:ℝ)),Real.sqrt_sq (Nat.cast_nonneg m)]
  refine ⟨m,ℓ,fun q => (U q).image F,fun q u v => Z q (G u) (G v),z,a,hm,hb,?_,?_,?_⟩
  · intro q S hS
    have hsub : S.image G ⊆ U q := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      obtain ⟨u,hu,h⟩ := mem_image.mp (hS hv)
      simpa only [← h,gf q u hu] using hu
    have I : Set.InjOn G S := by
      intro x hx y hy e
      simpa only [fg q x (hS hx),fg q y (hS hy)] using congrArg F e
    have hp := hpos q (S.image G) hsub
    simpa only [sum_image I] using hp
  · simp only [sum_image (inj _)]
    convert hnorm using 1
    congr 1
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro u hu
    exact sum_congr rfl fun v hv => by rw [gf q u hu,gf q v hv]
  · intro t ht
    have hz := hrad (m*t) (mul_nonneg (Nat.cast_nonneg m) ht)
    rw [show (∑ q, ∑ u ∈ (U q).image F, Z q (G u) (G u)) =
          ∑ q, ∑ u ∈ U q, Z q u u by
      apply sum_congr rfl; intro q _
      rw [sum_image (inj q)]
      exact sum_congr rfl fun u hu => by rw [gf q u hu]]
    convert hz using 1
    congr 1
    apply sum_congr rfl
    intro q _
    rw [sum_image (inj q)]
    apply sum_congr rfl
    intro u hu
    dsimp only
    rw [gf q u hu,erase_image_of_injOn _ _ (inj q) hu,
      sum_image (show Set.InjOn F ((U q).erase u) from (inj q).mono (erase_subset _ _))]
    exact sum_congr rfl fun v hv => by
      have hv' := mem_of_mem_erase hv
      rw [gf q v hv',distance q u hu v hv']
      ring_nf
end DaviesCert
end

section
open Function Set Filter Finset MeasureTheory CompactlySupported CompactlySupportedContinuousMap
open scoped Topology
namespace DaviesCert

/-- Strong duality for the compact frequency space. Every approximate upper
bound has a certificate using finitely many of the copositive constraints. -/
theorem finite_dual_certificate {X I : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (Ω g : C(X,ℝ)) (R : I → C(X,ℝ)) (b : ℝ)
    (primal : ∀ μ : Measure X, IsFiniteMeasure μ → (∫ x, Ω x ∂μ)=0 →
      (∀ i, 0 ≤ ∫ x, R i x ∂μ) → (∫ x, g x ∂μ) ≤ b * μ.real Set.univ)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (a : ℝ) (c : I →₀ ℝ), (∀ i, 0 ≤ c i) ∧
      ∀ x, g x ≤ b+ε+a*Ω x-∑ i ∈ c.support,c i*R i x := by
  classical
  let A := Finsupp.linearCombination ℝ R
  let C : Set C(X,ℝ) := {f | ∃ (a : ℝ) (c : I →₀ ℝ), (∀ i,0 ≤ c i) ∧ f ≤ a • Ω-A c}
  have cz : (0 : C(X,ℝ)) ∈ C := ⟨0,0,fun _ => le_rfl,by simp⟩
  have add {f h : C(X,ℝ)} (hf : f ∈ C) (hh : h ∈ C) : f+h ∈ C := by
    obtain ⟨a,c,hc,fc⟩ := hf
    obtain ⟨b,d,hd,hh⟩ := hh
    refine ⟨a+b,c+d,fun i => add_nonneg (hc i) (hd i),?_⟩
    rw [add_smul,map_add,add_sub_add_comm]
    exact add_le_add fc hh
  have scal (r : ℝ) (hr : 0 ≤ r) {f : C(X,ℝ)} (hf : f ∈ C) : r • f ∈ C := by
    obtain ⟨a,c,hc,fc⟩ := hf
    refine ⟨r*a,r • c,fun i => mul_nonneg hr (hc i),?_⟩
    rw [← smul_smul, A.map_smul,← smul_sub]
    exact fun x => mul_le_mul_of_nonneg_left (fc x) hr
  have co : Convex ℝ C := fun _ hf _ hh _ _ hr ht _ => add (scal _ hr hf) (scal _ ht hh)
  let F := g-ContinuousMap.const X b
  have clos : F ∈ closure C := by
    by_contra hn
    obtain ⟨Λ,z,hz,hF⟩ := geometric_hahn_banach_closed_point co.closure isClosed_closure hn
    have h0 := hz _ (subset_closure cz)
    rw [map_zero] at h0
    have negC {f : C(X,ℝ)} (hf : f ∈ C) : Λ f ≤ 0 := by
      by_contra! hp
      have h := hz _ (subset_closure (scal (z/Λ f) (div_nonneg h0.le hp.le) hf))
      rw [map_smul,smul_eq_mul, div_mul_cancel₀ _ hp.ne'] at h
      exact (lt_irrefl _ h)
    have pos (f : C(X,ℝ)) (hf : 0 ≤ f) : 0 ≤ Λ f := by
      have hn : -f ∈ C := ⟨0,0,fun _ => le_rfl,by simpa using neg_nonpos.mpr hf⟩
      simpa using negC hn
    have LO : Λ Ω = 0 := by
      have hp : Ω ∈ C := ⟨1,0,fun _ => le_rfl,by simp⟩
      have hm : -Ω ∈ C := ⟨-1,0,fun _ => le_rfl,by simp⟩
      have a := negC hp
      have b := negC hm
      rw [map_neg] at b
      linarith
    have LR (i : I) : 0 ≤ Λ (R i) := by
      have h : -(R i) ∈ C := by
        refine ⟨0,Finsupp.single i 1,?_,?_⟩
        · intro j; by_cases e : i=j <;> simp [e]
        · simp [A]
      simpa using negC h
    let L : C_c(X,ℝ) →ₚ[ℝ] ℝ :=
      { toFun u := Λ u.toContinuousMap
        map_add' u v := Λ.map_add _ _
        map_smul' a u := Λ.map_smul a _
        monotone' := by
          intro u v huv
          have h := pos (v.toContinuousMap-u.toContinuousMap) (sub_nonneg.mpr huv)
          rwa [map_sub,sub_nonneg] at h }
    let μ := RealRMK.rieszMeasure L
    have ev (f : C(X,ℝ)) : (∫ x, f x ∂μ) = Λ f :=
      RealRMK.integral_rieszMeasure L ⟨f,HasCompactSupport.of_compactSpace _⟩
    have h := primal μ inferInstance ((ev Ω).trans LO) (fun i => by rw [ev]; exact LR i)
    rw [ev] at h
    have hb := ev (ContinuousMap.const X b)
    simp only [ContinuousMap.const_apply,integral_const,smul_eq_mul] at hb
    dsimp only [F] at hF
    rw [map_sub,← hb] at hF
    nlinarith
  obtain ⟨f,⟨a,c,hc,hf⟩,hd⟩ := (Metric.mem_closure_iff.mp clos) ε he
  refine ⟨a,c,hc,fun x => ?_⟩
  have h := ((ContinuousMap.dist_apply_le_dist x).trans_lt hd).le
  rw [Real.dist_eq] at h
  have hx := hf x
  change f x ≤ a*Ω x - A c x at hx
  have HA : A c x = ∑ i ∈ c.support,c i*R i x := by
    simp [A,Finsupp.linearCombination_apply,Finsupp.sum,ContinuousMap.sum_apply]
  rw [HA] at hx
  change |g x-b-f x| ≤ ε at h
  linarith [le_abs_self (g x-b-f x)]

end DaviesCert
end

open scoped NNReal in
abbrev DaviesCert.Frequency := (OnePoint ℝ≥0) ⊕ Unit

local instance freqMeasure : MeasurableSpace DaviesCert.Frequency := borel _
local instance freqBorel : BorelSpace DaviesCert.Frequency := ⟨rfl⟩

section
open MeasureTheory Filter Set Finset
open scoped Topology NNReal OnePoint
namespace DaviesCert
abbrev Test (d : ℕ) := Σ U : Finset (Fin d → ℚ),
  {Z : (Fin d → ℚ) → (Fin d → ℚ) → ℝ //
     ∀ S : Finset (Fin d → ℚ), S ⊆ U → 0 ≤ ∑ u ∈ S, ∑ v ∈ S,Z u v}

noncomputable def mark : C(Frequency,ℝ) :=
  ⟨Sum.elim (fun _ => 0) (fun _ => 1),continuous_const.sumElim continuous_const⟩

noncomputable def omegaAt (Ω : ℝ → ℝ) (hc : Continuous Ω) (ho : Ω 0=1)
    (hf : Tendsto Ω atTop (𝓝 0)) (r : ℝ) (hr : 0 ≤ r) : C(Frequency,ℝ) := by
  let f : C(ℝ≥0,ℝ) := ⟨fun t => Ω (r*(t:ℝ)),by fun_prop⟩
  let d : ℝ := if r=0 then 1 else 0
  have ht : Tendsto f (coclosedCompact ℝ≥0) (𝓝 d) := by
    rw [coclosedCompact_eq_cocompact,cocompact_eq_atTop]
    rcases hr.eq_or_lt with e|hp
    · subst r; simp [f,d,ho]
    · simpa [f,d,hp.ne',Function.comp_def] using hf.comp ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hp)
  let F := OnePoint.continuousMapMk f d ht
  exact ⟨Sum.elim F (fun _ => 1),F.continuous.sumElim continuous_const⟩

noncomputable def testMoment {d : ℕ} (Ω : ℝ → ℝ) (hc : Continuous Ω) (ho : Ω 0=1)
    (hf : Tendsto Ω atTop (𝓝 0)) (T : Test d) : C(Frequency,ℝ) :=
  ∑ u ∈ T.1,∑ v ∈ T.1,T.2.val u v • omegaAt Ω hc ho hf (ratDist u v) (Real.sqrt_nonneg _)

theorem rat_of_spectral_primal {d : ℕ} (Ω : ℝ → ℝ) (hc : Continuous Ω) (ho : Ω 0=1)
    (hf : Tendsto Ω atTop (𝓝 0)) (b ε : ℝ) (he : 0 < ε)
    (primal : ∀ μ : Measure Frequency, IsFiniteMeasure μ →
      (∫ x, omegaAt Ω hc ho hf 1 (by norm_num) x ∂μ)=0 →
      (∀ T : Test d, 0 ≤ ∫ x, testMoment Ω hc ho hf T x ∂μ) →
      (∫ x, mark x ∂μ) ≤ b*μ.real univ) : RatCertificate d Ω (b+ε) := by
  classical
  let k := omegaAt Ω hc ho hf
  let T := testMoment (d:=d) Ω hc ho hf
  obtain ⟨a,c,hc',all⟩ := finite_dual_certificate (k 1 (by norm_num)) mark T b primal (ε/2) (by positivity)
  let E := Fintype.equivFin ↥c.support
  let t (q : Fin (Fintype.card ↥c.support)) := (E.symm q).val
  let Z (q : Fin (Fintype.card ↥c.support)) (u v : Fin d → ℚ) := c (t q) * (t q).2.val u v
  have coord (x : Frequency) : (∑ T' ∈ c.support,c T'*T T' x) =
      ∑ q : Fin (Fintype.card ↥c.support), ∑ u ∈ (t q).1,∑ v ∈ (t q).1,
        Z q u v*k (ratDist u v) (Real.sqrt_nonneg _) x := by
    rw [← sum_attach]
    change (∑ i : ↥c.support,c i.val*T i.val x) = _
    rw [← E.symm.sum_comp (fun i : ↥c.support => c i.val*T i.val x)]
    apply sum_congr rfl
    intro q _
    simp [T,t,Z,k,testMoment,ContinuousMap.sum_apply,Finset.mul_sum,mul_assoc]
  refine ⟨_,fun q => (t q).1,Z,b+ε/2,a,by linarith,?_,?_,?_⟩
  · intro q S hS
    have h := mul_nonneg (hc' (t q)) ((t q).2.property S hS)
    simpa [Z,mul_sum] using h
  · have eq := all (Sum.inr ())
    rw [coord] at eq
    simpa [mark,k,omegaAt] using eq
  · intro τ hτ
    let x : Frequency := Sum.inl (OnePoint.some (⟨τ,hτ⟩ : ℝ≥0))
    have h := all x
    rw [coord] at h
    change 0 ≤ b+ε/2+a*Ω (1*τ)-
      ∑ q,∑ u ∈ (t q).1,∑ v ∈ (t q).1,Z q u v*Ω (ratDist u v*τ) at h
    rw [one_mul] at h
    have split (q) : (∑ u ∈ (t q).1,∑ v ∈ (t q).1,Z q u v*Ω (ratDist u v*τ)) =
        (∑ u ∈ (t q).1, Z q u u)+
        ∑ u ∈ (t q).1,∑ v ∈ (t q).1.erase u,Z q u v*Ω (ratDist u v*τ) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro u hu
      have e := (t q).1.add_sum_erase (fun v => Z q u v*Ω (ratDist u v*τ)) hu
      simpa [ratDist,ho] using e.symm
    simp_rw [split] at h
    rw [sum_add_distrib] at h
    linarith
end DaviesCert
end

section
open MeasureTheory Filter Set
open scoped Topology NNReal OnePoint Classical
namespace DaviesCert
noncomputable def physical (Ω : ℝ → ℝ) (hc : Continuous Ω) (ho : Ω 0=1)
    (hf : Tendsto Ω atTop (𝓝 0)) (r : ℝ) (s : Frequency) : ℝ :=
  if s = Sum.inl (∞ : OnePoint ℝ≥0) then 0 else omegaAt Ω hc ho hf |r| (abs_nonneg _) s

noncomputable def zeroMass (s : Frequency) : ℝ :=
  if s = Sum.inr () ∨ s = Sum.inl (OnePoint.some (0:ℝ≥0)) then 1 else 0

theorem physical_law (Ω : ℝ → ℝ) (hc : Continuous Ω) (ho : Ω 0=1)
    (hf : Tendsto Ω atTop (𝓝 0)) (hb : ∀ t, |Ω t|≤1) (μ : Measure Frequency) [IsFiniteMeasure μ] :
    let F := fun r : ℝ => ∫ s,physical Ω hc ho hf r s ∂μ
    Continuous F ∧ Tendsto F atTop (𝓝 (∫ s,zeroMass s ∂μ)) ∧
    (∫ s,mark s ∂μ) ≤ ∫ s,zeroMass s ∂μ ∧ 0 ≤ F 0 ∧ F 0 ≤ μ.real univ ∧
    F 1 = ∫ s,omegaAt Ω hc ho hf 1 (by norm_num) s ∂μ ∧ (∫ s,mark s ∂μ) ≤ F 0 ∧ (∀ r, |F r| ≤ F 0) := by
  classical
  let k := physical Ω hc ho hf
  let I : Frequency := Sum.inl (∞ : OnePoint ℝ≥0)
  have meas (r : ℝ) : Measurable (k r) :=
    Measurable.ite (measurableSet_singleton I) measurable_const (omegaAt Ω hc ho hf _ _).continuous.measurable
  have bound (r : ℝ) (s : Frequency) : |k r s| ≤ 1 := by
    rcases s with s|s
    · induction s using OnePoint.rec with
      | infty => simp [k,physical]
      | coe t => simpa [k,physical,omegaAt,OnePoint.continuousMapMk,Function.comp_def] using hb (|r| *(t:ℝ))
    · simp [k,physical,omegaAt,OnePoint.continuousMapMk]
  have M (r : ℝ) : Integrable (k r) μ :=
    (integrable_const (1:ℝ)).mono' (meas r).aestronglyMeasurable (ae_of_all _ fun s => by simpa [Real.norm_eq_abs] using bound r s)
  have cont (s : Frequency) : Continuous (fun r => k r s) := by
    rcases s with s|s
    · induction s using OnePoint.rec with
      | infty => simpa [k,physical] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
      | coe t => simpa [k,physical,omegaAt,OnePoint.continuousMapMk,Function.comp_def] using hc.comp (continuous_abs.mul_const (t:ℝ))
    · simpa [k,physical,omegaAt,OnePoint.continuousMapMk,Function.comp_def] using (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
  have lim (s : Frequency) : Tendsto (fun r => k r s) atTop (𝓝 (zeroMass s)) := by
    rcases s with s|s
    · induction s using OnePoint.rec with
      | infty => simp [k,physical,zeroMass]
      | coe t =>
        rcases (show 0 ≤ t from bot_le).eq_or_lt with e|hp
        · subst t; simp [k,physical,omegaAt,OnePoint.continuousMapMk,zeroMass,ho]
        · have hp' : 0 < (t:ℝ) := by exact_mod_cast hp
          simpa [k,physical,omegaAt,OnePoint.continuousMapMk,Function.comp_def,zeroMass,hp.ne',Function.comp_def] using
            hf.comp (Filter.tendsto_abs_atTop_atTop.atTop_mul_const hp')
    · simp [k,physical,omegaAt,OnePoint.continuousMapMk,zeroMass]
  have markM := mark.continuous.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
  have zsm : Measurable zeroMass := Measurable.ite
    ((measurableSet_singleton (Sum.inr () : Frequency)).union (measurableSet_singleton _))
    measurable_const measurable_const
  have zM : Integrable zeroMass μ := (integrable_const (1:ℝ)).mono' zsm.aestronglyMeasurable
    (ae_of_all _ fun s => by simp [zeroMass]; split <;> norm_num)
  have aux (s : Frequency) : 0 ≤ k 0 s ∧ mark s ≤ k 0 s ∧ mark s ≤ zeroMass s := by
    rcases s with s|s
    · induction s using OnePoint.rec with
      | infty => simp [mark,k,physical,zeroMass]
      | coe t => simp [mark,k,physical,omegaAt,OnePoint.continuousMapMk,zeroMass,ho]; split <;> norm_num
    · simp [mark,k,physical,omegaAt,OnePoint.continuousMapMk,zeroMass]
  refine ⟨continuous_of_dominated (fun r => (meas r).aestronglyMeasurable)
      (fun r => ae_of_all _ fun s => by simpa [Real.norm_eq_abs] using bound r s) (integrable_const (1:ℝ)) (ae_of_all _ cont),
    tendsto_integral_filter_of_dominated_convergence (fun _=>1)
      (Eventually.of_forall fun r => (meas r).aestronglyMeasurable)
      (Eventually.of_forall fun r => ae_of_all _ fun s => by simpa [Real.norm_eq_abs] using bound r s)
      (integrable_const _) (ae_of_all _ lim),
    integral_mono markM zM (fun s => (aux s).2.2),integral_nonneg (fun s => (aux s).1),?_,?_,
    integral_mono markM (M 0) (fun s => (aux s).2.1),?_⟩
  · simpa using integral_mono (M 0) (integrable_const (1:ℝ)) (fun s => (le_abs_self _).trans (bound 0 s))
  · apply integral_congr_ae
    apply ae_of_all
    intro s
    by_cases h : s = I
    · subst s; simp [I,physical,omegaAt,OnePoint.continuousMapMk]
    · simp [physical,show s ≠ Sum.inl (∞:OnePoint ℝ≥0) from h]
  · intro r
    apply (abs_integral_le_integral_abs).trans
    apply integral_mono (M r).abs (M 0)
    intro s
    rcases s with s|s
    · induction s using OnePoint.rec with
      | infty => simp [k,physical]
      | coe t => simpa [k,physical,omegaAt,OnePoint.continuousMapMk,Function.comp_def,ho] using hb (|r| *(t:ℝ))
    · simp [k,physical,omegaAt,OnePoint.continuousMapMk]

end DaviesCert
end

section

/- Smooth-edge cutoff for the Euclidean to periodic transfer in DeCorte, de Oliveira Filho,
and Vallentin, Theorem 6.3, implication (A2). The window is continuous on a unit torus. -/
open Finset Set Filter MeasureTheory WithLp
open scoped Topology Classical
namespace DaviesPeriodic

noncomputable def rep (z : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 z).val
noncomputable def gate (L t : ℝ) := min 1 (max 0 (L*min t (1-t)-1))
noncomputable def chart (L t : ℝ) := t * min 1 (max 0 (L*min t (1-t)))
noncomputable def mask {d : ℕ} (L : ℝ) (z : Fin d → UnitAddCircle) := ∏ j, gate L (rep (z j))
noncomputable def point {d : ℕ} (L : ℝ) (z : Fin d → UnitAddCircle) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 fun j => L*chart L (rep (z j))

theorem rep_mem (z : UnitAddCircle) : rep z ∈ Ico (0:ℝ) 1 := by
  simpa [rep] using (AddCircle.equivIco 1 0 z).property

theorem rep_cast (z : UnitAddCircle) : (rep z : UnitAddCircle) = z := AddCircle.coe_equivIco

theorem gate_continuous (L : ℝ) : Continuous (fun z : UnitAddCircle => gate L (rep z)) := by
  apply AddCircle.liftIco_zero_continuous (p:=1) (f:=gate L)
  · simp [gate]
  · unfold gate; fun_prop

theorem chart_continuous (L : ℝ) : Continuous (fun z : UnitAddCircle => chart L (rep z)) := by
  apply AddCircle.liftIco_zero_continuous (p:=1) (f:=chart L)
  · simp [chart]
  · unfold chart; fun_prop

theorem mask_continuous (d : ℕ) (L : ℝ) : Continuous (mask (d:=d) L) := by
  unfold mask
  exact continuous_finsetProd _ (fun i _ => (gate_continuous L).comp (continuous_apply i))

theorem point_continuous (d : ℕ) (L : ℝ) : Continuous (point (d:=d) L) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => continuous_const.mul ((chart_continuous L).comp (continuous_apply i))

theorem mask_bounds {d : ℕ} (L : ℝ) (x : Fin d → UnitAddCircle) :
    0 ≤ mask L x ∧ mask L x ≤ 1 := by
  have h (i : Fin d) : 0 ≤ gate L (rep (x i)) := le_min zero_le_one (le_max_left _ _)
  exact ⟨prod_nonneg fun i _ => h i, Finset.prod_le_one (fun i _ => h i) (fun _ _ => min_le_left _ _)⟩

private theorem gate_core {L t : ℝ} (hL : 0 < L) (hg : gate L t ≠ 0) :
    1/L < t ∧ t < 1-1/L ∧ chart L t = t := by
  have hgt : 0 < gate L t := lt_of_le_of_ne (le_min zero_le_one (le_max_left _ _)) hg.symm
  have hp := lt_of_lt_of_le hgt (min_le_right _ _)
  have hmin : 1 < L*min t (1-t) := by rcases lt_max_iff.mp hp with hn|hn <;> linarith
  have h := (div_lt_iff₀ hL).mpr (by linarith : 1 < min t (1-t)*L)
  have hc : min 1 (max 0 (L*min t (1-t)))=1 := min_eq_left (hmin.le.trans (le_max_right _ _))
  exact ⟨h.trans_le (min_le_left _ _),by linarith [h.trans_le (min_le_right t (1-t))], by simp [chart,hc]⟩

theorem unit_edge {d : ℕ} (L : ℝ) (hL : 0 < L) (z : Fin d → UnitAddCircle) (v : Fin d → ℝ)
    (hv : ∑ i, (v i)^2 = 1)
    (hx : mask L z ≠ 0) (hy : mask L (z + fun j => ((v j/L:ℝ):UnitAddCircle)) ≠ 0) :
    dist (point L z) (point L (z + fun j => ((v j/L:ℝ):UnitAddCircle))) = 1 := by
  let y := z + fun j => ((v j/L:ℝ):UnitAddCircle)
  have hcoord (j : Fin d) : point L y j - point L z j = v j := by
    have h₁ := gate_core hL (Finset.prod_ne_zero_iff.mp hx j (mem_univ _))
    have h₂ := gate_core hL (Finset.prod_ne_zero_iff.mp hy j (mem_univ _))
    have ha : |v j| ≤ 1 := by
      have h := Finset.single_le_sum (s:=univ) (f:=fun i => (v i)^2) (fun i _ => sq_nonneg _) (mem_univ j)
      rw [hv] at h
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v j+1)],by nlinarith [sq_nonneg (v j-1)]⟩
    have hb : rep (z j)+v j/L ∈ Ico (0:ℝ) (0+1) := by
      obtain ⟨hva,hvb⟩ := abs_le.mp ha
      have e1 := div_le_div_of_nonneg_right hva hL.le
      have e2 := div_le_div_of_nonneg_right hvb hL.le
      rw [neg_div] at e1
      exact ⟨by linarith [h₁.1],by linarith [h₁.2.1]⟩
    have hcy : y j = ((rep (z j)+v j/L:ℝ):UnitAddCircle) := by
      change z j + _ = _
      rw [AddCircle.coe_add,rep_cast]
    have hyr : rep (y j) = rep (z j)+v j/L := by
      rw [hcy]
      exact AddCircle.equivIco_coe_of_mem hb
    change L*chart L (rep (y j))-L*chart L (rep (z j)) = v j
    rw [show chart L (rep (y j)) = rep (y j) from h₂.2.2,h₁.2.2,hyr]
    field_simp; ring
  rw [dist_comm,dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
  change Real.sqrt (∑ i, (point L y i-point L z i)^2) = 1
  simp only [hcoord,hv,Real.sqrt_one]

end DaviesPeriodic
end

section

/- Windowed torus kernels preserve the radial limit in their integral. -/
open Set Filter Finset MeasureTheory WithLp
open scoped Topology Classical
namespace DaviesPeriodic

private theorem circle_diffuse : NullSingletonClass (volume : Measure UnitAddCircle) := by
  constructor
  intro x
  simpa using (AddCircle.volume_closedBall (T:=1) (x:=x) 0)

private theorem circle_probability : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simpa using (inferInstance : IsProbabilityMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle))


private theorem eventually_core {d : ℕ} (z : Fin d → UnitAddCircle) (hz : ∀ j, z j ≠ 0) :
    ∀ᶠ L : ℝ in atTop, mask L z = 1 ∧ ∀ j, chart L (rep (z j)) = rep (z j) := by
  have hi (j : Fin d) : 0 < min (rep (z j)) (1-rep (z j)) := by
    have h0 : rep (z j) ≠ 0 := fun h => hz j (by rw [← rep_cast (z j), h]; rfl)
    exact lt_min ((rep_mem _).1.lt_of_ne h0.symm) (sub_pos.mpr (rep_mem _).2)
  have hi' (j : Fin d) : ∀ᶠ L : ℝ in atTop, 2 ≤ L* min (rep (z j)) (1-rep (z j)) :=
    (tendsto_id.atTop_mul_const (hi j)).eventually_ge_atTop _
  filter_upwards [Filter.eventually_all.mpr hi'] with L hL
  constructor
  · apply Finset.prod_eq_one
    intro j _
    change min _ _ = _
    apply min_eq_left
    exact (show (1:ℝ) ≤ L*min (rep (z j)) (1-rep (z j))-1 by linarith [hL j]).trans (le_max_right _ _)
  · intro j
    have hh : 1 ≤ max 0 (L*min (rep (z j)) (1-rep (z j))) :=
      (show (1:ℝ) ≤ L*min (rep (z j)) (1-rep (z j)) by linarith [hL j]).trans (le_max_right _ _)
    simp [chart, min_eq_left hh]

private theorem ae_core (d : ℕ) : ∀ᵐ z : Fin d → UnitAddCircle ∂volume, ∀ j, z j ≠ 0 := by
  let : NullSingletonClass (volume : Measure UnitAddCircle) := circle_diffuse
  apply (Filter.eventually_all).mpr
  intro j
  change ∀ᵐ z ∂Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)), z j ≠ 0
  apply compl_mem_ae_iff.mpr
  exact Measure.pi_hyperplane _ j 0

noncomputable def windowKernel {d : ℕ} (F : ℝ → ℝ) (L : ℝ) (x y : Fin d → UnitAddCircle) :=
  mask L x * mask L y * F (dist (point L x) (point L y))

theorem window_continuous (d : ℕ) (F : ℝ → ℝ) (hF : Continuous F) (L : ℝ) :
    Continuous (fun p : (Fin d → UnitAddCircle) × (Fin d → UnitAddCircle) => windowKernel F L p.1 p.2) :=
  ((mask_continuous d L).comp continuous_fst |>.mul ((mask_continuous d L).comp continuous_snd)).mul
    (hF.comp (((point_continuous d L).comp continuous_fst).dist ((point_continuous d L).comp continuous_snd)))

theorem window_limits {d : ℕ} [Nonempty (Fin d)] (F : ℝ → ℝ) (c : ℝ)
    (hF : Continuous F) (hF₀ : F 0 = 1) (hFb : ∀ s, 0 ≤ s → |F s| ≤ 1) (hlim : Tendsto F atTop (𝓝 c)) :
    Tendsto (fun L : ℝ => ∫ z : Fin d → UnitAddCircle, windowKernel F L z z) atTop (𝓝 1) ∧
    Tendsto (fun L : ℝ => ∫ z : (Fin d → UnitAddCircle) × (Fin d → UnitAddCircle), windowKernel F L z.1 z.2) atTop (𝓝 c) := by
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) := circle_probability
  let : NullSingletonClass (volume : Measure UnitAddCircle) := circle_diffuse
  let T := Fin d → UnitAddCircle
  have bound (L : ℝ) (x y : T) : ‖windowKernel F L x y‖ ≤ 1 := by
    simp only [windowKernel,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mask_bounds _ _).1]
    exact mul_le_one₀ (mul_le_one₀ (mask_bounds _ _).2 (mask_bounds _ _).1 (mask_bounds _ _).2)
      (abs_nonneg _) (hFb _ dist_nonneg)
  constructor
  · have h : Tendsto (fun L : ℝ => ∫ z : T, windowKernel F L z z) atTop (𝓝 (∫ _ : T, (1:ℝ))) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      · exact .of_forall fun L => ((window_continuous d F hF L).comp (continuous_id.prodMk continuous_id)).aestronglyMeasurable
      · exact .of_forall fun L => ae_of_all _ fun z => bound L z z
      · exact integrable_const _
      · filter_upwards [ae_core d] with z hz
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_core z hz] with L hL
        simp [windowKernel,hL.1,hF₀]
    simpa [T] using h
  · have hne : ∀ᵐ z : T × T ∂(volume : Measure (T × T)), z.1 ≠ z.2 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
      exact ae_of_all _ fun x => (Measure.ae_ne volume x).mono fun _ h => h.symm
    have h : Tendsto (fun L : ℝ => ∫ z : T × T, windowKernel F L z.1 z.2) atTop (𝓝 (∫ _ : T × T, c)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      · exact .of_forall fun L => (window_continuous d F hF L).aestronglyMeasurable
      · exact .of_forall fun L => ae_of_all _ fun z => bound L z.1 z.2
      · exact integrable_const _
      · have hc1 : ∀ᵐ z : T × T ∂volume, ∀ j, z.1 j ≠ 0 := Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_core d)
        have hc2 : ∀ᵐ z : T × T ∂volume, ∀ j, z.2 j ≠ 0 := Measure.quasiMeasurePreserving_snd.tendsto_ae (ae_core d)
        filter_upwards [hne,hc1,hc2] with z hne hx hy
        let v (x : T) : EuclideanSpace ℝ (Fin d) := toLp 2 (fun j => rep (x j))
        have hd : 0 < dist (v z.1) (v z.2) := dist_pos.mpr (fun heq => hne (by
          funext j
          have h := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x j) heq
          exact (rep_cast _).symm.trans ((congrArg (fun x : ℝ => (x:UnitAddCircle)) h).trans (rep_cast _))))
        apply (hlim.comp (tendsto_id.atTop_mul_const hd)).congr'
        filter_upwards [eventually_core z.1 hx,eventually_core z.2 hy,eventually_ge_atTop (0:ℝ)] with L hl hr hL
        have point_eq (x : T) (h : ∀ j, chart L (rep (x j)) = rep (x j)) : point L x = L • v x := by
          ext j
          exact congrArg (fun r : ℝ => L*r) (h j)
        simp [windowKernel,hl.1,hr.1,point_eq _ hl.2,point_eq _ hr.2,dist_smul₀,Real.norm_eq_abs,abs_of_nonneg hL]
    simpa [T] using h

end DaviesPeriodic
end

section

/- The Euclidean-to-torus direction (A2) of DeCorte et al., Theorem 6.3,
for radial kernels with a limit at infinity. -/
open Filter Set Finset MeasureTheory
open scoped Topology Classical
namespace DaviesPeriodic

theorem window_copositive {d k : ℕ} (L : ℝ) (F : ℝ → ℝ)
    (hpos : ∀ p : Fin k → EuclideanSpace ℝ (Fin d), ∀ B : Fin k → Fin k → ℝ,
      (∀ v : Fin k → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ ∑ i, ∑ j, B i j*v i*v j) →
       0 ≤ ∑ i, ∑ j, B i j*F (dist (p i) (p j)))
    (p : Fin k → (Fin d → UnitAddCircle)) (B : Fin k → Fin k → ℝ)
    (hB : ∀ v : Fin k → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ ∑ i, ∑ j, B i j*v i*v j) :
    0 ≤ ∑ i, ∑ j, B i j * windowKernel F L (p i) (p j) := by
  let c (i : Fin k) := mask L (p i)
  let Z (i j : Fin k) := B i j*c i*c j
  have hZ (v : Fin k → ℝ) (hv : ∀ i, 0 ≤ v i) : 0 ≤ ∑ i, ∑ j, Z i j*v i*v j := by
    convert hB (fun i => c i*v i) (fun i => mul_nonneg ((mask_bounds _ _).1) (hv i)) using 1
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    dsimp only [Z]; ring
  simpa only [windowKernel,Z,c,mul_assoc] using hpos (fun i => point L (p i)) Z hZ

theorem euclidean_to_torus {d : ℕ} [Nonempty (Fin d)] (F : ℝ → ℝ) (c : ℝ)
    (hF : Continuous F) (h₀ : F 0=1) (h₁ : F 1=0) (hb : ∀ t, 0 ≤ t → |F t| ≤ 1)
    (hlim : Tendsto F atTop (𝓝 c))
    (hpos : ∀ k : ℕ, ∀ x : Fin k → EuclideanSpace ℝ (Fin d), ∀ B : Fin k → Fin k → ℝ,
      (∀ v : Fin k → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ ∑ i, ∑ j, B i j*v i*v j) →
      0 ≤ ∑ i, ∑ j, B i j * F (dist (x i) (x j))) (ε : ℝ) (he : 0 < ε) :
    ∃ (L : ℝ) (A : C((Fin d → UnitAddCircle) × (Fin d → UnitAddCircle), ℝ)),
      2 < L ∧ (∀ x y, A (x,y)=A (y,x)) ∧
      (∀ k : ℕ, ∀ x : Fin k → (Fin d → UnitAddCircle), ∀ B : Fin k → Fin k → ℝ,
        (∀ v : Fin k → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ ∑ i, ∑ j, B i j*v i*v j) →
        0 ≤ ∑ i, ∑ j, B i j * A (x i,x j)) ∧
      (∀ (z : Fin d → UnitAddCircle) (v : Fin d → ℝ), (∑ i, (v i)^2)=1 →
        A (z,z+fun j => ((v j/L:ℝ):UnitAddCircle))=0) ∧
      (∫ z : Fin d → UnitAddCircle, A (z,z))=1 ∧ c-ε < ∫ z, A z := by
  let T := Fin d → UnitAddCircle
  let tr (L : ℝ) := ∫ z : T, windowKernel F L z z
  let mass (L : ℝ) := ∫ z : T×T, windowKernel F L z.1 z.2
  obtain ⟨ht,hm⟩ := window_limits (d:=d) F c hF h₀ hb hlim
  have hratio : Tendsto (fun L : ℝ => mass L/tr L) atTop (𝓝 c) := by
    change Tendsto (mass / tr) atTop (𝓝 c)
    have hm' : Tendsto mass atTop (𝓝 c) := hm
    have ht' : Tendsto tr atTop (𝓝 1) := ht
    exact (div_one c) ▸ hm'.div ht' one_ne_zero
  obtain ⟨L,hbig,hp,hmass⟩ := ((eventually_gt_atTop (2:ℝ)).and
    ((ht.eventually (lt_mem_nhds zero_lt_one)).and (hratio.eventually (lt_mem_nhds (sub_lt_self c he))))).exists
  let A : C(T × T,ℝ) := ⟨fun p => windowKernel F L p.1 p.2 / tr L,(window_continuous d F hF L).div_const _⟩
  refine ⟨L,A,hbig,?_,?_,?_,?_,?_⟩
  · intro x y
    simp [A,windowKernel,dist_comm,mul_comm]
  · intro k x B hB
    have h := div_nonneg (window_copositive L F (hpos k) x B hB) hp.le
    simpa [A,← mul_div_assoc,Finset.sum_div] using h
  · intro z v hv
    change mask L z * mask L (z+fun j => ((v j/L:ℝ):UnitAddCircle)) *
      F (dist (point L z) (point L (z+fun j => ((v j/L:ℝ):UnitAddCircle)))) / tr L = 0
    by_cases h : mask L z=0
    · simp [h]
    by_cases h' : mask L (z+fun j => ((v j/L:ℝ):UnitAddCircle))=0
    · simp [h']
    rw [unit_edge L (by linarith) z v hv h h',h₁]
    simp
  · change (∫ z : T, windowKernel F L z z / tr L)=1
    rw [integral_div]
    exact div_self hp.ne'
  · change c-ε < ∫ z : T×T, windowKernel F L z.1 z.2 / tr L
    rw [integral_div]
    exact hmass

end DaviesPeriodic
end

section
open MeasureTheory Filter Finset Set
open scoped Topology
namespace DaviesCert

def TorusKernelBound (d : ℕ) (b : ℝ) : Prop :=
  ∀ (L : ℝ) (A : C((Torus d) × (Torus d),ℝ)), 2 < L →
    (∀ x y, A (x,y)=A (y,x)) →
    (∀ k : ℕ, ∀ x : Fin k → Torus d, ∀ B : Fin k → Fin k → ℝ,
      (∀ v : Fin k → ℝ, (∀ i,0 ≤ v i) → 0 ≤ ∑ i,∑ j,B i j*v i*v j) →
      0 ≤ ∑ i,∑ j,B i j*A (x i,x j)) →
    (∀ z : Torus d, ∀ v : Fin d → ℝ, (∑ i,(v i)^2)=1 → A (z,z+torusShift L v)=0) →
    (∫ z : Torus d,A (z,z))=1 → (∫ z,A z) ≤ b

theorem mark_le_of_torus_bound {d : ℕ} [Nonempty (Fin d)]
    (Ω : ℝ → ℝ) (hc : Continuous Ω) (ho : Ω 0=1) (hf : Tendsto Ω atTop (𝓝 0))
    (hb : ∀ t, |Ω t|≤1) (b : ℝ) (bpos : 0 ≤ b) (torus : TorusKernelBound d b)
    (μ : Measure Frequency) [IsFiniteMeasure μ] (unit : (∫ x,omegaAt Ω hc ho hf 1 (by norm_num) x ∂μ)=0)
    (pos : ∀ k : ℕ, ∀ x : Fin k → EuclideanSpace ℝ (Fin d), ∀ Z : Fin k → Fin k → ℝ,
      (∀ u : Fin k → ℝ,(∀ i,0≤u i) → 0≤∑ i,∑ j,Z i j*u i*u j) →
      0 ≤ ∑ i,∑ j,Z i j*(∫ s,physical Ω hc ho hf (dist (x i) (x j)) s ∂μ)) :
    (∫ s,mark s ∂μ) ≤ b*μ.real univ := by
  let F (r : ℝ) := ∫ s,physical Ω hc ho hf r s ∂μ
  let c := ∫ s,zeroMass s ∂μ
  obtain ⟨cont,lim,mc,h0,bound,e1,m0,range⟩ := physical_law Ω hc ho hf hb μ
  change Tendsto F atTop (𝓝 c) at lim
  change 0 ≤ F 0 at h0
  change (∫ s,mark s ∂μ) ≤ F 0 at m0
  rcases h0.eq_or_lt with h|hp
  · rw [← h] at m0
    exact m0.trans (mul_nonneg bpos measureReal_nonneg)
  have normpos (k : ℕ) (x : Fin k → EuclideanSpace ℝ (Fin d)) (Z : Fin k → Fin k → ℝ)
      (hZ : ∀ u : Fin k → ℝ,(∀ i,0≤u i) → 0≤∑ i,∑ j,Z i j*u i*u j) :
      0 ≤ ∑ i,∑ j,Z i j * (F (dist (x i) (x j)) / F 0) := by
    simpa only [← mul_div_assoc,← sum_div,F] using div_nonneg (pos k x Z hZ) hp.le
  have bc : c/F 0 ≤ b := by
    by_contra! hgt
    obtain ⟨L,A,hL,asym,apos,edge,tr,am⟩ := DaviesPeriodic.euclidean_to_torus (d:=d)
      (fun r => F r/F 0) (c/F 0) (cont.div_const _) (div_self hp.ne')
      (by rw [show F 1=0 from e1.trans unit,zero_div]) (fun t _ => by
        rw [abs_div,abs_of_pos hp,div_le_one hp]; exact range t)
      (lim.div_const _) normpos ((c/F 0-b)/2) (by linarith)
    have ha := torus L A hL asym apos edge tr
    linarith
  exact mc.trans (((div_le_iff₀ hp).mp bc).trans (mul_le_mul_of_nonneg_left bound bpos))
end DaviesCert
end

section
open Filter Set Finset WithLp
open scoped Topology
namespace DaviesCert

private theorem avoid_finitely_many {A Y : Type*} [Fintype A]
    (q : A → ℕ → Y) (inj : ∀ a, Function.Injective (q a)) (n : ℕ) :
    ∃ k : A → ℕ, (∀ a, n ≤ k a) ∧ Function.Injective (fun a => q a (k a)) := by
  classical
  have aux (s : Finset A) : ∃ k : A → ℕ, (∀ a, n ≤ k a) ∧
      Set.InjOn (fun a => q a (k a)) (↑s : Set A) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => n,fun _ => le_rfl,by simp⟩
    | insert a s ha ih =>
      obtain ⟨k,large,sep⟩ := ih
      let g (m : ℕ) := q a (n+m)
      have gi : Function.Injective g := fun i j h => Nat.add_left_cancel (inj a h)
      obtain ⟨_,⟨m,rfl⟩,hout⟩ := (Set.infinite_range_of_injective gi).exists_notMem_finset
        (s.image (fun i => q i (k i)))
      refine ⟨Function.update k a (n+m),fun i => ?_,?_⟩
      · by_cases h : i=a <;> simp [Function.update,h,large]
      · rw [Finset.coe_insert]
        have eq (i) (hi : i ∈ s) : Function.update k a (n+m) i = k i :=
          Function.update_of_ne (fun (e : i=a) => ha (e ▸ hi)) _ _
        apply (Set.injOn_insert (show a ∉ (↑s : Set A) from ha)).mpr
        constructor
        · exact sep.congr (fun i hi => congrArg _ (eq i hi).symm)
        · rintro ⟨i,hi,h⟩
          apply hout
          apply Finset.mem_image.mpr
          refine ⟨i,hi,?_⟩
          simpa [eq i hi,g] using h
  obtain ⟨k,b,h⟩ := aux univ
  exact ⟨k,b,fun i j => h (by simp) (by simp)⟩

theorem rational_injective_approximation {d : ℕ} (hd : 0 < d) {A : Type*} [Fintype A]
    (x : A → EuclideanSpace ℝ (Fin d)) :
    ∃ y : ℕ → A → Fin d → ℚ, (∀ n, Function.Injective (y n)) ∧
      ∀ a, Tendsto (fun n => (toLp 2 (fun j => (y n a j:ℝ)) : EuclideanSpace ℝ (Fin d))) atTop (𝓝 (x a)) := by
  choose q hq using fun a j => Real.exists_seq_rat_strictMono_tendsto (x a j)
  let v (a : A) (n : ℕ) (j : Fin d) := q a j n
  have vi (a : A) : Function.Injective (v a) := fun _ _ e =>
    (hq a ⟨0,hd⟩).1.injective (congrFun e ⟨0,hd⟩)
  choose k hk hi using fun n => avoid_finitely_many v vi n
  refine ⟨fun n a => v a (k n a),hi,?_⟩
  intro a
  apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro j
  exact (hq a j).2.2.comp (tendsto_atTop_mono (fun n => hk n a) tendsto_id)

end DaviesCert

open Filter Set Finset WithLp
open scoped Topology
namespace DaviesCert

/-- Removing diagonal noise from a continuous kernel by duplicating every labelled point.
For N copies, the regular term has multiplicity N² and the trace term has multiplicity N. -/
theorem remove_diagonal_noise {d : ℕ} (hd : 0 < d)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hc : Continuous (Function.uncurry K)) (c : ℝ)
    {I : Type*} [Fintype I] (x : I → EuclideanSpace ℝ (Fin d)) (Z : I → I → ℝ)
    (tests : ∀ (N : ℕ) (y : I×Fin N → Fin d → ℚ), Function.Injective y →
      0 ≤ (∑ a : I×Fin N, ∑ b : I×Fin N, Z a.1 b.1 *
        K (toLp 2 (fun j => (y a j:ℝ))) (toLp 2 (fun j => (y b j:ℝ)))) +
        c * ∑ a : I×Fin N, Z a.1 a.1) :
    0 ≤ ∑ i, ∑ j, Z i j * K (x i) (x j) := by
  classical
  let H := ∑ i, ∑ j, Z i j * K (x i) (x j)
  let T := ∑ i, Z i i
  have withNoise (N : ℕ) :
      0 ≤ (N:ℝ)^2*H + c*((N:ℝ)*T) := by
    obtain ⟨q,inj,lim⟩ := rational_injective_approximation hd (fun a : I×Fin N => x a.1)
    let y (n : ℕ) (a : I×Fin N) : EuclideanSpace ℝ (Fin d) := toLp 2 (fun j => (q n a j:ℝ))
    have hlim (a b : I×Fin N) : Tendsto (fun n => Z a.1 b.1*K (y n a) (y n b))
        atTop (𝓝 (Z a.1 b.1*K (x a.1) (x b.1))) :=
      (hc.continuousAt.tendsto.comp ((lim a).prodMk_nhds (lim b))).const_mul _
    have limAll := tendsto_finsetSum (s:=univ) (fun a _ =>
      tendsto_finsetSum (s:=univ) (fun b _ => hlim a b))
    have L := ge_of_tendsto (limAll.add_const (c*∑ a : I×Fin N,Z a.1 a.1))
      (.of_forall fun n => tests N (q n) (inj n))
    simpa [H,T,Fintype.sum_prod_type,← Finset.mul_sum,pow_two,mul_assoc] using L
  have bound (n : ℕ) : 0 ≤ H + c*T/((n:ℝ)+1) := by
    have hn : 0 < (n:ℝ)+1 := by positivity
    have h := withNoise (n+1)
    push_cast at h
    apply nonneg_of_mul_nonneg_right (a:=((n:ℝ)+1)^2) _ (sq_pos_of_pos hn)
    field_simp
    nlinarith only [h]
  have seq : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have L := ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop seq))
    (.of_forall bound)
  simpa using L

end DaviesCert

open Set Filter MeasureTheory WithLp
open scoped Topology OnePoint NNReal Classical
namespace DaviesCert

theorem physical_kernel_continuous {E : Type*} [PseudoMetricSpace E]
    (Ω : ℝ → ℝ) (hc : Continuous Ω) (ho : Ω 0=1) (hb : ∀ t, |Ω t| ≤ 1) (hf : Tendsto Ω atTop (𝓝 0))
    (μ : Measure Frequency) [IsFiniteMeasure μ] :
    Continuous (fun p : E×E => ∫ s, if s=(Sum.inl (∞ : OnePoint ℝ≥0) : Frequency) then 0
      else omegaAt Ω hc ho hf (dist p.1 p.2) dist_nonneg s ∂μ) := by
  let e : Frequency := Sum.inl (∞ : OnePoint ℝ≥0)
  let f (p : E×E) := omegaAt Ω hc ho hf (dist p.1 p.2) dist_nonneg
  apply continuous_of_dominated (bound:=fun _ => (1:ℝ)) (fun p =>
    (measurable_const.ite (measurableSet_singleton e) (f p).continuous.measurable).aestronglyMeasurable)
  · intro p
    apply ae_of_all
    intro q
    change ‖if q=(Sum.inl (∞ : OnePoint ℝ≥0) : Frequency) then 0 else f p q‖ ≤ 1
    rcases q with s|b
    · induction s using OnePoint.rec with
      | infty => simp
      | coe t =>
        simp only [Sum.inl.injEq,OnePoint.coe_ne_infty,if_false,Real.norm_eq_abs]
        exact hb (dist p.1 p.2*(t:ℝ))
    · change ‖if (Sum.inr b : Frequency)=Sum.inl (∞:OnePoint ℝ≥0) then 0 else (1:ℝ)‖≤1
      simp
  · exact integrable_const _
  · apply ae_of_all
    intro q
    change Continuous (fun p : E×E => if q=(Sum.inl (∞ : OnePoint ℝ≥0) : Frequency) then 0 else f p q)
    rcases q with s|b
    · induction s using OnePoint.rec with
      | infty => simpa using (continuous_const : Continuous (fun _ : E×E => (0:ℝ)))
      | coe t =>
        change Continuous (fun p : E×E => if Sum.inl (↑t : OnePoint ℝ≥0) = (Sum.inl (∞ : OnePoint ℝ≥0) : Frequency) then 0 else Ω (dist p.1 p.2*(t:ℝ)))
        simp only [Sum.inl.injEq,OnePoint.coe_ne_infty,if_false]
        exact hc.comp (continuous_dist.mul continuous_const)
    · simpa [f,omegaAt] using (continuous_const : Continuous (fun _ : E×E => (1:ℝ)))

theorem integral_omega_split {d : ℕ} (Ω : ℝ → ℝ) (hc : Continuous Ω) (ho : Ω 0=1) (hf : Tendsto Ω atTop (𝓝 0))
    (μ : Measure Frequency) [IsFiniteMeasure μ] (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ s, omegaAt Ω hc ho hf (dist x y) dist_nonneg s ∂μ) =
    (∫ s, if s=(Sum.inl (∞ : OnePoint ℝ≥0) : Frequency) then 0
      else omegaAt Ω hc ho hf (dist x y) dist_nonneg s ∂μ) +
    (if x=y then μ.real {Sum.inl (∞ : OnePoint ℝ≥0)} else 0) := by
  let e : Frequency := Sum.inl (∞ : OnePoint ℝ≥0)
  let f := omegaAt Ω hc ho hf (dist x y) dist_nonneg
  have mf : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : f e = if x=y then 1 else 0 := by
    change (if dist x y=0 then (1:ℝ) else 0) = _
    simp only [dist_eq_zero]
  have H := integral_add_compl (μ:=μ) (s:={e}) (measurableSet_singleton e) mf
  have hi : (∫ s in ({e}:Set Frequency)ᶜ, f s ∂μ) =
      ∫ s, if s=e then 0 else f s ∂μ := by
    rw [← integral_indicator (measurableSet_singleton e).compl]
    simp [Set.indicator_apply]
  change (∫ s, f s ∂μ) = (∫ s, if s=e then 0 else f s ∂μ) + (if x=y then μ.real {e} else 0)
  rw [← H,hi,integral_singleton,he]
  by_cases h : x=y <;> simp [h,smul_eq_mul,e,add_comm]

end DaviesCert

open Set Filter MeasureTheory Finset WithLp
open scoped Topology OnePoint NNReal Classical
namespace DaviesCert

/-- A finite set of labelled rational points can be tested against every matrix copositive
on the nonnegative orthant. Labels with the same first entry are grouped. -/
private theorem labelled_test {d N : ℕ} {I : Type*} [Fintype I] [Nonempty (I×Fin N)]
    (Z : I → I → ℝ) (hZ : ∀ f : I → ℝ, (∀ i, 0 ≤ f i) → 0 ≤ ∑ i,∑ j,Z i j*f i*f j)
    (y : I×Fin N → Fin d → ℚ) (inj : Function.Injective y)
    (Ω : ℝ → ℝ) (hc : Continuous Ω) (ho : Ω 0=1) (hf : Tendsto Ω atTop (𝓝 0))
    (μ : Measure Frequency) [IsFiniteMeasure μ]
    (ht : ∀ T : Test d, 0 ≤ ∫ s, testMoment Ω hc ho hf T s ∂μ) :
    0 ≤ ∑ a : I×Fin N, ∑ b : I×Fin N, Z a.1 b.1 *
      ∫ s, omegaAt Ω hc ho hf (ratDist (y a) (y b)) (Real.sqrt_nonneg _) s ∂μ := by
  let emb : (I×Fin N) ↪ (Fin d → ℚ) := ⟨y,inj⟩
  let U := univ.map emb
  let W (u v : Fin d → ℚ) := Z (Function.invFun y u).1 (Function.invFun y v).1
  have inv (a : I×Fin N) : Function.invFun y (y a) = a := (Function.leftInverse_invFun inj) a
  have htW (g : (Fin d → ℚ) → ℝ) (hg : ∀ u ∈ U,0 ≤ g u) :
      0 ≤ ∑ u ∈ U,∑ v ∈ U,W u v*g u*g v := by
    let f (i : I) := ∑ k : Fin N,g (y (i,k))
    have pos := hZ f (fun i => sum_nonneg (fun k _ => hg _ (mem_map.mpr ⟨(i,k),mem_univ _,rfl⟩)))
    simp only [U,sum_map,W,emb,Function.Embedding.coeFn_mk,inv,Fintype.sum_prod_type]
    convert pos using 1
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp only [f,sum_mul,mul_sum]
    exact sum_comm
  have sub (S : Finset (Fin d → ℚ)) (sU : S ⊆ U) : 0 ≤ ∑ u ∈ S,∑ v ∈ S,W u v := by
    have h := htW (fun u => if u ∈ S then 1 else 0) (fun _ _ => by split <;> norm_num)
    simpa [mul_ite,Finset.sum_ite_irrel,Finset.inter_eq_right.mpr sU] using h
  have pos := ht ⟨U,W,sub⟩
  let f (u v : Fin d → ℚ) := omegaAt Ω hc ho hf (ratDist u v) (Real.sqrt_nonneg _)
  have li (u v) : Integrable (fun s => W u v * f u v s) μ :=
    ((f u v).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  change 0 ≤ ∫ s, (∑ u ∈ U,∑ v ∈ U,W u v • f u v : C(Frequency,ℝ)) s ∂μ at pos
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul] at pos
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => li u v))] at pos
  simp_rw [integral_finsetSum U (fun v _ => li _ v),integral_const_mul] at pos
  simpa only [U,sum_map,emb,Function.Embedding.coeFn_mk,W,inv,f] using pos


/-- Finite copositive tests on rational configurations imply all real-point copositive
tests on the continuous physical kernel, after the atom at infinite frequency is removed. -/
theorem physical_kernel_copositive {d : ℕ} (hd : 0 < d)
    (Ω : ℝ → ℝ) (hc : Continuous Ω) (ho : Ω 0=1) (hb : ∀ t, |Ω t| ≤ 1)
    (hf : Tendsto Ω atTop (𝓝 0)) (μ : Measure Frequency) [IsFiniteMeasure μ]
    (ht : ∀ T : Test d, 0 ≤ ∫ s, testMoment Ω hc ho hf T s ∂μ)
    {I : Type*} [Fintype I] (x : I → EuclideanSpace ℝ (Fin d)) (Z : I → I → ℝ)
    (hZ : ∀ f : I → ℝ, (∀ i,0 ≤ f i) → 0 ≤ ∑ i,∑ j,Z i j*f i*f j) :
    0 ≤ ∑ i,∑ j,Z i j * ∫ s, if s=(Sum.inl (∞ : OnePoint ℝ≥0) : Frequency) then 0
      else omegaAt Ω hc ho hf (dist (x i) (x j)) dist_nonneg s ∂μ := by
  let e : Frequency := Sum.inl (∞ : OnePoint ℝ≥0)
  let K (u v : EuclideanSpace ℝ (Fin d)) := ∫ s, if s=e then 0
    else omegaAt Ω hc ho hf (dist u v) dist_nonneg s ∂μ
  apply remove_diagonal_noise hd K (physical_kernel_continuous Ω hc ho hb hf μ) (μ.real {e}) x Z
  intro N y yi
  cases isEmpty_or_nonempty (I×Fin N) with
  | inl he => simp
  | inr he =>
    have H := labelled_test Z hZ y yi Ω hc ho hf μ ht
    let g (v : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) := toLp 2 (fun j => (v j:ℝ))
    have gd (u v : Fin d → ℚ) : dist (g u) (g v) = ratDist u v := by
      rw [dist_comm,dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (g v-g u)),EuclideanSpace.real_norm_sq_eq]
      rfl
    have gi : Function.Injective g := by
      intro u v h
      funext i
      apply Rat.cast_injective (α:=ℝ)
      exact congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) h
    have term (a b : I×Fin N) :
        (∫ s, omegaAt Ω hc ho hf (ratDist (y a) (y b)) (Real.sqrt_nonneg _) s ∂μ) =
        K (g (y a)) (g (y b)) + (if a=b then μ.real {e} else 0) := by
      have h := integral_omega_split Ω hc ho hf μ (g (y a)) (g (y b))
      change _ = K _ _ + _ at h
      simpa only [gd,gi.eq_iff,yi.eq_iff] using h
    simp_rw [term,mul_add,Finset.sum_add_distrib] at H
    simpa [mul_ite,←Finset.sum_mul,mul_comm (μ.real {e})] using H

end DaviesCert
end

section
open MeasureTheory Finset
namespace DaviesCert

/-- Compact completely positive kernels on the flat torus can be rounded to
independent sets with measure arbitrarily close to their mean. -/
def CompactRecovery (d : ℕ) : Prop :=
  ∀ (b : ℝ), (∀ (L : ℝ), 2 < L → ∀ K : Set (Torus d), IsCompact K →
    (∀ k ∈ K, ∀ l ∈ K, ∀ x : Fin d → ℝ, (∑ i,(x i)^2)=1 → k+torusShift L x≠l) →
    volume.real K ≤ b) → TorusKernelBound d b

theorem main_from_recovery (compact : ∀ d : ℕ, 5 ≤ d → CompactRecovery d) :
    OMA.R_Erdos704_erdos_704_variants_davies_lower_R1.H2 := by
  intro d hd
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  dsimp only
  intro P B hP hB hPB ε he
  change IntCertificate d (omegaD d) (B/(1+B)+ε)
  have h3 : 3 ≤ d := by omega
  obtain ⟨hc,hb,hf⟩ := omega_analytic_data h3
  have ho := omega_zero h3
  apply int_of_rat
  apply rat_of_spectral_primal _ hc ho hf _ _ he
  intro μ hμ hu hT
  let : IsFiniteMeasure μ := hμ
  have tor : TorusKernelBound d (B/(1+B)) := compact d hd _ (fun L _ K hK havo =>
    periodic_compact_bound h3 L B P hB hP hPB K hK havo)
  apply mark_le_of_torus_bound (d:=d) _ hc ho hf hb _ (by positivity) tor μ hu
  intro k x Z hZ
  simpa only [physical,abs_of_nonneg dist_nonneg] using
    physical_kernel_copositive (by omega : 0 < d) _ hc ho hb hf μ hT x Z hZ
end DaviesCert
end

end

section
open Function Set Finset
open scoped Topology
namespace DaviesCP

/-- Approximate a finite completely positive matrix by an explicit positive
sum of rank-one, entrywise nonnegative matrices, using finite-dimensional duality. -/
theorem approximate_CP {I : Type*} [Fintype I] (K : I → I → ℝ)
    (hK : ∀ Z : I → I → ℝ, (∀ v : I → ℝ, (∀ i,0 ≤ v i) →
        0 ≤ ∑ i,∑ j,Z i j*v i*v j) → 0 ≤ ∑ i,∑ j,Z i j*K i j)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (v : Fin n → I → ℝ), (∀ j,0 ≤ c j) ∧
      (∀ j i, 0 ≤ v j i) ∧ ∀ i j, |K i j - ∑ k,c k*v k i*v k j| < ε := by
  classical
  let V := {v : I → ℝ // ∀ i,0 ≤ v i}
  let rank (v : V) : I × I → ℝ := fun z => v.val z.1*v.val z.2
  let A := Finsupp.linearCombination ℝ rank
  let C : Set (I × I → ℝ) := {M | ∃ c : V →₀ ℝ, (∀ j,0 ≤ c j) ∧ M=A c}
  have cz : 0 ∈ C := ⟨0,fun _ => le_rfl,by simp⟩
  have co : Convex ℝ C := by
    rintro _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ r t hr ht _
    refine ⟨r • c+t • d,fun j => add_nonneg (mul_nonneg hr (hc j)) (mul_nonneg ht (hd j)),?_⟩
    simp
  have scal {M} (hM : M ∈ C) {a : ℝ} (ha : 0 ≤ a) : a • M ∈ C := by
    obtain ⟨c,hc,rfl⟩ := hM
    exact ⟨a • c,fun j => mul_nonneg ha (hc j),by simp⟩
  have hh : (fun z : I × I => K z.1 z.2) ∈ closure C := by
    by_contra hn
    obtain ⟨Λ,z,hz,hK'⟩ := geometric_hahn_banach_point_closed co.closure isClosed_closure hn
    have h0 := hz
    have h0' := hK' _ (subset_closure cz)
    rw [map_zero] at h0'
    have pos (M) (hM : M ∈ C) : 0 ≤ Λ M := by
      by_contra! hneg
      have h := hK' _ (subset_closure (scal hM ((div_nonneg_iff.mpr (Or.inr ⟨h0'.le,hneg.le⟩)))))
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hneg.ne] at h
      exact (lt_irrefl _ h)
    let B (i j : I) := Λ (Pi.single (i,j) (1:ℝ))
    have repr (M : I×I → ℝ) : Λ M = ∑ i,∑ j,B i j*M (i,j) := by
      calc
        _ = Λ (∑ z : I × I, M z • Pi.single z (1:ℝ)) := by
          congr 1
          ext u
          simp [Finset.sum_apply,Pi.single_apply]
        _ = _ := by simp [map_sum,map_smul,Fintype.sum_prod_type,B,mul_comm]
    have cop (v : I → ℝ) (hv : ∀ i,0 ≤ v i) : 0 ≤ ∑ i, ∑ j,B i j*v i*v j := by
      let w : V := ⟨v,hv⟩
      have m : rank w ∈ C := ⟨Finsupp.single w 1,by intro j; by_cases e:w=j <;> simp [e],by simp [A]⟩
      simpa only [repr,rank,w,mul_assoc] using pos _ m
    have hn := hK B cop
    rw [repr] at hz
    linarith
  obtain ⟨M,⟨c,hc,rfl⟩,hm⟩ := Metric.mem_closure_iff.mp hh ε he
  let E := Fintype.equivFin ↥c.support
  let v (j : Fin (Fintype.card ↥c.support)) := (E.symm j).val
  refine ⟨_,fun j => c (v j),fun j => (v j).val,fun j => hc _,fun j => (v j).property,?_⟩
  intro i j
  have e := (dist_le_pi_dist (fun z : I × I => K z.1 z.2) (A c) (i,j)).trans_lt hm
  rw [Real.dist_eq] at e
  have value : (∑ j', c (v j')*(v j').val i*(v j').val j) = A c (i,j) := by
    rw [show A c (i,j) = ∑ w ∈ c.support,c w*w.val i*w.val j by
      simp [A,rank,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,mul_assoc]]
    rw [← Finset.sum_attach c.support]
    exact E.symm.sum_comp (fun w : ↥c.support => c w.val*w.val.val i*w.val.val j)
  rw [value]
  exact e

end DaviesCP

open Finset Set
open scoped Topology
namespace DaviesCP

theorem net_partition {X : Type*} [MetricSpace X] [CompactSpace X] (δ : ℝ) (hd : 0 < δ) :
    ∃ (n : ℕ) (p : Fin n → X) (w : Fin n → C(X,ℝ)), (∀ i x,0 ≤ w i x) ∧
      (∀ x,∑ i,w i x=1) ∧ ∀ i x, w i x≠0 → dist (p i) x < δ := by
  classical
  obtain ⟨s,_,hs,cover⟩ := finite_cover_balls_of_compact (isCompact_univ (X:=X)) hd
  let : Fintype s := hs.fintype
  let E := Fintype.equivFin s
  let p (i : Fin (Fintype.card s)) := (E.symm i).val
  let a (i : Fin (Fintype.card s)) (x : X) := max 0 (δ-dist (p i) x)
  let t (x : X) := ∑ i,a i x
  have ac i : Continuous (a i) := by unfold a; fun_prop
  have tc : Continuous t := continuous_finsetSum _ (fun i _ => ac i)
  have pos x : 0<t x := by
    obtain ⟨y,hy,hy'⟩ : ∃ y ∈ s, x ∈ Metric.ball y δ := by simpa using cover (mem_univ x)
    have h : 0 < a (E ⟨y,hy⟩) x := by
      simpa [a,p,sub_pos,dist_comm] using hy'
    exact sum_pos' (fun i _ => le_max_left _ _) ⟨_,Finset.mem_univ _,h⟩
  let w (i : Fin (Fintype.card s)) : C(X,ℝ) := ⟨fun x => a i x/t x,(ac i).div tc (fun x => (pos x).ne')⟩
  refine ⟨_,p,w,fun i x => div_nonneg (le_max_left _ _) (pos x).le,?_,?_⟩
  · intro x
    change (∑ i,a i x/t x)=1
    rw [← sum_div,show (∑ i,a i x) = t x from rfl,div_self (pos x).ne']
  · intro i x h
    by_contra! hh
    exact h (by change a i x/t x=0; simp [a,max_eq_left (sub_nonpos.mpr hh)])

theorem continuous_cp_approx {X : Type*} [MetricSpace X] [CompactSpace X] (K : C(X×X,ℝ))
    (cop : ∀ n : ℕ,∀ p : Fin n → X, ∀ Z : Fin n → Fin n → ℝ,
      (∀ w : Fin n → ℝ, (∀ i,0 ≤ w i) → 0 ≤ ∑ i,∑ j,Z i j*w i*w j) →
      0 ≤ ∑ i,∑ j,Z i j*K (p i,p j)) (ε : ℝ) (he : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (f : Fin n → C(X,ℝ)),
      (∀ i,0 ≤ c i) ∧ (∀ i x,0 ≤ f i x) ∧
      ∀ x y, |K (x,y) - ∑ k,c k*f k x*f k y| ≤ ε := by
  classical
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous K.continuous) (ε/2) (by positivity)
  obtain ⟨m,p,w,wp,ws,near⟩ := net_partition (X:=X) δ hd
  obtain ⟨n,c,v,cp,vp,approx⟩ := approximate_CP (fun i j => K (p i,p j)) (cop m p) (ε/2) (by positivity)
  let f (k : Fin n) : C(X,ℝ) := ∑ i, v k i • w i
  have fe (k : Fin n) (x : X) : f k x = ∑ i,v k i*w i x := by simp [f,ContinuousMap.sum_apply]
  refine ⟨n,c,f,cp,fun k x => by rw [fe]; exact sum_nonneg (fun i _ => mul_nonneg (vp k i) (wp i x)),?_⟩
  intro x y
  let A (i j : Fin m) := ∑ k,c k*v k i*v k j
  have W : (∑ s : Fin m×Fin m, w s.1 x*w s.2 y)=1 := by
    simp [Fintype.sum_prod_type,← mul_sum,ws]
  have err (s : Fin m×Fin m) : w s.1 x*w s.2 y*|K (x,y)-A s.1 s.2| ≤ w s.1 x*w s.2 y*ε := by
    by_cases hx : w s.1 x=0
    · simp [hx]
    by_cases hy : w s.2 y=0
    · simp [hy]
    have h : dist (p s.1,p s.2) (x,y) < δ := max_lt (near _ _ hx) (near _ _ hy)
    have hdif := hu h
    rw [Real.dist_eq,abs_sub_comm] at hdif
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wp _ _) (wp _ _))
    apply (abs_sub_le _ (K (p s.1,p s.2)) _).trans
    have hh : |K (p s.1,p s.2)-A s.1 s.2| < ε/2 := approx s.1 s.2
    linarith
  have repr : (∑ k,c k*f k x*f k y) = ∑ s : Fin m×Fin m, w s.1 x*w s.2 y*A s.1 s.2 := by
    calc
      _ = ∑ k,∑ s : Fin m×Fin m, w s.1 x*w s.2 y*(c k*v k s.1*v k s.2) := by
        simp only [Fintype.sum_prod_type,fe,Finset.mul_sum,Finset.sum_mul]
        apply sum_congr rfl; intro k _
        rw [Finset.sum_comm]
        apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro j _; ring
      _ = _ := by rw [Finset.sum_comm]; simp only [A,Finset.mul_sum]
  rw [repr]
  calc
    _ = |∑ s : Fin m×Fin m,w s.1 x*w s.2 y*(K (x,y)-A s.1 s.2)| := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,W,one_mul]
    _ ≤ ∑ s : Fin m×Fin m, |w s.1 x*w s.2 y*(K (x,y)-A s.1 s.2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Fin m×Fin m,w s.1 x*w s.2 y*ε := sum_le_sum fun s _ => by
      rw [abs_mul,abs_of_nonneg (mul_nonneg (wp _ _) (wp _ _))]; exact err s
    _ = ε := by rw [← sum_mul,W,one_mul]

end DaviesCP


open Finset MeasureTheory
namespace DaviesCP

theorem prob_cp_approx {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (K : C(X×X,ℝ))
    (trace : (∫ x,K (x,x) ∂μ)=1)
    (cop : ∀ n : ℕ,∀ p : Fin n → X, ∀ Z : Fin n → Fin n → ℝ,
      (∀ w : Fin n → ℝ, (∀ i,0 ≤ w i) → 0 ≤ ∑ i,∑ j,Z i j*w i*w j) →
      0 ≤ ∑ i,∑ j,Z i j*K (p i,p j)) (ε : ℝ) (he : 0 < ε) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (f : Fin n → C(X,ℝ)),
      (∀ i,0 ≤ w i) ∧ (∑ i,w i)=1 ∧ (∀ i x,0 ≤ f i x) ∧
      (∀ i,(∫ x,(f i x)^2 ∂μ) ≤ 1) ∧
      ∀ x y, |K (x,y) - ∑ i,w i*f i x*f i y| ≤ ε := by
  classical
  let η := min (1/4:ℝ) (ε/(8*(‖K‖+1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have qη : η ≤ 1/4 := min_le_left _ _
  have Kη : η*(8*(‖K‖+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨n,c,g,cp,gp,approx⟩ := continuous_cp_approx K cop η hη
  let S (x y : X) := ∑ i,c i*g i x*g i y
  let q (i : Fin n) := ∫ x,(g i x)^2 ∂μ
  have qpos i : 0 ≤ q i := integral_nonneg (fun x => sq_nonneg _)
  have cc : 0 ≤ ∑ i,c i := sum_nonneg fun i _ => cp i
  let e := η/(1+∑ i,c i)
  have ep : 0 < e := div_pos hη (by linarith)
  have small : e*(∑ i,c i) ≤ η := by
    have h : e*(1+∑ i,c i)=η := div_mul_cancel₀ _ (by linarith)
    linarith
  let m := ∑ i,c i*(q i+e)
  have traceS : (∫ x,S x x ∂μ) = ∑ i,c i*q i := by
    simp only [S,mul_assoc,← sq]
    rw [integral_finsetSum]
    · simp only [q,integral_const_mul]
    · intro i _
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      fun_prop
  have tr : |1-∑ i,c i*q i| ≤ η := by
    rw [← trace,← traceS,← integral_sub]
    · apply abs_integral_le_integral_abs.trans
      simpa using integral_mono_of_nonneg (μ:=μ) (ae_of_all μ fun x => abs_nonneg (K (x,x)-S x x)) (integrable_const η)
        (ae_of_all _ fun x => approx x x)
    · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      fun_prop
    · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      unfold S; fun_prop
  have meq : m = (∑ i,c i*q i)+e*(∑ i,c i) := by simp [m,mul_add,sum_add_distrib,mul_comm e, sum_mul]
  have ml : 1/2 ≤ m := by
    have h := le_of_abs_le tr
    have h' := mul_nonneg ep.le cc
    linarith
  have mp : 0 < m := by linarith
  have ma : |m-1| ≤ 2*η := by
    rw [abs_le] at tr ⊢
    constructor <;> nlinarith [mul_nonneg ep.le cc]
  let t (i : Fin n) := Real.sqrt (q i+e)
  have tp i : 0 < t i := Real.sqrt_pos.mpr (by linarith [qpos i])
  have ts i : t i^2=q i+e := Real.sq_sqrt (by linarith [qpos i])
  let f (i : Fin n) : C(X,ℝ) := (t i)⁻¹ • g i
  let w (i : Fin n) := c i*(q i+e)/m
  refine ⟨n,w,f,fun i => div_nonneg (mul_nonneg (cp i) (by linarith [qpos i])) mp.le,
    by change (∑ i,c i*(q i+e)/m)=1; rw [← sum_div,show (∑ i,c i*(q i+e))=m from rfl,div_self mp.ne'],
    fun i x => mul_nonneg (inv_nonneg.mpr (tp i).le) (gp i x),?_,?_⟩
  · intro i
    change (∫ x,((t i)⁻¹*g i x)^2 ∂μ) ≤ 1
    simp_rw [mul_pow]
    rw [integral_const_mul,inv_pow,ts,← div_eq_inv_mul]
    exact (div_le_one (by linarith [qpos i])).mpr (by change q i ≤ q i+e; linarith)
  · intro x y
    have ev : (∑ i,w i*f i x*f i y) = S x y/m := by
      rw [show S x y/m = ∑ i,(c i*g i x*g i y)/m from (sum_div univ (fun i => c i*g i x*g i y) m)]
      apply sum_congr rfl; intro i _
      change c i*(q i+e)/m*((t i)⁻¹*g i x)*((t i)⁻¹*g i y) = _
      rw [← ts]
      field_simp [(tp i).ne',mp.ne']
    rw [ev,sub_div' mp.ne',abs_div,abs_of_pos mp]
    apply (div_le_iff₀ mp).mpr
    have ident : K (x,y)*m-S x y=(m-1)*K (x,y)+(K (x,y)-S x y) := by ring
    rw [ident]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hK : |K (x,y)| ≤ ‖K‖ := K.norm_coe_le_norm _
    have h := mul_le_mul ma hK (abs_nonneg _) (by positivity)
    have ea := approx x y
    change |K (x,y)-S x y| ≤ η at ea
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr ml),mul_nonneg (norm_nonneg K) hη.le]

end DaviesCP


open MeasureTheory Finset
open scoped Topology
namespace DaviesCP

theorem integrate_blend {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (ν : Measure (X×X)) [IsProbabilityMeasure ν] (K : C(X×X, ℝ)) {n : ℕ}
    (c : Fin n → ℝ) (f : Fin n → C(X,ℝ)) (ε : ℝ)
    (h : ∀ x y,|K (x,y)-∑ j,c j*f j x*f j y|≤ε) :
    |(∫ z,K z ∂ν)-∑ j,c j*∫ z,f j z.1*f j z.2 ∂ν|≤ ε := by
  let G (j : Fin n) (z : X×X) := c j*(f j z.1*f j z.2)
  have gi j : Integrable (G j) ν :=
    (show Continuous (G j) by unfold G; fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have gI : ∀ j, (∫ z,G j z ∂ν)=c j*∫ z,f j z.1*f j z.2 ∂ν := fun _ => integral_const_mul _ _
  simp_rw [← gI]
  rw [← integral_finsetSum _ (fun j _ => gi j),← integral_sub
    (K.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_finsetSum _ (fun j _ => gi j))]
  apply abs_integral_le_integral_abs.trans
  simpa using integral_mono_of_nonneg (μ:=ν) (ae_of_all ν fun z => abs_nonneg (K z-∑ j,G j z))
    (integrable_const ε) (ae_of_all ν (fun z => by simpa [G,mul_assoc] using h z.1 z.2))

theorem continuous_kernel_mixtures {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure (X×X)) [IsProbabilityMeasure ν]
    (K : C(X×X,ℝ)) (trace : (∫ x,K (x,x) ∂μ)=1) (edge : ∀ᵐ z ∂ν,K z=0)
    (cop : ∀ n : ℕ,∀ p : Fin n → X, ∀ Z : Fin n → Fin n → ℝ,
      (∀ w : Fin n → ℝ, (∀ i,0 ≤ w i) → 0 ≤ ∑ i,∑ j,Z i j*w i*w j) →
      0 ≤ ∑ i,∑ j,Z i j*K (p i,p j)) (ε : ℝ) (he : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (f : Fin n → C(X,ℝ)),
      (∀ i,0 ≤ c i) ∧ (∑ i,c i)=1 ∧ (∀ i x,0 ≤ f i x) ∧ (∀ i,(∫ x,(f i x)^2 ∂μ) ≤ 1) ∧
      (∫ z,K z ∂μ.prod μ)-ε ≤ ∑ i,c i*(∫ x,f i x ∂μ)^2 ∧
      ∑ i,c i*(∫ z,f i z.1*f i z.2 ∂ν) ≤ ε := by
  obtain ⟨n,c,f,cp,cs,fp,fq,uniform⟩ := prob_cp_approx μ K trace cop ε he
  have h0 := integrate_blend (μ.prod μ) K c f ε uniform
  have hE := integrate_blend ν K c f ε uniform
  simp_rw [integral_prod_mul,← sq] at h0
  rw [integral_eq_zero_of_ae edge,zero_sub,abs_neg] at hE
  exact ⟨n,c,f,cp,cs,fp,fq,by linarith [le_of_abs_le h0],le_of_abs_le hE⟩

end DaviesCP

end

section
open MeasureTheory Set WithLp
namespace DaviesCert
theorem edge_joining {d : ℕ} (L : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, ‖x‖=1) (K : C(Torus d×Torus d,ℝ))
    (edge : ∀ z : Torus d, ∀ v : Fin d → ℝ,(∑ i,(v i)^2)=1 → K (z,z+torusShift L v)=0) :
    ∃ ν : Measure (Torus d×Torus d), IsProbabilityMeasure ν ∧
      (∀ᵐ z ∂ν,K z=0) ∧ ∀ f : C(Torus d,ℝ),
      (∫ z,f z.1*f z.2 ∂ν) = ∫ x,∫ z,f z*f (z+torusShift L x.ofLp) ∂volume ∂μ := by
  let T := Torus d
  let E := EuclideanSpace ℝ (Fin d)
  let shift (x : E) := torusShift L x.ofLp
  have sc : Continuous shift := by
    apply continuous_pi; intro i
    exact (AddCircle.continuous_mk' (1:ℝ)).comp (((continuous_apply i : Continuous (fun x : Fin d → ℝ => x i)).comp
      (PiLp.continuous_ofLp 2 _)).div_const L)
  let D (p : E×T) := (p.2,p.2+shift p.1)
  have dc : Continuous D := continuous_snd.prodMk (continuous_snd.add (sc.comp continuous_fst))
  let torusMeasure : Measure T := volume
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simpa using (inferInstance : IsProbabilityMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle))
  let : IsProbabilityMeasure torusMeasure := inferInstanceAs (IsProbabilityMeasure (volume : Measure (Fin d → UnitAddCircle)))
  let ν := (μ.prod torusMeasure).map D
  refine ⟨ν,Measure.isProbabilityMeasure_map dc.aemeasurable,?_,?_⟩
  · apply (ae_map_iff dc.aemeasurable (measurableSet_eq_fun K.continuous.measurable measurable_const)).mpr
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (K.continuous.comp dc).measurable measurable_const)).mpr
    filter_upwards [hs] with x hx
    apply ae_of_all
    intro z
    apply edge z x.ofLp
    rw [← EuclideanSpace.real_norm_sq_eq,hx]; norm_num
  · intro f
    have cf : Continuous (fun z : T×T => f z.1*f z.2) :=
      (f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)
    rw [integral_map dc.aemeasurable cf.aestronglyMeasurable]
    apply integral_prod
    refine (integrable_const (‖f‖*‖f‖)).mono' ((cf.comp dc).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (f.norm_coe_le_norm _) (f.norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)

end DaviesCert
end

section
section

/- The weakly compact positive unit ball of real L², realized by Riesz representation
inside the weak-star dual, with explicit continuous mass observable. -/
open Set Metric MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace DaviesPeriodic

abbrev L2R {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ

noncomputable def positiveBall {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] : Set (WeakDual ℝ (L2R μ)) :=
  (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ (L2R μ)) 1) ∩
    {u | ∀ (s : Set X) (hs : MeasurableSet s), 0 ≤ u (indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℝ))}

theorem positiveBall_compact {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    IsCompact (positiveBall μ) := by
  apply (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (L2R μ)) 1).inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun hs => isClosed_le continuous_const (WeakDual.eval_continuous _)

noncomputable def ballFunction {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (b : positiveBall μ) : L2R μ := (InnerProductSpace.toDual ℝ (L2R μ)).symm b.val.toStrongDual

theorem ballFunction_norm {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (b : positiveBall μ) : ‖ballFunction b‖ ≤ 1 := by
  rw [ballFunction, LinearIsometryEquiv.norm_map]
  simpa only [mem_preimage,mem_closedBall,dist_zero_right] using b.property.1

theorem ballFunction_eval {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (b : positiveBall μ) (g : L2R μ) : inner ℝ (ballFunction b) g = b.val g :=
  InnerProductSpace.toDual_symm_apply

theorem ballFunction_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (b : positiveBall μ) : ∀ᵐ x ∂μ, 0 ≤ ballFunction b x := by
  apply ae_nonneg_of_forall_setIntegral_nonneg ((Lp.memLp (ballFunction b)).integrable (by norm_num))
  intro s hs _
  rw [← L2.inner_indicatorConstLp_one hs (measure_ne_top μ s),real_inner_comm,ballFunction_eval]
  exact b.property.2 s hs

theorem ballFunction_inner_continuous {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : L2R μ) : Continuous (fun b : positiveBall μ => inner ℝ (ballFunction b) g) := by
  simp_rw [ballFunction_eval]
  exact (WeakDual.eval_continuous g).comp (continuous_subtype_val : Continuous ((↑) : positiveBall μ → WeakDual ℝ (L2R μ)))

theorem ballFunction_mean_continuous {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    Continuous (fun b : positiveBall μ => ∫ x, ballFunction b x ∂μ) := by
  have h := ballFunction_inner_continuous μ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1:ℝ))
  apply h.congr
  intro b
  rw [real_inner_comm,L2.inner_indicatorConstLp_one,setIntegral_univ]

noncomputable def ofPositiveFunction {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (f : L2R μ) (hn : ‖f‖ ≤ 1) (hp : ∀ᵐ x ∂μ, 0 ≤ f x) : positiveBall μ := by
  refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (L2R μ) f),?_,?_⟩
  · change dist ((InnerProductSpace.toDual ℝ (L2R μ)) f) 0 ≤ 1
    simpa only [dist_zero_right,LinearIsometryEquiv.norm_map] using hn
  · intro s hs
    change 0 ≤ inner ℝ f (indicatorConstLp 2 hs (measure_ne_top μ s) 1)
    rw [real_inner_comm,L2.inner_indicatorConstLp_one]
    exact integral_nonneg_of_ae (ae_restrict_of_ae hp)

theorem ballFunction_ofPositiveFunction {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (f : L2R μ) (hn : ‖f‖ ≤ 1) (hp : ∀ᵐ x ∂μ, 0 ≤ f x) : ballFunction (ofPositiveFunction f hn hp)=f :=
  (InnerProductSpace.toDual ℝ (L2R μ)).symm_apply_apply f

end DaviesPeriodic
end

section

/- On a compact space a limit of probability mixtures with vanishing nonnegative cost
contains a point of cost zero that retains the limiting reward. -/
open Set Finset
open scoped Topology
namespace DaviesPeriodic

theorem compact_select {B : Type*} [TopologicalSpace B] [CompactSpace B]
    (h Q : B → ℝ) (hh : Continuous h) (hQ : Continuous Q) (hpos : ∀ x, 0 ≤ Q x) (m : ℝ)
    (approx : ∀ η : ℝ, 0 < η → ∃ (k : ℕ) (x : Fin k → B) (c : Fin k → ℝ),
      (∀ i, 0 ≤ c i) ∧ (∑ i,c i)=1 ∧ m-η ≤ ∑ i,c i*h (x i) ∧ ∑ i,c i*Q (x i) ≤ η) :
    ∃ x, Q x=0 ∧ m ≤ h x := by
  classical
  have hb : Nonempty B := by
    obtain ⟨k,x,c,_,hs,_,_⟩ := approx 1 zero_lt_one
    cases k with
    | zero => simp at hs
    | succ k => exact ⟨x 0⟩
  let N (n : ℕ) := {x : B | m+(n:ℝ)*Q x ≤ h x}
  have hclosed (n : ℕ) : IsClosed (N n) := isClosed_le (continuous_const.add (continuous_const.mul hQ)) hh
  have hne (n : ℕ) : (N n).Nonempty := by
    let g := fun b => h b-(n:ℝ)*Q b
    obtain ⟨b,_,hmax⟩ := isCompact_univ.exists_isMaxOn (s:=(@univ B)) univ_nonempty
      (f:=g) (hh.sub (continuous_const.mul hQ)).continuousOn
    refine ⟨b,?_⟩
    change m+(n:ℝ)*Q b ≤ h b
    by_contra! hlt
    have hgap : 0 < m-g b := by dsimp [g]; linarith
    let η := (m-g b)/(2*((n:ℝ)+1))
    have he : 0 < η := div_pos hgap (by positivity)
    obtain ⟨k,x,c,hc,hs,hm,hq⟩ := approx η he
    have hsum : (∑ i,c i*h (x i))-(n:ℝ)*(∑ i,c i*Q (x i)) ≤ g b := by
      calc
        _ = ∑ i,c i*g (x i) := by simp [g,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_left_comm]
        _ ≤ ∑ i,c i*g b := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmax (mem_univ (x i))) (hc i)
        _ = g b := by rw [← Finset.sum_mul,hs,one_mul]
    have eq : η*(2*((n:ℝ)+1))=m-g b := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n)]
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed N
    (fun i x hx => by
      change m+(i:ℝ)*Q x ≤ h x
      change m+((i+1:ℕ):ℝ)*Q x ≤ h x at hx
      push_cast at hx
      nlinarith [hpos x]) hne (hclosed 0).isCompact hclosed
  have alln : ∀ n : ℕ, m+(n:ℝ)*Q x ≤ h x := fun n => (show x ∈ N n from (mem_iInter.mp hx) n)
  refine ⟨x,le_antisymm ?_ (hpos x),by simpa using alln 0⟩
  by_contra! hp
  obtain ⟨n,hn⟩ := exists_nat_gt ((h x-m)/Q x)
  have hn' := (div_lt_iff₀ hp).1 hn
  linarith [alln n]

end DaviesPeriodic
end

section

/- Density point extraction for the compact translation graph, the final step of
DeCorte--de Oliveira Filho--Vallentin, Lemma 5.6. -/
open Filter Set Metric MeasureTheory
open scoped Topology ENNReal
namespace DaviesPeriodic

noncomputable def densityCore {d : ℕ} (S : Set (Fin d → UnitAddCircle)) :=
  {x | Tendsto (fun r : ℝ => volume.real (S ∩ closedBall x r) / volume.real (closedBall x r))
    (𝓝[>] 0) (𝓝 1)}

theorem ae_densityCore {d : ℕ} (S : Set (Fin d → UnitAddCircle)) :
    ∀ᵐ x ∂volume.restrict S, x ∈ densityCore S := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume S 1] with x hx
  have h := hx (fun _ : ℝ => x) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_closedBall_self (by simpa using (show 0 ≤ r from le_of_lt hr)))
  have hr := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  simpa [densityCore,Measure.real,Function.comp_def,ENNReal.toReal_div] using hr

theorem no_core_neighbor {d : ℕ} (S : Set (Fin d → UnitAddCircle)) (hS : MeasurableSet S)
    (v : Fin d → UnitAddCircle) (hnull : volume (S ∩ (fun z => z+v) ⁻¹' S)=0)
    (x : Fin d → UnitAddCircle) (hx : x ∈ densityCore S) : x+v ∉ densityCore S := by
  intro hy
  let P := (fun z => z+v) ⁻¹' S
  have hP : MeasurableSet P := hS.preimage (measurable_id.add_const _)
  have hball (r : ℝ) : (fun z => z+v) ⁻¹' closedBall (x+v) r = closedBall x r := by
    ext z
    simp only [mem_preimage,mem_closedBall,dist_add_right]
  have htrans (r : ℝ) : volume.real (S ∩ closedBall (x+v) r) = volume.real (P ∩ closedBall x r) := by
    unfold Measure.real
    rw [← measure_preimage_add_right volume v (S ∩ closedBall (x+v) r),preimage_inter,hball]
  have hvol (r : ℝ) : volume.real (closedBall (x+v) r) = volume.real (closedBall x r) := by
    unfold Measure.real
    rw [← measure_preimage_add_right volume v (closedBall (x+v) r),hball]
  have hy' : Tendsto (fun r : ℝ => volume.real (P ∩ closedBall x r) / volume.real (closedBall x r))
      (𝓝[>] 0) (𝓝 1) := by
    change Tendsto (fun r : ℝ => volume.real (S ∩ closedBall (x+v) r) / volume.real (closedBall (x+v) r)) _ _ at hy
    simpa only [htrans,hvol] using hy
  change Tendsto (fun r : ℝ => volume.real (S ∩ closedBall x r) / volume.real (closedBall x r)) _ _ at hx
  have hh := hx.add hy'
  have hle : (1:ℝ)+1 ≤ 1 := by
    apply le_of_tendsto_of_tendsto' hh tendsto_const_nhds
    intro r
    change volume.real (S ∩ closedBall x r)/volume.real (closedBall x r)+
      volume.real (P ∩ closedBall x r)/volume.real (closedBall x r) ≤ 1
    rw [← add_div]
    apply div_le_one_of_le₀ _ measureReal_nonneg
    have hd : AEDisjoint volume (S ∩ closedBall x r) (P ∩ closedBall x r) :=
      by
        change volume ((S ∩ closedBall x r) ∩ (P ∩ closedBall x r))=0
        apply measure_mono_null (t:=S ∩ P) _ hnull
        exact fun z hz => ⟨hz.1.1,hz.2.1⟩
    rw [← measureReal_union₀ ((hP.inter isClosed_closedBall.measurableSet).nullMeasurableSet) hd]
    exact measureReal_mono (union_subset inter_subset_right inter_subset_right)
  linarith

theorem compact_independent_of_null_overlaps {d : ℕ} (S : Set (Fin d → UnitAddCircle))
    (hS : MeasurableSet S) (V : Set (Fin d → UnitAddCircle))
    (hnull : ∀ v ∈ V, volume (S ∩ (fun z => z+v) ⁻¹' S)=0)
    (r : ℝ≥0∞) (hr : r < volume S) :
    ∃ K ⊆ S, IsCompact K ∧ r < volume K ∧ ∀ x ∈ K, ∀ v ∈ V, x+v ∉ K := by
  have hbad : volume (S \ densityCore S)=0 := by
    have h := (ae_restrict_iff' hS).mp (ae_densityCore S)
    rw [ae_iff] at h
    convert h using 2
    ext x
    simp [Classical.not_imp]
  obtain ⟨B,hB,hBm,hB0⟩ := exists_measurable_superset_of_null hbad
  obtain ⟨K,hK,hKc,hKr⟩ := (hS.diff hBm).exists_lt_isCompact_of_ne_top
    (measure_ne_top _ _) (by rwa [measure_sdiff_null hB0] : r < volume (S\B))
  have hgood (x) (hx : x ∈ K) : x ∈ densityCore S := by
    by_contra h
    exact (hK hx).2 (hB ⟨(hK hx).1,h⟩)
  refine ⟨K,fun x hx => (hK hx).1,hKc,hKr,?_⟩
  exact fun x hx v hv h => no_core_neighbor S hS v (hnull v hv) x (hgood x hx) (hgood _ h)

end DaviesPeriodic
end

section

open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace DaviesPeriodic

theorem sq_mean_le_support {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : Lp ℝ 2 μ) (hf : ‖f‖ ≤ 1) :
    (∫ x, f x ∂μ)^2 ≤ μ.real (Function.support f) := by
  let S := Function.support f
  have hS : MeasurableSet S := (Lp.stronglyMeasurable f).measurableSet_support
  let u := indicatorConstLp 2 hS (measure_ne_top μ S) (1:ℝ)
  have h := real_inner_mul_inner_self_le u f
  have hi : inner ℝ u f = ∫ x, f x ∂μ := by
    rw [L2.inner_indicatorConstLp_one hS (measure_ne_top μ S) f]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => Function.notMem_support.mp hx)
  have hu : inner ℝ u u = μ.real S := by
    unfold u
    rw [L2.inner_indicatorConstLp_indicatorConstLp (𝕜:=ℝ)]
    simp
  rw [hi,hu,real_inner_self_eq_norm_sq] at h
  have h1 : ‖f‖^2 ≤ 1 := by nlinarith [sq_nonneg (1-‖f‖),mul_nonneg (by linarith : 0≤1-‖f‖) (by positivity : 0≤1+‖f‖)]
  simpa [pow_two] using h.trans (by simpa using mul_le_mul_of_nonneg_left h1 (measureReal_nonneg : 0 ≤ μ.real S))

theorem compact_of_correlation {d : ℕ} (f : Lp ℝ 2 (volume : Measure (Fin d → UnitAddCircle)))
    (hf : ‖f‖ ≤ 1) (hpos : ∀ᵐ x, 0 ≤ f x) (V : Set (Fin d → UnitAddCircle))
    (hzero : ∀ v ∈ V, (∫ x, f x * f (x+v))=0) (r : ℝ) (hr : 0 ≤ r)
    (hmean : r < (∫ x, f x)^2) :
    ∃ K : Set (Fin d → UnitAddCircle), IsCompact K ∧ r < volume.real K ∧
      ∀ x ∈ K, ∀ v ∈ V, x+v ∉ K := by
  let S := Function.support f
  have hS : MeasurableSet S := (Lp.stronglyMeasurable f).measurableSet_support
  have hn (v) (hv : v ∈ V) : volume (S ∩ (fun z => z+v) ⁻¹' S)=0 := by
    have hp := measurePreserving_add_right (volume : Measure (Fin d → UnitAddCircle)) v
    have him : Integrable (fun x => f x*f (x+v)) := (Lp.memLp f).integrable_mul ((Lp.memLp f).comp_measurePreserving hp)
    have hnn : ∀ᵐ x, 0 ≤ f x*f (x+v) := by
      filter_upwards [hpos,hp.quasiMeasurePreserving.ae hpos] with x h1 h2 using mul_nonneg h1 h2
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn him).mp (hzero v hv)
    have hz' : ∀ᵐ x, x ∉ (S ∩ (fun z => z+v) ⁻¹' S) := by
      filter_upwards [hz] with x hx
      rintro ⟨ha,hb⟩
      exact (mul_ne_zero ha hb) hx
    simpa only [ae_iff,not_not,ofPred_mem_eq] using hz'
  have hmass : ENNReal.ofReal r < volume S := (ENNReal.ofReal_lt_iff_lt_toReal hr (measure_ne_top _ _)).2
    (hmean.trans_le (sq_mean_le_support volume f hf))
  obtain ⟨K,_,hc,hv,hi⟩ := compact_independent_of_null_overlaps S hS V hn _ hmass
  exact ⟨K,hc,(ENNReal.ofReal_lt_iff_lt_toReal hr (measure_ne_top _ _)).1 hv,hi⟩

end DaviesPeriodic
end

section

open Set Finset MeasureTheory
open scoped ENNReal
namespace DaviesPeriodic

theorem compact_from_mixtures {d : ℕ} (V : Set (Fin d → UnitAddCircle))
    (Q : Lp ℝ 2 (volume : Measure (Fin d → UnitAddCircle)) → ℝ)
    (hc : Continuous (fun b : positiveBall (volume : Measure (Fin d → UnitAddCircle)) => Q (ballFunction b)))
    (hp : ∀ f, ‖f‖ ≤ 1 → (∀ᵐ x, 0 ≤ f x) → 0 ≤ Q f)
    (hz : ∀ f, ‖f‖ ≤ 1 → (∀ᵐ x, 0 ≤ f x) → Q f=0 → ∀ v ∈ V, (∫ x, f x*f (x+v))=0)
    (m : ℝ) (approx : ∀ η : ℝ, 0 < η → ∃ (k : ℕ) (f : Fin k → Lp ℝ 2 (volume : Measure (Fin d → UnitAddCircle)))
      (c : Fin k → ℝ), (∀ i, ‖f i‖ ≤ 1) ∧ (∀ i, ∀ᵐ x, 0 ≤ f i x) ∧ (∀ i, 0 ≤ c i) ∧
      (∑ i,c i)=1 ∧ m-η ≤ ∑ i,c i*(∫ x, f i x)^2 ∧ ∑ i,c i*Q (f i) ≤ η)
    (r : ℝ) (hr : 0 ≤ r) (hm : r < m) :
    ∃ K : Set (Fin d → UnitAddCircle), IsCompact K ∧ r < volume.real K ∧ ∀ x ∈ K, ∀ v ∈ V, x+v ∉ K := by
  let μ := (volume : Measure (Fin d → UnitAddCircle))
  let : CompactSpace (positiveBall μ) := isCompact_iff_compactSpace.mp (positiveBall_compact μ)
  obtain ⟨b,hb,hrw⟩ := compact_select (B:=positiveBall μ) (fun b => (∫ x,ballFunction b x ∂μ)^2)
    (fun b => Q (ballFunction b)) ((ballFunction_mean_continuous μ).pow 2) hc
    (fun b => hp _ (ballFunction_norm b) (ballFunction_nonneg b)) m (fun η he => by
      obtain ⟨k,f,c,hn,hnn,hc',hs,h1,h2⟩ := approx η he
      refine ⟨k,fun i => ofPositiveFunction (f i) (hn i) (hnn i),c,hc',hs,?_,?_⟩
      · simpa only [ballFunction_ofPositiveFunction] using h1
      · simpa only [ballFunction_ofPositiveFunction] using h2)
  exact compact_of_correlation (ballFunction b) (ballFunction_norm b) (ballFunction_nonneg b) V
    (hz _ (ballFunction_norm b) (ballFunction_nonneg b) hb) r hr (hm.trans_le hrw)

end DaviesPeriodic
end

section

/- Passage from well-defined finite mixtures of continuous functions to the weak L² ball.
The singular edge law is tested only against continuous representatives. -/
open Set Finset MeasureTheory
open scoped InnerProductSpace
namespace DaviesPeriodic

theorem compact_from_continuous_mixtures {d : ℕ} (V : Set (Fin d → UnitAddCircle))
    (ν : Measure ((Fin d → UnitAddCircle) × (Fin d → UnitAddCircle)))
    (Q : Lp ℝ 2 (volume : Measure (Fin d → UnitAddCircle)) → ℝ)
    (hc : Continuous (fun b : positiveBall (volume : Measure (Fin d → UnitAddCircle)) => Q (ballFunction b)))
    (hp : ∀ f, ‖f‖ ≤ 1 → (∀ᵐ x, 0 ≤ f x) → 0 ≤ Q f)
    (hz : ∀ f, ‖f‖ ≤ 1 → (∀ᵐ x, 0 ≤ f x) → Q f=0 → ∀ v ∈ V, (∫ x, f x*f (x+v))=0)
    (heval : ∀ f : C((Fin d → UnitAddCircle),ℝ), Q (ContinuousMap.toLp 2 volume ℝ f) = ∫ z,f z.1*f z.2 ∂ν)
    (m : ℝ) (mix : ∀ η : ℝ, 0 < η → ∃ (k : ℕ) (c : Fin k → ℝ) (f : Fin k → C((Fin d → UnitAddCircle),ℝ)),
      (∀ i, 0 ≤ c i) ∧ (∑ i,c i)=1 ∧ (∀ i x, 0 ≤ f i x) ∧ (∀ i, (∫ x,(f i x)^2) ≤ 1) ∧
      m-η ≤ ∑ i,c i*(∫ x, f i x)^2 ∧ ∑ i,c i*(∫ z, f i z.1*f i z.2 ∂ν) ≤ η)
    (r : ℝ) (hr : 0 ≤ r) (hm : r < m) :
    ∃ K : Set (Fin d → UnitAddCircle), IsCompact K ∧ r < volume.real K ∧ ∀ x ∈ K, ∀ v ∈ V, x+v ∉ K := by
  apply compact_from_mixtures V Q hc hp hz m _ r hr hm
  intro η hη
  obtain ⟨k,c,f,hw,hs,hnon,hunit,hreward,hpenalty⟩ := mix η hη
  let g (i : Fin k) := ContinuousMap.toLp 2 volume ℝ (f i)
  have heq (i : Fin k) : g i =ᵐ[volume] (f i : _ → ℝ) := (f i).coeFn_toLp (p:=2) (𝕜:=ℝ) volume
  refine ⟨k,g,c,?_,?_,hw,hs,?_,?_⟩
  · intro i
    have eq : ‖g i‖ ^ 2 = ∫ x, (f i x)^2 := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (ContinuousMap.toLp 2 volume ℝ (f i)) (ContinuousMap.toLp 2 volume ℝ (f i)) = _
      rw [ContinuousMap.inner_toLp]
      simp [sq]
    nlinarith [hunit i,norm_nonneg (g i)]
  · intro i
    filter_upwards [heq i] with x hx
    rw [hx]
    exact hnon i x
  · simpa only [fun i => integral_congr_ae (heq i)] using hreward
  · simpa only [g,heval] using hpenalty

end DaviesPeriodic
end
end

section
section
open MeasureTheory Finset UnitAddTorus Complex
open scoped Topology Real ComplexConjugate
namespace DaviesSpectral

theorem lp_complex_autocorrelation {ι : Type*} [Fintype ι] (g : UnitAddTorus ι → ℂ)
    (hg : MemLp g 2 volume) (x : UnitAddTorus ι) :
    HasSum (fun n => ((‖mFourierCoeff g n‖^2:ℝ):ℂ)*mFourier n x)
      (∫ t, conj (g t)*g (t+x)) := by
  rw [torus_volume] at hg ⊢
  let μ := Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  let G (t : UnitAddTorus ι) := g (t+x)
  have hG : MemLp G 2 μ := hg.comp_measurePreserving (measurePreserving_add_right μ x)
  have h := hasSum_prod_mFourierCoeff (hg.toLp g) (hG.toLp G)
  have eq : (∫ t, conj ((hg.toLp g) t)*(hG.toLp G) t ∂μ) = ∫ t, conj (g t)*g (t+x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp,hG.coeFn_toLp] with t he hf
    rw [he,hf]
  change HasSum _ (∫ t, conj (g t)*g (t+x) ∂μ)
  rw [← eq]
  apply h.congr_fun
  intro n
  have cf (v : UnitAddTorus ι → ℂ) (hv : MemLp v 2 μ) : mFourierCoeff (hv.toLp v) n = mFourierCoeff v n := by
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with t ht
    rw [ht]
  rw [cf,cf]
  symm
  change conj (mFourierCoeff g n)*mFourierCoeff (fun t => g (t+x)) n = _
  rw [torus_translate_coeff]
  rw [show conj (mFourierCoeff g n)*(mFourier n x*mFourierCoeff g n) =
    (conj (mFourierCoeff g n)*mFourierCoeff g n)*mFourier n x by ring]
  rw [Complex.conj_mul',Complex.ofReal_pow]

theorem lp_real_autocorrelation {ι : Type*} [Fintype ι] (g : UnitAddTorus ι → ℝ) (hg : MemLp g 2 volume)
    (L : ℝ) (x : ι → ℝ) :
    HasSum (fun n => ‖mFourierCoeff (fun t => (g t:ℂ)) n‖^2 *
      Real.cos (∑ i, (2*π*(n i:ℝ)/L)*x i))
      (∫ t, g t * g (t + fun i => ((x i / L:ℝ):UnitAddCircle))) := by
  let G (t : UnitAddTorus ι) : ℂ := (g t:ℂ)
  have gI : MemLp G 2 volume := Complex.ofRealCLM.comp_memLp' hg
  let u : UnitAddTorus ι := fun i => ((x i/L:ℝ):UnitAddCircle)
  have h := RCLike.hasSum_re ℂ (lp_complex_autocorrelation G gI u)
  have hm : (∫ t, conj (G t)*G (t+u)) = (↑(∫ t, g t*g (t+u)) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by simp [G])
  change HasSum (fun n => ((↑(‖mFourierCoeff G n‖^2:ℝ):ℂ)*mFourier n u).re)
      (∫ t, conj (G t)*G (t+u)).re at h
  rw [hm,Complex.ofReal_re] at h
  apply h.congr_fun
  intro n
  change ‖mFourierCoeff G n‖^2 * _ = _
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [show mFourier n u = _ from torus_character_lift n (fun i => x i/L),Complex.exp_ofReal_mul_I_re]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

end DaviesSpectral
end

section
open Filter Finset Set Metric
open scoped Topology
namespace DaviesMixture

/-- A diagonal quadratic multiplier with entries tending to zero is weakly continuous
on a set with uniformly bounded Fourier mass. -/
theorem diagonal_continuous {X J : Type*} [TopologicalSpace X] (a : J → X → ℝ)
    (ac : ∀ j, Continuous (a j)) (ap : ∀ j x, 0≤a j x)
    (asum : ∀ x, Summable (fun j => a j x)) (unit : ∀ x, (∑' j, a j x) ≤ 1)
    (b : J → ℝ) (bb : ∀ j, |b j|≤1)
    (decay : ∀ ε : ℝ, 0 < ε → ∃ s : Finset J, ∀ j ∉ s, |b j| < ε) :
    Continuous (fun x => ∑' j, a j x*b j) := by
  classical
  have summ (x : X) : Summable (fun j => ‖a j x*b j‖) := by
    apply (asum x).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ap j x)]
    exact mul_le_of_le_one_right (ap j x) (bb j)
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε,hε,small⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨s,hs⟩ := decay (ε/2) (by positivity)
  refine ⟨fun x => ∑ j ∈ s,a j x*b j,continuous_finsetSum s (fun j _ => (ac j).mul_const _),fun x => small ?_⟩
  change dist (∑' j,a j x*b j) (∑ j ∈ s,a j x*b j)<ε
  rw [dist_eq_norm, ← (summ x).of_norm.sum_add_tsum_subtype_compl s, add_sub_cancel_left]
  have h1 := norm_tsum_le_tsum_norm ((summ x).subtype (↑s : Set J)ᶜ)
  have h2 : (∑' p : {j : J // j ∉ s}, ‖a p.val x*b p.val‖) ≤
      ∑' p : {j : J // j ∉ s},a p.val x*(ε/2) := by
    apply ((summ x).subtype _).tsum_le_tsum _ (((asum x).subtype _).mul_right _)
    intro j
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ap _ x)]
    exact mul_le_mul_of_nonneg_left (hs _ j.property).le (ap _ x)
  have h3 := (asum x).tsum_subtype_le (fun j => a j x) (↑s : Set J)ᶜ (fun j => ap j x)
  rw [tsum_mul_right] at h2
  have h4 := mul_le_mul_of_nonneg_right (h3.trans (unit x)) (show 0≤ε/2 by positivity)
  exact (h1.trans (h2.trans h4)).trans_lt (by linarith)

end DaviesMixture
end

section
open Filter Set Finset WithLp
open scoped Topology
namespace DaviesMixture

theorem radial_multiplier_decay {d : ℕ} (Ω : ℝ → ℝ) (lim : Tendsto Ω atTop (𝓝 0))
    (L : ℝ) (hL : 0<L) (ε : ℝ) (hε : 0<ε) :
    ∃ s : Finset (Fin d → ℤ), ∀ n ∉ s, |Ω (‖(toLp 2 (fun i => (n i:ℝ)) : EuclideanSpace ℝ (Fin d))‖/L)| < ε := by
  classical
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp lim) ε hε)
  obtain ⟨D,hD⟩ := exists_nat_gt (L*R)
  refine ⟨Fintype.piFinset (fun _ => Finset.Icc (-(D:ℤ)) D),?_⟩
  intro n hn
  have hi : ∃ i, n i < -(D:ℤ) ∨ (D:ℤ) < n i := by
    by_contra! h
    exact hn (Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (h i)))
  obtain ⟨i,hi⟩ := hi
  let v : EuclideanSpace ℝ (Fin d) := toLp 2 (fun i => (n i:ℝ))
  have hl : |(n i:ℝ)| ≤ ‖v‖ := by simpa [v,Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hr : R ≤ ‖v‖/L := by
    apply (le_div_iff₀ hL).mpr
    rcases hi with hi|hi
    · have h : (n i:ℝ) < -(D:ℝ) := by exact_mod_cast hi
      linarith [neg_le_abs (n i:ℝ)]
    · have h : (D:ℝ) < (n i:ℝ) := by exact_mod_cast hi
      linarith [le_abs_self (n i:ℝ)]
  simpa [Real.dist_eq] using hR _ hr

end DaviesMixture
end

section
open MeasureTheory UnitAddTorus Finset
open scoped Topology Real InnerProductSpace
namespace DaviesMixture

theorem fourier_mass {ι : Type*} [Fintype ι] (f : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) :
    HasSum (fun n => ‖mFourierCoeff (fun t => (f t:ℂ)) n‖^2) (‖f‖^2) := by
  have h := DaviesSpectral.lp_real_autocorrelation f (Lp.memLp f) 1 0
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simpa [show (fun _ : ι => (0:UnitAddCircle)) = 0 from rfl,Real.inner_apply,pow_two] using h

theorem weak_fourier_coordinates {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (f : X → Lp ℝ 2 (volume : Measure (UnitAddTorus ι)))
    (weak : ∀ h, Continuous (fun x => inner ℝ (f x) h)) (n : ι → ℤ) :
    Continuous (fun x => ‖mFourierCoeff (fun t => (f x t:ℂ)) n‖^2) := by
  let c := mFourier (-n)
  let R : C(UnitAddTorus ι,ℝ) := ⟨fun t => (c t).re, Complex.continuous_re.comp c.continuous⟩
  let I : C(UnitAddTorus ι,ℝ) := ⟨fun t => (c t).im, Complex.continuous_im.comp c.continuous⟩
  let h := R.toLp 2 volume ℝ
  let k := I.toLp 2 volume ℝ
  have eq (x : X) : mFourierCoeff (fun t => (f x t:ℂ)) n =
      ⟨inner ℝ (f x) h,inner ℝ (f x) k⟩ := by
    have gI : Integrable (fun t => c t*(f x t:ℂ)) := by
      apply ((Complex.ofRealCLM.comp_memLp' (Lp.memLp (f x))).integrable (by norm_num)).bdd_mul
        c.continuous.aestronglyMeasurable (c:=1)
      exact ae_of_all _ (fun t => by simp [c,mFourier,Circle.norm_coe])
    change (∫ t, c t*(f x t:ℂ) ∂Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))) = _
    rw [← DaviesSpectral.torus_volume]
    simp only [L2.inner_def,Real.inner_apply]
    apply Complex.ext
    · change RCLike.re (∫ t,c t * (f x t:ℂ)) = _
      rw [← integral_re gI]
      apply integral_congr_ae
      filter_upwards [R.coeFn_toLp (p:=2) (𝕜:=ℝ) volume] with t ht
      change (c t * (f x t:ℂ)).re = f x t * h t
      rw [show h t = (c t).re from ht]
      simp [mul_comm]
    · change RCLike.im (∫ t,c t * (f x t:ℂ)) = _
      rw [← integral_im gI]
      apply integral_congr_ae
      filter_upwards [I.coeFn_toLp (p:=2) (𝕜:=ℝ) volume] with t ht
      change (c t * (f x t:ℂ)).im = f x t * k t
      rw [show k t = (c t).im from ht]
      simp [mul_comm]
  simp_rw [eq]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  exact ((weak h).mul (weak h)).add ((weak k).mul (weak k))

end DaviesMixture
end

section
open MeasureTheory Filter Set Submodule
open scoped Topology
namespace DaviesMixture

/-- Every direction belongs to the support of a rotation-invariant probability on the unit
sphere. Thus a continuous nonnegative function of spherical average zero vanishes there. -/
theorem zero_all_directions {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, ‖x‖=1)
    (rot : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), MeasurePreserving e μ μ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hc : Continuous f) (hi : Integrable f μ)
    (nn : ∀ᵐ x ∂μ, 0≤f x) (h0 : (∫ x,f x ∂μ)=0) (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖=1) :
    f y=0 := by
  obtain ⟨x,hx,hσ⟩ := (hs.and (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae)).exists
  let e := (ℝ ∙ (x-y))ᗮ.reflection
  have he : e x=y := Submodule.reflection_sub (hx.trans hy.symm)
  have ae0 : ∀ᵐ t ∂μ,f t=0 := (integral_eq_zero_iff_of_nonneg_ae nn hi).mp h0
  have ae' : ∀ᵐ t ∂μ, f (e t)=0 := (rot e).quasiMeasurePreserving.tendsto_ae ae0
  have support : μ.support ⊆ {z | f (e z)=0} :=
    Measure.support_subset_of_isClosed (isClosed_eq (hc.comp e.continuous) continuous_const) ae'
  exact he ▸ support hσ

end DaviesMixture
end

section
open MeasureTheory Filter Finset UnitAddTorus WithLp
open scoped Topology Real InnerProductSpace
namespace DaviesMixture

theorem correlation_continuous {d : ℕ} (L : ℝ)
    (g : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => ∫ t,g t*g (t+fun i => ((x i/L:ℝ):UnitAddCircle))) := by
  let a (n : Fin d → ℤ) := ‖mFourierCoeff (fun t => (g t:ℂ)) n‖^2
  let f (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) := a n*Real.cos (∑ i,(2*π*(n i:ℝ)/L)*x i)
  have eq (x : EuclideanSpace ℝ (Fin d)) := (DaviesSpectral.lp_real_autocorrelation g (Lp.memLp g) L x.ofLp).tsum_eq
  simp_rw [← eq]
  apply continuous_tsum (u:=a)
  · intro n; fun_prop
  · exact (fourier_mass g).summable
  · intro n x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)

theorem spherical_quadratic_spectrum {d : ℕ} (hd : 3≤d) (L : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hS : ∀ᵐ x ∂μ, ‖x‖=1) (rot : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e μ μ)
    (g : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    (∫ x, ∫ t,g t*g (t+fun i => ((x i/L:ℝ):UnitAddCircle)) ∂volume ∂μ) =
      ∑' n : Fin d → ℤ, ‖mFourierCoeff (fun t => (g t:ℂ)) n‖^2 *
        DaviesCert.omegaD d (‖(toLp 2 (fun i => (n i:ℝ)) : EuclideanSpace ℝ (Fin d))‖/L) := by
  let j : Fin d := ⟨0,by omega⟩
  let a (n : Fin d → ℤ) := ‖mFourierCoeff (fun t => (g t:ℂ)) n‖^2
  let f (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) := a n*Real.cos (∑ i,(2*π*(n i:ℝ)/L)*x i)
  have pos (n) : 0≤a n := sq_nonneg _
  have bound n x : ‖f n x‖ ≤ a n := by
    simp only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pos n)]
    exact mul_le_of_le_one_right (pos n) (Real.abs_cos_le_one _)
  have intf (n) : Integrable (f n) μ :=
    (integrable_const (a n)).mono' (by unfold f; fun_prop) (ae_of_all _ (bound n))
  have intsum : Summable (fun n => ∫ x, ‖f n x‖ ∂μ) := by
    apply (fourier_mass g).summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
    intro n
    simpa [a] using integral_mono (intf n).norm (integrable_const (a n)) (bound n)
  have eval (n) : (∫ x, f n x ∂μ) = a n * DaviesCert.omegaD d
      (‖(toLp 2 (fun i => (n i:ℝ)) : EuclideanSpace ℝ (Fin d))‖/L) := by
    let v : EuclideanSpace ℝ (Fin d) := toLp 2 fun i => (n i:ℝ)
    have e := DaviesSphereMoment.sphere_cosine_projection j hd μ hS rot (2*π/L) v
    have dot (x : EuclideanSpace ℝ (Fin d)) : (2*π/L)*inner ℝ v x = ∑ i,(2*π*(n i:ℝ)/L)*x i := by
      simp only [PiLp.inner_apply,v,Real.inner_apply,Finset.mul_sum]
      apply sum_congr rfl; intro i _; ring
    simp_rw [dot] at e
    rw [show (∫ x, f n x ∂μ) = a n * ∫ x,Real.cos (∑ i,(2*π*(n i:ℝ)/L)*x i) ∂μ from integral_const_mul _ _, e]
    unfold DaviesCert.omegaD
    rw [show 2*π/L*‖v‖ = 2*π*(‖v‖/L) by ring]
  have hh := (hasSum_integral_of_summable_integral_norm intf intsum).tsum_eq
  simp_rw [eval] at hh
  rw [hh]
  apply integral_congr_ae
  exact ae_of_all _ fun x => (DaviesSpectral.lp_real_autocorrelation g (Lp.memLp g) L x.ofLp).tsum_eq.symm

theorem spherical_quadratic_weak_continuous {d : ℕ} (hd : 3≤d) (L : ℝ) (hL : 0<L)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hS : ∀ᵐ x ∂μ, ‖x‖=1) (rot : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e μ μ)
    {X : Type*} [TopologicalSpace X] (g : X → Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (weak : ∀ h, Continuous (fun x => inner ℝ (g x) h)) (un : ∀ x, ‖g x‖≤1) :
    Continuous (fun z => ∫ x, ∫ t,g z t*g z (t+fun i => ((x i/L:ℝ):UnitAddCircle)) ∂volume ∂μ) := by
  obtain ⟨_,hb,lim⟩ := DaviesCert.omega_analytic_data hd
  simp_rw [spherical_quadratic_spectrum hd L μ hS rot]
  apply diagonal_continuous (ac:=weak_fourier_coordinates g weak) (ap:=fun _ _ => sq_nonneg _)
    (asum:=fun z => (fourier_mass (g z)).summable)
  · intro z
    rw [(fourier_mass (g z)).tsum_eq]
    nlinarith only [sq_nonneg (1-‖g z‖),mul_nonneg (sub_nonneg.mpr (un z)) (by positivity : 0≤1+‖g z‖)]
  · exact fun n => hb _
  · exact radial_multiplier_decay _ lim L hL

end DaviesMixture
end

section
open MeasureTheory UnitAddTorus WithLp
open scoped Topology
namespace DaviesMixture

theorem spherical_quadratic_detect {d : ℕ} (L : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hS : ∀ᵐ x ∂μ, ‖x‖=1) (rot : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e μ μ)
    (g : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) (nn : ∀ᵐ t,0≤g t) :
    let c := fun x : EuclideanSpace ℝ (Fin d) => ∫ t,g t*g (t+fun i => ((x i/L:ℝ):UnitAddCircle))
    0 ≤ (∫ x,c x ∂μ) ∧ ((∫ x,c x ∂μ)=0 → ∀ x,‖x‖=1 → c x=0) := by
  dsimp only
  let c (x : EuclideanSpace ℝ (Fin d)) := ∫ t,g t*g (t+fun i => ((x i/L:ℝ):UnitAddCircle))
  have pos (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ c x := by
    apply integral_nonneg_of_ae
    let v : UnitAddTorus (Fin d) := fun i => ((x i/L:ℝ):UnitAddCircle)
    have trans : ∀ᵐ t,0≤g (t+v) := (measurePreserving_add_right volume v).quasiMeasurePreserving.tendsto_ae nn
    filter_upwards [nn,trans] with t ht hx
    exact mul_nonneg ht hx
  have cont : Continuous c := correlation_continuous L g
  have supp : ∀ᵐ x ∂μ,x ∈ Metric.sphere (0:EuclideanSpace ℝ (Fin d)) 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using hS
  have hi : IntegrableOn c (Metric.sphere 0 1) μ := cont.continuousOn.integrableOn_compact (isCompact_sphere ..)
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem supp] at hi
  exact ⟨integral_nonneg pos, zero_all_directions μ hS rot c cont hi (ae_of_all _ pos)⟩

end DaviesMixture
end
end

section
open Set MeasureTheory Finset WithLp UnitAddTorus
namespace DaviesCert

theorem compact_from_spherical_mixtures {d : ℕ} (hd : 3≤d) (L : ℝ) (hL : 0<L)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hS : ∀ᵐ x ∂μ, ‖x‖=1) (rot : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e μ μ)
    (ν : Measure (Torus d × Torus d))
    (heval : ∀ f : C(Torus d,ℝ), (∫ z,f z.1*f z.2 ∂ν) = ∫ x,∫ z,f z*f (z+torusShift L x.ofLp) ∂volume ∂μ)
    (m : ℝ) (mix : ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℝ) (f : Fin n → C(Torus d,ℝ)),
      (∀ i, 0 ≤ c i) ∧ (∑ i,c i)=1 ∧ (∀ i x,0 ≤ f i x) ∧ (∀ i,(∫ x,(f i x)^2)≤1) ∧
      m-η ≤ ∑ i,c i*(∫ x,f i x)^2 ∧ ∑ i,c i*(∫ z,f i z.1*f i z.2 ∂ν) ≤ η)
    (r : ℝ) (hr : 0 ≤ r) (hm : r < m) :
    ∃ K : Set (Torus d), IsCompact K ∧ r < volume.real K ∧
      ∀ k ∈ K,∀ l ∈ K,∀ x : Fin d → ℝ, (∑ i,(x i)^2)=1 → k+torusShift L x≠l := by
  let V : Set (Torus d) := {v | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖=1 ∧ v=torusShift L x.ofLp}
  let Q (f : Lp ℝ 2 (volume : Measure (Torus d))) := ∫ x,∫ t,f t*f (t+torusShift L x.ofLp) ∂volume ∂μ
  have hq := DaviesMixture.spherical_quadratic_weak_continuous hd L hL μ hS rot
    DaviesPeriodic.ballFunction (DaviesPeriodic.ballFunction_inner_continuous volume) DaviesPeriodic.ballFunction_norm
  have ev (f : C(Torus d,ℝ)) : Q (ContinuousMap.toLp 2 volume ℝ f) = ∫ z,f z.1*f z.2 ∂ν := by
    rw [heval]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    let u := torusShift L x.ofLp
    have h := f.coeFn_toLp (p:=2) (𝕜:=ℝ) volume
    apply integral_congr_ae
    exact h.mul ((measurePreserving_add_right volume u).quasiMeasurePreserving.ae_eq_comp h)
  obtain ⟨K,hK,mK,avoid⟩ := DaviesPeriodic.compact_from_continuous_mixtures V ν Q hq
    (fun f _ nn => (DaviesMixture.spherical_quadratic_detect L μ hS rot f nn).1)
    (fun f _ nn z v ⟨x,hx,he⟩ => he.symm ▸ (DaviesMixture.spherical_quadratic_detect L μ hS rot f nn).2 z x hx)
    ev m mix r hr hm
  refine ⟨K,hK,mK,?_⟩
  intro k hk l hl x hx e
  apply avoid k hk (torusShift L x) _ (e.symm ▸ hl)
  refine ⟨toLp 2 x,?_,rfl⟩
  have h := EuclideanSpace.real_norm_sq_eq (toLp 2 x)
  nlinarith only [h,hx,norm_nonneg (toLp 2 x : EuclideanSpace ℝ (Fin d))]

end DaviesCert
end

section
open MeasureTheory Set
namespace DaviesCert

theorem compact_recovery (d : ℕ) (hd : 5 ≤ d) : CompactRecovery d := by
  intro b ind L A hL _ cp edge tr
  by_contra! hgt
  have bpos : 0 ≤ b := by
    simpa using ind L hL ∅ isCompact_empty (by simp)
  obtain ⟨μ,pμ,hs,rot⟩ := unit_sphere_law (⟨0,by omega⟩ : Fin d)
  let : IsProbabilityMeasure μ := pμ
  obtain ⟨ν,pν,zero,eval⟩ := edge_joining L μ hs A edge
  let : IsProbabilityMeasure ν := pν
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simpa using (inferInstance : IsProbabilityMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle))
  obtain ⟨K,hK,hm,avoid⟩ := compact_from_spherical_mixtures (by omega : 3 ≤ d) L (by linarith)
    μ hs rot ν eval (∫ z,A z) (DaviesCP.continuous_kernel_mixtures (volume : Measure (Torus d)) ν A tr zero cp) b bpos hgt
  exact (ind L hL K hK avoid).not_gt hm

end DaviesCert
end

theorem OMA.solution : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1.H2 :=
  DaviesCert.main_from_recovery DaviesCert.compact_recovery
