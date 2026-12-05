import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R1_H2_R1
import Mathlib

/-! Davies's polynomial upper bound for the density of a measurable unit-distance-free
set. The periodic Fourier estimate is adapted from the merged Erdős 704 certificate proof
by @masmt555. A padded crop transfers that estimate to each Euclidean cube. -/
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
end

open MeasureTheory Set Filter WithLp
open scoped ENNReal Topology Pointwise

namespace Davies704Density

private theorem quotient_preserves_cell (d : ℕ) :
    MeasurePreserving (fun x : Fin d → ℝ => fun i => (x i : UnitAddCircle))
      (volume.restrict (Set.univ.pi (fun _ : Fin d => Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1))))
      volume := by
  let I := Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)
  have h := measurePreserving_pi
    (fun _ : Fin d => (volume : Measure ℝ).restrict I)
    (fun _ : Fin d => (volume : Measure UnitAddCircle))
    (fun _ => AddCircle.measurePreserving_mk (1 : ℝ) (-(1/2 : ℝ)))
  have hrestrict : Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict I) =
      volume.restrict (Set.univ.pi fun _ : Fin d => I) := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.restrict_apply ((measurableSet_pi Set.countable_univ).mpr
      (Or.inl fun i _ => hs i)), ← Set.pi_inter_distrib, volume_pi_pi]
    simp_rw [Measure.restrict_apply (hs _)]
  rw [hrestrict] at h
  exact h

private theorem cube_eq_preimage {d : ℕ} (n : ℕ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ (n : ℝ)} =
      WithLp.ofLp ⁻¹' (Set.univ.pi (fun _ : Fin d => Icc (-(n : ℝ)) (n : ℝ))) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Icc, abs_le]

private theorem cube_measurable {d : ℕ} (n : ℕ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ (n : ℝ)} := by
  rw [cube_eq_preimage]
  exact (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

private theorem cube_finite {d : ℕ} (n : ℕ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ (n : ℝ)} ≠ ∞ := by
  rw [cube_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)).nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Icc, ENNReal.ofReal_ne_top]

private theorem crop_bound {d : ℕ} (hd : 3 ≤ d) (P : Polynomial ℝ) (B : ℝ)
    (hB : 0 < B) (hP : P.eval 0 = 1)
    (hc : ∀ s : ℝ, 0 ≤ s → -B ≤ P.eval (s^2) * DaviesCert.omegaD d (s/(2*Real.pi)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : MeasurableSet A)
    (avoid : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) (n : ℕ) :
    volume.real (A ∩ {x | ∀ i, |x i| ≤ (n : ℝ)}) ≤
      (2 * (n : ℝ) + 4)^d * (B / (1+B)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set E := {x | ∀ i, |x i| ≤ (n : ℝ)}
  let L : ℝ := 2*(n : ℝ)+4
  have hL : 0 < L := by dsimp [L]; positivity
  have hC : volume (A ∩ C) ≠ ∞ :=
    ne_top_of_le_ne_top (cube_finite n) (measure_mono Set.inter_subset_right)
  by_contra! greater
  have hbound : 0 ≤ L^d * (B/(1+B)) := by positivity
  have gt := (ENNReal.ofReal_lt_iff_lt_toReal hbound hC).mpr greater
  obtain ⟨K, hKAC, hK, volK⟩ := (hA.inter (cube_measurable n)).exists_lt_isCompact_of_ne_top hC gt
  have volK' := (ENNReal.ofReal_lt_iff_lt_toReal hbound hK.measure_ne_top).mp volK
  let K' : Set E := L⁻¹ • K
  let W : Set (Fin d → ℝ) := Set.univ.pi (fun _ => Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1))
  let q (x : Fin d → ℝ) : Fin d → UnitAddCircle := fun i => (x i : UnitAddCircle)
  let R : Set (Fin d → ℝ) := WithLp.ofLp '' K'
  let D := q '' R
  have hK' : IsCompact K' := hK.smul L⁻¹
  have hR : IsCompact R := hK'.image (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
  have hq : Continuous q := continuous_pi fun i =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)
  have hD : IsCompact D := hR.image hq
  have scaled_cell {z : ℝ} (hz : |z| ≤ (n : ℝ) + 1) :
      z / L ∈ Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1) := by
    have bounds := abs_le.mp hz
    constructor
    · apply (lt_div_iff₀ hL).2
      dsimp [L]
      linarith [bounds.1]
    · apply (div_le_iff₀ hL).2
      dsimp [L]
      linarith [bounds.2]
  have classify {x : Fin d → ℝ} (hx : x ∈ R) :
      ∃ k ∈ K, ∀ i, x i = k i / L := by
    rcases hx with ⟨y, hy, rfl⟩
    obtain ⟨k, hk, rfl⟩ := Set.mem_smul_set.mp hy
    exact ⟨k, hk, fun i => by simp [PiLp.smul_apply, div_eq_mul_inv, mul_comm]⟩
  have hRW : R ⊆ W := by
    intro x hx i hi
    obtain ⟨k, hk, form⟩ := classify hx
    rw [form]
    exact scaled_cell (by linarith [(hKAC hk).2 i])
  have hpre : q ⁻¹' D ∩ W = R := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxW⟩
      obtain ⟨y, hyR, hxy⟩ := hxD
      have equal : x = y := by
        funext i
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hxW i trivial)
          (hRW hyR i trivial)).mp ((congrFun hxy i).symm)
      simpa [equal] using hyR
    · exact fun x hx => ⟨Set.mem_image_of_mem q hx, hRW hx⟩
  have volD : (volume : Measure (Fin d → UnitAddCircle)) D = volume K' := by
    have h := (quotient_preserves_cell d).measure_preimage hD.measurableSet.nullMeasurableSet
    change (volume.restrict W) (q ⁻¹' D) = volume D at h
    rw [Measure.restrict_apply (hq.measurable hD.measurableSet), hpre] at h
    rw [← h, ← (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      hR.measurableSet.nullMeasurableSet]
    congr 1
    exact Set.preimage_image_eq _ (WithLp.ofLp_injective 2)
  have no_torus_edge : ∀ x ∈ D, ∀ y ∈ D, ∀ u : Fin d → ℝ, (∑ i, (u i)^2) = 1 →
      x + DaviesCert.torusShift L u ≠ y := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u hu eq
    obtain ⟨a, ha, ax⟩ := classify hx
    obtain ⟨b, hb, byy⟩ := classify hy
    have coord (i : Fin d) : a i + u i = b i := by
      have ub : |u i| ≤ 1 := by
        have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => (u i)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        rw [hu, ← sq_abs (u i)] at h
        nlinarith [abs_nonneg (u i)]
      have sum_mem := scaled_cell ((abs_add_le (a i) (u i)).trans
        (add_le_add ((hKAC ha).2 i) ub))
      have b_mem := scaled_cell (z := b i) (by linarith [(hKAC hb).2 i])
      have eqi := congrFun eq i
      change (x i : UnitAddCircle) + ((u i / L : ℝ) : UnitAddCircle) = (y i : UnitAddCircle) at eqi
      rw [ax, byy, ← AddCircle.coe_add, ← add_div] at eqi
      exact (div_left_inj' hL.ne').mp ((AddCircle.coe_eq_coe_iff_of_mem_Ioc sum_mem b_mem).mp eqi)
    apply avoid a (hKAC ha).1 b (hKAC hb).1
    rw [dist_comm, dist_eq_norm]
    have hdif : b - a = (toLp 2 u : E) := by
      ext i
      change b i - a i = u i
      linarith [coord i]
    rw [hdif, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    change Real.sqrt (∑ i, (u i)^2) = 1
    rw [hu, Real.sqrt_one]
  have ht := DaviesCert.periodic_compact_bound hd L B P hB hP hc D hD no_torus_edge
  have volScaled : volume.real D = (L^d)⁻¹ * volume.real K := by
    change (volume D).toReal = _
    rw [volD]
    change (volume (L⁻¹ • K)).toReal = _
    rw [Measure.addHaar_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    have dim : Module.finrank ℝ E = d := by simp [E]
    change |(L⁻¹) ^ Module.finrank ℝ E| * (volume K).toReal = _
    rw [dim, inv_pow, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hL.le _))]
    rfl
  rw [volScaled] at ht
  have power_pos : 0 < L^d := pow_pos hL _
  have hback : volume.real K ≤ L^d * (B/(1+B)) := by
    rw [← div_eq_inv_mul] at ht
    simpa [mul_comm] using (div_le_iff₀ power_pos).mp ht
  exact volK'.not_ge hback

end Davies704Density

theorem OMA.solution : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H2_R1.H1 := by
  intro d hd
  dsimp only
  intro P B hP hB hc
  apply csSup_le
  · refine ⟨0, ∅, MeasurableSet.empty, by simp, ?_⟩
    simp
  · rintro δ ⟨A, hA, avoid, rfl⟩
    let s (n : ℕ) : ℝ := volume.real (A ∩ {x | ∀ i, |x i| ≤ (n : ℝ)}) / (2*(n : ℝ))^d
    let t (n : ℕ) : ℝ := ((2 * (n : ℝ) + 4) / (2 * (n : ℝ)))^d * (B/(1+B))
    have hlarge : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
    have htend : Tendsto t atTop (𝓝 (B/(1+B))) := by
      have hzero : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
        (hzero.const_mul 2)).pow d |>.mul_const (B/(1+B))
      have heq : t =ᶠ[atTop] fun n => (1 + 2*(n : ℝ)⁻¹)^d * (B/(1+B)) := by
        filter_upwards [hlarge] with n hn
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        dsimp [t]
        congr 2
        field_simp
        ring
      simpa using h.congr' heq.symm
    have hle : s ≤ᶠ[atTop] t := by
      filter_upwards [hlarge] with n hn
      have bound := Davies704Density.crop_bound (by omega : 3 ≤ d) P B hB hP hc A hA avoid n
      dsimp [s,t]
      rw [div_pow, mul_comm (_ / _), ← mul_div_assoc, mul_comm (B/(1+B))]
      exact div_le_div_of_nonneg_right bound (by positivity)
    have scobounded : IsCoboundedUnder (· ≤ ·) atTop s :=
      IsCoboundedUnder.of_frequently_ge ((Eventually.of_forall (fun _ => by
        dsimp [s]; positivity : ∀ n, 0 ≤ s n)).frequently)
    exact (limsup_le_limsup hle scobounded htend.isBoundedUnder_le).trans_eq htend.limsup_eq
