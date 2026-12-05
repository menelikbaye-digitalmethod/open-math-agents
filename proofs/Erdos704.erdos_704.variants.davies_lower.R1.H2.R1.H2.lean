import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R1_H2_R1
import Mathlib

/-! The feasible-primal bound for unit-distance avoidance. The torus cutoff and
kernel recovery use the merged Erdős 704 certificate proof by @masmt555. -/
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

end DaviesCert
open Finset WithLp MeasureTheory
namespace DaviesCert

theorem omega_zero {d : ℕ} (hd : 3 ≤ d) : omegaD d 0=1 := by
  let j : Fin d := ⟨0,by omega⟩
  obtain ⟨μ,hμ,hS,hI⟩ := unit_sphere_law j
  let : IsProbabilityMeasure μ := hμ
  have e := DaviesSphereMoment.sphere_cosine_projection j hd μ hS hI 0 0
  simpa [omegaD] using e.symm

abbrev Torus (d : ℕ) := Fin d → UnitAddCircle
noncomputable def torusShift {d : ℕ} (L : ℝ) (x : Fin d → ℝ) : Torus d :=
  fun i => ((x i/L:ℝ):UnitAddCircle)

end DaviesCert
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
open scoped NNReal in
abbrev DaviesCert.Frequency := (OnePoint ℝ≥0) ⊕ Unit

local instance freqMeasure : MeasurableSpace DaviesCert.Frequency := borel _
local instance freqBorel : BorelSpace DaviesCert.Frequency := ⟨rfl⟩

section
open MeasureTheory Filter Set Finset
open scoped Topology NNReal OnePoint
namespace DaviesCert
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
open MeasureTheory Finset
namespace DaviesCert

/-- Compact completely positive kernels on the flat torus can be rounded to
independent sets with measure arbitrarily close to their mean. -/
def CompactRecovery (d : ℕ) : Prop :=
  ∀ (b : ℝ), (∀ (L : ℝ), 2 < L → ∀ K : Set (Torus d), IsCompact K →
    (∀ k ∈ K, ∀ l ∈ K, ∀ x : Fin d → ℝ, (∑ i,(x i)^2)=1 → k+torusShift L x≠l) →
    volume.real K ≤ b) → TorusKernelBound d b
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

open MeasureTheory Set Filter Function WithLp
open scoped ENNReal NNReal Topology OnePoint Pointwise
open DaviesCert

namespace DaviesPrimal

local instance primalFreqMeasure : MeasurableSpace Frequency := borel _
local instance primalFreqBorel : BorelSpace Frequency := ⟨rfl⟩

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Tests (d : ℕ) (Ω : ℝ → ℝ) := {R : ℝ → ℝ //
  ∃ (n : ℕ) (μ : Fin n → Measure (E d)) (Z : Matrix (Fin n) (Fin n) ℝ),
    (∀ u, IsFiniteMeasure (μ u)) ∧ (∀ u, NullSingletonClass (μ u)) ∧
    (∀ w : Fin n → ℝ, (∀ u, 0 ≤ w u) → 0 ≤ ∑ u, ∑ v, Z u v * w u * w v) ∧
    ∀ t, R t = ∑ u, ∑ v, Z u v * ∫ z, Ω (dist z.1 z.2 * t) ∂(μ u).prod (μ v)}

private theorem bounded_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb x)

private theorem continuous_pair_avg {d : ℕ} (Ω : ℝ → ℝ) (hc : Continuous Ω)
    (hb : ∀ t, |Ω t| ≤ 1) (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Continuous (fun t : ℝ => ∫ z, Ω (dist z.1 z.2 * t) ∂μ.prod ν) := by
  apply continuous_of_dominated (bound := fun _ => 1)
  · intro t
    exact (hc.comp ((continuous_fst.dist continuous_snd).mul_const t)).aestronglyMeasurable
  · intro t
    exact ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hb (dist z.1 z.2 * t)
  · exact integrable_const _
  · exact ae_of_all _ fun z => hc.comp (continuous_const.mul continuous_id)

private theorem tendsto_pair_avg {d : ℕ} (Ω : ℝ → ℝ) (hc : Continuous Ω)
    (hb : ∀ t, |Ω t| ≤ 1) (hf : Tendsto Ω atTop (𝓝 0))
    (μ ν : Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass ν] :
    Tendsto (fun t : ℝ => ∫ z, Ω (dist z.1 z.2 * t) ∂μ.prod ν) atTop (𝓝 0) := by
  have sep : ∀ᵐ z ∂μ.prod ν, z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    apply ae_of_all
    intro x
    rw [ae_iff]
    simp
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ.prod ν)
    (F := fun (t : ℝ) z => Ω (dist z.1 z.2 * t)) (f := fun _ => (0 : ℝ))
    (fun _ => 1)
    (Eventually.of_forall fun t =>
      (hc.comp ((continuous_fst.dist continuous_snd).mul_const t)).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ fun z => by
      simpa [Real.norm_eq_abs] using hb (dist z.1 z.2 * t))
    (integrable_const _) (sep.mono fun z hz =>
      hf.comp (tendsto_id.const_mul_atTop (dist_pos.mpr hz)))
  simpa using h

private theorem test_continuous {d : ℕ} {Ω : ℝ → ℝ} (hc : Continuous Ω)
    (hb : ∀ t, |Ω t| ≤ 1) (F : Tests d Ω) : Continuous F.val := by
  obtain ⟨n, μ, Z, fin, _, _, eq⟩ := F.property
  let (i : Fin n) : IsFiniteMeasure (μ i) := fin i
  rw [funext eq]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_pair_avg Ω hc hb (μ i) (μ j)).const_mul _

private theorem test_decay {d : ℕ} {Ω : ℝ → ℝ} (hc : Continuous Ω)
    (hb : ∀ t, |Ω t| ≤ 1) (hf : Tendsto Ω atTop (𝓝 0)) (F : Tests d Ω) :
    Tendsto F.val atTop (𝓝 0) := by
  obtain ⟨n, μ, Z, fin, diffuse, _, eq⟩ := F.property
  let (i : Fin n) : IsFiniteMeasure (μ i) := fin i
  let (i : Fin n) : NullSingletonClass (μ i) := diffuse i
  rw [funext eq]
  have h (i j : Fin n) := (tendsto_pair_avg Ω hc hb hf (μ i) (μ j)).const_mul (Z i j)
  simpa only [mul_zero, Finset.sum_const_zero] using
    (tendsto_finsetSum (s := Finset.univ) fun i _ =>
      tendsto_finsetSum (s := Finset.univ) fun j _ => h i j)

private noncomputable def extend_test {d : ℕ} {Ω : ℝ → ℝ} (hc : Continuous Ω)
    (hb : ∀ t, |Ω t| ≤ 1) (hf : Tendsto Ω atTop (𝓝 0)) (F : Tests d Ω) :
    C(Frequency, ℝ) := by
  let f : C(ℝ≥0, ℝ) := ⟨fun t => F.val t, (test_continuous hc hb F).comp continuous_subtype_val⟩
  let e := OnePoint.continuousMapMk f 0 (by
    rw [coclosedCompact_eq_cocompact, cocompact_eq_atTop]
    exact (test_decay hc hb hf F).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))
  exact ⟨Sum.elim e (fun _ => F.val 0), e.continuous.sumElim continuous_const⟩

private theorem integral_convex {X α : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] (h : α → C(X, ℝ)) :
    Convex ℝ (Set.range (fun μ : ProbabilityMeasure X => fun i => ∫ x, h i x ∂(μ : Measure X))) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨μ, hμ⟩ := hx
  obtain ⟨ν, hν⟩ := hy
  subst x
  subst y
  let u : Measure X := ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X)
  have hprob : IsProbabilityMeasure u := ⟨by
    simp [u, ← ENNReal.ofReal_add ha hb, hab]⟩
  refine ⟨⟨u, hprob⟩, ?_⟩
  funext i
  have im (m : ProbabilityMeasure X) : Integrable (h i) (m : Measure X) :=
    (h i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, h i x ∂u) = a * (∫ x, h i x ∂(μ : Measure X)) + b * (∫ x, h i x ∂(ν : Measure X))
  rw [show u = _ from rfl, integral_add_measure
    ((im μ).smul_measure ENNReal.ofReal_ne_top) ((im ν).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

private theorem recover_measure {d : ℕ} {Ω : ℝ → ℝ} (hc : Continuous Ω)
    (hb : ∀ t, |Ω t| ≤ 1) (hf : Tendsto Ω atTop (𝓝 0)) (ho : Ω 0 = 1)
    (x : (Tests d Ω → ℝ) × ℝ × ℝ)
    (hx : x ∈ closure (convexHull ℝ {y : (Tests d Ω → ℝ) × ℝ × ℝ |
      y = 0 ∨ y = (fun F => F.val 0, 1, 1) ∨
      ∃ t : ℝ, 0 ≤ t ∧ y = (fun F => F.val t, Ω t, 0)})) :
    ∃ μ : ProbabilityMeasure Frequency,
      (∀ F, x.1 F = ∫ s, extend_test hc hb hf F s ∂(μ : Measure Frequency)) ∧
      x.2.1 = (∫ s, omegaAt Ω hc ho hf 1 (by norm_num) s ∂(μ : Measure Frequency)) ∧
      x.2.2 = (∫ s, mark s ∂(μ : Measure Frequency)) := by
  let K := omegaAt Ω hc ho hf 1 (by norm_num)
  let h : (Tests d Ω ⊕ Bool) → C(Frequency, ℝ) :=
    Sum.elim (extend_test hc hb hf) (fun b => if b then mark else K)
  let M (μ : ProbabilityMeasure Frequency) : (Tests d Ω → ℝ) × ℝ × ℝ :=
    (fun F => ∫ s, extend_test hc hb hf F s ∂(μ : Measure Frequency),
      ∫ s, K s ∂(μ : Measure Frequency), ∫ s, mark s ∂(μ : Measure Frequency))
  have M_cont : Continuous M :=
    (continuous_pi fun F => ProbabilityMeasure.continuous_integral_continuousMap
      (extend_test hc hb hf F)).prodMk
      ((ProbabilityMeasure.continuous_integral_continuousMap K).prodMk
        (ProbabilityMeasure.continuous_integral_continuousMap mark))
  have M_closed : IsClosed (Set.range M) := (isCompact_range M_cont).isClosed
  have M_conv : Convex ℝ (Set.range M) := by
    intro u hu v hv a b ha hb hab
    obtain ⟨μ, hμ⟩ := hu
    obtain ⟨ν, hν⟩ := hv
    subst u
    subst v
    let N (p : ProbabilityMeasure Frequency) (j : Tests d Ω ⊕ Bool) :=
      ∫ s, h j s ∂(p : Measure Frequency)
    obtain ⟨w, equ⟩ := integral_convex h (show N μ ∈ Set.range N from ⟨μ, rfl⟩)
      (show N ν ∈ Set.range N from ⟨ν, rfl⟩) ha hb hab
    refine ⟨w, Prod.ext (funext fun F => ?_) (Prod.ext ?_ ?_)⟩
    · simpa [N, h, M] using congrFun equ (Sum.inl F)
    · simpa [N, h, M] using congrFun equ (Sum.inr false)
    · simpa [N, h, M] using congrFun equ (Sum.inr true)
  have M_mem : x ∈ Set.range M := by
    apply closure_minimal (convexHull_min ?_ M_conv) M_closed hx
    rintro y (rfl | rfl | ⟨t, ht, rfl⟩)
    · refine ⟨⟨Measure.dirac (Sum.inl (OnePoint.infty : OnePoint ℝ≥0)), inferInstance⟩, ?_⟩
      simp [M, K, extend_test, mark, omegaAt, OnePoint.continuousMapMk, OnePoint.elim]
      exact ⟨rfl, rfl⟩
    · refine ⟨⟨Measure.dirac (Sum.inr ()), inferInstance⟩, ?_⟩
      simp [M, K, extend_test, mark, omegaAt, OnePoint.continuousMapMk, OnePoint.elim]
    · refine ⟨⟨Measure.dirac (Sum.inl (OnePoint.some (⟨t,ht⟩ : ℝ≥0))), inferInstance⟩, ?_⟩
      simp [M, K, extend_test, mark, omegaAt, OnePoint.continuousMapMk, OnePoint.elim]
      exact ⟨rfl, rfl⟩
  obtain ⟨μ, rfl⟩ := M_mem
  exact ⟨μ, fun _ => rfl, rfl, rfl⟩


private def cube (d n : ℕ) : Set (E d) := {p | ∀ i, |p i| ≤ (n : ℝ)}

private theorem cube_preimage (d n : ℕ) :
    cube d n = WithLp.ofLp ⁻¹'
      (Set.univ.pi fun _ : Fin d => Icc (-(n : ℝ)) (n : ℝ)) := by
  ext x
  simp only [cube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Icc, abs_le]

private theorem cube_measurable (d n : ℕ) : MeasurableSet (cube d n) := by
  rw [cube_preimage]
  exact (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

private theorem cube_volume (d n : ℕ) : volume (cube d n) = ENNReal.ofReal ((2*(n : ℝ))^d) := by
  rw [cube_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)).nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ (n : ℝ) + n)]
  ring_nf

private noncomputable def density (d : ℕ) (A : Set (E d)) (n : ℕ) : ℝ :=
  volume.real (A ∩ cube d n) / (2*(n : ℝ))^d

private theorem density_bounds (d : ℕ) (A : Set (E d)) (n : ℕ) :
    0 ≤ density d A n ∧ density d A n ≤ 1 := by
  refine ⟨by unfold density; positivity, ?_⟩
  have h := measureReal_mono (μ := volume) (Set.inter_subset_right : A ∩ cube d n ⊆ cube d n)
    (by rw [cube_volume]; exact ENNReal.ofReal_ne_top)
  have hcube : volume.real (cube d n) = (2*(n : ℝ))^d := by
    rw [Measure.real, cube_volume, ENNReal.toReal_ofReal (by positivity)]
  rw [hcube] at h
  unfold density
  by_cases hz : (2*(n : ℝ))^d = 0
  · simp [hz]
  · exact (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr (by simpa using h)

private def possibleDensities (d : ℕ) : Set ℝ :=
  {δ | ∃ A : Set (E d), MeasurableSet A ∧
    (∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) ∧ limsup (density d A) atTop = δ}

private noncomputable def maximumDensity (d : ℕ) : ℝ := sSup (possibleDensities d)

private theorem upper_bound_densities (d : ℕ) : BddAbove (possibleDensities d) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨A, _, _, rfl⟩
  exact limsup_le_of_le (Filter.IsCoboundedUnder.of_frequently_ge
    (Filter.Eventually.of_forall (fun n => (density_bounds d A n).1)).frequently)
    (Filter.Eventually.of_forall fun n => (density_bounds d A n).2)

private theorem maximum_nonneg (d : ℕ) : 0 ≤ maximumDensity d := by
  apply le_csSup (upper_bound_densities d)
  refine ⟨∅, MeasurableSet.empty, by simp, ?_⟩
  have eq : density d ∅ = fun _ => 0 := by funext n; simp [density]
  rw [eq, limsup_const]

private theorem periodic_le_maximum {d : ℕ} (L : ℝ) (K : Set (Torus d)) (hK : IsCompact K)
    (avoid : ∀ x ∈ K, ∀ y ∈ K, ∀ u : Fin d → ℝ, (∑ i, (u i)^2) = 1 →
      x + torusShift L u ≠ y) :
    volume.real K ≤ maximumDensity d := by
  classical
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simpa using (inferInstance : IsProbabilityMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle))
  let : IsProbabilityMeasure (volume : Measure (Torus d)) :=
    inferInstanceAs (IsProbabilityMeasure (volume : Measure (Fin d → UnitAddCircle)))
  let q (p : E d) : Torus d := torusShift L p.ofLp
  have hq : Continuous q := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp
      (((continuous_apply i : Continuous (fun x : Fin d → ℝ => x i)).comp
        (PiLp.continuous_ofLp 2 _)).div_const L)
  let A (a : Torus d) : Set (E d) := (fun p => a + q p) ⁻¹' K
  have hA (a : Torus d) : MeasurableSet (A a) :=
    hK.measurableSet.preimage (continuous_const.add hq).measurable
  have Aavoid (a : Torus d) : ∀ x ∈ A a, ∀ y ∈ A a, dist x y ≠ 1 := by
    intro x hx y hy dist1
    let u := (y - x).ofLp
    have sum_u : ∑ i, (u i)^2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq (y-x), ← dist_eq_norm, dist_comm, dist1, one_pow]
    apply avoid (a + q x) hx (a + q y) hy u sum_u
    rw [add_assoc]
    congr 1
    ext i
    change ((x i / L : ℝ) : UnitAddCircle) + (((y i - x i)/L : ℝ) : UnitAddCircle) =
      ((y i / L : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_add, ← add_div, add_sub_cancel]
  let s (n : ℕ) (a : Torus d) := density d (A a) n
  have s_lim (a : Torus d) : limsup (fun n => s n a) atTop ≤ maximumDensity d := by
    apply le_csSup (upper_bound_densities d)
    exact ⟨A a, hA a, Aavoid a, rfl⟩
  let F (z : Torus d × E d) : ℝ := K.indicator (fun _ => 1) (z.1 + q z.2)
  have F_meas : Measurable F :=
    (measurable_const.indicator hK.measurableSet).comp
      (continuous_fst.add (hq.comp continuous_snd)).measurable
  let ν (n : ℕ) := (volume : Measure (E d)).restrict (cube d n)
  let (n : ℕ) : IsFiniteMeasure (ν n) :=
    ⟨by
      rw [show ν n = _ from rfl, Measure.restrict_apply_univ, cube_volume]
      exact ENNReal.ofReal_lt_top⟩
  have F_int (n : ℕ) : Integrable F ((volume : Measure (Torus d)).prod (ν n)) :=
    bounded_integrable _ F_meas (by
      intro z
      by_cases hz : z.1 + q z.2 ∈ K <;> simp [F, Set.indicator_apply, hz])
  have integ (n : ℕ) (a : Torus d) :
      (∫ x, F (a,x) ∂ν n) = volume.real (A a ∩ cube d n) := by
    have eq : (fun x => F (a,x)) = (A a).indicator (fun _ => 1) := by
      funext x
      simp [F, A, Set.indicator_apply]
    rw [eq]
    have h := integral_indicator_one (μ := ν n) (hA a)
    rw [show ν n = _ from rfl, measureReal_restrict_apply (hA a)] at h
    exact h
  have s_int (n : ℕ) : Integrable (s n) := by
    have ss := (F_int n).integral_prod_left.div_const ((2*(n : ℝ))^d)
    simpa only [integ, s, density] using ss
  have s_mean (n : ℕ) (hn : 0 < n) : (∫ a, s n a) = volume.real K := by
    simp only [s, density, ← integ, integral_div]
    rw [integral_integral_swap (F_int n)]
    have avg (x : E d) : (∫ a : Torus d, F (a,x)) = volume.real K := by
      change (∫ a : Torus d, (fun b => K.indicator (fun _ => (1:ℝ)) b) (a + q x)) = _
      rw [integral_add_right_eq_self]
      exact integral_indicator_one hK.measurableSet
    simp_rw [avg]
    rw [integral_const]
    have hVol : (ν n).real univ = (2 * (n : ℝ))^d := by
      change ((volume.restrict (cube d n)) univ).toReal = _
      rw [Measure.restrict_apply_univ, cube_volume, ENNReal.toReal_ofReal (by positivity)]
    rw [hVol, smul_eq_mul, mul_comm, mul_div_cancel_right₀]
    positivity
  by_contra! strict
  let m := maximumDensity d
  let g (n : ℕ) (a : Torus d) := max (s n a - m) 0
  have g_nonneg (n : ℕ) (a : Torus d) : 0 ≤ g n a := le_max_right _ _
  have g_le (n : ℕ) (a : Torus d) : g n a ≤ 1 := by
    dsimp [g]
    exact max_le (by linarith [(density_bounds d (A a) n).2, maximum_nonneg d]) zero_le_one
  have g_tendsto (a : Torus d) : Tendsto (fun n => g n a) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun l hl => Eventually.of_forall fun n =>
      hl.trans_le (g_nonneg n a), fun u hu => ?_⟩
    have ev := eventually_lt_of_limsup_lt ((s_lim a).trans_lt (lt_add_of_pos_right m hu))
      (Filter.isBoundedUnder_of ⟨1, fun n => (density_bounds d (A a) n).2⟩)
    filter_upwards [ev] with n hn
    exact max_lt (sub_lt_iff_lt_add.mpr (by simpa [add_comm] using hn)) hu
  have g_as (n : ℕ) : AEStronglyMeasurable (g n) volume :=
    ((continuous_id.sub (continuous_const (y := m))).max
      (continuous_const (y := (0:ℝ)))).comp_aestronglyMeasurable (s_int n).1
  have limitInt := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := g) (f := fun _ : Torus d => (0 : ℝ)) (fun _ => 1)
    (Eventually.of_forall g_as)
    (Eventually.of_forall fun n => ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (g_nonneg n a)]; exact g_le n a)
    (integrable_const _) (ae_of_all _ g_tendsto)
  have lim0 : Tendsto (fun n => ∫ a, g n a) atTop (𝓝 0) := by simpa using limitInt
  have lower : ∀ᶠ n : ℕ in atTop, volume.real K - m ≤ ∫ a, g n a := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have g_int : Integrable (g n) :=
      (integrable_const (1 : ℝ)).mono' (g_as n) (ae_of_all _ fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (g_nonneg n a)]; exact g_le n a)
    have h := integral_mono ((s_int n).sub (integrable_const m)) g_int
      (fun a => le_max_left (s n a - m) 0)
    change (∫ a, s n a - m) ≤ ∫ a, g n a at h
    rw [integral_sub (s_int n) (integrable_const m), s_mean n hn] at h
    simpa using h
  have bad := ge_of_tendsto lim0 lower
  linarith


local instance opMeasure : MeasurableSpace (OnePoint ℝ≥0) := borel _
local instance opBorel : BorelSpace (OnePoint ℝ≥0) := ⟨rfl⟩

private theorem physical_abs_le (Ω : ℝ → ℝ) (hc : Continuous Ω) (ho : Ω 0 = 1)
    (hf : Tendsto Ω atTop (𝓝 0)) (hb : ∀ t, |Ω t| ≤ 1) (r : ℝ) (s : Frequency) :
    |physical Ω hc ho hf r s| ≤ 1 := by
  rcases s with s | s
  · induction s using OnePoint.rec with
    | infty => simp [physical]
    | coe t => simpa [physical, omegaAt, OnePoint.continuousMapMk] using hb (|r| * (t : ℝ))
  · simp [physical, omegaAt]

private theorem physical_measurable {d : ℕ} (Ω : ℝ → ℝ) (hc : Continuous Ω)
    (ho : Ω 0 = 1) (hf : Tendsto Ω atTop (𝓝 0)) :
    Measurable (fun z : Frequency × (E d × E d) =>
      physical Ω hc ho hf (dist z.2.1 z.2.2) z.1) := by
  classical
  let embed : ℝ≥0 → Frequency := Sum.inl ∘ OnePoint.some
  have emb : MeasurableEmbedding embed :=
    (Topology.IsOpenEmbedding.inl.comp OnePoint.isOpenEmbedding_coe).measurableEmbedding
  let slope : Frequency → ℝ :=
    Function.extend embed (fun t : ℝ≥0 => (t : ℝ)) (fun _ => 0)
  have hslope : Measurable slope :=
    emb.measurable_extend measurable_subtype_coe measurable_const
  have slope_coe (t : ℝ≥0) : slope (Sum.inl (OnePoint.some t)) = t :=
    emb.injective.extend_apply _ _ t
  have slope_mark (u : Unit) : slope (Sum.inr u) = 0 := by
    simp [slope, embed]
  have hfun (s : Frequency) (r : ℝ) : physical Ω hc ho hf r s =
      if s = Sum.inl (OnePoint.infty : OnePoint ℝ≥0) then 0 else Ω (|r| * slope s) := by
    rcases s with s | s
    · induction s using OnePoint.rec with
      | infty => simp [physical]
      | coe t =>
        rw [slope_coe]
        have hne : (Sum.inl (OnePoint.some t) : Frequency) ≠ Sum.inl OnePoint.infty := by simp
        simp [physical, hne, omegaAt, OnePoint.continuousMapMk, OnePoint.elim]
        rfl
    · simp [physical, omegaAt, slope_mark, ho]
  simp_rw [hfun]
  exact Measurable.ite (measurable_fst (measurableSet_singleton _)) measurable_const
    (hc.measurable.comp ((((measurable_fst.comp measurable_snd).dist
      (measurable_snd.comp measurable_snd)).abs).mul (hslope.comp measurable_fst)))

private theorem test_integral {d n : ℕ} (Ω : ℝ → ℝ) (hc : Continuous Ω)
    (ho : Ω 0 = 1) (hf : Tendsto Ω atTop (𝓝 0)) (hb : ∀ t, |Ω t| ≤ 1)
    (μ : Measure Frequency) [IsFiniteMeasure μ]
    (ν : Fin n → Measure (E d)) [∀ i, IsFiniteMeasure (ν i)] [∀ i, NullSingletonClass (ν i)]
    (Z : Matrix (Fin n) (Fin n) ℝ)
    (hZ : ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → 0 ≤ ∑ i, ∑ j, Z i j * w i * w j)
    (pos : ∀ F : Tests d Ω, 0 ≤ ∫ s, extend_test hc hb hf F s ∂μ) :
    0 ≤ ∑ i, ∑ j, Z i j * ∫ z, (∫ s, physical Ω hc ho hf (dist z.1 z.2) s ∂μ) ∂(ν i).prod (ν j) := by
  let F : Tests d Ω :=
    ⟨fun t => ∑ i, ∑ j, Z i j * ∫ z, Ω (dist z.1 z.2 * t) ∂(ν i).prod (ν j),
      ⟨n, ν, Z, fun _ => inferInstance, fun _ => inferInstance, hZ, fun _ => rfl⟩⟩
  let f (s : Frequency) (z : E d × E d) := physical Ω hc ho hf (dist z.1 z.2) s
  have repr (s : Frequency) : extend_test hc hb hf F s =
      ∑ i, ∑ j, Z i j * ∫ z, f s z ∂(ν i).prod (ν j) := by
    rcases s with s | s
    · induction s using OnePoint.rec with
      | infty => simp [extend_test, OnePoint.continuousMapMk, f, physical]
      | coe t => simp [extend_test, OnePoint.continuousMapMk, F, f, physical,
          omegaAt, abs_of_nonneg dist_nonneg]
    · simp [extend_test, F, f, physical, omegaAt, ho]
  have integrable_both (i j : Fin n) : Integrable (Function.uncurry f) (μ.prod ((ν i).prod (ν j))) :=
    bounded_integrable _ (physical_measurable Ω hc ho hf) fun z =>
      physical_abs_le Ω hc ho hf hb _ _
  have hi (i j : Fin n) : Integrable (fun s => Z i j * ∫ z, f s z ∂(ν i).prod (ν j)) μ :=
    ((integrable_both i j).integral_prod_left).const_mul _
  have hg (i : Fin n) : Integrable
      (fun s => ∑ j, Z i j * ∫ z, f s z ∂(ν i).prod (ν j)) μ :=
    integrable_finsetSum Finset.univ (fun j _ => hi i j)
  have group (i : Fin n) :
      (∫ s, ∑ j, Z i j * ∫ z, f s z ∂(ν i).prod (ν j) ∂μ) =
        ∑ j, Z i j * ∫ z, (∫ s, f s z ∂μ) ∂(ν i).prod (ν j) := by
    rw [integral_finsetSum Finset.univ (fun j _ => hi i j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, integral_integral_swap (integrable_both i j)]
  have H := pos F
  simp_rw [repr] at H
  rw [integral_finsetSum Finset.univ (fun i _ => hg i)] at H
  simpa only [group, f] using H

private theorem diffuse_near {d : ℕ} [Nonempty (Fin d)] (x : E d) {r : ℝ} (hr : 0 < r) :
    ∃ ν : Measure (E d), IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧
      ∀ᵐ y ∂ν, dist y x < r := by
  let B := Metric.ball x r
  let ν : Measure (E d) := (volume B)⁻¹ • (volume.restrict B)
  have hfin : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall x r).measure_ne_top
      (measure_mono Metric.ball_subset_closedBall)
  have hvol : volume B ≠ 0 := (Metric.measure_ball_pos volume x hr).ne'
  have p : IsProbabilityMeasure ν := ⟨by
    rw [show ν = _ from rfl, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hvol hfin⟩
  have hnull : NullSingletonClass ν := by
    constructor
    intro y
    have zero : volume (({y} : Set (E d)) ∩ B) = 0 :=
      measure_mono_null Set.inter_subset_left (measure_singleton y)
    rw [show ν = _ from rfl, Measure.smul_apply,
      Measure.restrict_apply (measurableSet_singleton _), zero, smul_zero]
  refine ⟨ν, p, hnull, ?_⟩
  exact (Measure.ae_smul_measure_le _ : ae ν ≤ ae (volume.restrict B))
    (ae_restrict_mem Metric.isOpen_ball.measurableSet)

private theorem physical_copositive {d : ℕ} [Nonempty (Fin d)]
    (Ω : ℝ → ℝ) (hc : Continuous Ω) (ho : Ω 0 = 1)
    (hf : Tendsto Ω atTop (𝓝 0)) (hb : ∀ t, |Ω t| ≤ 1)
    (μ : Measure Frequency) [IsFiniteMeasure μ]
    (pos : ∀ F : Tests d Ω, 0 ≤ ∫ s, extend_test hc hb hf F s ∂μ) :
    ∀ n : ℕ, ∀ x : Fin n → E d, ∀ Z : Fin n → Fin n → ℝ,
      (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → 0 ≤ ∑ i, ∑ j, Z i j * w i * w j) →
      0 ≤ ∑ i, ∑ j, Z i j * ∫ s, physical Ω hc ho hf (dist (x i) (x j)) s ∂μ := by
  intro n x Z hZ
  let r (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have rlim : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose ν hprob hnull near using fun (k : ℕ) (i : Fin n) => diffuse_near (x i) (show 0 < r k by
    dsimp [r]; positivity)
  let (k : ℕ) (i : Fin n) : IsProbabilityMeasure (ν k i) := hprob k i
  let (k : ℕ) (i : Fin n) : NullSingletonClass (ν k i) := hnull k i
  let K (z : E d × E d) : ℝ := ∫ s, physical Ω hc ho hf (dist z.1 z.2) s ∂μ
  have K_cont : Continuous K :=
    (physical_law Ω hc ho hf hb μ).1.comp (continuous_fst.dist continuous_snd)
  have K_bdd (z : E d × E d) : |K z| ≤ μ.real univ := by
    obtain ⟨_, _, _, _, h0, _, _, h⟩ := physical_law Ω hc ho hf hb μ
    exact (h _).trans h0
  have K_int (i j : Fin n) (k : ℕ) : Integrable K ((ν k i).prod (ν k j)) :=
    (integrable_const (μ.real (Set.univ : Set Frequency))).mono' K_cont.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using K_bdd z)
  have conv (i j : Fin n) :
      Tendsto (fun k => ∫ z, K z ∂(ν k i).prod (ν k j)) atTop (𝓝 (K (x i, x j))) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨δ, hδ, control⟩ := Metric.continuousAt_iff.mp
      (K_cont.continuousAt (x := (x i, x j))) (ε/2) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp rlim).2 δ hδ)
    refine ⟨N, fun k hk => ?_⟩
    have near_pair : ∀ᵐ z ∂(ν k i).prod (ν k j), dist z (x i,x j) < δ := by
      apply (Measure.ae_prod_iff_ae_ae (isOpen_lt (continuous_id.dist continuous_const)
        continuous_const).measurableSet).mpr
      filter_upwards [near k i] with u hu
      filter_upwards [near k j] with v hv
      rw [Prod.dist_eq]
      exact max_lt (hu.trans (hN k hk)) (hv.trans (hN k hk))
    rw [Real.dist_eq]
    have close : ∀ᵐ z ∂(ν k i).prod (ν k j), |K z - K (x i,x j)| ≤ ε/2 := by
      filter_upwards [near_pair] with z hz
      exact (Real.dist_eq _ _ ▸ control hz).le
    have bound := integral_mono_of_nonneg
      (ae_of_all ((ν k i).prod (ν k j)) fun z => abs_nonneg (K z-K (x i,x j)))
      (integrable_const (ε/2)) close
    have est := (abs_integral_le_integral_abs (μ := (ν k i).prod (ν k j))
      (f := fun z => K z-K (x i,x j))).trans bound
    rw [integral_sub (K_int i j k) (integrable_const _)] at est
    have mass : ((ν k i).prod (ν k j)).real univ = 1 := by simp [Measure.real]
    simp only [integral_const, mass, one_smul] at est
    exact est.trans_lt (half_lt_self hε)
  have lim := tendsto_finsetSum (s := Finset.univ) fun i _ =>
    tendsto_finsetSum (s := Finset.univ) fun j _ => (conv i j).const_mul (Z i j)
  exact ge_of_tendsto lim (Eventually.of_forall fun k =>
    test_integral Ω hc ho hf hb μ (ν k) Z hZ pos)

theorem prove : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H2_R1.H2 := by
  intro d hd
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let Ω := omegaD d
  obtain ⟨hc, hb, hf⟩ := omega_analytic_data (by omega : 3 ≤ d)
  have ho := omega_zero (by omega : 3 ≤ d)
  dsimp only
  intro x hx hpos hzero
  change x.2.2 ≤ maximumDensity d
  obtain ⟨p, coord, edge, mark_eq⟩ := recover_measure hc hb hf ho x hx
  let μ : Measure Frequency := p
  have prob : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (p : Measure Frequency))
  let : IsProbabilityMeasure μ := prob
  have cp := physical_copositive Ω hc ho hf hb μ fun f => (coord f) ▸ hpos f
  have bd : TorusKernelBound d (maximumDensity d) := compact_recovery d hd _ fun L _ K hK avoids =>
    periodic_le_maximum L K hK avoids
  rw [mark_eq]
  simpa [μ] using mark_le_of_torus_bound Ω hc ho hf hb (maximumDensity d)
    (maximum_nonneg d) bd μ (edge ▸ hzero) cp

end DaviesPrimal

theorem OMA.solution : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H2_R1.H2 :=
  DaviesPrimal.prove
