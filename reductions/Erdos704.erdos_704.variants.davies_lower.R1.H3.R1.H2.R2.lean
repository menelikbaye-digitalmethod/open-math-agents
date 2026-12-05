import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1
import Mathlib
-- uses note #477950

/-! # Davies's rotation lower bound from the scalar four-square minor-arc estimate

Yu Masumoto (masmt555) proved the sphere projection, rational Haar cubature and
angular design results used below in lefttosolve2/open-math-agents PR 115319,
revision 123aebd81244864c00781c08a899512abe68793f. The quaternionic rotation
argument is adapted from that proof. The original four-square enumeration
comes from Yordan's formalization referenced in PR 12538, and the sphere
moment computation draws on Masumoto's PR 113334.

The additional argument samples rational rotations uniformly on a frequency
ball times the unit sphere. It clears their denominators and smooths a single
integer shell. A separation estimate on rational grids then extends control
from the fixed ball to any requested band.
-/

/- Four-dimensional lattice Fourier estimates and spherical rotation design

Davies, arXiv:2610.12301, Lemmas 4.2 to 4.4 and 6.2. The shell uses all integer
quaternions of norm p squared with equal weights. Its finite enumeration and
membership predicate follow Yordan's four-square formalization as reused in the
Erdős 338 squares proof, PR 12538. The one-dimensional weighted-moment recurrence,
positive mass, and termwise integration of the cosine series in the spherical marginal
reuse the checked proof in masmt555's Davies PR 113334. Rational cubature uses
Mathlib's strong law of large numbers and Cartan–Dieudonné theorem. -/

section
open MeasureTheory Finset Polynomial
open scoped InnerProductSpace

namespace Davies704ShellR2.SphereMoment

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

end Davies704ShellR2.SphereMoment

open MeasureTheory Set Finset Filter
open scoped InnerProductSpace
namespace Davies704ShellR2.SphereMoment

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

end Davies704ShellR2.SphereMoment
end

section
open Matrix Set Filter Topology Submodule EuclideanSpace WithLp
open scoped InnerProductSpace

namespace Davies704ShellR2.Radial

theorem rational_orthogonal_dense (d : ℕ) :
    Dense {M : Matrix.unitaryGroup (Fin d) ℝ | ∀ i j, ∃ q : ℚ, M.val i j = (q:ℝ)} := by
  classical

  let matrixRepresentation (d : ℕ) : ((EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d))) ≃* (Matrix.unitaryGroup (Fin d) ℝ) :=
    let h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).symm
    let s : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) ≃⋆* Matrix (Fin d) (Fin d) ℝ :=
      { h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star' := fun x => h.map_star' x }
    Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv s).toMulEquiv

  have representation_apply (d : ℕ) (e : (EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d))) (x : (EuclideanSpace ℝ (Fin d))) :
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((matrixRepresentation d e).val) x = e x := by
    let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
    change h (h.symm _) x = _
    rw [StarAlgEquiv.apply_symm_apply]
    rfl

  have reflection_entry (d : ℕ) (v : (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
      ((matrixRepresentation d ((ℝ ∙ v)ᗮ.reflection)).val i j) =
        (if i=j then 1 else 0) - 2*v i*v j/(∑ k, (v k)^2) := by
    let g := (ℝ ∙ v)ᗮ.reflection
    have q := congrArg (fun y : (EuclideanSpace ℝ (Fin d)) => y i) (representation_apply d g (EuclideanSpace.single j 1))
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply] at q
    simp only [Matrix.ofLp_toEuclideanCLM, EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, Matrix.col_apply, PiLp.neg_apply, PiLp.sub_apply,
      PiLp.single_apply, EuclideanSpace.inner_single_right, one_mul,
      RCLike.ofReal_real_eq_id, id_eq, starRingEnd_apply, star_trivial, EuclideanSpace.real_norm_sq_eq,
      two_nsmul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at q
    change _ = _ at q
    rw [q]
    ring

  let rationalEntries (d : ℕ) : Submonoid ((Matrix.unitaryGroup (Fin d) ℝ)) := {
    carrier := {M | ∀ i j, ∃ q : ℚ, M.val i j = (q:ℝ)}
    one_mem' := by
      intro i j
      use if i=j then 1 else 0
      by_cases h : i=j <;> simp [h]
    mul_mem' := by
      intro a b ha hb i j
      choose r hr using ha
      choose s hs using hb
      refine ⟨∑ k, r i k * s k j, ?_⟩
      change (∑ k, a.val i k * b.val k j) = _
      simp [hr,hs]
  }

  let R := rationalEntries d
  let I := matrixRepresentation d
  have refl (v : (EuclideanSpace ℝ (Fin d))) : I ((ℝ ∙ v)ᗮ.reflection) ∈ R.topologicalClosure := by
    by_cases hv : v = 0
    · subst v
      have he : ((ℝ ∙ (0 : (EuclideanSpace ℝ (Fin d))))ᗮ.reflection) = 1 := by
        simp only [span_zero_singleton, bot_orthogonal_eq_top]
        exact LinearIsometryEquiv.ext fun y => Submodule.reflection_mem_subspace_eq_self (by simp)
      rw [he, map_one]
      exact R.topologicalClosure.one_mem
    choose q hq using fun i : Fin d => Real.exists_seq_rat_strictMono_tendsto (v i)
    let V (n : ℕ) : (EuclideanSpace ℝ (Fin d)) := toLp 2 fun i => (q i n : ℝ)
    let M (n : ℕ) := I ((ℝ ∙ V n)ᗮ.reflection)
    have hcoord (i : Fin d) : Tendsto (fun n => (q i n : ℝ)) atTop (𝓝 (v i)) := (hq i).2.2
    have hden : (∑ i, (v i)^2) ≠ 0 := by
      rw [← EuclideanSpace.real_norm_sq_eq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
    have hlim : Tendsto M atTop (𝓝 (I ((ℝ ∙ v)ᗮ.reflection))) := by
      apply tendsto_subtype_rng.mpr
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      intro j
      simp only [M,I,reflection_entry,V]
      exact tendsto_const_nhds.sub
        (((tendsto_const_nhds.mul (hcoord i)).mul (hcoord j)).div
          (tendsto_finsetSum _ fun k _ => (hcoord k).pow 2) hden)
    apply mem_closure_of_tendsto hlim (Eventually.of_forall ?_)
    intro n i j
    refine ⟨(if i=j then 1 else 0) - 2*q i n*q j n/(∑ k, (q k n)^2), ?_⟩
    simp only [M,I,reflection_entry,V]
    push_cast
    split_ifs <;> norm_num
  intro A
  obtain ⟨u,rfl⟩ := I.surjective A
  obtain ⟨L,_,rfl⟩ := u.reflections_generate_dim
  change I _ ∈ R.topologicalClosure
  rw [map_list_prod]
  apply R.topologicalClosure.list_prod_mem
  intro x hx
  obtain ⟨_,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  exact refl v

theorem compact_orthogonal (d : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin d) ℝ) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a := (-1:ℝ)) (b := 1)).matrix.of_isClosed_subset
  · exact isClosed_unitary
  · intro M hM i j
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using entry_norm_bound_of_unitary hM i j)

end Davies704ShellR2.Radial



open MeasureTheory ProbabilityTheory Filter Topology Set

namespace Davies704ShellR2.Cubature

/-- An equal-weight quadrature rule with every node in an arbitrary dense subset. -/
theorem dense_banach_average {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure X) [IsProbabilityMeasure μ]
    (D : Set X) (hD : Dense D) (f : C(X,E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ u : Fin n → X, (∀ i, u i ∈ D) ∧
      ‖(n:ℝ)⁻¹ • (∑ i, f (u i)) - ∫ x, f x ∂μ‖ < ε := by
  classical
  let laws := fun _ : ℕ => μ
  let P := Measure.infinitePi laws
  let F (i : ℕ) (ω : ℕ → X) := f (ω i)
  have hf : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pre (i : ℕ) : MeasurePreserving (Function.eval i) P μ :=
    measurePreserving_eval_infinitePi laws i
  have hi : iIndepFun F P :=
    iIndepFun_infinitePi (P := laws) (X := fun _ => (f : X → E)) (fun _ => f.continuous.measurable)
  have hL := strong_law_ae F ((pre 0).integrable_comp hf.1 |>.2 hf)
    (fun _ _ hij => hi.indepFun hij)
    (fun i => ((pre i).hasLaw.identDistrib (pre 0).hasLaw).comp f.continuous.measurable)
  have hmean : ∫ w, F 0 w ∂P = ∫ x, f x ∂μ := by
    have q := integral_map ((pre 0).measurable.aemeasurable)
      (f := (f : X → E)) (by rw [(pre 0).map_eq]; exact hf.1)
    simpa [(pre 0).map_eq, F, Function.eval] using q.symm
  rw [hmean] at hL
  obtain ⟨ω, hω⟩ := hL.exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω ε hε
  let n := N + 1
  let avg (v : Fin n → X) : E := (n:ℝ)⁻¹ • ∑ i, f (v i)
  have havg : Continuous avg := by
    dsimp [avg]
    fun_prop
  let U := avg ⁻¹' Metric.ball (∫ x, f x ∂μ) ε
  have hopen : IsOpen U := havg.isOpen_preimage _ Metric.isOpen_ball
  have hne : U.Nonempty := by
    refine ⟨fun i => ω i, ?_⟩
    change dist ((n:ℝ)⁻¹ • ∑ i : Fin n, f (ω (i:ℕ))) (∫ x, f x ∂μ) < ε
    rw [Fin.sum_univ_eq_sum_range (fun i => f (ω i))]
    exact hN n (Nat.le_succ _)
  have hd : Dense ((Set.univ : Set (Fin n)).pi (fun _ => D)) := dense_pi _ fun _ _ => hD
  obtain ⟨v, hv, hvU⟩ := hd.exists_mem_open hopen hne
  exact ⟨n, Nat.succ_pos _, v, fun i => hv i (Set.mem_univ _),
    by simpa [U, avg, Metric.mem_ball, dist_eq_norm] using hvU⟩

/-- Uniform simultaneous quadrature for a continuous kernel on compact spaces. -/
theorem dense_uniform_average {X T : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace T] [CompactSpace T]
    (μ : Measure X) [IsProbabilityMeasure μ] (D : Set X) (hD : Dense D)
    (K : C(X × T, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ u : Fin n → X, (∀ i, u i ∈ D) ∧
      ∀ t, |(n:ℝ)⁻¹ * (∑ i, K (u i,t)) - ∫ x, K (x,t) ∂μ| < ε := by
  let : MeasurableSpace C(T,ℝ) := borel _
  let : BorelSpace C(T,ℝ) := ⟨rfl⟩
  have hf : Integrable K.curry μ :=
    K.curry.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨n, hn, u, hu, he⟩ := dense_banach_average μ D hD K.curry hε
  refine ⟨n, hn, u, hu, fun t => ?_⟩
  have ht := (ContinuousMap.norm_coe_le_norm
    ((n:ℝ)⁻¹ • (∑ i, K.curry (u i)) - ∫ x, K.curry x ∂μ) t).trans_lt he
  simpa only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
    ContinuousMap.integral_apply hf, ContinuousMap.curry_apply, smul_eq_mul, Real.norm_eq_abs] using ht

end Davies704ShellR2.Cubature


open MeasureTheory TopologicalSpace
namespace Davies704ShellR2.Radial

/-- One normalized Haar probability on the full orthogonal group works for
all continuous kernels and all compact parameter spaces. -/
theorem haar_rational_cubature (d : ℕ) [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)]
    [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)] {T : Type*} [TopologicalSpace T] [CompactSpace T] :
    ∃ μ : Measure (Matrix.unitaryGroup (Fin d) ℝ), μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧
      ∀ K : C(Matrix.unitaryGroup (Fin d) ℝ × T, ℝ), ∀ ε : ℝ, 0 < ε →
        ∃ n : ℕ, 0 < n ∧ ∃ R : Fin n → Matrix.unitaryGroup (Fin d) ℝ,
          (∀ a i j, ∃ q : ℚ, (R a).val i j = (q:ℝ)) ∧
          ∀ t, |(n:ℝ)⁻¹ * (∑ a, K (R a,t)) - ∫ x, K (x,t) ∂μ| < ε := by
  let : CompactSpace (Matrix.unitaryGroup (Fin d) ℝ) := compact_orthogonal d
  let μ : Measure (Matrix.unitaryGroup (Fin d) ℝ) := Measure.haarMeasure ⊤
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  exact ⟨μ, inferInstanceAs (Measure.haarMeasure _).IsHaarMeasure, inferInstance,
    fun K ε hε => Davies704ShellR2.Cubature.dense_uniform_average μ _ (rational_orthogonal_dense d) K hε⟩

end Davies704ShellR2.Radial
end

namespace Davies704ShellR2.Design

section
open Finset Matrix MeasureTheory Set Filter Topology Submodule EuclideanSpace WithLp
open scoped InnerProductSpace Topology Classical
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem comparison_haar_exact {n : ℕ}
    [MeasurableSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
    [BorelSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ)]
    (μ : Measure (Matrix.unitaryGroup (Fin (4+n)) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (ν : Measure (Matrix.unitaryGroup (Fin 4) ℝ)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν]
    (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) :
  let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
    v (finSumFinEquiv (Sum.inl i))
  let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
    v (finSumFinEquiv (Sum.inr i))
  let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
    2*Real.pi*∑ i, (w i:ℝ)*θ i
  let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2
  let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
    Real.sqrt (sqR (fun i => (w i:ℝ)))
  let omegaD (d : ℕ) (t : ℝ) : ℝ :=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
    Real.cos (pairing (tailN w) (tailN u)) *
      omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))
  (∫ A, comparison w (A.val.transpose *ᵥ u) ∂μ) =
        omegaD (4+n) (lengthZ w * Real.sqrt (sqR u)) := by
  classical
  let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
    v (finSumFinEquiv (Sum.inl i))

  let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
    v (finSumFinEquiv (Sum.inr i))

  let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
    2*Real.pi*∑ i, (w i:ℝ)*θ i

  let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2

  let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
    Real.sqrt (sqR (fun i => (w i:ℝ)))

  let omegaD (d : ℕ) (t : ℝ) : ℝ :=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))

  let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
    Real.cos (pairing (tailN w) (tailN u)) *
      omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))

  let matrixRepresentation (d : ℕ) : ((EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d))) ≃* (Matrix.unitaryGroup (Fin d) ℝ) :=
    let h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).symm
    let s : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) ≃⋆* Matrix (Fin d) (Fin d) ℝ :=
      { h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star' := fun x => h.map_star' x }
    Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv s).toMulEquiv

  have representation_apply (d : ℕ) (e : (EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d))) (x : (EuclideanSpace ℝ (Fin d))) :
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((matrixRepresentation d e).val) x = e x := by
    let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
    change h (h.symm _) x = _
    rw [StarAlgEquiv.apply_symm_apply]
    rfl

  have haar_orbit_law (d : ℕ) [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
      let orbit := fun A : Matrix.unitaryGroup (Fin d) ℝ => Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
      let ν := μ.map orbit
      IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, ‖x‖ = 1) ∧
        ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), MeasurePreserving e ν ν := by
    let orbit (A : (Matrix.unitaryGroup (Fin d) ℝ)) := Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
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
      have equivariant (B : (Matrix.unitaryGroup (Fin d) ℝ)) : e (orbit B) = orbit (A*B) := by
        change e _ = Matrix.toEuclideanCLM (𝕜:=ℝ) (A.val*B.val) u
        rw [map_mul]
        change e _ = Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (orbit B)
        exact (representation_apply d e _).symm
      refine ⟨e.continuous.measurable, ?_⟩
      change Measure.map e (Measure.map orbit μ) = Measure.map orbit μ
      rw [Measure.map_map e.continuous.measurable hm]
      have hfun : (e ∘ orbit) = orbit ∘ (fun B => A * B) := funext equivariant
      rw [hfun, ← Measure.map_map hm (by fun_prop), map_mul_left_eq_self]

  have transfer_haar_cosine {d : ℕ} (j : Fin d)
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (Φ : ℝ → ℝ)
      (hΦ : ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν],
        (∀ᵐ x ∂ν, ‖x‖ = 1) →
        (∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), MeasurePreserving e ν ν) →
        ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin d)),
          (∫ x, Real.cos (t * inner ℝ v x) ∂ν) = Φ (t * ‖v‖)) (t : ℝ)
      (w v : EuclideanSpace ℝ (Fin d)) :
      (∫ A, Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) =
        Φ (t * ‖w‖ * ‖v‖) := by
    obtain ⟨u, hu, hwu⟩ : ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖=1 ∧ ‖w‖ • u = w := by
      by_cases hw : w = 0
      · refine ⟨EuclideanSpace.single j 1, ?_, by simp [hw]⟩
        simp [EuclideanSpace.single, PiLp.norm_single]
      · exact ⟨NormedSpace.normalize w, NormedSpace.norm_normalize hw, NormedSpace.norm_smul_normalize w⟩
    let orbit (A : Matrix.unitaryGroup (Fin d) ℝ) := Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
    have hc : Continuous orbit :=
      (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
    obtain ⟨hn, hs, hi⟩ := haar_orbit_law d μ u hu
    let : IsProbabilityMeasure (μ.map orbit) := hn
    have h := hΦ (μ.map orbit) hs hi (t * ‖w‖) v
    rw [integral_map hc.measurable.aemeasurable (by fun_prop)] at h
    convert h using 1
    apply integral_congr_ae
    filter_upwards with A
    congr 1
    calc _ = t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (‖w‖ • u)) := by rw [hwu]
         _ = _ := by rw [map_smul,real_inner_smul_right]; dsimp [orbit]; ring

  have fixed_radius_mixture {d : ℕ}
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      {S : Type} [MeasurableSpace S] [TopologicalSpace S] [BorelSpace S] [SecondCountableTopology S]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [IsProbabilityMeasure μ]
      (ν : Measure S) [IsProbabilityMeasure ν] (f : C(S, EuclideanSpace ℝ (Fin d)))
      (r c : ℝ) (hr : ∀ s, ‖f s‖ = r) (t : ℝ) (v : EuclideanSpace ℝ (Fin d))
      (h : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = r →
        (∫ A, Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) = c) :
      (∫ A, (∫ s, Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (f s))) ∂ν) ∂μ) = c := by
    let K (A : Matrix.unitaryGroup (Fin d) ℝ) (s : S) :=
      Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (f s)))
    have hc : Continuous (Function.uncurry K) := by
      apply Real.continuous_cos.comp
      apply continuous_const.mul
      apply continuous_const.inner
      apply (PiLp.continuous_toLp 2 _).comp
      exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
        ((PiLp.continuous_ofLp 2 _).comp (f.continuous.comp continuous_snd))
    have hInt : Integrable (Function.uncurry K) (μ.prod ν) := by
      apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
      exact ae_of_all _ fun _ => by simp [K,Function.uncurry,Real.norm_eq_abs,abs_le,Real.neg_one_le_cos,Real.cos_le_one]
    change (∫ A, ∫ s, K A s ∂ν ∂μ) = c
    rw [integral_integral_swap hInt]
    calc _ = ∫ _s, c ∂ν := integral_congr_ae (ae_of_all _ fun s => h _ (hr s))
         _ = c := by simp

  have haar_cosine_transform {d : ℕ} (hd : 3 ≤ d)
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (t : ℝ) (w v : EuclideanSpace ℝ (Fin d)) :
      (∫ A, Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) =
        (∫ u in (-1:ℝ)..1, Real.cos ((t*‖w‖*‖v‖)*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
        (∫ u in (-1:ℝ)..1, (1-u^2)^(((d:ℝ)-3)/2)) := by
    let j : Fin d := ⟨0,by omega⟩
    exact transfer_haar_cosine j μ (fun s =>
      (∫ u in (-1:ℝ)..1,Real.cos (s*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))) (fun ν _ hs hi a b =>
      Davies704ShellR2.SphereMoment.sphere_cosine_projection j hd ν hs hi a b) t w v

  have haar_sine_zero {d : ℕ}
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant]
      (t : ℝ) (w v : EuclideanSpace ℝ (Fin d)) :
      (∫ A, Real.sin (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) = 0 := by
    let f (A : Matrix.unitaryGroup (Fin d) ℝ) := Real.sin (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w))
    let g := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))
    let N := matrixRepresentation d g
    have hN (A : Matrix.unitaryGroup (Fin d) ℝ) : f (N * A) = - f A := by
      have h : Matrix.toEuclideanCLM (𝕜:=ℝ) (N.val * A.val) w = -Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w := by
        rw [map_mul]
        exact representation_apply d g _
      change Real.sin (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) (N.val * A.val) w)) = _
      rw [h]
      simp [f]
    have h := integral_mul_left_eq_self (μ:=μ) f N
    simp_rw [hN] at h
    rw [integral_neg] at h
    change ∫ A, f A ∂μ = 0
    linarith

  have haar_shifted_cosine {d : ℕ} (hd : 3 ≤ d)
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (b t : ℝ) (w v : EuclideanSpace ℝ (Fin d)) :
      (∫ A, Real.cos (b+t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) =
        Real.cos b * ((∫ u in (-1:ℝ)..1, Real.cos ((t*‖w‖*‖v‖)*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
        (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))) := by
    let p (A : Matrix.unitaryGroup (Fin d) ℝ) := t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)
    have hcont : Continuous p := continuous_const.mul (continuous_const.inner <|
      (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const))
    have hcos : Integrable (fun A => Real.cos (p A)) μ :=
      (integrable_const (1:ℝ)).mono' (Real.continuous_cos.comp hcont).aestronglyMeasurable <|
        ae_of_all _ fun A => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (p A)
    have hsin : Integrable (fun A => Real.sin (p A)) μ :=
      (integrable_const (1:ℝ)).mono' (Real.continuous_sin.comp hcont).aestronglyMeasurable <|
        ae_of_all _ fun A => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (p A)
    change (∫ A, Real.cos (b+p A) ∂μ) = _
    simp_rw [Real.cos_add]
    rw [integral_sub (hcos.const_mul _) (hsin.const_mul _),integral_const_mul,integral_const_mul]
    dsimp only [p]
    rw [haar_cosine_transform hd,haar_sine_zero,mul_zero,sub_zero]

  let joinBlocks {n : ℕ} (a : Fin 4 → ℝ) (b : Fin n → ℝ) (i : Fin (4+n)) : ℝ :=
    Sum.elim a b (finSumFinEquiv.symm i)

  have sum_blocks {n : ℕ} (f : Fin (4+n) → ℝ) :
      ∑ i, f i = ∑ i, head4 f i + ∑ i, tailN f i := by
    rw [← finSumFinEquiv.sum_comp f]
    simp [Fintype.sum_sum_type, head4, tailN]

  have join_dot {n : ℕ} (h : Fin 4 → ℝ) (b : Fin n → ℝ) (z : Fin (4+n) → ℝ) :
      inner ℝ (toLp 2 z) (toLp 2 (joinBlocks h b)) =
        (∑ i, head4 z i*h i) + (∑ i, tailN z i*b i) := by
    rw [PiLp.inner_apply, sum_blocks]
    simp [joinBlocks,head4,tailN,mul_comm]

  have join_norm {n : ℕ} (h : Fin 4 → ℝ) (b : Fin n → ℝ) :
      ‖(toLp 2 (joinBlocks h b) : EuclideanSpace ℝ (Fin (4+n)))‖^2 =
        (∑ i, (h i)^2) + ∑ i, (b i)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_blocks]
    simp [joinBlocks,head4,tailN]

  have norm_cast_vec {d : ℕ} (w : Fin d → ℤ) :
      ‖(toLp 2 (fun i => (w i:ℝ)) : EuclideanSpace ℝ (Fin d))‖ = lengthZ w := by
    dsimp only [lengthZ,sqR]
    rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 (fun i => (w i:ℝ))), Real.sqrt_sq (norm_nonneg _)]

  have norm_real_vec {d : ℕ} (u : Fin d → ℝ) :
      ‖(toLp 2 u : EuclideanSpace ℝ (Fin d))‖ = Real.sqrt (sqR u) := by
    dsimp only [sqR]
    rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 u), Real.sqrt_sq (norm_nonneg _)]

  have comparison_haar_exact {n : ℕ}
      [MeasurableSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
      [BorelSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
      [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin (4+n)) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (ν : Measure (Matrix.unitaryGroup (Fin 4) ℝ)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν]
      (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) :
      (∫ A, comparison w (A.val.transpose *ᵥ u) ∂μ) =
        omegaD (4+n) (lengthZ w * Real.sqrt (sqR u)) := by
    let w₄ : EuclideanSpace ℝ (Fin 4) := toLp 2 fun i => ((head4 (R:=ℤ) w i:ℤ):ℝ)
    let V (R : Matrix.unitaryGroup (Fin 4) ℝ) :=
      Matrix.toEuclideanCLM (𝕜:=ℝ) R.val w₄
    let Y (R : Matrix.unitaryGroup (Fin 4) ℝ) : EuclideanSpace ℝ (Fin (4+n)) :=
      toLp 2 <| joinBlocks (V R).ofLp (fun i => ((tailN (R:=ℤ) w i:ℤ):ℝ))
    have hV : Continuous V :=
      (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
    have hY : Continuous Y := by
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro i
      change Continuous (fun R => Sum.elim (V R).ofLp (fun k => ((tailN (R:=ℤ) w k:ℤ):ℝ)) (finSumFinEquiv.symm i))
      cases finSumFinEquiv.symm i with
      | inl k => exact (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp hV)
      | inr k => exact continuous_const
    have hnorm (R : Matrix.unitaryGroup (Fin 4) ℝ) : ‖Y R‖ = lengthZ w := by
      have hv : ‖V R‖ = ‖w₄‖ := by
        obtain ⟨e,rfl⟩ := (matrixRepresentation 4).surjective R
        change ‖Matrix.toEuclideanCLM (𝕜:=ℝ) _ w₄‖ = _
        rw [representation_apply, e.norm_map]
      rw [← norm_cast_vec]
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [show ‖Y R‖^2 = _ from join_norm _ _, ← EuclideanSpace.real_norm_sq_eq, hv,
        EuclideanSpace.real_norm_sq_eq w₄, EuclideanSpace.real_norm_sq_eq, sum_blocks]
    let c := omegaD (4+n) (lengthZ w * Real.sqrt (sqR u))
    let : SecondCountableTopology (Matrix (Fin 4) (Fin 4) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin 4 → Fin 4 → ℝ))
    let : SecondCountableTopology (Matrix.unitaryGroup (Fin 4) ℝ) :=
      (show Topology.IsEmbedding (fun R : Matrix.unitaryGroup (Fin 4) ℝ => (R.val : Matrix (Fin 4) (Fin 4) ℝ)) from ⟨⟨rfl⟩, Subtype.val_injective⟩).secondCountableTopology
    have hmix := fixed_radius_mixture μ ν (⟨Y,hY⟩ : C(_, _)) (lengthZ w) c hnorm
      (2*Real.pi) (toLp 2 u) (fun x hx => by
        rw [haar_cosine_transform (by omega : 3 ≤ 4+n),hx,norm_real_vec]
        simp only [c,omegaD,mul_assoc])
    change (∫ A, comparison w (A.val.transpose *ᵥ u) ∂μ) = c
    rw [← hmix]
    apply integral_congr_ae
    filter_upwards with A
    let z := A.val.transpose *ᵥ u
    let b := pairing (tailN w) (tailN z)
    let v₄ : EuclideanSpace ℝ (Fin 4) := toLp 2 (head4 z)
    have hphase (R : Matrix.unitaryGroup (Fin 4) ℝ) :
        (2*Real.pi) * inner ℝ (toLp 2 u) (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (Y R)) =
        b+(2*Real.pi)*inner ℝ v₄ (V R) := by
      have htranspose : inner ℝ (toLp 2 u) (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (Y R)) =
          inner ℝ (toLp 2 z) (Y R) := by
        rw [Matrix.inner_toEuclideanCLM,EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, z]
        exact (Matrix.dotProduct_transpose_mulVec A.val (Y R).ofLp u).symm
      rw [htranspose,show inner ℝ (toLp 2 z) (Y R) = _ from join_dot _ _ _]
      dsimp [b,pairing,v₄]
      rw [PiLp.inner_apply]
      simp only [Real.inner_apply]
      simp_rw [mul_comm (tailN z _) ((tailN (R:=ℤ) w _:ℤ):ℝ)]
      ring
    change comparison w z = ∫ R, Real.cos ((2*Real.pi)*inner ℝ (toLp 2 u)
       (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (Y R))) ∂ν
    simp_rw [hphase]
    rw [show (∫ R, Real.cos (b+2*Real.pi*inner ℝ v₄ (V R)) ∂ν) = _ from
      haar_shifted_cosine (by decide : 3 ≤ 4) ν b (2*Real.pi) w₄ v₄]
    simp only [comparison,b,omegaD,w₄,v₄,norm_real_vec,lengthZ,mul_assoc]

  exact comparison_haar_exact μ ν w u
end

section
open Finset Matrix MeasureTheory Set Filter Topology TopologicalSpace Davies704ShellR2.Radial
open scoped Classical Topology
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem bounded_angular :
  let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
    v (finSumFinEquiv (Sum.inl i))
  let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
    v (finSumFinEquiv (Sum.inr i))
  let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
    2*Real.pi*∑ i, (w i:ℝ)*θ i
  let avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
    (1/(Fintype.card I:ℝ))*∑ i, f i
  let pull {I : Type} [Fintype I] (A : Matrix I I ℤ) (θ : I → ℝ) (j : I) : ℝ :=
    ∑ i, (A i j:ℝ)*θ i
  let sim {I : Type} [Fintype I] (p : ℕ) (A : Matrix I I ℤ) : Prop :=
    ∀ w : I → ℤ, (∑ i, ((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i, (w i:ℝ)^2)
  let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2
  let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
    Real.sqrt (sqR (fun i => (w i:ℝ)))
  let omegaD (d : ℕ) (t : ℝ) : ℝ :=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
    Real.cos (pairing (tailN w) (tailN u)) *
      omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))
  let BoundedAngular : Prop := ∀ n : ℕ, 0 < n → ∀ L J : ℕ, 0 < L → 0 < J →
      ∀ A : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ, (∀ l, sim L (A l)) →
      ∀ W : Finset (Fin (4+n) → ℤ), ∀ T e : ℝ, 0 < T → 0 < e →
      ∃ (k : ℕ) (H : Fin k → Matrix.unitaryGroup (Fin (4+n)) ℝ), 0 < k ∧
        (∀ i s t, ∃ q : ℚ, (H i).val s t=(q:ℝ)) ∧
        ∀ u : Fin (4+n) → ℝ, sqR u ≤ T → ∀ w ∈ W,
          |avg (fun i => avg (fun l => comparison w (pull (A l) ((H i).val.transpose *ᵥ u)))) -
           omegaD (4+n) (lengthZ w*(L*Real.sqrt (sqR u)))| ≤ e
  BoundedAngular := by
  classical
  let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
    v (finSumFinEquiv (Sum.inl i))

  let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
    v (finSumFinEquiv (Sum.inr i))

  let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
    2*Real.pi*∑ i, (w i:ℝ)*θ i

  let avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
    (1/(Fintype.card I:ℝ))*∑ i, f i

  let pull {I : Type} [Fintype I] (A : Matrix I I ℤ) (θ : I → ℝ) (j : I) : ℝ :=
    ∑ i, (A i j:ℝ)*θ i

  let sim {I : Type} [Fintype I] (p : ℕ) (A : Matrix I I ℤ) : Prop :=
    ∀ w : I → ℤ, (∑ i, ((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i, (w i:ℝ)^2)

  let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2

  let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
    Real.sqrt (sqR (fun i => (w i:ℝ)))

  let omegaD (d : ℕ) (t : ℝ) : ℝ :=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))

  let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
    Real.cos (pairing (tailN w) (tailN u)) *
      omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))

  have integral_gram {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ) (L : ℕ)
      (h : ∀ w : I → ℤ, (∑ t, ((A *ᵥ w) t)^2)=(L:ℤ)^2 * ∑ t, (w t)^2) :
      A.transpose * A = (L:ℤ)^2 • (1:Matrix I I ℤ) := by
    classical
    have pair (x y : I → ℤ) :
        (∑ t, (A *ᵥ x) t*(A *ᵥ y) t) = (L:ℤ)^2*∑ t, x t*y t := by
      have e := h (x+y)
      rw [Matrix.mulVec_add] at e
      simp only [Pi.add_apply,add_sq,Finset.sum_add_distrib] at e
      have hx := h x
      have hy := h y
      simp_rw [mul_assoc (2:ℤ),← Finset.mul_sum] at e
      nlinarith only [e,hx,hy]
    ext i j
    have e := pair (Pi.single i 1) (Pi.single j 1)
    simp only [Matrix.mulVec_single_one,Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply] at *
    have single : (∑ t, Pi.single i (1:ℤ) t * Pi.single j (1:ℤ) t) =
        (if i=j then (1:ℤ) else 0) := by
      rw [Finset.sum_eq_single i]
      · by_cases h : i=j <;> simp [h]
      · intro x _ hx
        simp [Pi.single_eq_of_ne hx]
      · simp
    simpa only [single,Matrix.col_apply] using e

  have normalize_integral_sim {I : Type} [Fintype I] [DecidableEq I]
      (A : Matrix I I ℤ) (L : ℕ) (hL : 0 < L)
      (h : ∀ w : I → ℤ, (∑ t, ((A *ᵥ w) t)^2)=(L:ℤ)^2 * ∑ t, (w t)^2) :
      ∃ O : Matrix.unitaryGroup I ℝ, ∀ i j, (O.val i j)=(A i j:ℝ)/L := by
    classical
    let O := Matrix.of (fun i j => (A i j:ℝ)/L)
    refine ⟨⟨O,Matrix.mem_unitaryGroup_iff'.mpr ?_⟩,fun _ _ => rfl⟩
    have g := integral_gram A L h
    ext i j
    have e := congrArg (fun M : Matrix I I ℤ => M i j) g
    change (∑ t, (A t i:ℤ)*(A t j:ℤ))=(L:ℤ)^2 * (if i=j then 1 else 0) at e
    have er : (∑ t, (A t i:ℝ)*(A t j:ℝ))=(L:ℝ)^2 * (if i=j then 1 else 0) := by exact_mod_cast e
    simp only [Matrix.mul_apply,Matrix.star_apply,star_trivial,Matrix.one_apply,O,Matrix.of_apply]
    simp_rw [div_mul_div_comm,← sum_div]
    rw [er]
    have hl : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp

  let BoundedAngular : Prop := ∀ n : ℕ, 0 < n → ∀ L J : ℕ, 0 < L → 0 < J →
      ∀ A : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ, (∀ l, sim L (A l)) →
      ∀ W : Finset (Fin (4+n) → ℤ), ∀ T e : ℝ, 0 < T → 0 < e →
      ∃ (k : ℕ) (H : Fin k → Matrix.unitaryGroup (Fin (4+n)) ℝ), 0 < k ∧
        (∀ i s t, ∃ q : ℚ, (H i).val s t=(q:ℝ)) ∧
        ∀ u : Fin (4+n) → ℝ, sqR u ≤ T → ∀ w ∈ W,
          |avg (fun i => avg (fun l => comparison w (pull (A l) ((H i).val.transpose *ᵥ u)))) -
           omegaD (4+n) (lengthZ w*(L*Real.sqrt (sqR u)))| ≤ e

  have right_normalized_haar {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
      [BorelSpace G] [SecondCountableTopology G] (μ : Measure G)
      [μ.IsHaarMeasure] [IsProbabilityMeasure μ] : μ.IsMulRightInvariant := by
    constructor
    intro g
    let : IsProbabilityMeasure (μ.map (fun x => x*g)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    calc
      μ.map (fun x => x*g) = Measure.haarMeasure ⊤ :=
        ((Measure.haarMeasure_eq_iff ⊤ _).mpr (by simp)).symm
      _ = μ := (Measure.haarMeasure_eq_iff ⊤ _).mpr (by simp)

  have pull_normalized {d : ℕ} (L : ℕ) (hL : 0 < L)
      (A : Matrix (Fin d) (Fin d) ℤ) (O H : Matrix.unitaryGroup (Fin d) ℝ)
      (hO : ∀ i j, O.val i j = (A i j:ℝ)/L) (u : Fin d → ℝ) :
      pull A (H.val.transpose *ᵥ u) = (H*O).val.transpose *ᵥ ((L:ℝ) • u) := by
    change _ = (H.val * O.val).transpose *ᵥ ((L:ℝ) • u)
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec,Matrix.mulVec_smul,Matrix.mulVec_smul]
    funext j
    change (∑ i, (A i j:ℝ)*((H.val.transpose *ᵥ u) i)) =
      (L:ℝ) * ∑ i, O.val i j*((H.val.transpose *ᵥ u) i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hO]
    field_simp [show (L:ℝ) ≠ 0 by exact_mod_cast hL.ne']

  have sqR_scalar {d : ℕ} (s : ℝ) (hs : 0 ≤ s) (u : Fin d → ℝ) :
      Real.sqrt (sqR (s • u)) = s*Real.sqrt (sqR u) := by
    dsimp only [sqR]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ←Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]

  have comparison_pull_haar {n : ℕ}
      [MeasurableSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
      [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin (4+n)) ℝ))
      [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
      (ν : Measure (Matrix.unitaryGroup (Fin 4) ℝ)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν]
      (L : ℕ) (hL : 0 < L) (A : Matrix (Fin (4+n)) (Fin (4+n)) ℤ)
      (hA : sim L A) (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) :
      (∫ H, comparison w (pull A (H.val.transpose *ᵥ u)) ∂μ) =
        omegaD (4+n) (lengthZ w*(L*Real.sqrt (sqR u))) := by
    let : CompactSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ) := compact_orthogonal _
    let : SecondCountableTopology (Matrix (Fin (4+n)) (Fin (4+n)) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin (4+n) → Fin (4+n) → ℝ))
    let : SecondCountableTopology (Matrix.unitaryGroup (Fin (4+n)) ℝ) :=
      (show Topology.IsEmbedding (fun R : Matrix.unitaryGroup (Fin (4+n)) ℝ => (R.val : Matrix (Fin (4+n)) (Fin (4+n)) ℝ)) from ⟨⟨rfl⟩, Subtype.val_injective⟩).secondCountableTopology
    let : μ.IsMulRightInvariant := right_normalized_haar μ
    obtain ⟨O,hO⟩ := normalize_integral_sim A L hL (fun z => by exact_mod_cast hA z)
    simp_rw [pull_normalized L hL A O _ hO]
    rw [show (∫ H, comparison w ((H*O).val.transpose *ᵥ ((L:ℝ) • u)) ∂μ) = _ from
      integral_mul_right_eq_self (fun H : Matrix.unitaryGroup (Fin (4+n)) ℝ =>
        comparison w (H.val.transpose *ᵥ ((L:ℝ) • u))) O]
    rw [comparison_haar_exact μ ν, sqR_scalar _ (by positivity)]

  have continuous_omega_four : Continuous (omegaD 4) := by
    dsimp only [omegaD]
    apply Continuous.div_const
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun z : ℝ × ℝ => Real.cos (2*Real.pi*z.1*z.2) *
      (1-z.2^2)^((((4:ℕ):ℝ)-3)/2))
    apply Continuous.mul
    · fun_prop
    · exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (((4:ℕ):ℝ)-3)/2)).comp (by fun_prop)

  have continuous_comparison_family {n : ℕ} {P : Type} [TopologicalSpace P]
      (w : P → Fin (4+n) → ℤ) (v : P → Fin (4+n) → ℝ)
      (hw : Continuous w) (hv : Continuous v) : Continuous (fun p => comparison (w p) (v p)) := by
    dsimp only [comparison,pairing,sqR,lengthZ,head4,tailN]
    apply Continuous.mul
    · fun_prop
    · apply continuous_omega_four.comp
      fun_prop

  have bounded_angular : BoundedAngular := by
    classical
    intro n hn L J hL hJ A hA W T e hT he
    let M := Real.sqrt T
    let P := ↥W × (Fin (4+n) → ↥(Set.Icc (-M) M))
    let : CompactSpace ↥(Set.Icc (-M) M) := isCompact_iff_compactSpace.mp isCompact_Icc
    let : CompactSpace P := inferInstanceAs (CompactSpace (↥W × (Fin (4+n) → ↥(Set.Icc (-M) M))))
    let G := Matrix.unitaryGroup (Fin (4+n)) ℝ
    let : MeasurableSpace G := borel _
    let : BorelSpace G := ⟨rfl⟩
    let : CompactSpace G := compact_orthogonal _
    let : MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ) := borel _
    let : BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ) := ⟨rfl⟩
    let : CompactSpace (Matrix.unitaryGroup (Fin 4) ℝ) := compact_orthogonal _
    let ν : Measure (Matrix.unitaryGroup (Fin 4) ℝ) := Measure.haarMeasure ⊤
    let : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
    let U (p : P) (i : Fin (4+n)) : ℝ := (p.2 i).val
    have hU : Continuous U := continuous_pi fun i => continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_snd)
    let F (l : Fin J) (z : G × P) := comparison z.2.1.val (pull (A l) (z.1.val.transpose *ᵥ U z.2))
    have hF (l : Fin J) : Continuous (F l) := by
      apply continuous_comparison_family (n:=n) (P:=G × P)
        (fun z : G × P => z.2.1.val) (fun z : G × P => pull (A l) (z.1.val.transpose *ᵥ U z.2))
      · exact continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
      · have hm : Continuous (fun z : G × P => z.1.val.transpose *ᵥ U z.2) :=
          (continuous_subtype_val.comp continuous_fst).matrix_transpose.matrix_mulVec (hU.comp continuous_snd)
        dsimp only [pull]
        fun_prop
    let K : C(G × P,ℝ) := ⟨fun z => avg (fun l => F l z),by
      exact continuous_const.mul (continuous_finsetSum _ fun l _ => hF l)⟩
    obtain ⟨μ,hμ,hprob,hsample⟩ := haar_rational_cubature (T:=P) (4+n)
    let : μ.IsHaarMeasure := hμ
    let : IsProbabilityMeasure μ := hprob
    obtain ⟨k,hk,H,hH,happrox⟩ := hsample K e he
    refine ⟨k,H,hk,hH,?_⟩
    intro u hu w hw
    have hcoord (i : Fin (4+n)) : u i ∈ Set.Icc (-M) M := by
      have hi : (u i)^2 ≤ sqR u :=
        Finset.single_le_sum (s:=Finset.univ) (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
      have ha : |u i| ≤ M := (Real.le_sqrt (abs_nonneg _) hT.le).mpr (by simpa using hi.trans hu)
      exact abs_le.mp ha
    let p : P := (⟨w,hw⟩,fun i => ⟨u i,hcoord i⟩)
    have hm (l : Fin J) : Integrable (fun R : G => F l (R,p)) μ :=
      ((hF l).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hc : (∫ R, K (R,p) ∂μ) = omegaD (4+n) (lengthZ w*(L*Real.sqrt (sqR u))) := by
      change (∫ R, (1/(Fintype.card (Fin J):ℝ))*∑ l, F l (R,p) ∂μ) = _
      rw [integral_const_mul, integral_finsetSum _ (fun l _ => hm l)]
      have hval (l : Fin J) : (∫ R, F l (R,p) ∂μ) = _ := comparison_pull_haar μ ν L hL (A l) (hA l) w u
      calc
        _ = 1/(Fintype.card (Fin J):ℝ) * ∑ _l : Fin J, omegaD (4+n) (lengthZ w*(L*Real.sqrt (sqR u))) := by
          congr 1
          exact Finset.sum_congr rfl fun l _ => hval l
        _ = _ := by simp [Fintype.card_fin, hJ.ne']
    have ha := (happrox p).le
    rw [hc] at ha
    simpa [K,F,p,U,avg,one_div] using ha

  exact @bounded_angular
end

section
open Polynomial Finset Matrix MeasureTheory Set Filter
open scoped Classical Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem finite_design_of_bounded :
  (let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
      v (finSumFinEquiv (Sum.inl i))
    let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
      v (finSumFinEquiv (Sum.inr i))
    let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
      2*Real.pi*∑ i, (w i:ℝ)*θ i
    let avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
      (1/(Fintype.card I:ℝ))*∑ i, f i
    let pull {I : Type} [Fintype I] (A : Matrix I I ℤ) (θ : I → ℝ) (j : I) : ℝ :=
      ∑ i, (A i j:ℝ)*θ i
    let sim {I : Type} [Fintype I] (p : ℕ) (A : Matrix I I ℤ) : Prop :=
      ∀ w : I → ℤ, (∑ i, ((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i, (w i:ℝ)^2)
    let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2
    let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
      Real.sqrt (sqR (fun i => (w i:ℝ)))
    let omegaD (d : ℕ) (t : ℝ) : ℝ :=
      (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
    let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
      Real.cos (pairing (tailN w) (tailN u)) *
        omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))
    ∀ n : ℕ, 0 < n → ∀ L J : ℕ, 0 < L → 0 < J →
        ∀ A : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ, (∀ l, sim L (A l)) →
        ∀ W : Finset (Fin (4+n) → ℤ), ∀ T e : ℝ, 0 < T → 0 < e →
        ∃ (k : ℕ) (H : Fin k → Matrix.unitaryGroup (Fin (4+n)) ℝ), 0 < k ∧
          (∀ i s t, ∃ q : ℚ, (H i).val s t=(q:ℝ)) ∧
          ∀ u : Fin (4+n) → ℝ, sqR u ≤ T → ∀ w ∈ W,
            |avg (fun i => avg (fun l => comparison w (pull (A l) ((H i).val.transpose *ᵥ u)))) -
             omegaD (4+n) (lengthZ w*(L*Real.sqrt (sqR u)))| ≤ e) →
  (let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
      v (finSumFinEquiv (Sum.inl i))
    let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
      v (finSumFinEquiv (Sum.inr i))
    let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
      2*Real.pi*∑ i, (w i:ℝ)*θ i
    let avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
      (1/(Fintype.card I:ℝ))*∑ i, f i
    let pull {I : Type} [Fintype I] (A : Matrix I I ℤ) (θ : I → ℝ) (j : I) : ℝ :=
      ∑ i, (A i j:ℝ)*θ i
    let sim {I : Type} [Fintype I] (p : ℕ) (A : Matrix I I ℤ) : Prop :=
      ∀ w : I → ℤ, (∑ i, ((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i, (w i:ℝ)^2)
    let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2
    let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
      Real.sqrt (sqR (fun i => (w i:ℝ)))
    let omegaD (d : ℕ) (t : ℝ) : ℝ :=
      (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
    let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
      Real.cos (pairing (tailN w) (tailN u)) *
        omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))
    ∀ n : ℕ, 0 < n → ∀ W : Finset (Fin (4+n) → ℤ),
        (∀ w ∈ W, head4 w ≠ 0) → ∀ e : ℝ, 0 < e →
        ∃ (h J : ℕ) (R : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ), 0 < h ∧ 0 < J ∧
        (∀ i, sim h (R i)) ∧
        (∀ S : Finset (Fin J), e*J < S.card →
          Function.Injective (Matrix.of (fun (j : S) i =>
            ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec) ∧
        ∀ u : Fin (4+n) → ℝ, ∀ w ∈ W, |avg (fun i => comparison w (pull (R i) u)) -
          omegaD (4+n) (lengthZ w*((h:ℝ)*Real.sqrt (sqR u)))| ≤ e) := by
  classical
  intro integralEstimate
  let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
    v (finSumFinEquiv (Sum.inl i))

  let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
    v (finSumFinEquiv (Sum.inr i))

  let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
    2*Real.pi*∑ i, (w i:ℝ)*θ i

  let avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
    (1/(Fintype.card I:ℝ))*∑ i, f i

  let pull {I : Type} [Fintype I] (A : Matrix I I ℤ) (θ : I → ℝ) (j : I) : ℝ :=
    ∑ i, (A i j:ℝ)*θ i

  let sim {I : Type} [Fintype I] (p : ℕ) (A : Matrix I I ℤ) : Prop :=
    ∀ w : I → ℤ, (∑ i, ((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i, (w i:ℝ)^2)

  have sim_comp {I : Type} [Fintype I] {p q : ℕ} {A B : Matrix I I ℤ}
      (hA : sim p A) (hB : sim q B) : sim (p*q) (A*B) := by
    intro w
    rw [← Matrix.mulVec_mulVec,hA,hB,Nat.cast_mul,mul_pow,mul_assoc]

  have avg_prod {I J : Type} [Fintype I] [Fintype J] (f : I × J → ℝ) :
      avg f = avg (fun i => avg (fun j => f (i,j))) := by
    simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← mul_sum]
    ring

  have avg_abs_le {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (a : ℝ)
      (h : ∀ i, |f i| ≤ a) : |avg f| ≤ a := by
    have hp : (0:ℝ) < Fintype.card I := by positivity
    dsimp only [avg]
    rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
    calc
      _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : I, a := sum_le_sum (fun i _ => h i)
      _ = _ := by simp [mul_comm]

  let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2

  let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
    Real.sqrt (sqR (fun i => (w i:ℝ)))

  have sparse_avg {I : Type} [Fintype I] [Nonempty I] (B : Finset I) (e : ℝ) (he : 0 ≤ e)
      (f : I → ℝ) (all : ∀ i, |f i| ≤ 1) (outside : ∀ i ∉ B, |f i| ≤ e)
      (sparse : (B.card:ℝ) ≤ e*Fintype.card I) : |avg f| ≤ 2*e := by
    classical
    have hp : 0 < (Fintype.card I:ℝ) := by positivity
    have point (i : I) : |f i| ≤ e + (if i ∈ B then 1 else 0) := by
      by_cases h : i ∈ B
      · rw [if_pos h]; linarith [all i]
      · simpa [h] using outside i h
    have sum := Finset.sum_le_sum (s:=univ) (fun i _ => point i)
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole,
      filter_mem_eq_inter,Finset.univ_inter] at sum
    dsimp only [avg]
    rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
    have tri := abs_sum_le_sum_abs (s:=univ) (f:=f)
    nlinarith only [tri,sum,sparse]

  have common_den {ι : Type} [Fintype ι] (r : ι → ℚ) :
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

  have integer_left_inverse {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : Matrix J I ℤ) (hinj : Function.Injective (A.map (Int.castRingHom ℚ)).mulVec) :
      ∃ D : ℕ, 0 < D ∧ ∃ B : Matrix I J ℤ,
        ∀ θ : I → ℝ, ∀ i, (∑ j, (B i j:ℝ) * ∑ s, (A j s:ℝ)*θ s) = D*θ i := by
    classical
    let A' := A.map (Int.castRingHom ℚ)
    obtain ⟨g,hg⟩ := A'.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    let L := LinearMap.toMatrix' g
    have hL : L * A' = 1 := by
      have h := congrArg LinearMap.toMatrix' hg
      simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] using h
    obtain ⟨D,hD,v,hv⟩ := common_den (fun p : I × J => L p.1 p.2)
    let B : Matrix I J ℤ := Matrix.of (fun i j => v (i,j))
    have ent (i : I) (j : J) : (B i j:ℚ)=D*L i j := hv (i,j)
    have ident (i s : I) : (∑ j, (B i j:ℝ)*(A j s:ℝ)) = if i=s then D else 0 := by
      have e := congrArg (fun M : Matrix I I ℚ => M i s) hL
      change (∑ j, L i j * (A j s:ℚ)) = (1 : Matrix I I ℚ) i s at e
      have z : (∑ j, (B i j:ℚ)*(A j s:ℚ)) = (if i=s then (D:ℚ) else 0) := by
        simp_rw [ent,mul_assoc]
        rw [← mul_sum,e,Matrix.one_apply]
        split_ifs <;> simp
      exact_mod_cast z
    refine ⟨D,hD,B,?_⟩
    intro θ i
    simp_rw [mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← sum_mul,ident]
    simp

  let omegaD (d : ℕ) (t : ℝ) : ℝ :=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))

  let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
    Real.cos (pairing (tailN w) (tailN u)) *
      omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))

  let Design : Prop := ∀ n : ℕ, 0 < n → ∀ W : Finset (Fin (4+n) → ℤ),
      (∀ w ∈ W, head4 w ≠ 0) → ∀ e : ℝ, 0 < e →
      ∃ (h J : ℕ) (R : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ), 0 < h ∧ 0 < J ∧
      (∀ i, sim h (R i)) ∧
      (∀ S : Finset (Fin J), e*J < S.card →
        Function.Injective (Matrix.of (fun (j : S) i =>
          ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec) ∧
      ∀ u : Fin (4+n) → ℝ, ∀ w ∈ W, |avg (fun i => comparison w (pull (R i) u)) -
        omegaD (4+n) (lengthZ w*((h:ℝ)*Real.sqrt (sqR u)))| ≤ e

  have ortho_sq {I : Type} [Fintype I] [DecidableEq I] (H : Matrix.unitaryGroup I ℝ) (u : I → ℝ) :
      (∑ i, ((H.val *ᵥ u) i)^2) = ∑ i, (u i)^2 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp H.property
    have ht : H.val.transpose*H.val = 1 := by simpa [Matrix.star_eq_conjTranspose] using h
    change (∑ i, ((H.val *ᵥ u) i)^2) = _
    simp only [pow_two]
    change (H.val *ᵥ u) ⬝ᵥ (H.val *ᵥ u) = u ⬝ᵥ u
    rw [← Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,ht,Matrix.one_mulVec]

  have clear_orthogonal_family {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
      (H : J → Matrix.unitaryGroup I ℝ)
      (rat : ∀ k i j, ∃ q : ℚ, (H k).val i j = (q:ℝ)) :
      ∃ D : ℕ, 0 < D ∧ ∃ B : J → Matrix I I ℤ,
        (∀ k i j, (B k i j:ℝ) = D*(H k).val i j) ∧
        (∀ k (w : I → ℤ), (∑ t, ((B k *ᵥ w) t:ℝ)^2)=(D:ℝ)^2 * ∑ t, (w t:ℝ)^2) ∧
        ∀ k, Function.Injective ((B k).map (Int.castRingHom ℚ)).transpose.mulVec := by
    classical
    choose q hq using rat
    obtain ⟨D,hD,v,hv⟩ := common_den (fun t : J × I × I => q t.1 t.2.1 t.2.2)
    let B (k : J) : Matrix I I ℤ := Matrix.of (fun i j => v (k,i,j))
    have ent (k : J) (i j : I) : (B k i j:ℝ)=D*(H k).val i j := by
      rw [hq]
      exact_mod_cast hv (k,i,j)
    have dpos : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    refine ⟨D,hD,B,ent,?_,?_⟩
    · intro k w
      have e (t : I) : ((B k *ᵥ w) t:ℝ) = D*((H k).val *ᵥ (fun i => (w i:ℝ))) t := by
        simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,ent,mul_assoc,Finset.mul_sum]
      simp only [e,mul_pow,← Finset.mul_sum,ortho_sq]
    · intro k u u' hu
      have realEq (t : I) : ((H k).val.transpose *ᵥ (fun i => (u i:ℝ))) t =
          ((H k).val.transpose *ᵥ (fun i => (u' i:ℝ))) t := by
        have eq := congrFun hu t
        change ∑ j,(B k j t:ℚ)*u j=∑ j,(B k j t:ℚ)*u' j at eq
        have er : ∑ j,(B k j t:ℝ)*(u j:ℝ)=∑ j,(B k j t:ℝ)*(u' j:ℝ) := by exact_mod_cast eq
        simp only [ent,mul_assoc,← Finset.mul_sum] at er
        exact mul_left_cancel₀ dpos er
      have eq := congrArg ((H k).val.mulVec) (funext realEq)
      have ht : (H k).val * (H k).val.transpose=1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (H k).property
      simp only [Matrix.mulVec_mulVec,ht,Matrix.one_mulVec] at eq
      funext j
      exact_mod_cast congrFun eq j

  have large_fiber {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (S : Finset (I × J)) (b : ℝ) (hb : (Fintype.card I:ℝ)*b < S.card) :
      ∃ i : I, b < ((Finset.univ.filter (fun j => (i,j) ∈ S)).card:ℝ) := by
    classical
    by_contra! no
    have hsum := Finset.sum_le_sum (s:=univ) (fun i _ => no i)
    have eq : (∑ i : I, ((Finset.univ.filter (fun j : J => (i,j) ∈ S)).card:ℝ)) = S.card := by
      calc
        _ = ∑ i : I, ∑ j : J, if (i,j) ∈ S then (1:ℝ) else 0 := by simp
        _ = ∑ p : I × J, if p ∈ S then (1:ℝ) else 0 := (Fintype.sum_prod_type (fun p : I × J => if p ∈ S then (1:ℝ) else 0)).symm
        _ = _ := by simp
    rw [eq] at hsum
    have hh : (S.card:ℝ) ≤ (Fintype.card I:ℝ)*b := by simpa using hsum
    exact hb.not_ge hh

  have product_rank {D I J : Type} [Fintype D] [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (j₀ : D) (e : ℝ)
      (A : J → Matrix D D ℤ) (B : I → Matrix D D ℤ)
      (rank : ∀ S : Finset J, e*Fintype.card J < S.card →
        Function.Injective (Matrix.of (fun (j : S) i => (A j.val i j₀:ℚ))).mulVec)
      (inv : ∀ i, Function.Injective ((B i).map (Int.castRingHom ℚ)).transpose.mulVec) :
      ∀ S : Finset (I × J), e*Fintype.card (I × J) < S.card →
        Function.Injective (Matrix.of (fun (j : S) i => ((B j.val.1*A j.val.2) i j₀:ℚ))).mulVec := by
    classical
    intro S hS
    have hi' : (Fintype.card I:ℝ)*(e*Fintype.card J) < S.card := by
      simpa only [Fintype.card_prod,Nat.cast_mul,mul_left_comm] using hS
    obtain ⟨i,hi⟩ := large_fiber S _ hi'
    let U := Finset.univ.filter (fun j => (i,j) ∈ S)
    intro x y hxy
    apply inv i
    apply rank U hi
    funext j
    have hmem : (i,j.val) ∈ S := (Finset.mem_filter.mp j.property).2
    have val (w : D → ℚ) : (∑ t, (A j.val t j₀:ℚ)*((((B i).map (Int.castRingHom ℚ)).transpose *ᵥ w) t)) =
        ∑ t, ((B i*A j.val) t j₀:ℚ)*w t := by
      simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.map_apply,
        Int.coe_castRingHom,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro z _
      ring
    have h := congrFun hxy ⟨(i,j.val),hmem⟩
    change (∑ t, (A j.val t j₀:ℚ)*_) = (∑ t, (A j.val t j₀:ℚ)*_)
    rw [val x,val y]
    exact h

  have pull_product {I : Type} [Fintype I] (A B : Matrix I I ℤ) (θ : I → ℝ) :
      pull (B*A) θ = pull A (pull B θ) := by
    funext j
    simp only [pull,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro t _
    ring

  have pull_scaled_orthogonal {I : Type} [Fintype I] [DecidableEq I] (D : ℕ)
      (B : Matrix I I ℤ) (H : Matrix.unitaryGroup I ℝ)
      (hB : ∀ i j, (B i j:ℝ)=D*H.val i j) (u : I → ℝ) :
      pull B u = H.val.transpose *ᵥ (fun i => (D:ℝ)*u i) := by
    funext j
    simp only [pull,hB,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
    apply sum_congr rfl
    intro i _
    ring

  have ortho_transpose_sq {I : Type} [Fintype I] [DecidableEq I]
      (H : Matrix.unitaryGroup I ℝ) (u : I → ℝ) :
      sqR (H.val.transpose *ᵥ u) = sqR u := by
    exact ortho_sq (⟨_,Matrix.transpose_mem_unitaryGroup_iff.mpr H.property⟩ : Matrix.unitaryGroup I ℝ) u

  have sqR_scale {I : Type} [Fintype I] (r : ℝ) (u : I → ℝ) :
      sqR (fun i => r*u i) = r^2*sqR u := by simp [sqR,mul_pow,Finset.mul_sum]

  have realize_product {d k J : ℕ} [NeZero d] (h k₀ : ℕ) (e : ℝ)
      (A : Fin J → Matrix (Fin d) (Fin d) ℤ) (B : Fin k → Matrix (Fin d) (Fin d) ℤ)
      (hA : ∀ j, sim h (A j)) (hB : ∀ i, sim k₀ (B i))
      (rank : ∀ S : Finset (Fin J), e*J < S.card →
        Function.Injective (Matrix.of (fun (j : S) i => (A j.val i 0:ℚ))).mulVec)
      (hinv : ∀ i, Function.Injective ((B i).map (Int.castRingHom ℚ)).transpose.mulVec) :
      ∃ R : Fin (k*J) → Matrix (Fin d) (Fin d) ℤ, (∀ t, sim (k₀*h) (R t)) ∧
        (∀ S : Finset (Fin (k*J)), e*(k*J:ℕ) < S.card →
          Function.Injective (Matrix.of (fun (j : S) i => (R j.val i 0:ℚ))).mulVec) ∧
        ∀ f : Matrix (Fin d) (Fin d) ℤ → ℝ, avg (fun t => f (R t)) =
          avg (fun i => avg (fun j => f (B i*A j))) := by
    classical
    let E : Fin k × Fin J ≃ Fin (k*J) := finProdFinEquiv
    let R (t : Fin (k*J)) := B (E.symm t).1 * A (E.symm t).2
    refine ⟨R,fun t => sim_comp (hB _) (hA _),?_,?_⟩
    · intro S hS
      let U := S.map E.symm.toEmbedding
      have hcard : U.card=S.card := Finset.card_map _
      have h := product_rank (0:Fin d) e A B (by simpa using rank) hinv U
        (by simpa only [Fintype.card_prod,Fintype.card_fin,hcard] using hS)
      intro w w' hww'
      apply h
      funext j
      obtain ⟨t,ht,htj⟩ := Finset.mem_map.mp j.property
      have val := congrFun hww' ⟨t,ht⟩
      change (∑ i, ((B j.val.1*A j.val.2) i 0:ℚ)*w i) =
        ∑ i, ((B j.val.1*A j.val.2) i 0:ℚ)*w' i
      change E.symm t=j.val at htj
      rw [← htj]
      exact val
    · intro f
      rw [← avg_prod (fun t : Fin k × Fin J => f (B t.1*A t.2))]
      simp only [avg,Fintype.card_fin,Fintype.card_prod]
      rw [E.symm.sum_comp (fun t : Fin k × Fin J => f (B t.1*A t.2))]

  have reflection_projections_separate {d : ℕ} [NeZero d] (hd : 2 ≤ d)
      {ι : Type} [Fintype ι] (t : ι → ℚ) (ht : Function.Injective t)
      (hcard : 2 * (d-1) < Fintype.card ι) (w : Fin d → ℚ)
      (hz : ∀ j, w 0 * (∑ i : Fin d, (t j)^(2*i.val)) -
        2 * ∑ i : Fin d, w i * (t j)^i.val = 0) : w = 0 := by
    classical
    let A : ℚ[X] := ∑ i : Fin d, monomial (2*i.val) (w 0)
    let B : ℚ[X] := ∑ i : Fin d, monomial i.val (2*w i)
    have degA : A.natDegree ≤ 2*(d-1) :=
      natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (by have := i.isLt; omega)
    have degB : B.natDegree ≤ d-1 :=
      natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (by have := i.isLt; omega)
    have hAB : A = B := by
      apply sub_eq_zero.mp
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht ?_ ?_
      · intro j
        simp only [eval_sub, A, B, eval_finsetSum, eval_monomial, Finset.mul_sum, mul_assoc] at hz ⊢
        simpa [Finset.mul_sum, mul_assoc] using hz j
      · exact lt_of_le_of_lt ((natDegree_sub_le A B).trans (max_le degA (by omega))) hcard
    let last : Fin d := ⟨d-1, by omega⟩
    have acoeff : A.coeff (2*(d-1)) = w 0 := by
      rw [show A = _ from rfl, finsetSum_coeff]
      rw [Finset.sum_eq_single last]
      · simp [last]
      · intro i _ hi
        exact coeff_monomial_of_ne _ (by have : i.val ≠ last.val := fun h => hi (Fin.ext h)
                                         dsimp [last] at this; omega)
      · simp
    have wzero : w 0 = 0 := by
      rw [hAB, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt degB (by omega))] at acoeff
      exact acoeff.symm
    have hB : B = 0 := by rw [← hAB]; simp [A,wzero]
    funext j
    have cj := congrArg (fun p : ℚ[X] => p.coeff j.val) hB
    change B.coeff j.val = (0:ℚ[X]).coeff j.val at cj
    have cB : B.coeff j.val = 2 * w j := by
      rw [show B = _ from rfl, finsetSum_coeff, Finset.sum_eq_single j]
      · simp
      · intro i _ hne
        exact coeff_monomial_of_ne _ (fun h => hne (Fin.ext h.symm))
      · simp
    rw [cB, coeff_zero] at cj
    change w j = 0
    linarith

  have householder_norm {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
      (u w : ι → R) :
      let D := ∑ i, (u i)^2
      let A : Matrix ι ι R := fun i j => (if i=j then D else 0) - 2*u i*u j
      ∑ i, ((A *ᵥ w) i)^2 = D^2 * ∑ i, (w i)^2 := by
    classical
    dsimp only
    let D := ∑ i, (u i)^2
    let S := ∑ i, u i * w i
    have hrow (i : ι) :
        (∑ j, ((if i=j then D else 0) - 2*u i*u j)*w j) = D*w i - (2*u i)*S := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      simp [S, Finset.mul_sum, ite_mul, mul_assoc]
    change ∑ i, (∑ j, ((if i=j then D else 0)-2*u i*u j)*w j)^2 = _
    simp_rw [hrow]
    calc
      _ = ∑ i, (D^2*(w i)^2 - (4*D*S) * (u i*w i) + (4*S^2) * (u i)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
        change D^2 * _ - (4*D*S)*S + (4*S^2)*D = D^2 * _
        ring

  have common_scale_reflections {d : ℕ} [NeZero d] (hd : 2 ≤ d)
      {ι : Type} [Fintype ι] (t : ι → ℤ) (ht : Function.Injective t) :
      ∃ L : ℕ, 0 < L ∧ ∃ A : ι → Matrix (Fin d) (Fin d) ℤ,
        (∀ s (w : Fin d → ℤ), ∑ i, ((A s *ᵥ w) i)^2 = (L:ℤ)^2 * ∑ i, (w i)^2) ∧
        ∀ S : Finset ι, 2*(d-1) < S.card →
          Function.Injective ((Matrix.of fun (s : S) (i : Fin d) => (A s.val i 0:ℚ)).mulVec) := by
    classical
    let u (s : ι) (i : Fin d) := (t s)^i.val
    let D (s : ι) := ∑ i, (u s i)^2
    have hD (s : ι) : 0 < D s := by
      apply Finset.sum_pos' (fun i _ => sq_nonneg _)
      exact ⟨0,mem_univ _,by simp [u]⟩
    let c (s : ι) := ∏ j ∈ Finset.univ.erase s, D j
    have hc (s : ι) : 0 < c s := Finset.prod_pos fun j _ => hD j
    let Z := ∏ s, D s
    have hZ : 0 < Z := Finset.prod_pos fun s _ => hD s
    have hcD (s : ι) : c s * D s = Z := Finset.prod_erase_mul _ _ (mem_univ s)
    let A (s : ι) : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j =>
      c s * ((if i = j then D s else 0) - 2*u s i*u s j)
    have hscale : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg hZ.le
    refine ⟨Z.toNat, by omega, A, ?_, ?_⟩
    · intro s w
      have hh := householder_norm (u s) w
      let A' : Matrix (Fin d) (Fin d) ℤ := fun i j => (if i=j then D s else 0) - 2*u s i*u s j
      change ∑ i, ((A' *ᵥ w) i)^2 = (D s)^2 * ∑ i, (w i)^2 at hh
      have hrow (i : Fin d) : (A s *ᵥ w) i = c s * ((A' *ᵥ w) i) := by
        simp only [A,A',Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum,mul_assoc]
      simp only [hrow,mul_pow]
      rw [← Finset.mul_sum, hh, hscale, ← mul_assoc, ← mul_pow, hcD]
    · intro S hS
      let M : Matrix S (Fin d) ℚ := Matrix.of fun s i => (A s.val i 0:ℚ)
      change Function.Injective M.mulVec
      change Function.Injective M.toLin'
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      intro w hw
      refine reflection_projections_separate hd (fun s : S => (t s.val:ℚ)) ?_ (by simpa using hS) w ?_
      · intro a b hab
        change (t a.val:ℚ) = t b.val at hab
        exact Subtype.ext (ht (by exact_mod_cast hab))
      · intro j
        have e := congrFun hw j
        change (∑ i, (A j.val i 0:ℚ) * w i) = 0 at e
        have hcq : (c j.val:ℚ) ≠ 0 := by exact_mod_cast (hc j.val).ne'
        have hr (i : Fin d) : (A j.val i 0:ℚ) =
            (c j.val:ℚ) * ((if i=0 then (D j.val:ℚ) else 0) - 2*(t j.val:ℚ)^i.val) := by
          by_cases he : i=0 <;> simp [A,u,he]
        simp_rw [hr,mul_assoc] at e
        rw [← Finset.mul_sum] at e
        have e' := (mul_eq_zero.mp e).resolve_left hcq
        have hDq : (D j.val:ℚ) = ∑ i : Fin d, (t j.val:ℚ)^(2*i.val) := by
          simp only [D,u,Int.cast_sum,Int.cast_pow]
          apply Finset.sum_congr rfl
          intro i _
          rw [← pow_mul, Nat.mul_comm]
        simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
          Finset.mem_univ, if_true] at e'
        rw [← hDq, mul_comm (w 0)]
        convert e' using 2
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring

  have rank_energy {I J : Type} [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (A : Matrix J I ℤ)
      (hinj : Function.Injective (A.map (Int.castRingHom ℚ)).mulVec) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : I → ℝ) (δ : ℝ), 0 ≤ δ →
        (∀ j, (∑ i, (A j i:ℝ)*u i)^2 ≤ δ) → sqR u ≤ C*δ := by
    classical
    obtain ⟨D,hD,B,hB⟩ := integer_left_inverse A hinj
    let N := ∑ i, ∑ j, (B i j:ℝ)^2
    have hN : 0 ≤ N := by dsimp [N]; positivity
    refine ⟨N * (Fintype.card J : ℝ), by positivity, ?_⟩
    intro u δ _ hδ
    let y (j : J) := ∑ i, (A j i:ℝ)*u i
    have hy : ∑ j, y j ^ 2 ≤ (Fintype.card J:ℝ)*δ := by
      simpa using Finset.sum_le_sum (s:=univ) (fun j _ => hδ j)
    have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
    have one (i : I) : (u i)^2 ≤ (∑ j, (B i j:ℝ)^2)*((Fintype.card J:ℝ)*δ) := by
      have cs := sum_mul_sq_le_sq_mul_sq univ (fun j => (B i j:ℝ)) y
      change (∑ j, (B i j:ℝ)*∑ i, (A j i:ℝ)*u i)^2 ≤ _ at cs
      rw [hB,mul_pow] at cs
      calc
        (u i)^2 ≤ (D:ℝ)^2 * (u i)^2 := by
          exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
        _ ≤ _ := cs
        _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)
    simpa [sqR,N,← Finset.sum_mul,mul_assoc] using Finset.sum_le_sum (s:=univ) (fun i _ => one i)

  have rank_projection_sparse {I J : Type} [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (A : Matrix J I ℤ) (b : ℝ)
      (rank : ∀ S : Finset J, b < S.card →
        Function.Injective (Matrix.of (fun (j : S) i => (A j.val i:ℚ))).mulVec) :
      ∃ κ : ℝ, 0 < κ ∧ ∀ u : I → ℝ, 0 < sqR u →
        ((univ.filter (fun j => (∑ i, (A j i:ℝ)*u i)^2 ≤ κ*sqR u)).card:ℝ) ≤ b := by
    classical
    let K := {S : Finset J // b < S.card}
    have get (k : K) := rank_energy (Matrix.of (fun (j : k.val) i => A j.val i))
      (rank k.val k.property)
    choose C hC hc using get
    let M := 1+∑ k,C k
    have hM : 0 < M := by
      dsimp [M]
      linarith [sum_nonneg (s:=univ) (fun k _ => hC k)]
    refine ⟨M⁻¹,inv_pos.mpr hM,?_⟩
    intro u hu
    let S := univ.filter (fun j => (∑ i, (A j i:ℝ)*u i)^2 ≤ M⁻¹*sqR u)
    change (S.card:ℝ) ≤ b
    by_contra! big
    let k : K := ⟨S,big⟩
    have small (j : k.val) : (∑ i, (A j.val i:ℝ)*u i)^2 ≤ M⁻¹*sqR u :=
      (mem_filter.mp j.property).2
    have lower := hc k u (M⁻¹*sqR u) (by positivity) small
    have less : C k < M := by
      have := single_le_sum (s:=univ) (f:=C) (fun l _ => hC l) (mem_univ k)
      dsimp [M]
      linarith
    have coef : C k * M⁻¹ < 1 := by rwa [← div_eq_mul_inv,div_lt_one hM]
    linarith only [mul_lt_mul_of_pos_right coef hu, show sqR u ≤ (C k * M⁻¹)*sqR u by simpa [mul_assoc] using lower]

  have omegaD_abs_le_one (d : ℕ) (hd : 3 ≤ d) (t : ℝ) : |omegaD d t| ≤ 1 := by
    let a := ((d:ℝ)-3)/2
    let w (u:ℝ) := (1-u^2)^a
    have ha : 0 ≤ a := by
      dsimp [a]
      have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have wc : Continuous w := (Real.continuous_rpow_const ha).comp (show Continuous (fun u:ℝ => 1-u^2) by fun_prop)
    have cc : Continuous (fun u => Real.cos (2*Real.pi*t*u)*w u) := by fun_prop
    have hmass : 0 < ∫ u in (-1:ℝ)..1,w u := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on (wc.intervalIntegrable _ _)
      · intro u hu
        apply Real.rpow_pos_of_pos
        nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      · norm_num
    have non (u : ℝ) (hu : u ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ w u := by
      apply Real.rpow_nonneg
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
    change |(∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u)*w u)/(∫ u in (-1:ℝ)..1,w u)| ≤ 1
    rw [abs_div,abs_of_pos hmass,div_le_one hmass,abs_le]
    constructor
    · rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_mono_on (by norm_num) (wc.neg.intervalIntegrable _ _) (cc.intervalIntegrable _ _)
      intro u hu
      change -w u ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right (Real.neg_one_le_cos (2*Real.pi*t*u)) (non u hu)]
    · apply intervalIntegral.integral_mono_on (by norm_num) (cc.intervalIntegrable _ _) (wc.intervalIntegrable _ _)
      intro u hu
      exact mul_le_of_le_one_left (non u hu) (Real.cos_le_one _)

  have omegaD_uniform_tail {ι : Type} (d : ℕ) (hd : 3 ≤ d) (W : Finset ι)
      (L : ι → ℝ) (hL : ∀ w ∈ W, 0 < L w) (e : ℝ) (he : 0 < e) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ t, D ≤ t → ∀ w ∈ W, |omegaD d (L w*t)| ≤ e := by
    have ha : 0 ≤ ((d:ℝ)-3)/2 := by
      have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hc := (Real.continuous_rpow_const ha).comp (show Continuous (fun u : ℝ => 1-u^2) by fun_prop)
    have ht : Tendsto (omegaD d) atTop (𝓝 0) := by
      dsimp only [omegaD]
      simpa using (OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.decay _ hc).div_const
        (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
    have each (w : ι) (hw : w ∈ W) : ∀ᶠ t : ℝ in atTop, |omegaD d (L w*t)| ≤ e := by
      have h := (ht.comp (tendsto_id.const_mul_atTop (hL w hw))).norm
      simpa [Function.comp_def,Real.norm_eq_abs] using h.eventually_le_const (by simpa using he : ‖(0:ℝ)‖ < e)
    obtain ⟨D,hD⟩ := Filter.eventually_atTop.1 ((Finset.eventually_all W).mpr each)
    exact ⟨max 0 D,le_max_left _ _, fun t ht => hD t ((le_max_right _ _).trans ht)⟩

  have design_comparison_tail {n J : ℕ} (hJ : 0 < J)
      (R : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ)
      (W : Finset (Fin (4+n) → ℤ)) (hW : ∀ w ∈ W, head4 w ≠ 0)
      (e : ℝ) (he : 0 < e)
      (rank : ∀ S : Finset (Fin J), e*J < S.card →
        Function.Injective (Matrix.of (fun (j : S) i =>
          ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec) :
      ∃ T : ℝ, 0 < T ∧ ∀ u : Fin (4+n) → ℝ, T ≤ sqR u → ∀ w ∈ W,
        |avg (fun j => comparison w (pull (R j) u))| ≤ 2*e := by
    classical
    let A := Matrix.of (fun (j:Fin J) i => R j i (finSumFinEquiv (Sum.inl (0:Fin 4))))
    obtain ⟨κ,hκ,hsparse⟩ := rank_projection_sparse A (e*J) rank
    have hL (w : Fin (4+n) → ℤ) (hw : w ∈ W) : 0 < lengthZ (head4 w) := by
      apply Real.sqrt_pos.mpr
      apply Finset.sum_pos'
      · exact fun i _ => sq_nonneg _
      · obtain ⟨i,hi⟩ := Function.ne_iff.mp (hW w hw)
        exact ⟨i,mem_univ _,sq_pos_of_ne_zero (by change ((head4 w i : ℤ):ℝ) ≠ 0; exact_mod_cast (show head4 w i ≠ 0 from hi))⟩
    obtain ⟨D,hD,far⟩ := omegaD_uniform_tail 4 (by decide) W (fun w => lengthZ (head4 w)) hL e he
    refine ⟨D^2/κ+1,by positivity,?_⟩
    intro u hu w hw
    let B := univ.filter (fun j => (∑ i, (A j i:ℝ)*u i)^2 ≤ κ*sqR u)
    have hq : 0 < sqR u := lt_of_lt_of_le (by positivity) hu
    have hb : (B.card:ℝ) ≤ e*J := hsparse u hq
    have : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
    apply sparse_avg B e he.le _ _ _ (by simpa using hb)
    · intro j
      dsimp only [comparison]
      rw [abs_mul]
      exact mul_le_one₀ (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (abs_nonneg _)
        (omegaD_abs_le_one 4 (by decide) _)
    · intro j hj
      have hp : κ*sqR u < (∑ i, (A j i:ℝ)*u i)^2 := by
        simpa only [B,mem_filter,Finset.mem_univ,true_and,not_le] using hj
      have hfirst : (∑ i, (A j i:ℝ)*u i)^2 ≤ sqR (head4 (pull (R j) u)) := by
        exact single_le_sum (s:=univ) (f:=fun r:Fin 4 => (head4 (pull (R j) u) r)^2)
          (fun r _ => sq_nonneg _) (mem_univ 0)
      have hrad : D ≤ Real.sqrt (sqR (head4 (pull (R j) u))) := by
        apply Real.le_sqrt_of_sq_le
        have h1 : D^2/κ ≤ sqR u := by linarith
        have h2 := (div_le_iff₀ hκ).mp h1
        linarith
      dsimp only [comparison]
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)).trans
        (far _ hrad w hw)

  let BoundedAngular : Prop := ∀ n : ℕ, 0 < n → ∀ L J : ℕ, 0 < L → 0 < J →
      ∀ A : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ, (∀ l, sim L (A l)) →
      ∀ W : Finset (Fin (4+n) → ℤ), ∀ T e : ℝ, 0 < T → 0 < e →
      ∃ (k : ℕ) (H : Fin k → Matrix.unitaryGroup (Fin (4+n)) ℝ), 0 < k ∧
        (∀ i s t, ∃ q : ℚ, (H i).val s t=(q:ℝ)) ∧
        ∀ u : Fin (4+n) → ℝ, sqR u ≤ T → ∀ w ∈ W,
          |avg (fun i => avg (fun l => comparison w (pull (A l) ((H i).val.transpose *ᵥ u)))) -
           omegaD (4+n) (lengthZ w*(L*Real.sqrt (sqR u)))| ≤ e

  have design_of_bounded (bounded : BoundedAngular) : Design := by
    classical
    intro n hn W hw ε hε
    let e := ε/4
    have he : 0 < e := by dsimp [e]; positivity
    obtain ⟨J,hJ⟩ := exists_nat_gt ((2*(4+n-1):ℕ)/e)
    have nump : (0:ℝ) < ((2*(4+n-1):ℕ):ℝ) := by exact_mod_cast (show 0 < 2*(4+n-1) by omega)
    have jR : 0 < (J:ℝ) := (div_pos nump he).trans hJ
    have Jpos : 0 < J := by exact_mod_cast jR
    have : NeZero J := ⟨Jpos.ne'⟩
    obtain ⟨L,hL,A,hsim,hrank⟩ := common_scale_reflections (d:=4+n) (by omega)
      (fun i : Fin J => (i.val:ℤ)) (fun i j h => Fin.ext (by change (i.val:ℤ) = (j.val:ℤ) at h; exact_mod_cast h))
    have hsim' (l : Fin J) : sim L (A l) := fun w => by exact_mod_cast hsim l w
    have rank (S : Finset (Fin J)) (hs : e*J < S.card) :
        Function.Injective (Matrix.of (fun (j : S) i =>
          ((A j.val i (0:Fin (4+n))):ℚ))).mulVec := by
      apply hrank
      have lo := (div_lt_iff₀ he).mp hJ
      exact_mod_cast (show ((2*(4+n-1):ℕ):ℝ)<S.card by linarith)
    have f0 : finSumFinEquiv (Sum.inl (0:Fin 4)) = (0:Fin (4+n)) := Fin.ext rfl
    obtain ⟨T₀,hT₀,tail⟩ := design_comparison_tail Jpos A W hw e he (by simpa only [f0] using rank)
    have wpos (w : Fin (4+n) → ℤ) (h : w ∈ W) : 0 < lengthZ w := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (hw w h)
      apply Real.sqrt_pos.mpr
      apply Finset.sum_pos' (fun i _ => sq_nonneg _)
      refine ⟨finSumFinEquiv (Sum.inl i),mem_univ _,sq_pos_of_ne_zero ?_⟩
      change (w (finSumFinEquiv (Sum.inl i)):ℝ) ≠ 0
      exact_mod_cast (show w (finSumFinEquiv (Sum.inl i))≠0 from hi)
    obtain ⟨D,hD,decay⟩ := omegaD_uniform_tail (4+n) (by omega) W lengthZ wpos e he
    let T := max T₀ (D^2)
    have hTp : 0 < T := hT₀.trans_le (le_max_left _ _)
    obtain ⟨k,H,hk,hRat,compact⟩ := bounded n hn L J hL Jpos A hsim' W T e hTp he
    have : NeZero k := ⟨hk.ne'⟩
    obtain ⟨M,hM,B,hEnt,hB,hinv⟩ := clear_orthogonal_family H hRat
    obtain ⟨R,hnorm,hrank',heq⟩ := realize_product L M e A B hsim' hB rank hinv
    refine ⟨M*L,k*J,R,Nat.mul_pos hM hL,Nat.mul_pos hk Jpos,hnorm,?_,?_⟩
    · intro S hS
      rw [f0]
      apply hrank'
      have hp : 0 ≤ ((k*J:ℕ):ℝ) := by positivity
      have eε : e ≤ ε := by dsimp [e]; linarith
      exact (mul_le_mul_of_nonneg_right eε hp).trans_lt hS
    intro u w hmem
    let v (s : Fin (4+n)) := (M:ℝ)*u s
    have pullB (i : Fin k) : pull (B i) u = (H i).val.transpose *ᵥ v :=
      pull_scaled_orthogonal M _ _ (hEnt i) u
    have rad : (M*L:ℕ)*Real.sqrt (sqR u) = (L:ℝ)*Real.sqrt (sqR v) := by
      change ((M*L:ℕ):ℝ)*_ = (L:ℝ)*Real.sqrt (sqR (fun s => (M:ℝ)*u s))
      rw [sqR_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
      push_cast
      ring
    rw [heq (fun C => comparison w (pull C u)),rad]
    simp only [pull_product,pullB]
    by_cases hbound : sqR v ≤ T
    · have h := compact v hbound w hmem
      exact h.trans (by dsimp [e]; linarith)
    · have hlarge : T ≤ sqR v := le_of_not_ge hbound
      have hq : T₀ ≤ sqR v := (le_max_left _ _).trans hlarge
      have absavg := avg_abs_le (fun i : Fin k => avg (fun l => comparison w (pull (A l) ((H i).val.transpose *ᵥ v)))) (2*e)
        (fun i => tail _ (by rwa [ortho_transpose_sq]) w hmem)
      have hdsq : D^2 ≤ sqR v := (le_max_right _ _).trans hlarge
      have hroot : D ≤ Real.sqrt (sqR v) := Real.le_sqrt_of_sq_le hdsq
      have hLR : (1:ℝ) ≤ L := by exact_mod_cast hL
      have htime := hroot.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hLR)
      have hdecay := decay _ htime w hmem
      refine (abs_sub _ _).trans ?_
      dsimp only [e] at absavg hdecay
      linarith only [absavg,hdecay,hε]
  exact design_of_bounded integralEstimate
end

open Finset Matrix MeasureTheory Set Filter
open scoped Classical Topology

end Davies704ShellR2.Design

open Finset Matrix

namespace OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1_H2_R2

def H1 : Prop :=
  let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
    2*Real.pi*∑ i, (w i:ℝ)*θ i
  let phase {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
    Real.cos (pairing w θ)
  let avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
    (1/(Fintype.card I:ℝ))*∑ i, f i
  let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2
  let QInt := Quaternion ℤ
  let coordsEquiv := Quaternion.equivProd ℤ
  let quatShell (N : ℕ) : Finset QInt :=
    let I := Finset.Icc (-(N:ℤ)) (N:ℤ)
    ((I ×ˢ (I ×ˢ (I ×ˢ I))).map coordsEquiv.symm.toEmbedding).filter (fun q => Quaternion.normSq q=N)
  let fourCoordinates (q : Quaternion ℤ) : Fin 4 → ℤ := ![q.re,q.imI,q.imJ,q.imK]
  let FourSquareShell (p : ℕ) := ↥(quatShell (p^2))
  let scalarShellAverage (p : ℕ) (θ : Fin 4 → ℝ) : ℝ :=
    avg (fun z : FourSquareShell p => phase (fourCoordinates z.val) θ)
  ∀ (e : ℝ), 0 < e → ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 < C ∧
      ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → 2 < p → ∀ θ : Fin 4 → ℝ,
      (∀ z : Fin 4 → ℤ, (C/p)^2 ≤ sqR (fun i => θ i-(z i:ℝ)/q)) → |scalarShellAverage p θ| ≤ e

/-- Equal-weight rational quadrature for the genuine four-dimensional cosine average,
with one family uniform in both the frequency vector and the unit direction. -/
def H2 : Prop :=
  let sq (u : Fin 4 → ℝ) := ∑ j, (u j)^2
  let omega4 (r : ℝ) :=
    (∫ x in (-1:ℝ)..1, Real.cos (2*Real.pi*r*x)*(1-x^2)^(((4:ℝ)-3)/2)) /
    (∫ x in (-1:ℝ)..1, (1-x^2)^(((4:ℝ)-3)/2))
  ∀ T e : ℝ, 0 < T → 0 < e → ∃ n : ℕ, 0 < n ∧
    ∃ O : Fin n → Matrix.unitaryGroup (Fin 4) ℝ,
      (∀ i k j, ∃ q : ℚ, (O i).val k j = (q:ℝ)) ∧
      ∀ u v : Fin 4 → ℝ, sq u ≤ T → sq v = 1 →
        |(n:ℝ)⁻¹ * ∑ i, Real.cos (2*Real.pi*(∑ k, u k * ((O i).val *ᵥ v) k)) -
          omega4 (Real.sqrt (sq u))| ≤ e

end OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1_H2_R2

namespace OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1_H2_R2

open Finset Matrix MeasureTheory Set Filter
open scoped Classical Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem main : H1 → H2 → OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H2 := by
  classical
  intro minor cubature
  let Vec4 := Fin 4 → ℝ

  let ZVec4 := Fin 4 → ℤ

  let sqVec (u : Vec4) : ℝ := ∑ i, (u i)^2

  let omega4 (r : ℝ) : ℝ :=
    (∫ x in (-1:ℝ)..1, Real.cos (2*Real.pi*r*x) * (1-x^2)^(((4:ℝ)-3)/2)) /
    (∫ x in (-1:ℝ)..1, (1-x^2)^(((4:ℝ)-3)/2))

  let phase4 (v : ZVec4) (θ : Vec4) : ℝ :=
    Real.cos (2*Real.pi*∑ j, (v j:ℝ)*θ j)

  let shellMean {I : Type} [Fintype I] (v : I → ZVec4) (θ : Vec4) : ℝ :=
    (1/(Fintype.card I:ℝ))*∑ i, phase4 (v i) θ

  let integerSphere {I : Type} (r : ℕ) (v : I → ZVec4) : Prop :=
    ∀ i, ∑ j, (v i j)^2 = (r:ℤ)^2

  let gridFar (q : ℕ) (C : ℝ) (r : ℕ) (θ : Vec4) : Prop :=
    ∀ z : ZVec4, (C/(r:ℝ))^2 ≤ sqVec (fun i => θ i - (z i:ℝ)/q)

  let MinorShell : Prop := ∀ e : ℝ, 0 < e →
    ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 < C ∧ ∀ M : ℝ,
      ∃ (r N : ℕ) (x : Fin N → ZVec4),
        M < r ∧ 0 < r ∧ 0 < N ∧ integerSphere r x ∧
        ∀ θ, gridFar q C r θ → |shellMean x θ| ≤ e

  let SmoothShell : Prop := ∀ e : ℝ, 0 < e →
    ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 < C ∧ ∀ T M : ℝ,
      ∃ (r N : ℕ) (x : Fin N → ZVec4),
        M < r ∧ 0 < r ∧ 0 < N ∧ integerSphere r x ∧
        (∀ u : Vec4, sqVec u ≤ T →
          |shellMean x (fun k => u k/(r:ℝ)) - omega4 (Real.sqrt (sqVec u))| ≤ e) ∧
        ∀ θ, gridFar q C r θ → |shellMean x θ| ≤ e

  have engine_from_smooth (hs : SmoothShell) :
      OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H2 := by
    classical
    have hdesign := Davies704ShellR2.Design.finite_design_of_bounded Davies704ShellR2.Design.bounded_angular
    let quatLeft (x : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
      !![x 0, -x 1, -x 2, -x 3;
         x 1, x 0, -x 3, x 2;
         x 2, x 3, x 0, -x 1;
         x 3, -x 2, x 1, x 0]

    have quat_sim (x w : Fin 4 → ℤ) :
        (∑ i, ((quatLeft x *ᵥ w) i)^2) = (∑ i, (x i)^2)*(∑ i, (w i)^2) := by
      simp [quatLeft,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
      ring

    let quatBlock (n p : ℕ) (x : Fin 4 → ℤ) : Matrix (Fin 4 ⊕ Fin n) (Fin 4 ⊕ Fin n) ℤ :=
      Matrix.fromBlocks (quatLeft x) 0 0 (Matrix.diagonal (fun _ => (p:ℤ)))

    let quatMatrix (n p : ℕ) (x : Fin 4 → ℤ) : Matrix (Fin (4+n)) (Fin (4+n)) ℤ :=
      (quatBlock n p x).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

    have block_sim (n p : ℕ) (x : Fin 4 → ℤ)
        (hn : (∑ i, (x i)^2)=(p:ℤ)^2) (w : Fin 4 ⊕ Fin n → ℤ) :
        (∑ i, ((quatBlock n p x *ᵥ w) i)^2) = (p:ℤ)^2*(∑ i, (w i)^2) := by
      dsimp only [quatBlock]
      rw [Matrix.fromBlocks_mulVec]
      simp only [zero_mulVec,add_zero,zero_add,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
        Matrix.mulVec_diagonal,mul_pow,← Finset.mul_sum,quat_sim,hn,mul_add]
      rfl

    have quatMatrix_sim (n p : ℕ) (x : Fin 4 → ℤ)
        (hn : (∑ i, (x i)^2)=(p:ℤ)^2) (w : Fin (4+n) → ℤ) :
        (∑ i, (((quatMatrix n p x *ᵥ w) i:ℤ):ℝ)^2) =
          (p:ℝ)^2*(∑ i, (w i:ℝ)^2) := by
      suffices h : (∑ i, ((quatMatrix n p x *ᵥ w) i)^2) = (p:ℤ)^2*(∑ i, (w i)^2) by
        exact_mod_cast h
      dsimp only [quatMatrix]
      rw [Matrix.submatrix_mulVec_equiv]
      have a := block_sim n p x hn (w ∘ finSumFinEquiv)
      calc
        _ = ∑ i, ((quatBlock n p x *ᵥ (w ∘ finSumFinEquiv)) i)^2 :=
          finSumFinEquiv.symm.sum_comp _
        _ = _ := a.trans (congrArg (fun z : ℤ => (p:ℤ)^2*z) (finSumFinEquiv.sum_comp (fun i => (w i)^2)))

    have phase_transpose {ι : Type} [Fintype ι] (A : Matrix ι ι ℤ)
        (w : ι → ℤ) (θ : ι → ℝ) :
        ∑ i, ((A *ᵥ w) i:ℝ)*θ i = ∑ j, (w j:ℝ)*(∑ i, (A i j:ℝ)*θ i) := by
      simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      ring

    let head4 {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin 4) : R :=
      v (finSumFinEquiv (Sum.inl i))

    let tailN {R : Type} {n : ℕ} (v : Fin (4+n) → R) (i : Fin n) : R :=
      v (finSumFinEquiv (Sum.inr i))

    let pairing {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
      2*Real.pi*∑ i, (w i:ℝ)*θ i

    let phase {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) : ℝ :=
      Real.cos (pairing w θ)

    have quat_pairing (n p : ℕ) (x : Fin 4 → ℤ) (w : Fin (4+n) → ℤ) (θ : Fin (4+n) → ℝ) :
        pairing (quatMatrix n p x *ᵥ w) θ =
          pairing (quatLeft x *ᵥ head4 w) (head4 θ) + p*pairing (tailN w) (tailN θ) := by
      dsimp only [pairing]
      dsimp only [quatMatrix]
      rw [Matrix.submatrix_mulVec_equiv]
      simp only [Equiv.symm_symm,Function.comp_apply]
      rw [← finSumFinEquiv.sum_comp (fun i : Fin (4+n) =>
        (((quatBlock n p x *ᵥ (w ∘ finSumFinEquiv)) (finSumFinEquiv.symm i)):ℝ)*θ i)]
      simp only [Equiv.symm_apply_apply,Fintype.sum_sum_type,quatBlock,Matrix.fromBlocks_mulVec,
        zero_mulVec,add_zero,zero_add,Sum.elim_inl,Sum.elim_inr,Matrix.mulVec_diagonal,
        Int.cast_mul,Int.cast_natCast,Function.comp_apply,head4,tailN]
      change _ = 2 * Real.pi * (∑ i, ((quatLeft x *ᵥ ((w ∘ finSumFinEquiv) ∘ Sum.inl)) i:ℝ) * θ (finSumFinEquiv (Sum.inl i))) + _
      simp_rw [mul_assoc (p:ℝ),← mul_sum]
      ring

    have quatLeft_neg (x : Fin 4 → ℤ) : quatLeft (-x) = -quatLeft x := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [quatLeft]

    have pairing_neg {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) :
        pairing (-w) θ = -pairing w θ := by simp [pairing]

    have quat_cos_pair (n p : ℕ) (x : Fin 4 → ℤ) (w : Fin (4+n) → ℤ) (θ : Fin (4+n) → ℝ) :
        phase (quatMatrix n p x *ᵥ w) θ + phase (quatMatrix n p (-x) *ᵥ w) θ =
        2 * phase (quatLeft x *ᵥ head4 w) (head4 θ) *
          Real.cos (p*pairing (tailN w) (tailN θ)) := by
      simp only [phase,quat_pairing,quatLeft_neg,Matrix.neg_mulVec,pairing_neg,Real.cos_add,
        Real.cos_neg,Real.sin_neg]
      ring

    have symmetric_realization {I α : Type} [Fintype I] [Fintype α] [Nonempty α]
        (p : ℕ) (A : α → Matrix I I ℤ)
        (norm : ∀ a (w : I → ℤ), (∑ i, ((A a *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i, (w i:ℝ)^2)) :
        ∃ (j : ℕ) (G : Fin j → Matrix I I ℤ) (neg : Fin j → Fin j), 0 < j ∧
          Function.Involutive neg ∧ (∀ i, G (neg i) = -(G i)) ∧
          (∀ i (w : I → ℤ), (∑ t, ((G i *ᵥ w) t:ℝ)^2) = (p:ℝ)^2*(∑ t, (w t:ℝ)^2)) ∧
          ∀ (w : I → ℤ) (θ : I → ℝ),
            (1/(j:ℝ))*(∑ i, phase (G i *ᵥ w) θ) =
            (1/(Fintype.card α:ℝ))*(∑ a, phase (A a *ᵥ w) θ) := by
      classical
      let e := (Fintype.equivFin (α ⊕ α)).symm
      let f : α ⊕ α → Matrix I I ℤ := Sum.elim A (fun a => -A a)
      let neg (i : Fin (Fintype.card (α ⊕ α))) := e.symm ((e i).swap)
      refine ⟨_,fun i => f (e i),neg,Fintype.card_pos,?_,?_,?_,?_⟩
      · intro i
        simp [neg]
      · intro i
        dsimp [neg]
        rw [Equiv.apply_symm_apply]
        cases e i <;> simp [f]
      · intro i w
        change (∑ t, ((f (e i) *ᵥ w) t:ℝ)^2) = _
        rcases h : e i with a|a
        · exact norm a w
        · simpa [f,Matrix.neg_mulVec] using norm a w
      · intro w θ
        rw [e.sum_comp (fun v => phase (f v *ᵥ w) θ)]
        simp only [Fintype.card_sum,Fintype.sum_sum_type,f,Sum.elim_inl,Sum.elim_inr,
          Matrix.neg_mulVec,phase,pairing_neg,Real.cos_neg,Nat.cast_add]
        have nz : (Fintype.card α:ℝ) ≠ 0 := by positivity
        field_simp

    let avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
      (1/(Fintype.card I:ℝ))*∑ i, f i

    let pull {I : Type} [Fintype I] (A : Matrix I I ℤ) (θ : I → ℝ) (j : I) : ℝ :=
      ∑ i, (A i j:ℝ)*θ i

    let sim {I : Type} [Fintype I] (p : ℕ) (A : Matrix I I ℤ) : Prop :=
      ∀ w : I → ℤ, (∑ i, ((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i, (w i:ℝ)^2)

    have sim_comp {I : Type} [Fintype I] {p q : ℕ} {A B : Matrix I I ℤ}
        (hA : sim p A) (hB : sim q B) : sim (p*q) (A*B) := by
      intro w
      rw [← Matrix.mulVec_mulVec,hA,hB,Nat.cast_mul,mul_pow,mul_assoc]

    have phase_pull {I : Type} [Fintype I] (A : Matrix I I ℤ) (w : I → ℤ) (θ : I → ℝ) :
        phase (A *ᵥ w) θ = phase w (pull A θ) := by
      simp only [phase,pairing,pull,phase_transpose]

    have avg_prod {I J : Type} [Fintype I] [Fintype J] (f : I × J → ℝ) :
        avg f = avg (fun i => avg (fun j => f (i,j))) := by
      simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← mul_sum]
      ring

    have avg_abs_le {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (a : ℝ)
        (h : ∀ i, |f i| ≤ a) : |avg f| ≤ a := by
      have hp : (0:ℝ) < Fintype.card I := by positivity
      dsimp only [avg]
      rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
      calc
        _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : I, a := sum_le_sum (fun i _ => h i)
        _ = _ := by simp [mul_comm]

    have realize_kernel {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
        (n h p : ℕ) (R : ι → Matrix (Fin (4+n)) (Fin (4+n)) ℤ) (x : κ → Fin 4 → ℤ)
        (hR : ∀ i, sim h (R i)) (hx : ∀ j, (∑ s, (x j s)^2)=(p:ℤ)^2) :
        ∃ (j : ℕ) (G : Fin j → Matrix (Fin (4+n)) (Fin (4+n)) ℤ) (neg : Fin j → Fin j),
          0 < j ∧ Function.Involutive neg ∧ (∀ i, G (neg i) = -(G i)) ∧ (∀ i, sim (h*p) (G i)) ∧
          ∀ (w : Fin (4+n) → ℤ) (θ : Fin (4+n) → ℝ),
            avg (fun i => phase (G i *ᵥ w) θ) =
              avg (fun i => (Real.cos (p*pairing (tailN w) (tailN (pull (R i) θ)))) *
                avg (fun j => phase (quatLeft (x j) *ᵥ head4 w) (head4 (pull (R i) θ)))) := by
      classical
      let M (a : ι × κ × Bool) := R a.1 * quatMatrix n p (if a.2.2 then -(x a.2.1) else x a.2.1)
      have hn (a : ι × κ × Bool) : sim (h*p) (M a) := by
        apply sim_comp (hR a.1)
        apply quatMatrix_sim
        split <;> simpa using hx a.2.1
      obtain ⟨j,G,neg,hj,inv,hs,hnorm,he⟩ := symmetric_realization (h*p) M hn
      refine ⟨j,G,neg,hj,inv,hs,hnorm,?_⟩
      intro w θ
      change (1/(Fintype.card (Fin j):ℝ))*_ = _
      rw [Fintype.card_fin,he]
      change avg (fun i => phase (M i *ᵥ w) θ) = _
      rw [avg_prod]
      congr 1
      funext i
      rw [avg_prod]
      have piece (k : κ) :
          avg (fun z : Bool => phase (M (i,k,z) *ᵥ w) θ) =
          Real.cos (p*pairing (tailN w) (tailN (pull (R i) θ))) *
            phase (quatLeft (x k) *ᵥ head4 w) (head4 (pull (R i) θ)) := by
        dsimp only [avg]
        rw [Fintype.card_bool,Fintype.sum_bool]
        change (1/(2:ℝ))*(phase ((R i*quatMatrix n p (-(x k))) *ᵥ w) θ +
          phase ((R i*quatMatrix n p (x k)) *ᵥ w) θ) = _
        rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,phase_pull (R i),phase_pull (R i)]
        have h := quat_cos_pair n p (x k) w (pull (R i) θ)
        linarith only [h]
      simp_rw [piece]
      simp only [avg,← Finset.mul_sum]
      ring

    let sqR {I : Type} [Fintype I] (u : I → ℝ) : ℝ := ∑ i, (u i)^2

    let lengthZ {I : Type} [Fintype I] (w : I → ℤ) : ℝ :=
      Real.sqrt (sqR (fun i => (w i:ℝ)))

    have phase_integer_shift {I : Type} [Fintype I] (w z : I → ℤ) (θ : I → ℝ) :
        phase w (fun i => θ i-(z i:ℝ)) = phase w θ := by
      let k : ℤ := ∑ i, w i*z i
      have h : pairing w (fun i => θ i-(z i:ℝ)) = pairing w θ - (k:ℝ)*(2*Real.pi) := by
        simp only [k,pairing,mul_sub,sum_sub_distrib,Int.cast_sum,Int.cast_mul]
        ring
      dsimp only [phase]
      rw [h,Real.cos_sub_int_mul_two_pi]

    have avg_sub {I : Type} [Fintype I] (f g : I → ℝ) :
        avg f - avg g = avg (fun i => f i-g i) := by simp [avg,sum_sub_distrib,mul_sub]

    have sparse_avg {I : Type} [Fintype I] [Nonempty I] (B : Finset I) (e : ℝ) (he : 0 ≤ e)
        (f : I → ℝ) (all : ∀ i, |f i| ≤ 1) (outside : ∀ i ∉ B, |f i| ≤ e)
        (sparse : (B.card:ℝ) ≤ e*Fintype.card I) : |avg f| ≤ 2*e := by
      classical
      have hp : 0 < (Fintype.card I:ℝ) := by positivity
      have point (i : I) : |f i| ≤ e + (if i ∈ B then 1 else 0) := by
        by_cases h : i ∈ B
        · rw [if_pos h]; linarith [all i]
        · simpa [h] using outside i h
      have sum := Finset.sum_le_sum (s:=univ) (fun i _ => point i)
      simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole,
        filter_mem_eq_inter,Finset.univ_inter] at sum
      dsimp only [avg]
      rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
      have tri := abs_sum_le_sum_abs (s:=univ) (f:=f)
      nlinarith only [tri,sum,sparse]

    have head_pull_bound {ι : Type} [Fintype ι] (n : ℕ)
        (R : ι → Matrix (Fin (4+n)) (Fin (4+n)) ℤ) :
        ∃ K : ℝ, 0 < K ∧ ∀ i (θ : Fin (4+n) → ℝ),
          sqR (head4 (pull (R i) θ)) ≤ K*sqR θ := by
      let row (i : ι) := ∑ a : Fin 4, ∑ s, (R i s (finSumFinEquiv (Sum.inl a)):ℝ)^2
      have non (i : ι) : 0 ≤ row i := by dsimp [row]; positivity
      refine ⟨1+∑ i,row i,by linarith [sum_nonneg (s:=univ) (fun i _ => non i)],?_⟩
      intro i θ
      have ei := single_le_sum (s:=univ) (f:=row) (fun a _ => non a) (mem_univ i)
      calc
        _ ≤ row i * sqR θ := by
          dsimp [sqR,head4,pull,row]
          rw [sum_mul]
          exact sum_le_sum (fun a _ => sum_mul_sq_le_sq_mul_sq univ _ _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by dsimp [sqR]; positivity)

    have pull_scale {I : Type} [Fintype I] (A : Matrix I I ℤ) (θ : I → ℝ) (p : ℝ) :
        pull A (fun j => p*θ j) = fun j => p*pull A θ j := by
      funext j
      simp only [pull,mul_sum]
      apply sum_congr rfl
      intro i _
      ring

    have pairing_scale {I : Type} [Fintype I] (w : I → ℤ) (θ : I → ℝ) (p : ℝ) :
        pairing w (fun j => p*θ j) = p*pairing w θ := by
      dsimp only [pairing]
      simp_rw [mul_left_comm (w _:ℝ) p,← mul_sum]
      ring

    have pullback_grid {I J : Type} [Fintype I] [Fintype J]
        (D q : ℕ) (hD : 0 < D) (hq : 0 < q)
        (T : I → J → ℤ) (θ : I → ℝ) (y : J → ℝ)
        (hinv : ∀ i, ∑ j, (T i j:ℝ)*y j = (D:ℝ)*θ i)
        (z : J → ℤ) :
        ∃ v : I → ℤ, (∑ i, (θ i - (v i:ℝ)/(D*q:ℕ))^2) ≤
          ((∑ i, ∑ j, (T i j:ℝ)^2)/(D:ℝ)^2) *
            ∑ j, (y j - (z j:ℝ)/q)^2 := by
      classical
      let v (i : I) : ℤ := ∑ j, T i j * z j
      let e (j : J) := y j - (z j:ℝ)/q
      have dR : (0:ℝ) < D := by exact_mod_cast hD
      have qR : (0:ℝ) < q := by exact_mod_cast hq
      have coord (i : I) :
          θ i - (v i:ℝ)/(D*q:ℕ) = (∑ j, (T i j:ℝ)*e j)/D := by
        simp only [e,mul_sub,← mul_div_assoc,sum_sub_distrib,← sum_div,hinv]
        dsimp [v]
        push_cast
        field_simp
      refine ⟨v,?_⟩
      simp_rw [coord,div_pow]
      rw [← sum_div,div_mul_eq_mul_div,sum_mul]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      exact sum_mul_sq_le_sq_mul_sq univ (fun j => (T i j:ℝ)) e

    have common_den {ι : Type} [Fintype ι] (r : ι → ℚ) :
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

    have integer_left_inverse {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : Matrix J I ℤ) (hinj : Function.Injective (A.map (Int.castRingHom ℚ)).mulVec) :
        ∃ D : ℕ, 0 < D ∧ ∃ B : Matrix I J ℤ,
          ∀ θ : I → ℝ, ∀ i, (∑ j, (B i j:ℝ) * ∑ s, (A j s:ℝ)*θ s) = D*θ i := by
      classical
      let A' := A.map (Int.castRingHom ℚ)
      obtain ⟨g,hg⟩ := A'.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
      let L := LinearMap.toMatrix' g
      have hL : L * A' = 1 := by
        have h := congrArg LinearMap.toMatrix' hg
        simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] using h
      obtain ⟨D,hD,v,hv⟩ := common_den (fun p : I × J => L p.1 p.2)
      let B : Matrix I J ℤ := Matrix.of (fun i j => v (i,j))
      have ent (i : I) (j : J) : (B i j:ℚ)=D*L i j := hv (i,j)
      have ident (i s : I) : (∑ j, (B i j:ℝ)*(A j s:ℝ)) = if i=s then D else 0 := by
        have e := congrArg (fun M : Matrix I I ℚ => M i s) hL
        change (∑ j, L i j * (A j s:ℚ)) = (1 : Matrix I I ℚ) i s at e
        have z : (∑ j, (B i j:ℚ)*(A j s:ℚ)) = (if i=s then (D:ℚ) else 0) := by
          simp_rw [ent,mul_assoc]
          rw [← mul_sum,e,Matrix.one_apply]
          split_ifs <;> simp
        exact_mod_cast z
      refine ⟨D,hD,B,?_⟩
      intro θ i
      simp_rw [mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← sum_mul,ident]
      simp

    have full_rank_major_arc {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : Matrix J I ℤ) (hinj : Function.Injective (A.map (Int.castRingHom ℚ)).mulVec) :
        ∃ D : ℕ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ (θ : I → ℝ) (z : J → ℤ),
          ∃ v : I → ℤ, (∑ i, (θ i - (v i:ℝ)/(D*q:ℕ))^2) ≤ C *
            ∑ j, ((∑ s, (A j s:ℝ)*θ s) - (z j:ℝ)/q)^2 := by
      obtain ⟨D,hD,B,hB⟩ := integer_left_inverse A hinj
      let K := (∑ i, ∑ j, (B i j:ℝ)^2)/(D:ℝ)^2
      have hK : 0 ≤ K := by dsimp [K]; positivity
      refine ⟨D,hD,K+1,by positivity,?_⟩
      intro q hq θ z
      obtain ⟨v,hv⟩ := pullback_grid D q hD hq B θ _ (hB θ) z
      refine ⟨v,hv.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (show K ≤ K+1 by linarith) (by positivity)

    let away {I : Type} [Fintype I] (q : ℕ) (δ : ℝ) (θ : I → ℝ) : Prop :=
      ∀ z : I → ℤ, (∃ i, ¬ (q:ℤ) ∣ z i) → δ^2 ≤ ∑ i, (θ i-(z i:ℝ)/q)^2

    let nearInteger {I : Type} [Fintype I] (E : ℝ) (θ : I → ℝ) : Prop :=
      ∃ z : I → ℤ, (∑ i, (θ i-(z i:ℝ))^2) ≤ E

    have near_integer_of_good {I : Type} [Fintype I]
        (q : ℕ) (hq : 0 < q) (γ E : ℝ) (hE : E < γ^2) (θ : I → ℝ)
        (good : away q γ θ) (v : I → ℤ) (hv : (∑ i, (θ i-(v i:ℝ)/q)^2) ≤ E) :
        nearInteger E θ := by
      classical
      have divs : ∀ i, (q:ℤ) ∣ v i := by
        intro i
        by_contra h
        exact (not_lt_of_ge (good v ⟨i,h⟩)) (hv.trans_lt hE)
      choose z hz using divs
      refine ⟨z,?_⟩
      have he (i : I) : (v i:ℝ)/q = z i := by
        rw [hz]
        push_cast
        field_simp
      simpa only [he] using hv

    have uniform_major {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
        [DecidableEq I] [DecidableEq J] (A : K → Matrix J I ℤ)
        (hinj : ∀ k, Function.Injective ((A k).map (Int.castRingHom ℚ)).mulVec) :
        ∃ D : ℕ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
          ∀ q : ℕ, 0 < q → ∀ (θ : I → ℝ) (k : K) (z : J → ℤ),
            ∃ v : I → ℤ, (∑ i, (θ i - (v i:ℝ)/(D*q:ℕ))^2) ≤ C *
              ∑ j, ((∑ s, (A k j s:ℝ)*θ s) - (z j:ℝ)/q)^2 := by
      classical
      choose D hD C hC hf using (fun k => full_rank_major_arc (A k) (hinj k))
      let D₀ := ∏ k, D k
      let C₀ := 1 + ∑ k, C k
      have pos : 0 < D₀ := prod_pos (fun i _ => hD i)
      have cp : 0 < C₀ := by dsimp [C₀]; linarith [Finset.sum_nonneg (s:=univ) (fun i _ => (hC i).le)]
      refine ⟨D₀,pos,C₀,cp,?_⟩
      intro q hq θ k z
      obtain ⟨v,hv⟩ := hf k q hq θ z
      have div : D k ∣ D₀ := Finset.dvd_prod_of_mem _ (mem_univ k)
      obtain ⟨l,hl⟩ := div
      have lp : l ≠ 0 := by intro h; simp [hl,h] at pos
      refine ⟨fun i => (l:ℤ)*v i,?_⟩
      have e (i : I) : (((l:ℤ)*v i:ℤ):ℝ)/(D₀*q:ℕ) = (v i:ℝ)/(D k*q:ℕ) := by
        rw [hl]; push_cast
        field_simp
      simp only [e]
      refine hv.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have z := Finset.single_le_sum (s:=univ) (f:=C) (fun i _ => (hC i).le) (mem_univ k)
      dsimp [C₀]; linarith

    let mask {I J : Type} [DecidableEq J] (A : Matrix J I ℤ) (S : Finset J) : Matrix J I ℤ :=
      Matrix.of (fun j i => if j ∈ S then A j i else 0)

    have mask_injective_of_restriction {I J : Type} [Fintype I] [DecidableEq J]
        (A : Matrix J I ℤ) (S : Finset J)
        (h : Function.Injective (Matrix.of (fun (j : S) i => (A j.val i:ℚ))).mulVec) :
        Function.Injective ((mask A S).map (Int.castRingHom ℚ)).mulVec := by
      intro x y hxy
      apply h
      funext j
      have h' := congrFun hxy j.val
      simpa [Matrix.mulVec,dotProduct,mask,j.property] using h'

    have major_dichotomy {I J : Type} [Fintype I] [Fintype J]
        [DecidableEq I] [DecidableEq J] (A : Matrix J I ℤ) (b : ℝ)
        (rank : ∀ S : Finset J, b < S.card →
          Function.Injective (Matrix.of (fun (j : S) i => (A j.val i:ℚ))).mulVec) :
        ∃ D : ℕ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
        ∀ q : ℕ, 0 < q → ∀ (θ : I → ℝ) (γ η : ℝ),
          C * η^2 < γ^2 → away (D*q) γ θ →
          nearInteger (C*η^2) θ ∨
          ((Finset.univ.filter (fun j => ∃ z : ℤ, ((∑ i, (A j i:ℝ)*θ i)-(z:ℝ)/q)^2 ≤ η^2)).card:ℝ) ≤ b := by
      classical
      let K := {S : Finset J // b < S.card}
      obtain ⟨D,hD,C,hC,h⟩ := uniform_major (fun k : K => mask A k.val)
        (fun k => mask_injective_of_restriction A k.val (rank k.val k.property))
      let C₀ := C*(Fintype.card J+1)
      have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
      refine ⟨D,hD,C₀,hC₀,?_⟩
      intro q hq θ γ η small good
      let S := Finset.univ.filter (fun j => ∃ z : ℤ, ((∑ i, (A j i:ℝ)*θ i)-(z:ℝ)/q)^2 ≤ η^2)
      change _ ∨ (S.card:ℝ) ≤ b
      by_cases hS : (S.card:ℝ) ≤ b
      · exact Or.inr hS
      left
      let k : K := ⟨S,lt_of_not_ge hS⟩
      have ex (j : J) : ∃ z : ℤ, ((∑ i, (mask A S j i:ℝ)*θ i)-(z:ℝ)/q)^2 ≤ η^2 := by
        by_cases hjs : j ∈ S
        · have hz := (Finset.mem_filter.mp hjs).2
          simpa [mask,hjs] using hz
        · refine ⟨0,?_⟩
          simpa [mask,hjs] using sq_nonneg η
      choose z hz using ex
      have ee := sum_le_sum (s:=univ) (fun j _ => hz j)
      have err : (∑ j, ((∑ i, (mask A S j i:ℝ)*θ i)-(z j:ℝ)/q)^2) ≤
          (Fintype.card J:ℝ)*η^2 := by simpa using ee
      obtain ⟨v,hh⟩ := h q hq θ k z
      apply near_integer_of_good (D*q) (Nat.mul_pos hD hq) γ _ small θ good v
      refine hh.trans ?_
      have ee := mul_le_mul_of_nonneg_left err hC.le
      dsimp only [k,C₀]
      nlinarith only [ee,mul_nonneg hC.le (sq_nonneg η)]

    let omegaD (d : ℕ) (t : ℝ) : ℝ :=
      (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))

    let comparison {n : ℕ} (w : Fin (4+n) → ℤ) (u : Fin (4+n) → ℝ) : ℝ :=
      Real.cos (pairing (tailN w) (tailN u)) *
        omegaD 4 (lengthZ (head4 w)*Real.sqrt (sqR (head4 u)))

    let Design : Prop := ∀ n : ℕ, 0 < n → ∀ W : Finset (Fin (4+n) → ℤ),
        (∀ w ∈ W, head4 w ≠ 0) → ∀ e : ℝ, 0 < e →
        ∃ (h J : ℕ) (R : Fin J → Matrix (Fin (4+n)) (Fin (4+n)) ℤ), 0 < h ∧ 0 < J ∧
        (∀ i, sim h (R i)) ∧
        (∀ S : Finset (Fin J), e*J < S.card →
          Function.Injective (Matrix.of (fun (j : S) i =>
            ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec) ∧
        ∀ u : Fin (4+n) → ℝ, ∀ w ∈ W, |avg (fun i => comparison w (pull (R i) u)) -
          omegaD (4+n) (lengthZ w*((h:ℝ)*Real.sqrt (sqR u)))| ≤ e

    let Shell : Prop := ∀ W : Finset (Fin 4 → ℤ), (∀ w ∈ W, w ≠ 0) → ∀ e : ℝ, 0 < e →
        ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 < C ∧ ∀ T M : ℝ,
        ∃ (p N : ℕ) (x : Fin N → Fin 4 → ℤ), M < p ∧ 0 < p ∧ 0 < N ∧
        (∀ j, (∑ s, (x j s)^2)=(p:ℤ)^2) ∧
        (∀ w ∈ W, ∀ u : Fin 4 → ℝ, sqR u ≤ T →
          |avg (fun j => phase (quatLeft (x j) *ᵥ w) (fun i => u i/p)) -
            omegaD 4 (lengthZ w*Real.sqrt (sqR u))| ≤ e) ∧
        ∀ w ∈ W, ∀ θ : Fin 4 → ℝ, (∀ z : Fin 4 → ℤ, (C/p)^2 ≤ sqR (fun i => θ i-(z i:ℝ)/q)) →
          |avg (fun j => phase (quatLeft (x j) *ᵥ w) θ)| ≤ e

    have omega_far (n : ℕ) (hn : 0 < n) (W : Finset (Fin (4+n) → ℤ))
        (hW : ∀ w ∈ W, head4 w ≠ 0) (e : ℝ) (he : 0 < e) :
        ∃ t : ℝ, 0 ≤ t ∧ ∀ w ∈ W, |omegaD (4+n) (lengthZ w*t)| ≤ e := by
      have hr (w : Fin (4+n) → ℤ) (hw : w ∈ W) : 0 < lengthZ w := by
        apply Real.sqrt_pos.mpr
        apply Finset.sum_pos'
        · exact fun i _ => sq_nonneg _
        · have h := hW w hw
          obtain ⟨i,hi⟩ := Function.ne_iff.mp h
          exact ⟨finSumFinEquiv (Sum.inl i),mem_univ _,sq_pos_of_ne_zero
            (by change (w (finSumFinEquiv (Sum.inl i)):ℝ) ≠ 0; exact_mod_cast (show w (finSumFinEquiv (Sum.inl i)) ≠ 0 from hi))⟩
      have hd : 5 ≤ ((4+n:ℕ):ℝ) := by exact_mod_cast (show 5 ≤ 4+n by omega)
      have hc := (Real.continuous_rpow_const (by linarith : 0 ≤ (((4+n:ℕ):ℝ)-3)/2)).comp
        (show Continuous (fun u : ℝ => 1-u^2) by fun_prop)
      have ht : Tendsto (omegaD (4+n)) atTop (𝓝 0) := by
        dsimp only [omegaD]
        simpa using (OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.decay _ hc).div_const
          (∫ u in (-1:ℝ)..1,(1-u^2)^((((4+n:ℕ):ℝ)-3)/2))
      have each (w : Fin (4+n) → ℤ) (hw : w ∈ W) :
          ∀ᶠ t : ℝ in atTop, |omegaD (4+n) (lengthZ w*t)| ≤ e := by
        have h := (ht.comp (tendsto_id.const_mul_atTop (hr w hw))).norm
        simpa [Function.comp_def,Real.norm_eq_abs] using h.eventually_le_const (by simpa using he : ‖(0:ℝ)‖ < e)
      exact ((eventually_ge_atTop (0:ℝ)).and ((Finset.eventually_all W).mpr each)).exists

    have radial_engine (design : Design) (shell : Shell)
        (n : ℕ) (hn : 0 < n) (W : Finset (Fin (4+n) → ℤ)) (hw : ∀ w ∈ W, head4 w ≠ 0)
        (δ : ℝ) (hδ : 0 < δ) :
        ∃ q : ℕ, 0 < q ∧ ∀ γ : ℝ, 0 < γ →
        ∃ (L j : ℕ) (G : Fin j → Matrix (Fin (4+n)) (Fin (4+n)) ℤ) (neg : Fin j → Fin j),
          0 < L ∧ 0 < j ∧ Function.Involutive neg ∧ (∀ i, G (neg i) = -(G i)) ∧ (∀ i, sim L (G i)) ∧
          ∀ θ, away q γ θ → ∃ τ : ℝ, 0 ≤ τ ∧ ∀ w ∈ W,
            |avg (fun i => phase (G i *ᵥ w) θ) - omegaD (4+n) (lengthZ w*τ)| ≤ δ := by
      classical
      let e := δ/4
      have he : 0 < e := by dsimp [e]; positivity
      obtain ⟨h,J,R,hh,hJ,hsim,hrank,hr⟩ := design n hn W hw e he
      have : NeZero J := ⟨hJ.ne'⟩
      let W4 := W.image head4
      have w4 (w : Fin 4 → ℤ) (h : w ∈ W4) : w ≠ 0 := by
        obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact hw v hv
      obtain ⟨q,C,hq,hC,ar⟩ := shell W4 w4 e he
      let A : Matrix (Fin J) (Fin (4+n)) ℤ :=
        Matrix.of (fun i s => R i s (finSumFinEquiv (Sum.inl (0:Fin 4))))
      obtain ⟨D,hD,V,hV,split⟩ := major_dichotomy A (e*J) hrank
      obtain ⟨K,hK,hK'⟩ := head_pull_bound n R
      obtain ⟨τfar,htfar,hfar⟩ := omega_far n hn W hw e he
      refine ⟨D*q,Nat.mul_pos hD hq,?_⟩
      intro γ hγ
      obtain ⟨p,N,x,big,hp,hN,hx,localEst,farEst⟩ := ar (K*V*C^2) (Real.sqrt V*C/γ)
      have : NeZero N := ⟨hN.ne'⟩
      have pR : 0 < (p:ℝ) := by exact_mod_cast hp
      have err : V*(C/(p:ℝ))^2 < γ^2 := by
        have h := (div_lt_iff₀ hγ).mp big
        have hi : Real.sqrt V*(C/(p:ℝ)) < γ := by
          rw [← mul_div_assoc,div_lt_iff₀ pR]
          linarith
        have hhi := sq_lt_sq' (by nlinarith only [hγ,show 0 ≤ Real.sqrt V*(C/(p:ℝ)) by positivity]) hi
        rwa [mul_pow,Real.sq_sqrt hV.le] at hhi
      obtain ⟨j,G,neg,hj,inv,sgn,norm,repr⟩ := realize_kernel n h p R x hsim hx
      refine ⟨h*p,j,G,neg,Nat.mul_pos hh hp,hj,inv,sgn,norm,?_⟩
      intro θ good
      rcases split q hq θ γ (C/p) err good with near|few
      · obtain ⟨z,hz⟩ := near
        let θ₀ (s : Fin (4+n)) := θ s-(z s:ℝ)
        let u (s : Fin (4+n)) := (p:ℝ)*θ₀ s
        refine ⟨(h:ℝ)*Real.sqrt (sqR u),by positivity,?_⟩
        intro w hmem
        have h4 : head4 w ∈ W4 := mem_image_of_mem _ hmem
        have shifted : avg (fun i => phase (G i *ᵥ w) θ) = avg (fun i => phase (G i *ᵥ w) θ₀) := by
          congr 1
          funext i
          exact (phase_integer_shift _ z θ).symm
        rw [shifted,repr]
        have atI (i : Fin J) :
            |Real.cos (p*pairing (tailN w) (tailN (pull (R i) θ₀))) *
              avg (fun j => phase (quatLeft (x j) *ᵥ head4 w) (head4 (pull (R i) θ₀))) -
              comparison w (pull (R i) u)| ≤ e := by
          let b := head4 (pull (R i) θ₀)
          let s : Fin 4 → ℝ := fun l => (p:ℝ)*b l
          have hs : sqR s = (p:ℝ)^2*sqR b := by simp [s,sqR,mul_pow,Finset.mul_sum]
          have hz' : sqR θ₀ ≤ V*(C/p)^2 := hz
          have bound := (hK' i θ₀).trans (mul_le_mul_of_nonneg_left hz' hK.le)
          have hT : sqR s ≤ K*V*C^2 := by
            rw [hs]
            calc
              _ ≤ (p:ℝ)^2*(K*(V*(C/p)^2)) := mul_le_mul_of_nonneg_left bound (sq_nonneg _)
              _ = _ := by field_simp
          have local' := localEst (head4 w) h4 s hT
          have bs : (fun l => s l/(p:ℝ)) = b := by funext l; dsimp [s]; field_simp
          rw [bs] at local'
          have ru : pull (R i) u = fun j => (p:ℝ) * pull (R i) θ₀ j := pull_scale _ _ _
          have tail : tailN (pull (R i) u) = fun j => (p:ℝ)*tailN (pull (R i) θ₀) j := by rw [ru]
          have head : head4 (pull (R i) u) = s := by rw [ru]
          dsimp only [comparison]
          rw [tail,head,pairing_scale,← mul_sub,abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) local' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have m := avg_abs_le _ e atI
        rw [← avg_sub] at m
        have htotal := abs_sub_le
          (avg (fun i => Real.cos (p*pairing (tailN w) (tailN (pull (R i) θ₀))) *
            avg (fun j => phase (quatLeft (x j) *ᵥ head4 w) (head4 (pull (R i) θ₀)))))
          (avg (fun i => comparison w (pull (R i) u)))
          (omegaD (4+n) (lengthZ w*((h:ℝ)*Real.sqrt (sqR u))))
        have hr' := hr u w hmem
        dsimp only [e] at m hr'
        linarith only [htotal,m,hr',hδ]
      · refine ⟨τfar,htfar,?_⟩
        intro w hmem
        have h4 : head4 w ∈ W4 := mem_image_of_mem _ hmem
        let B := Finset.univ.filter (fun j => ∃ z : ℤ,
          ((∑ i, (A j i:ℝ)*θ i)-(z:ℝ)/q)^2 ≤ (C/p)^2)
        let val (i : Fin J) := Real.cos (p*pairing (tailN w) (tailN (pull (R i) θ))) *
          avg (fun j => phase (quatLeft (x j) *ᵥ head4 w) (head4 (pull (R i) θ)))
        have upper (i : Fin J) : |val i| ≤ 1 := by
          dsimp only [val]
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) (avg_abs_le _ 1 (fun _ => Real.abs_cos_le_one _))
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have sm (i : Fin J) (hi : i ∉ B) : |val i| ≤ e := by
          have far (z : Fin 4 → ℤ) : (C/(p:ℝ))^2 ≤ sqR (fun s => head4 (pull (R i) θ) s-(z s:ℝ)/q) := by
            have h0 : (C/(p:ℝ))^2 ≤ ((∑ l, (A i l:ℝ)*θ l)-(z 0:ℝ)/q)^2 := by
              by_contra! hh
              exact hi (Finset.mem_filter.mpr ⟨mem_univ _,z 0,hh.le⟩)
            exact h0.trans (Finset.single_le_sum (s:=univ)
              (f:=fun s => (head4 (pull (R i) θ) s-(z s:ℝ)/q)^2) (fun _ _ => sq_nonneg _) (mem_univ 0))
          have h := farEst _ h4 _ far
          dsimp only [val]
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h := sparse_avg B e he.le val upper sm (by simpa using few)
        rw [repr]
        change |avg val - _| ≤ δ
        have h1 := hfar w hmem
        have tri := abs_sub (avg val) (omegaD (4+n) (lengthZ w*τfar))
        dsimp only [e] at h h1
        linarith only [tri,h,h1,hδ]

    have radial_reduction : Design → Shell →
        OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H2 := by
      intro hD hS
      dsimp only [OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H2]
      intro d hd
      obtain ⟨n,rfl⟩ : ∃ n : ℕ, d = 4+n := ⟨d-4,by omega⟩
      intro W δ hδ first
      have hw (w : Fin (4+n) → ℤ) (h : w ∈ W) : head4 w ≠ 0 := by
        obtain ⟨i,hi,hn⟩ := first w h
        let k : Fin 4 := ⟨i.val,hi⟩
        have eq : finSumFinEquiv (Sum.inl k) = i := Fin.ext rfl
        intro z
        have he := congrFun z k
        exact hn (by simpa only [head4,eq,Pi.zero_apply] using he)
      obtain ⟨q,hq,h⟩ := radial_engine hD hS n (by omega) W hw δ hδ
      refine ⟨q,hq,?_⟩
      intro γ hγ
      obtain ⟨L,j,G,neg,hL,hj,inv,sgn,hn,hw⟩ := h γ hγ
      refine ⟨L,j,G,neg,hL,hj,inv,sgn,hn,?_⟩
      intro θ good
      obtain ⟨τ,ht,hw⟩ := hw θ good
      refine ⟨τ,ht,?_⟩
      intro w hmem
      simpa only [avg,Fintype.card_fin,phase,pairing,omegaD,lengthZ,sqR] using hw w hmem

    let quatRight (w : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
      !![w 0, -w 1, -w 2, -w 3;
         w 1, w 0, w 3, -w 2;
         w 2, -w 3, w 0, w 1;
         w 3, w 2, -w 1, w 0]

    have quatRight_action (w x : Fin 4 → ℤ) :
        quatLeft x *ᵥ w = quatRight w *ᵥ x := by
      funext i
      fin_cases i <;> simp [quatLeft,quatRight,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring

    have quat_transpose_norm {K : Type} [CommRing K] (w : Fin 4 → ℤ) (u : Fin 4 → K) :
        (∑ i, ((((quatRight w)ᵀ.map (Int.castRingHom K)) *ᵥ u) i)^2) =
          (∑ i, (w i : K)^2) * (∑ i, (u i)^2) := by
      simp [quatRight,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.transpose_apply]
      ring

    have quatRight_pull_norm (w : Fin 4 → ℤ) (u : Fin 4 → ℝ) :
        sqR (pull (quatRight w) u) = sqR (fun i => (w i:ℝ)) * sqR u := by
      exact quat_transpose_norm w u

    have quatRight_transpose_injective (w : Fin 4 → ℤ) (hw : w ≠ 0) :
        Function.Injective (((quatRight w)ᵀ.map (Int.castRingHom ℚ)).mulVec) := by
      intro x y h
      have hzero : (((quatRight w)ᵀ.map (Int.castRingHom ℚ)) *ᵥ (x-y)) = 0 := by
        rw [Matrix.mulVec_sub,h,sub_self]
      have hn := quat_transpose_norm w (x-y)
      rw [hzero] at hn
      simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero] at hn
      have hwpos : 0 < ∑ i, (w i : ℚ)^2 := by
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
        have hz : (w i:ℚ) ≠ 0 := by exact_mod_cast (show w i ≠ 0 from hi)
        exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hz⟩
      have hxy := (mul_eq_zero.mp hn.symm).resolve_left hwpos.ne'
      funext i
      have hi := Finset.single_le_sum (s:=univ) (f:=fun j => ((x-y) j)^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
      rw [hxy] at hi
      change (x i-y i)^2 ≤ 0 at hi
      nlinarith [sq_nonneg (x i-y i)]

    have shell_of_smooth : Shell := by
      classical
      intro W hW e he
      obtain ⟨q,C,hq,hC,estimates⟩ := hs e he
      obtain ⟨D,hD,K,hK,hgrid⟩ := uniform_major (fun w : W => (quatRight w.val)ᵀ)
        (fun w => quatRight_transpose_injective w.val (hW w.val w.property))
      refine ⟨D*q, Real.sqrt K*C, Nat.mul_pos hD hq, mul_pos (Real.sqrt_pos.mpr hK) hC, ?_⟩
      intro T M
      let L : ℝ := ∑ w ∈ W, sqR (fun i => (w i:ℝ))
      obtain ⟨p,N,x,hM,hp,hN,hnorm,hlocal,hminor⟩ := estimates (L * max T 0) M
      have havg (w : Fin 4 → ℤ) (θ : Fin 4 → ℝ) :
          avg (fun j => phase (quatLeft (x j) *ᵥ w) θ) = shellMean x (pull (quatRight w) θ) := by
        simp_rw [quatRight_action,phase_pull]
        rfl
      refine ⟨p,N,x,hM,hp,hN,hnorm,?_,?_⟩
      · intro w hw u hu
        have heval : pull (quatRight w) (fun i => u i / (p:ℝ)) =
            fun i => pull (quatRight w) u i / (p:ℝ) := by
          funext i
          simp only [pull, ← mul_div_assoc, Finset.sum_div]
        have hlen : sqR (fun i => (w i:ℝ)) ≤ L :=
          Finset.single_le_sum (s:=W) (f:=fun w => sqR (fun i => (w i:ℝ)))
            (fun i _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hw
        have hbound : sqR (pull (quatRight w) u) ≤ L * max T 0 := by
          rw [quatRight_pull_norm]
          exact mul_le_mul hlen (hu.trans (le_max_left _ _))
            (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
            ((Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans hlen)
        have hr := hlocal (pull (quatRight w) u) hbound
        change |shellMean x (fun j => pull (quatRight w) u j / (p:ℝ)) -
          omegaD 4 (Real.sqrt (sqR (pull (quatRight w) u)))| ≤ e at hr
        rw [havg, heval]
        have hw0 : 0 ≤ sqR (fun i => (w i:ℝ)) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        rw [quatRight_pull_norm, Real.sqrt_mul hw0] at hr
        exact hr
      · intro w hw θ hθ
        rw [havg]
        apply hminor
        intro z
        obtain ⟨v,hv⟩ := hgrid q hq θ ⟨w,hw⟩ z
        have hlow := hθ v
        change sqR _ ≤ K * sqR (fun i => pull (quatRight w) θ i-(z i:ℝ)/q) at hv
        have hscale : (Real.sqrt K*C/(p:ℝ))^2 = K*(C/p)^2 := by
          rw [mul_div_assoc, mul_pow, Real.sq_sqrt hK.le]
        rw [hscale] at hlow
        exact (mul_le_mul_iff_right₀ hK).mp (hlow.trans hv)

    exact radial_reduction hdesign shell_of_smooth

  let quaternionShell (p : ℕ) : Finset (Quaternion ℤ) :=
    let N := p^2
    let I := Finset.Icc (-(N:ℤ)) (N:ℤ)
    ((I ×ˢ (I ×ˢ (I ×ˢ I))).map (Quaternion.equivProd ℤ).symm.toEmbedding).filter
      (fun q => Quaternion.normSq q = N)

  let quaternionVector (q : Quaternion ℤ) : ZVec4 := ![q.re,q.imI,q.imJ,q.imK]

  have quaternionShell_nonempty (p : ℕ) (hp : 0 < p) : (quaternionShell p).Nonempty := by
    let z : Quaternion ℤ := ⟨p,0,0,0⟩
    refine ⟨z, Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · rw [Finset.mem_map_equiv]
      simp only [Finset.mem_product, Finset.mem_Icc]
      change (-((p^2:ℕ):ℤ) ≤ p ∧ (p:ℤ) ≤ (p^2:ℕ)) ∧
        (-((p^2:ℕ):ℤ) ≤ 0 ∧ (0:ℤ) ≤ (p^2:ℕ)) ∧
        (-((p^2:ℕ):ℤ) ≤ 0 ∧ (0:ℤ) ≤ (p^2:ℕ)) ∧
        -((p^2:ℕ):ℤ) ≤ 0 ∧ (0:ℤ) ≤ (p^2:ℕ)
      push_cast
      have h : (1:ℤ) ≤ p := by exact_mod_cast hp
      have pp : (p:ℤ) ≤ (p:ℤ)^2 := by nlinarith [mul_nonneg (by omega : 0 ≤ (p:ℤ)) (by omega : 0 ≤ (p:ℤ)-1)]
      have zeroPair : -(p:ℤ)^2 ≤ 0 ∧ 0 ≤ (p:ℤ)^2 := ⟨neg_nonpos.mpr (sq_nonneg _),sq_nonneg _⟩
      exact ⟨⟨by linarith [zeroPair.1],pp⟩,zeroPair,zeroPair,zeroPair⟩
    · calc
        Quaternion.normSq z = (p:ℤ)^2 + 0^2 + 0^2 + 0^2 := Quaternion.normSq_def' z
        _ = _ := by simp

  have minorShell_of_raw (raw : H1) :
      MinorShell := by
    classical
    intro e he
    obtain ⟨q,C,hq,hC,P,hP⟩ := raw e he
    refine ⟨q,C,hq,hC,?_⟩
    intro M
    obtain ⟨m,hm⟩ := exists_nat_gt M
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max P (max m 3))
    have hPp : P ≤ p := (le_max_left _ _).trans hp
    have hmp : m ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
    have h3p : 3 ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
    let S := ↥(quaternionShell p)
    let x (i : Fin (Fintype.card S)) := quaternionVector ((Fintype.equivFin S).symm i).val
    have posS : 0 < Fintype.card S := Fintype.card_pos_iff.mpr
      (by obtain ⟨z,hz⟩ := quaternionShell_nonempty p prime.pos; exact ⟨⟨z,hz⟩⟩)
    refine ⟨p,Fintype.card S,x,hm.trans_le (by exact_mod_cast hmp),prime.pos,posS,?_,?_⟩
    · intro i
      let z := (Fintype.equivFin S).symm i
      have norm : Quaternion.normSq z.val = (p^2:ℕ) := (Finset.mem_filter.mp z.property).2
      simpa [x,z,quaternionVector,Fin.sum_univ_four,Quaternion.normSq_def'] using norm
    · intro θ far
      have estimate := hP p hPp prime (by omega) θ far
      change |(1/(Fintype.card S : ℝ)) * ∑ z : S, phase4 (quaternionVector z.val) θ| ≤ e at estimate
      unfold shellMean
      simp only [Fintype.card_fin]
      rw [(Fintype.equivFin S).symm.sum_comp (fun z => phase4 (quaternionVector z.val) θ)]
      exact estimate

  have omega4_decay (e : ℝ) (he : 0 < e) :
      ∃ D : ℝ, ∀ t : ℝ, D ≤ t → |omega4 t| ≤ e := by
    let g (u : ℝ) := (1-u^2)^(((4:ℝ)-3)/2)
    have cg : Continuous g := (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ (4-3)/2)).comp
      (show Continuous (fun u : ℝ => 1-u^2) by fun_prop)
    have limit : Tendsto omega4 atTop (𝓝 0) := by
      change Tendsto (fun t => (∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u)*g u) /
        (∫ u in (-1:ℝ)..1, g u)) atTop (𝓝 0)
      simpa only [omega4, g, zero_div] using
        (OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.decay g cg).div_const
          (∫ u in (-1:ℝ)..1, g u)
    exact eventually_atTop.mp (by simpa only [Real.norm_eq_abs, norm_zero] using
      limit.norm.eventually_le_const (by simpa using he : ‖(0:ℝ)‖ < e))

  let IMat4 := Matrix (Fin 4) (Fin 4) ℤ

  let intPull (B : IMat4) (u : Vec4) : Vec4 := fun i => ∑ j, (B j i : ℝ)*u j

  let finiteMean {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
    (1/(Fintype.card I : ℝ))*∑ i, f i

  let cubaturePhase (B : IMat4) (m : ℕ) (u v : Vec4) : ℝ :=
    Real.cos (2*Real.pi*∑ j, u j * ((∑ k, (B j k:ℝ)*v k)/(m:ℝ)))

  let gram4 (B : IMat4) (m : ℕ) : Prop :=
    B.transpose * B = (m:ℤ)^2 • 1 ∧ B * B.transpose = (m:ℤ)^2 • 1

  let IntegerCubature : Prop := ∀ T : ℝ, 0 < T → ∀ e : ℝ, 0 < e →
    ∃ (m J : ℕ) (B : Fin J → IMat4), 0 < m ∧ 0 < J ∧ (∀ i, gram4 (B i) m) ∧
      ∀ (u v : Vec4), sqVec u ≤ T → sqVec v = 1 →
        |finiteMean (fun i => cubaturePhase (B i) m u v) - omega4 (Real.sqrt (sqVec u))| ≤ e

  have common_denominator {ι : Type} [Fintype ι] (r : ι → ℚ) :
      ∃ m : ℕ, 0 < m ∧ ∃ b : ι → ℤ, ∀ j, (b j : ℝ) = (m : ℝ) * (r j : ℝ) := by
    classical
    let m := ∏ j, (r j).den
    have hm : 0 < m := Finset.prod_pos (fun j _ => (r j).den_pos)
    have dvd (j : ι) : (r j).den ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    choose k hk using dvd
    refine ⟨m, hm, fun j => (r j).num * (k j : ℤ), ?_⟩
    intro j
    rw [hk j, Rat.cast_def]
    push_cast
    have hn : ((r j).den : ℝ) ≠ 0 := by exact_mod_cast (r j).den_ne_zero
    field_simp

  have lift_product {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
      {X Y : Matrix ι ι ℤ} {A C : Matrix ι ι ℝ}
      (hx : ∀ i j, (X i j : ℝ) = (m:ℝ)*A i j)
      (hy : ∀ i j, (Y i j : ℝ) = (m:ℝ)*C i j) (hac : A*C = 1) :
      X*Y = (m:ℤ)^2 • (1 : Matrix ι ι ℤ) := by
    ext i j
    have h := congrArg (fun M : Matrix ι ι ℝ => M i j) hac
    change (∑ k, A i k * C k j) = (1 : Matrix ι ι ℝ) i j at h
    apply Int.cast_injective (α := ℝ)
    change ((∑ k, X i k * Y k j : ℤ) : ℝ) = (((m : ℤ)^2*((1 : Matrix ι ι ℤ) i j):ℤ):ℝ)
    push_cast
    simp_rw [hx, hy]
    calc
      _ = (m : ℝ)^2 * ∑ k, A i k * C k j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by rw [h]; by_cases eq : i = j <;> simp [Matrix.one_apply,eq]

  have clear_orthogonal_family {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
      (O : κ → Matrix.unitaryGroup ι ℝ)
      (rational : ∀ k i j, ∃ r : ℚ, (O k).val i j = (r:ℝ)) :
      ∃ m : ℕ, 0 < m ∧ ∃ B : κ → Matrix ι ι ℤ,
        (∀ k i j, (B k i j:ℝ) = (m:ℝ) * (O k).val i j) ∧
        (∀ k, (B k)ᵀ * B k = (m:ℤ)^2 • (1 : Matrix ι ι ℤ)) ∧
        (∀ k, B k * (B k)ᵀ = (m:ℤ)^2 • (1 : Matrix ι ι ℤ)) := by
    classical
    choose r hr using rational
    obtain ⟨m,hm,b,hb⟩ := common_denominator (fun a : κ × ι × ι => r a.1 a.2.1 a.2.2)
    let B (k : κ) : Matrix ι ι ℤ := Matrix.of (fun i j => b (k,i,j))
    have scale (k : κ) (i j : ι) : (B k i j : ℝ) = (m:ℝ)*(O k).val i j := by
      rw [hr k i j]
      exact hb (k,i,j)
    refine ⟨m,hm,B,scale,?_,?_⟩
    · intro k
      exact lift_product m (A := (O k).valᵀ) (C := (O k).val)
        (fun i j => scale k j i) (scale k) (by
          simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using (O k).property.1)
    · intro k
      exact lift_product m (A := (O k).val) (C := (O k).valᵀ)
        (scale k) (fun i j => scale k j i) (by
          simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using (O k).property.2)

  have integerCubature_of_rational (shell : ∀ (T e : ℝ), 0 < T → 0 < e →
      ∃ n : ℕ, 0 < n ∧ ∃ O : Fin n → Matrix.unitaryGroup (Fin 4) ℝ,
        (∀ i k j, ∃ q : ℚ, (O i).val k j = (q:ℝ)) ∧
        ∀ u v : Fin 4 → ℝ, sqVec u ≤ T → sqVec v = 1 →
          |(n:ℝ)⁻¹ * ∑ i, Real.cos (2*Real.pi*(∑ k, u k * ((O i).val *ᵥ v) k)) -
            omega4 (Real.sqrt (sqVec u))| ≤ e) : IntegerCubature := by
    intro T hT e he
    obtain ⟨N, hN, O, rational, bound⟩ := shell T e hT he
    obtain ⟨m, hm, B, entries, leftGram, rightGram⟩ :=
      clear_orthogonal_family O rational
    refine ⟨m,N,B,hm,hN,fun i => ⟨leftGram i,rightGram i⟩, ?_⟩
    intro u v hu hv
    have mpos : (0:ℝ) < m := by exact_mod_cast hm
    have component (i : Fin N) (j : Fin 4) :
        (∑ k, (B i j k:ℝ)*v k)/(m:ℝ) = ((O i).val *ᵥ v) j := by
      apply (div_eq_iff mpos.ne').mpr
      change (∑ k, (B i j k:ℝ)*v k) = (∑ k, (O i).val j k*v k) * (m:ℝ)
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [entries]; ring
    simpa only [finiteMean,Fintype.card_fin, one_div,cubaturePhase,component] using bound u v hu hv

  let sq4 (u : Fin 4 → ℝ) : ℝ := ∑ i, (u i)^2

  let pull4 (B : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
    ∑ j, (B j i : ℝ)*u j

  let real4 (B : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => (B i j : ℝ)

  have real4_gram {B D : Matrix (Fin 4) (Fin 4) ℤ} {m : ℕ}
      (h : B*D = (m:ℤ)^2 • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
      real4 B * real4 D = (m:ℝ)^2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    change (∑ k, (B i k:ℝ)*(D k j:ℝ)) = _
    have hh := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℤ => A i j) h
    change (B*D) i j = _ at hh
    by_cases e : i = j
    · subst j
      simp [Matrix.mul_apply, real4, smul_eq_mul] at hh ⊢
      exact_mod_cast hh
    · simp [Matrix.mul_apply, real4, smul_eq_mul, e] at hh ⊢
      exact_mod_cast hh

  have sq4_pull {B : Matrix (Fin 4) (Fin 4) ℤ} {m : ℕ}
      (h : B*B.transpose = (m:ℤ)^2 • (1 : Matrix (Fin 4) (Fin 4) ℤ))
      (u : Fin 4 → ℝ) : sq4 (pull4 B u) = (m:ℝ)^2 * sq4 u := by
    let R := real4 B
    have hr : R * R.transpose = (m:ℝ)^2 • 1 := real4_gram h
    have sqDot (v : Fin 4 → ℝ) : sq4 v = dotProduct v v := by simp [sq4, dotProduct, pow_two]
    rw [sqDot, sqDot]
    change (R.transpose *ᵥ u) ⬝ᵥ (R.transpose *ᵥ u) = _
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hr,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]

  have integer_row_norm {B : Matrix (Fin 4) (Fin 4) ℤ} {m : ℕ}
      (left : B.transpose*B = (m:ℤ)^2 • (1 : Matrix (Fin 4) (Fin 4) ℤ))
      (z : Fin 4 → ℤ) : (∑ j, ((B *ᵥ z) j)^2) = (m:ℤ)^2 * (∑ j, (z j)^2) := by
    have trans : (B *ᵥ z) ᵥ* B = B.transpose *ᵥ (B *ᵥ z) := by
      simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose B.transpose (B *ᵥ z)
    calc
      _ = (B *ᵥ z) ⬝ᵥ (B *ᵥ z) := by simp [dotProduct, pow_two]
      _ = _ := by
        rw [Matrix.dotProduct_mulVec, trans, Matrix.mulVec_mulVec, left,
          Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
        simp [dotProduct, pow_two]

  have grid_pull_transfer {B : Matrix (Fin 4) (Fin 4) ℤ} {m : ℕ} (hm : 0 < m)
      (left : B.transpose*B = (m:ℤ)^2 • (1 : Matrix (Fin 4) (Fin 4) ℤ))
      (right : B*B.transpose = (m:ℤ)^2 • (1 : Matrix (Fin 4) (Fin 4) ℤ))
      {C q p : ℝ} (hq : 0 < q) (hp : 0 < p) (θ : Fin 4 → ℝ)
      (far : ∀ z : Fin 4 → ℤ, (C/((m:ℝ)*p))^2 ≤ sq4 (fun i => θ i - (z i:ℝ)/((m:ℝ)^2*q))) :
      ∀ v : Fin 4 → ℤ, (C/p)^2 ≤ sq4 (fun i => pull4 B θ i - (v i:ℝ)/q) := by
    intro v
    let R := real4 B
    let w (i : Fin 4) : ℝ := v i
    let z := B *ᵥ v
    have mr : 0 < (m:ℝ) := by exact_mod_cast hm
    have hl : R.transpose * R = (m:ℝ)^2 • 1 := real4_gram left
    have castZ (i : Fin 4) : (z i:ℝ) = (R *ᵥ w) i := by
      simp [z, R, w, Matrix.mulVec, dotProduct, real4]
    let x := θ - (((m:ℝ)^2*q)⁻¹ • (R *ᵥ w))
    have hx : (fun i => θ i - (z i:ℝ)/((m:ℝ)^2*q)) = x := by
      funext i
      simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, castZ, div_eq_mul_inv]
      ring
    have mapped : pull4 B x = fun i => pull4 B θ i - (v i:ℝ)/q := by
      change R.transpose *ᵥ (θ - (((m:ℝ)^2*q)⁻¹ • (R *ᵥ w))) = _
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hl, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      funext i
      change pull4 B θ i - ((m:ℝ)^2*q)⁻¹*((m:ℝ)^2*(v i:ℝ)) = _
      field_simp [mr.ne', hq.ne']
    have h := far z
    rw [hx] at h
    rw [← mapped, sq4_pull right]
    calc
      (C/p)^2 = (m:ℝ)^2*(C/((m:ℝ)*p))^2 := by field_simp [hp.ne', mr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

  have component_sq_le (u : Fin 4 → ℝ) (i : Fin 4) : (u i)^2 ≤ sq4 u :=
    Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)

  have grid_shell_separation {C T p q : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (hq : 0 < q)
      (u : Fin 4 → ℝ) (lo : C ≤ Real.sqrt (sq4 u)) (hi : Real.sqrt (sq4 u) ≤ Real.sqrt T)
      (hsep : 2*q*max (Real.sqrt T) C ≤ p) (z : Fin 4 → ℤ) :
      (C/p)^2 ≤ sq4 (fun i => u i/p-(z i:ℝ)/q) := by
    have sqpos : 0 ≤ sq4 u := Finset.sum_nonneg (fun i _ => sq_nonneg (u i))
    by_cases hz : z = 0
    · subst z
      have he : sq4 (fun i => u i/p-((0 : Fin 4 → ℤ) i:ℝ)/q) = sq4 u/p^2 := by
        simp [sq4, div_pow, Finset.sum_div]
      rw [he, div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (pow_le_pow_left₀ hC lo 2).trans_eq (Real.sq_sqrt sqpos)
    · obtain ⟨i, hzi⟩ : ∃ i, z i ≠ 0 := by
        by_contra! h
        exact hz (funext h)
      have abs1 : 1 ≤ |(z i : ℝ)| := by
        rcases lt_or_gt_of_ne hzi with hn | hn
        · rw [abs_of_neg (by exact_mod_cast hn)]
          exact_mod_cast (show (1:ℤ) ≤ -(z i) by omega)
        · rw [abs_of_pos (by exact_mod_cast hn)]
          exact_mod_cast (show (1:ℤ) ≤ z i by omega)
      have comp : |u i| ≤ Real.sqrt T :=
        (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (component_sq_le u i) :
          |u i| ≤ Real.sqrt (sq4 u)) |>.trans hi
      have hmax : q*(Real.sqrt T+C) ≤ p := by
        nlinarith only [hsep, mul_le_mul_of_nonneg_left (le_max_left (Real.sqrt T) C) hq.le,
          mul_le_mul_of_nonneg_left (le_max_right (Real.sqrt T) C) hq.le]
      have margin : C/p + Real.sqrt T/p ≤ 1/q := by
        rw [← add_div, div_le_div_iff₀ hp hq]
        linarith only [hmax]
      have close : |(z i:ℝ)/q| ≤ |u i/p| + |u i/p-(z i:ℝ)/q| := by
        calc
          _ = |u i/p - (u i/p-(z i:ℝ)/q)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      have harg : C/p ≤ |u i/p-(z i:ℝ)/q| := by
        rw [abs_div, abs_of_pos hq, abs_div, abs_of_pos hp] at close
        linarith only [close, margin, div_le_div_of_nonneg_right comp hp.le,
          div_le_div_of_nonneg_right abs1 hq.le]
      have hsquare := pow_le_pow_left₀ (div_nonneg hC hp.le) harg 2
      rw [sq_abs] at hsquare
      exact hsquare.trans (component_sq_le (fun j => u j/p-(z j:ℝ)/q) i)

  have finiteMean_abs_le {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} {e : ℝ}
      (h : ∀ i, |f i| ≤ e) : |finiteMean f| ≤ e := by
    have pos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    change |(1/(Fintype.card I:ℝ)) * ∑ i, f i| ≤ e
    rw [one_div, ← div_eq_inv_mul, abs_div,abs_of_pos pos, div_le_iff₀ pos]
    calc
      _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i:I, e := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp [mul_comm]

  have finiteMean_close {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} {a e : ℝ}
      (h : ∀ i, |f i - a| ≤ e) : |finiteMean f - a| ≤ e := by
    have pos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    have eq : finiteMean (fun i => f i-a) = finiteMean f-a := by
      simp [finiteMean, Finset.sum_sub_distrib, mul_sub, pos.ne']
    rw [←eq]
    exact finiteMean_abs_le h

  have finiteMean_swap {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℝ) :
      finiteMean (fun i => finiteMean (f i)) = finiteMean (fun j => finiteMean (fun i => f i j)) := by
    simp only [finiteMean, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    ring

  let mixRows {J N : ℕ} (B : Fin J → IMat4) (x : Fin N → ZVec4) (k : Fin (J*N)) : ZVec4 :=
    let ij := finProdFinEquiv.symm k
    B ij.1 *ᵥ x ij.2

  have mix_phase_mean {J N : ℕ} (B : Fin J → IMat4) (x : Fin N → ZVec4) (θ : Vec4) :
      shellMean (mixRows B x) θ =
      finiteMean (fun i => finiteMean (fun j => phase4 (B i *ᵥ x j) θ)) := by
    let f (ij : Fin J × Fin N) := phase4 (B ij.1 *ᵥ x ij.2) θ
    have eq := finProdFinEquiv.symm.sum_comp f
    change (1/(Fintype.card (Fin (J*N)):ℝ)) * (∑ k, f (finProdFinEquiv.symm k)) = _
    rw [eq, Fintype.sum_prod_type]
    simp only [finiteMean,Fintype.card_fin,Nat.cast_mul,← Finset.mul_sum]
    dsimp [f]
    ring

  have phase4_pull (B : IMat4) (z : ZVec4) (θ : Vec4) :
      phase4 (B *ᵥ z) θ = phase4 z (intPull B θ) := by
    unfold phase4
    congr 2
    change (∑ j, ((B *ᵥ z) j:ℝ)*θ j) = ∑ k, (z k:ℝ)*∑ j, (B j k:ℝ)*θ j
    simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

  have mix_pull_mean {J N : ℕ} (B : Fin J → IMat4) (x : Fin N → ZVec4) (θ : Vec4) :
      shellMean (mixRows B x) θ = finiteMean (fun i => shellMean x (intPull (B i) θ)) := by
    rw [mix_phase_mean]
    simp only [shellMean,finiteMean,phase4_pull]

  have phase4_at_local (B : IMat4) (z : ZVec4) (u : Vec4) (m p : ℕ) :
      phase4 (B *ᵥ z) (fun k => u k / ((m:ℝ)*p)) =
        cubaturePhase B m u (fun k => (z k:ℝ)/p) := by
    unfold phase4 cubaturePhase
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    have factor : (∑ k, (B j k:ℝ)*((z k:ℝ)/p)) = (∑ k, (B j k:ℝ)*(z k:ℝ))/(p:ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [factor]
    ring

  have normalized_row_sq {p : ℕ} (hp : 0 < p) (z : ZVec4)
      (hn : ∑ j, (z j)^2 = (p:ℤ)^2) : sqVec (fun j => (z j:ℝ)/(p:ℝ)) = 1 := by
    have hR : (∑ j, (z j:ℝ)^2) = (p:ℝ)^2 := by exact_mod_cast hn
    simp only [sqVec,div_pow,← Finset.sum_div,hR]
    exact div_self (by positivity)

  have mixed_small_frequency {m p J N : ℕ} (B : Fin J → IMat4) (x : Fin N → ZVec4)
      (hp : 0 < p) (hN : 0 < N) (sphere : integerSphere p x) (u : Vec4) {e : ℝ}
      (cub : ∀ v : Vec4, sqVec v = 1 →
        |finiteMean (fun i => cubaturePhase (B i) m u v) - omega4 (Real.sqrt (sqVec u))| ≤ e) :
      |shellMean (mixRows B x) (fun j => u j/((m*p:ℕ):ℝ))-omega4 (Real.sqrt (sqVec u))| ≤ e := by
    let : NeZero N := ⟨hN.ne'⟩
    rw [mix_phase_mean]
    simp only [Nat.cast_mul,phase4_at_local]
    rw [finiteMean_swap]
    exact finiteMean_close (fun j => cub _ (normalized_row_sq hp (x j) (sphere j)))

  have mixed_integerSphere {J N m p : ℕ} (B : Fin J → IMat4) (x : Fin N → ZVec4)
      (gram : ∀ i, gram4 (B i) m) (sphere : integerSphere p x) :
      integerSphere (m*p) (mixRows B x) := by
    intro k
    let ij := finProdFinEquiv.symm k
    change (∑ j, (((B ij.1) *ᵥ (x ij.2)) j)^2) = _
    rw [integer_row_norm (gram ij.1).1, sphere ij.2, Nat.cast_mul, mul_pow]

  have mixed_arbitrary_minor {J N m p q : ℕ} {C e : ℝ} (B : Fin J → IMat4) (x : Fin N → ZVec4)
      (hm : 0 < m) (hp : 0 < p) (hJ : 0 < J) (hq : 0 < q)
      (gram : ∀ i, gram4 (B i) m) (raw : ∀ θ, gridFar q C p θ → |shellMean x θ| ≤ e)
      (θ : Vec4) (far : gridFar (m^2*q) C (m*p) θ) : |shellMean (mixRows B x) θ| ≤ e := by
    let _ : NeZero J := ⟨Nat.ne_of_gt hJ⟩
    rw [mix_pull_mean]
    apply finiteMean_abs_le
    intro i
    apply raw
    apply grid_pull_transfer hm (gram i).1 (gram i).2 (by exact_mod_cast hq) (by exact_mod_cast hp)
    intro z
    simpa only [Nat.cast_mul, Nat.cast_pow, sqVec, sq4] using far z

  have mixed_intermediate_minor {J N m p q : ℕ} {C T e : ℝ} (B : Fin J → IMat4) (x : Fin N → ZVec4)
      (hm : 0 < m) (hp : 0 < p) (hJ : 0 < J) (hq : 0 < q) (hC : 0 ≤ C)
      (gram : ∀ i, gram4 (B i) m) (raw : ∀ θ, gridFar q C p θ → |shellMean x θ| ≤ e)
      (u : Vec4) (lo : C ≤ Real.sqrt (sqVec u)) (hi : sqVec u ≤ T)
      (sep : 2*(q:ℝ)*max (Real.sqrt T) C ≤ p) :
      |shellMean (mixRows B x) (fun k => u k / ((m*p : ℕ):ℝ))| ≤ e := by
    let _ : NeZero J := ⟨Nat.ne_of_gt hJ⟩
    have mr : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [mix_pull_mean]
    apply finiteMean_abs_le
    intro i
    let v (k : Fin 4) := pull4 (B i) u k / (m:ℝ)
    have norm : sq4 v = sqVec u := calc
      _ = sq4 (pull4 (B i) u)/(m:ℝ)^2 := by simp [sq4, v, div_pow, Finset.sum_div]
      _ = _ := by
        change sq4 (pull4 (B i) u)/(m:ℝ)^2 = sq4 u
        rw [sq4_pull (gram i).2]
        field_simp [mr]
    have freq : intPull (B i) (fun k => u k / ((m*p : ℕ):ℝ)) = fun k => v k / (p:ℝ) := by
      funext k
      simp only [intPull, v, pull4, Nat.cast_mul, ← mul_div_assoc, ← Finset.sum_div, div_div]
    rw [freq]
    apply raw
    apply grid_shell_separation (T := T) hC (by exact_mod_cast hp) (by exact_mod_cast hq) v
    · rwa [norm]
    · rw [norm]
      exact Real.sqrt_le_sqrt hi
    · exact sep

  have smooth_of_minor (raw : MinorShell) (cubature : IntegerCubature)
      (decay : ∀ e : ℝ, 0 < e → ∃ D : ℝ, ∀ t : ℝ, D ≤ t → |omega4 t| ≤ e) :
      SmoothShell := by
    intro e he
    let a := e / 2
    have ha : 0 < a := half_pos he
    obtain ⟨q,C,hq,hC,rawRows⟩ := raw a ha
    obtain ⟨D,hD⟩ := decay a ha
    let K := max (max 1 C) D
    have hKC : C ≤ K := (le_max_right _ _).trans (le_max_left _ _)
    have hKD : D ≤ K := le_max_right _ _
    have hK : 0 < K := hC.trans_le hKC
    obtain ⟨m,J,B,hm,hJ,gram,cub⟩ := cubature (K^2) (sq_pos_of_pos hK) a ha
    refine ⟨m^2*q,C,Nat.mul_pos (pow_pos hm 2) hq,hC,?_⟩
    intro T M
    let threshold := 2*(q:ℝ)*max (Real.sqrt T) C
    obtain ⟨p,N,x,large,hp,hN,sphere,minor⟩ := rawRows (max M threshold)
    have hM : M < (m*p:ℕ) := by
      have grow : (p:ℝ) ≤ (m:ℝ)*p := le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by exact_mod_cast (show 1 ≤ m by omega))
      simpa only [Nat.cast_mul] using ((le_max_left M threshold).trans_lt large).trans_le grow
    have hsep : threshold ≤ p := ((le_max_right M threshold).trans_lt large).le
    refine ⟨m*p,J*N,mixRows B x,hM,Nat.mul_pos hm hp,Nat.mul_pos hJ hN,
      mixed_integerSphere B x gram sphere,?_,?_⟩
    · intro u hu
      by_cases small : sqVec u ≤ K^2
      · exact (mixed_small_frequency B x hp hN sphere u (cub u · small ·)).trans (by dsimp [a]; linarith)
      · have usq : 0 ≤ sqVec u := Finset.sum_nonneg (fun i _ => sq_nonneg _)
        have uk : K ≤ Real.sqrt (sqVec u) := by
          have hl : K^2 ≤ sqVec u := (lt_of_not_ge small).le
          exact Real.le_sqrt_of_sq_le hl
        have hs := mixed_intermediate_minor B x hm hp hJ hq hC.le gram minor u
          (hKC.trans uk) hu hsep
        have hk := hD _ (hKD.trans uk)
        exact (abs_sub _ _).trans (by dsimp [a] at hs hk; linarith only [hs,hk])
    · intro θ far
      exact (mixed_arbitrary_minor B x hm hp hJ hq gram minor θ far).trans (by dsimp [a]; linarith)
  exact engine_from_smooth (smooth_of_minor (minorShell_of_raw minor)
    (integerCubature_of_rational cubature) omega4_decay)

end OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1_H2_R2
