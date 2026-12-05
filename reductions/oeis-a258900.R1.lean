import OMAStatements.S_oeis_a258900

/-!
# Hanna's generalized cosine and Kotěšovec's asymptotic constant

Paul Hanna gave the formal identities and Václav Kotěšovec conjectured the gamma constant
in OEIS A258900. Sudharsan Rajendiran registered the formal statement in PR 76094.
Girg–Kotrla established the convergence radius, Ding (arXiv:2106.15109, Theorem 2)
describes the univalent continuation, and Kotrla (EJDE 2018 No. 135) gives exact
Maclaurin coefficient formulas. The Cauchy estimate technique here is the classical
Darboux method. The Euler gamma limit, reflection and Stirling formulas are from Mathlib.

The remaining analytic inputs concern the genuine formal solution of the tangent and
cosine ODEs. If y=(z/R)^4 and h=1-y, its normalized cosine begins
  d^(1/3) h^(1/3) + d^(1/3) h^(4/3)/8 - 3 d^(5/3) h^(5/3)/28.
After subtraction the convergent Puiseux expansion has order at least 7/3.
Its second derivative is bounded at the cusp. All other points on the unit
circle are regular. The first hypothesis asks for continuation of the differentiated
remainder up to the regular arcs; the second asks for its actual locally bounded sum at
the cusp. The proof below derives the holomorphic coefficient bound, all three binomial
coefficient asymptotics and the literal factorial/gamma normalization.

Written proof: https://github.com/Mapika/open-math-agents/blob/d5aeaa95c4f8feaded1a23a3e55872406782dd6a/research/hanna-generalized-cosine/coefficients.md
-/

namespace GeneralizedCosine
open PowerSeries hiding C
open OMA.S_oeis_a258900 (C S)

theorem derivative_s (a : ℕ → ℝ) : PowerSeries.derivative ℝ (S a) = C a := by
  ext n
  rw [coeff_derivative]
  simp only [S,C,coeff_mk,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  by_cases h : n%4 = 0
  · rw [if_pos h, if_pos (by omega : (n+1)%4=1), show (n+1)/4=n/4 by omega]
    field_simp
  · rw [if_neg h, if_neg (by omega : (n+1)%4≠1),zero_mul]

theorem source_ode {a : ℕ → ℝ} (ha : a 0=1) (h : C a^4 + S a^4=1) :
    ∃ T : PowerSeries ℝ, T * C a = S a ∧ PowerSeries.constantCoeff T = 0 ∧
      PowerSeries.derivative ℝ T = 1+T^4 ∧
      PowerSeries.derivative ℝ (C a) = -(T^3)*(C a) := by
  have c0 : PowerSeries.constantCoeff (C a) = 1 := by
    rw [←coeff_zero_eq_constantCoeff_apply];simp [C,ha]
  have s0 : PowerSeries.constantCoeff (S a) = 0 := by
    rw [←coeff_zero_eq_constantCoeff_apply];simp [S]
  have hc : C a ≠ 0 := by intro e; simp [e] at c0
  let T := S a * (C a)⁻¹
  have hT : T * C a = S a := by
    dsimp [T];rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [c0]),mul_one]
  have H := congrArg (PowerSeries.derivative ℝ) h
  simp only [map_add,PowerSeries.derivative_pow,PowerSeries.derivative_one,derivative_s] at H
  have hd : PowerSeries.derivative ℝ (C a) = -(T^3)*(C a) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hc)
    have h4 : (4:PowerSeries ℝ)≠0 := by intro e; have eh := congrArg (PowerSeries.constantCoeff (R:=ℝ)) e; simp [show (4:PowerSeries ℝ)=1+1+1+1 by ring] at eh; norm_num at eh
    apply mul_left_cancel₀ h4
    rw [←hT] at H
    linear_combination H
  refine ⟨T,hT,by simp [T,s0],?_,hd⟩
  have eqD := congrArg (PowerSeries.derivative ℝ) hT
  rw [Derivation.leibniz,derivative_s,hd] at eqD
  apply mul_right_cancel₀ hc
  simp only [smul_eq_mul] at eqD
  linear_combination eqD

end GeneralizedCosine


namespace GeneralizedCosine
open Filter Topology
open scoped BigOperators

/-- Taylor coefficient of the germ (1-z)^a. -/
private noncomputable def bin (a:ℝ) (n:ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, (-a + (j:ℝ)))/(n.factorial:ℝ)

theorem bin_limit (a : ℝ) (hg : Real.Gamma (-a) ≠ 0) :
    Tendsto (fun n : ℕ => bin a n * (n:ℝ)^(1+a)) atTop (𝓝 (1/Real.Gamma (-a))) := by
  have invn : Tendsto (fun n : ℕ => ((n:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have rat := ((tendsto_const_nhds (x:=(1:ℝ))).sub (invn.const_mul a)).inv₀ (by simp)
  simp only [mul_zero,sub_zero,inv_one] at rat
  have lim := rat.div (Real.GammaSeq_tendsto_Gamma (-a)) hg
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ), (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop a] with n hn hna
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have nz : -a + (n:ℝ) ≠ 0 := by linarith
  change (1-a*(n:ℝ)⁻¹)⁻¹ / Real.GammaSeq (-a) n = _
  rw [bin,Real.GammaSeq,Finset.prod_range_succ,Real.rpow_neg np.le,Real.rpow_add np,Real.rpow_one]
  have ss := Real.rpow_pos_of_pos np a
  have nf : (n.factorial:ℝ)≠0 := by positivity
  rw [show 1-a*(n:ℝ)⁻¹=(-a+n)/n by field_simp;ring, div_div_eq_mul_div]
  by_cases hz : (∏ j ∈ Finset.range n, (-a+(j:ℝ))) = 0
  · simp [hz]
  field_simp

end GeneralizedCosine


namespace GeneralizedCosine
open Filter Topology Metric Complex

private theorem series_on_ball {q : ℕ→ℂ} {g : ℂ→ℂ}
    (h : ∀z:ℂ, ‖z‖<1 → HasSum (fun n=>q n*z^n) (g z)) :
    HasFPowerSeriesOnBall g (.ofScalars ℂ q) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr=>?_
    lift r to NNReal using hr.ne_top
    apply FormalMultilinearSeries.le_radius_of_summable
    simpa [norm_mul,mul_comm] using (h (r:ℂ) (by simpa using hr)).summable.norm
  · exact zero_lt_one
  · intro z hz
    rw [←ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,mem_ball_zero_iff] at hz
    simpa [mul_comm] using h z hz

theorem coeff_bound {q : ℕ→ℂ} {g : ℂ→ℂ} {M : ℝ}
    (h : ∀z:ℂ, ‖z‖<1 → HasSum (fun n=>q n*z^n) (g z))
    (hg : ∀z:ℂ, ‖z‖<1 → ‖g z‖ ≤ M) (n:ℕ) : ‖q n‖ ≤ M := by
  have H := series_on_ball h
  have D : DifferentiableOn ℂ g (ball 0 1) := by
    simpa only [←ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one] using H.analyticOnNhd.differentiableOn
  have A : iteratedDeriv n g 0=(n.factorial:ℂ)*q n := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    simpa [nsmul_eq_mul] using (H.factorial_smul (1:ℂ) n).symm
  have b {r:ℝ} (hr:0<r) (h1:r<1) : ‖q n‖ * r^n ≤ M := by
    have c := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
      (D.diffContOnCl_ball (closedBall_subset_ball h1)) (fun z hz=> hg z (by
        rw [mem_sphere_zero_iff_norm.mp hz];exact h1))
    rw [A,norm_mul,Complex.norm_natCast,le_div_iff₀ (pow_pos hr n)] at c
    have pos : (0:ℝ)<n.factorial := by positivity
    exact (le_of_mul_le_mul_left (a:= (n.factorial:ℝ)) (by linarith only [c, mul_assoc (n.factorial:ℝ) ‖q n‖ (r^n)]) pos)
  have L : Tendsto (fun r:ℝ=> ‖q n‖ * r ^ n) (𝓝[<] 1) (𝓝 (‖q n‖ * 1^n)) :=
    ((continuous_const (y:=‖q n‖)).mul (continuous_id.pow n)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa using le_of_tendsto L (by
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s:=Set.Iio 1)) (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with r h1 h0
    exact b h0 h1)

end GeneralizedCosine


namespace GeneralizedCosine
private noncomputable def rho : ℝ := Real.pi/(2*Real.sqrt 2)
private noncomputable def amplitude : ℝ := (3*rho/4)^((1:ℝ)/3)/Real.Gamma (-(1:ℝ)/3)

private theorem pos_product :
    (3*rho/4)^((1:ℝ)/3) * Real.sqrt 3 * 2^((8:ℝ)/3) * 3^((1:ℝ)/6) *
      Real.pi^((13:ℝ)/6) = 6 * Real.pi * Real.sqrt 2 * (Real.sqrt Real.pi)^3 := by
  unfold rho
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (6:ℕ)≠0)).mp
  simp only [mul_pow]
  rw [←Real.rpow_mul_natCast (by positivity) _ 6, ←Real.rpow_mul_natCast (by positivity) _ 6,
      ←Real.rpow_mul_natCast (by positivity) _ 6, ←Real.rpow_mul_natCast (by positivity) _ 6]
  norm_num [←pow_mul, Nat.mul_comm]; try norm_num
  have root6 (y : ℝ) (hy : 0≤y) : Real.sqrt y ^ 6=y^3 := by
    rw [show 6=2*3 by decide,pow_mul,Real.sq_sqrt hy]
  have root18 : Real.sqrt Real.pi ^ 18=Real.pi^9 := by
    rw [show 18=2*9 by decide,pow_mul,Real.sq_sqrt Real.pi_pos.le]
  simp only [root6 _ (by norm_num : (0:ℝ)≤3),root6 _ (by norm_num : (0:ℝ)≤2),root18]
  field_simp
  ring_nf
  norm_num

theorem gamma_constant : amplitude / (Real.sqrt 2*(Real.sqrt Real.pi)^3) =
    -OMA.S_oeis_a258900.c := by
  have gr := Real.Gamma_add_one (by norm_num : -(1:ℝ)/3≠0)
  have reflection := Real.Gamma_mul_Gamma_one_sub ((1:ℝ)/3)
  rw [show -(1:ℝ)/3+1=2/3 by norm_num] at gr
  rw [show 1-(1:ℝ)/3=2/3 by norm_num,show Real.pi*(1/3)=Real.pi/3 by ring,
      Real.sin_pi_div_three] at reflection
  have hG := Real.Gamma_pos_of_pos (by norm_num : 0<(2:ℝ)/3)
  have hG' : Real.Gamma (-(1:ℝ)/3)≠0 := by intro e;rw [e,mul_zero] at gr;linarith
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hh : Real.Gamma (1/3) * Real.Gamma (-(1:ℝ)/3)*Real.sqrt 3 = -6*Real.pi := by
    rw [gr] at reflection
    field_simp at reflection
    linarith
  unfold amplitude OMA.S_oeis_a258900.c
  have hG'' : Real.Gamma (-(1/3:ℝ))≠0 := by convert hG' using 2; ring
  field_simp [hG',hG'']
  apply mul_right_cancel₀ h3
  convert_to (3*rho/4)^((1:ℝ)/3) * 2^((8:ℝ)/3) * 3^((1:ℝ)/6) * Real.pi^((13:ℝ)/6) * Real.sqrt 3 =
    -(Real.sqrt 2 * (Real.sqrt Real.pi)^3 * Real.Gamma (1/3) * Real.Gamma (-(1:ℝ)/3) * Real.sqrt 3) using 1 <;> try ring_nf
  have pp := pos_product
  ring_nf at pp
  linear_combination pp + (Real.sqrt 2 * (Real.sqrt Real.pi)^3) * hh

end GeneralizedCosine


namespace GeneralizedCosine
open Filter Topology Stirling

private theorem factorial_scale {k n : ℕ} (hk : 0<k) (hn : 0<n) :
    ((k*n).factorial : ℝ) = stirlingSeq (k*n) * Real.sqrt k * Real.sqrt (2*n) *
      (((k:ℝ)^k)^n * (((n:ℝ)/Real.exp 1)^n)^k) := by
  have T : stirlingSeq (k*n) * (Real.sqrt (2*(k*n:ℕ)) *
      (((k*n:ℕ):ℝ)/Real.exp 1)^(k*n)) = (k*n).factorial := by
    unfold stirlingSeq
    field_simp
  rw [← T]
  push_cast
  rw [show 2*((k:ℝ)*n) = k*(2*n) by ring,Real.sqrt_mul (by positivity)]
  rw [show (k:ℝ)*n/Real.exp 1 = k*(n/Real.exp 1) by ring,mul_pow,
    pow_mul, Nat.mul_comm k n, pow_mul]
  ring

private noncomputable def correction (n : ℕ) : ℝ :=
  (Real.sqrt n)^3 * (4*n).factorial / ((256:ℝ)^n * (n.factorial:ℝ)^4)

private theorem correction_eq {n:ℕ} (hn:0<n) :
    correction n = (Real.sqrt 2)⁻¹ * (stirlingSeq (4*n)/(stirlingSeq n)^4) := by
  have f1 := factorial_scale (k:=1) (n:=n) (by decide) hn
  simp only [Nat.cast_one,Real.sqrt_one,mul_one,one_pow,one_mul,pow_one] at f1
  rw [correction,factorial_scale (k:=4) (by decide) hn,f1,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  norm_num
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have sn := sqrt_pi_le_stirlingSeq (n:=n) hn.ne'
  have ss : stirlingSeq n ≠0 := (lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) sn).ne'
  have H : 0<((n:ℝ)/Real.exp 1)^n := by positivity
  generalize ((n:ℝ)/Real.exp 1)^n = z at H ⊢
  field_simp
  ring_nf
  norm_num

theorem stirling_correction : Tendsto correction atTop
    (𝓝 (1/(Real.sqrt 2*(Real.sqrt Real.pi)^3))) := by
  have ht := tendsto_stirlingSeq_sqrt_pi
  have ht4 : Tendsto (fun n : ℕ => stirlingSeq (4*n)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    ht.comp (tendsto_atTop_mono (fun n : ℕ => by omega : ∀ n : ℕ, n≤4*n) tendsto_id)
  have h := (ht4.div (ht.pow 4) (by positivity)).const_mul (Real.sqrt 2)⁻¹
  rw [show (Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi/(Real.sqrt Real.pi)^4) =
      1/(Real.sqrt 2*(Real.sqrt Real.pi)^3) by field_simp] at h
  exact h.congr' (eventually_atTop.2 ⟨1,fun n hn => (correction_eq (by omega : 0<n)).symm⟩)
end GeneralizedCosine


namespace GeneralizedCosine
open Filter Topology

private noncomputable def normalized (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  a n / (4*n).factorial * rho^(4*n)

private theorem rho_power (n : ℕ) :
    rho^(4*n) * (2:ℝ)^(14*n) = Real.pi^(4*n) * 256^n := by
  rw [pow_mul,pow_mul,pow_mul,←mul_pow,←mul_pow]
  congr 1
  unfold rho
  have r := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  field_simp
  ring_nf
  nlinarith [congrArg (fun x:ℝ=>x^2) r]

theorem from_normalized {a:ℕ→ℝ}
    (h : Tendsto (fun n:ℕ=>normalized a n*(n:ℝ)^((4:ℝ)/3)) atTop (𝓝 amplitude)) :
    Asymptotics.IsEquivalent atTop a (fun n : ℕ =>
     -OMA.S_oeis_a258900.c * (2:ℝ)^(14*n)*(n.factorial:ℝ)^4 /
       (Real.pi^(4*n)*(n:ℝ)^((17:ℝ)/6))) := by
  have V := h.mul stirling_correction
  rw [show amplitude * (1/(Real.sqrt 2*Real.sqrt Real.pi^3)) = -OMA.S_oeis_a258900.c by simpa [div_eq_mul_inv] using gamma_constant] at V
  have cp : 0<OMA.S_oeis_a258900.c := by unfold OMA.S_oeis_a258900.c; exact div_pos (Real.Gamma_pos_of_pos (by norm_num)) (by positivity)
  have W := V.div_const (-OMA.S_oeis_a258900.c)
  rw [div_self (neg_ne_zero.mpr cp.ne')] at W
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply W.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have square : Real.sqrt (n:ℝ)^3=(n:ℝ)^((3:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast np.le];norm_num
  have addp : (n:ℝ)^((4:ℝ)/3) * (n:ℝ)^((3:ℝ)/2) = (n:ℝ)^((17:ℝ)/6) := by
    rw [←Real.rpow_add np];norm_num
  change normalized a n * _ * correction n / _ = _ / _
  rw [normalized,correction,square]
  have r := rho_power n
  field_simp
  linear_combination -(a n * (n:ℝ)^((17:ℝ)/6)) * r -
    (a n * rho^(4*n) * (2:ℝ)^(14*n)) * addp
end GeneralizedCosine


namespace GeneralizedCosine
open Filter Topology
noncomputable section
private def lead : ℝ := (3*rho/4)^((1:ℝ)/3)
private def second : ℝ := -(3/28)*(3*rho/4)^((5:ℝ)/3)
private def residual (a:ℕ→ℝ) (n:ℕ) : ℝ := normalized a n -
  (lead*bin (1/3) n + lead/8*bin (4/3) n + second*bin (5/3) n)
private def twice (a:ℕ→ℝ) (n:ℕ) : ℝ := (n+1)*(n+2)*residual a (n+2)

private theorem g_nonzero (k:ℕ) (hk:k%3≠0) : Real.Gamma (-(k:ℝ)/3)≠0 := by
  apply Real.Gamma_ne_zero
  intro m h
  have u : k=3*m := by exact_mod_cast (show (k:ℝ)=3*m by linarith)
  simp [u] at hk

private theorem lower_limit {s:ℝ} (hs:1/3<s) (hg : Real.Gamma (-s)≠0) :
    Tendsto (fun n:ℕ=>bin s n*(n:ℝ)^((4:ℝ)/3)) atTop (𝓝 0) := by
  have H := bin_limit s hg
  have t := (tendsto_rpow_neg_atTop (by linarith : 0<s-(1:ℝ)/3)).comp tendsto_natCast_atTop_atTop
  have V := H.mul t
  simp only [mul_zero] at V
  apply V.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change bin s n * (n:ℝ)^(1+s) * (n:ℝ)^(-(s-1/3))=_
  rw [mul_assoc,←Real.rpow_add (by exact_mod_cast hn)]
  congr 2
  ring

theorem from_bounded_remainder (a:ℕ→ℝ) (M:ℝ) (hm:∀ n, |twice a n|≤M) :
    Tendsto (fun n:ℕ=>normalized a n*(n:ℝ)^((4:ℝ)/3)) atTop (𝓝 amplitude) := by
  have M0 := (abs_nonneg _).trans (hm 0)
  have U : Tendsto (fun n:ℕ=>residual a n*(n:ℝ)^((4:ℝ)/3)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ (g:= fun n:ℕ => 2*M*(n:ℝ)^(-(2:ℝ)/3))
    · have V := (tendsto_rpow_neg_atTop (by norm_num : 0<(2:ℝ)/3)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
      simpa [neg_div,Function.comp_def] using V.const_mul (2*M)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      obtain ⟨j,rfl⟩ : ∃j,n=j+2 := ⟨n-2,by omega⟩
      let N : ℝ := (j:ℝ)+2
      have N0 : 0<N := by dsimp [N];positivity
      have h := hm j
      simp only [twice,abs_mul,abs_of_nonneg (show 0≤(j:ℝ)+1 by positivity), abs_of_nonneg (show 0≤(j:ℝ)+2 by positivity)] at h
      have H : |residual a (j+2)| * N^2 ≤ 2*M := by
        dsimp [N] at *
        nlinarith [mul_nonneg (abs_nonneg (residual a (j+2))) (show (0:ℝ)≤j by positivity),
          mul_nonneg (abs_nonneg (residual a (j+2))) (sq_nonneg (j:ℝ))]
      push_cast
      change |residual a (j+2) * N^((4:ℝ)/3)| ≤ 2*M*N^(-(2:ℝ)/3)
      rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos N0 _),show -(2:ℝ)/3= -(2/3) by ring,Real.rpow_neg N0.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos N0 _),mul_assoc,←Real.rpow_add N0]
      norm_num
      exact H
  have L := bin_limit ((1:ℝ)/3) (by convert g_nonzero 1 (by decide) using 2; norm_num)
  norm_num at L
  have J := lower_limit (s:=(4:ℝ)/3) (by norm_num) (by convert g_nonzero 4 (by decide) using 2; norm_num)
  have K := lower_limit (s:=(5:ℝ)/3) (by norm_num) (by convert g_nonzero 5 (by decide) using 2; norm_num)
  have t := (((L.const_mul lead).add (J.const_mul (lead/8))).add (K.const_mul second)).add U
  simp only [mul_zero,add_zero] at t
  convert t using 1
  · ext n; dsimp only [residual];ring
  · simp [amplitude,lead,div_eq_mul_inv]
end
end GeneralizedCosine


namespace OMA.R_oeis_a258900_R1
open GeneralizedCosine Filter Topology
open OMA.S_oeis_a258900 (C S)

/-- The normalized cosine after the first three Puiseux terms are removed has a
second derivative analytic in the disk and continuous up to each regular boundary arc. -/
def H1 : Prop :=
  ∀ C T : PowerSeries ℝ, PowerSeries.constantCoeff C = 1 →
    PowerSeries.constantCoeff T = 0 → PowerSeries.derivative ℝ T = 1+T^4 →
    PowerSeries.derivative ℝ C = -(T^3)*C →
    let R : ℝ := Real.pi / (2 * Real.sqrt 2)
    let d : ℝ := 3*R/4
    let bin (s : ℝ) (k : ℕ) := (∏ j ∈ Finset.range k, (-s+(j:ℝ)))/(k.factorial:ℝ)
    let q (n : ℕ) : ℂ :=
      let k := n+2
      (((n:ℝ)+1)*((n:ℝ)+2) *
        ((PowerSeries.coeff (4*k) C : ℝ)*R^(4*k) -
          (d^((1:ℝ)/3)*bin (1/3) k + d^((1:ℝ)/3)/8*bin (4/3) k -
            (3/28)*d^((5:ℝ)/3)*bin (5/3) k)) : ℝ)
    ∃ g : ℂ→ℂ, (∀ z:ℂ, ‖z‖<1 → HasSum (fun n=>q n*z^n) (g z)) ∧
      ContinuousOn g (Metric.closedBall 0 1 \ {(1:ℂ)})

/-- Local cusp regularity: the second derivative of the three-term remainder
stays bounded on approach to the singular point from the open disk. -/
def H2 : Prop :=
  ∀ C T : PowerSeries ℝ, PowerSeries.constantCoeff C = 1 →
    PowerSeries.constantCoeff T = 0 → PowerSeries.derivative ℝ T = 1+T^4 →
    PowerSeries.derivative ℝ C = -(T^3)*C →
    let R : ℝ := Real.pi / (2 * Real.sqrt 2)
    let d : ℝ := 3*R/4
    let bin (s : ℝ) (k : ℕ) := (∏ j ∈ Finset.range k, (-s+(j:ℝ)))/(k.factorial:ℝ)
    let q (n : ℕ) : ℂ :=
      let k := n+2
      (((n:ℝ)+1)*((n:ℝ)+2) *
        ((PowerSeries.coeff (4*k) C : ℝ)*R^(4*k) -
          (d^((1:ℝ)/3)*bin (1/3) k + d^((1:ℝ)/3)/8*bin (4/3) k -
            (3/28)*d^((5:ℝ)/3)*bin (5/3) k)) : ℝ)
    ∃ ε:ℝ, 0<ε ∧ ∃ M:ℝ, ∀ z:ℂ, ‖z‖<1 → ‖1-z‖<ε →
      ∃ v:ℂ, HasSum (fun n => q n*z^n) v ∧ ‖v‖≤M

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258900.main := by
  intro far near a a0 relation
  obtain ⟨T,_,ht0,ht,hc⟩ := source_ode a0 relation
  have h0 : PowerSeries.constantCoeff (C a)=1 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply];simp [C,a0]
  let t (n:ℕ) := (twice a n : ℂ)
  have identify (n:ℕ) : PowerSeries.coeff (4*n) (C a) * rho^(4*n) = normalized a n := by
    simp [C,normalized]
  have ⟨g,hg,continuity⟩ := far (C a) T h0 ht0 ht hc
  obtain ⟨ε,he,M,hM⟩ := near (C a) T h0 ht0 ht hc
  have model (n:ℕ) : t n =
    ((((n:ℝ)+1)*((n:ℝ)+2)*
      ((PowerSeries.coeff (4*(n+2)) (C a))*rho^(4*(n+2)) -
        ((3*rho/4)^((1:ℝ)/3)*bin (1/3) (n+2) + (3*rho/4)^((1:ℝ)/3)/8*bin (4/3) (n+2) -
          (3/28)*(3*rho/4)^((5:ℝ)/3)*bin (5/3) (n+2))):ℝ):ℂ) := by
    rw [identify]
    dsimp [t,twice,GeneralizedCosine.residual,lead,second]
    push_cast
    ring
  let K := Metric.closedBall (0:ℂ) 1 ∩ {z:ℂ | ε≤‖1-z‖}
  have compact : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)
  have sub : K ⊆ Metric.closedBall (0:ℂ) 1 \ {1} := by
    rintro z ⟨hz,hd⟩
    refine ⟨hz,?_⟩
    rintro rfl
    change ε≤‖(1:ℂ)-1‖ at hd
    simp at hd; exact he.not_ge hd
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn (continuity.mono sub)
  have hs (z:ℂ) (hz:‖z‖<1) : HasSum (fun n=> t n*z^n) (g z) := by
    simpa only [model, rho, bin] using hg z hz
  have bound (z:ℂ) (hz:‖z‖<1) : ‖g z‖ ≤ max B M := by
    by_cases hnear : ‖1-z‖<ε
    · apply le_trans _ (le_max_right _ _)
      obtain ⟨v,hv,hvM⟩ := hM z hz hnear
      have hv' : HasSum (fun n=>t n*z^n) v := by simpa only [model,rho,bin] using hv
      rw [(hs z hz).unique hv']
      exact hvM
    · exact (hB z ⟨by simpa [Metric.mem_closedBall] using hz.le,le_of_not_gt hnear⟩).trans (le_max_left _ _)
  apply from_normalized
  apply from_bounded_remainder a (max B M)
  intro n
  simpa [t] using coeff_bound hs bound n
end OMA.R_oeis_a258900_R1

