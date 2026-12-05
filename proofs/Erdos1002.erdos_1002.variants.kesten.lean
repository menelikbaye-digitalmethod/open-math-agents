import FormalConjectures.ErdosProblems.«1002»
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
/-! Proof of Kesten (1960) Cauchy limit law for Erdos 1002. -/
namespace Kesten1002
open Filter MeasureTheory Real Set Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
lemma vIoo{a b:ℝ}:volume (Ioo a b)≠⊤:=by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top
lemma vIco{a b:ℝ}:volume (Ico a b)≠⊤:=by rw [Real.volume_Ico];exact ENNReal.ofReal_ne_top
lemma vIooLt{a b:ℝ}:volume (Ioo a b)<⊤:=by rw [Real.volume_Ioo];exact ENNReal.ofReal_lt_top
lemma vIcoLt{a b:ℝ}:volume (Ico a b)<⊤:=by rw [Real.volume_Ico];exact ENNReal.ofReal_lt_top
alias Q0:=mul_le_mul_of_nonneg_left
alias Q1:=mul_le_mul_of_nonneg_right
alias Q2:=div_le_div_of_nonneg_right
alias Q3:=div_le_div_of_nonneg_left
alias Q4:=abs_integral_le_integral_abs
alias Q5:=MeasureTheory.integral_Ioc_eq_integral_Ioo
alias Q6:=MeasureTheory.integral_Ico_eq_integral_Ioo
alias Q7:=MeasureTheory.integral_image_eq_integral_abs_deriv_smul
alias Q8:=tendsto_of_tendsto_of_tendsto_of_le_of_le'
alias Q9:=Finset.abs_sum_le_sum_abs
alias Qa:=Finset.sum_le_sum
alias Qb:=Finset.sum_const
alias Qc:=Finset.card_range
alias Qd:=Finset.prod_le_one
alias Qe:=Finset.prod_nonneg
alias Qf:=Finset.sum_congr
alias Qg:=Finset.prod_congr
alias Qh:=Finset.sum_sub_distrib
alias Qi:=Finset.sum_add_distrib
alias Qj:=Finset.sum_neg_distrib
alias Qk:=Finset.sum_nonneg
alias Ql:=Finset.sum_image
alias Qm:=Finset.sum_union
alias Qn:=Finset.sum_comm
alias Qo:=Finset.sum_le_sum_of_subset_of_nonneg
alias Qp:=Finset.sum_filter_add_sum_filter_not
alias Qq:=Finset.filter_insert
alias Qr:=Finset.card_insert_of_notMem
alias Qs:=Finset.card_eq_sum_ones
alias Qt:=Finset.range_zero
alias Qu:=Finset.mem_singleton
alias Qv:=Finset.mem_insert_self
alias Qw:=Finset.mul_sum
alias Qx:=Finset.sum_mul
alias Qy:=Finset.abs_prod
alias Qz:=Finset.measurable_sum
alias QA:=Finset.measurable_prod
alias QB:=Finset.sum_range_succ
alias QC:=Finset.sum_range_add
alias QD:=Finset.sum_Ico_consecutive
alias QE:=Finset.sum_Ico_succ_top
alias QF:=Finset.sum_eq_single
alias QG:=Finset.sum_eq_zero
alias QH:=Finset.sum_filter
alias QI:=Finset.card_le_card
alias QJ:=Finset.card_filter
alias QK:=Finset.card_image_of_injOn
alias QL:=Finset.length_sort
alias QM:=Finset.mem_sort
alias QN:=Finset.countable_toSet
alias QO:=Finset.mem_Icc
alias QP:=Finset.mem_Ico
alias QQ:=Finset.mem_union
alias QR:=Finset.mem_insert
alias QS:=Finset.mem_filter
alias QT:=Finset.mem_range
alias QU:=Finset.mem_image
alias QV:=Finset.disjoint_left
alias QW:=Finset.sum_insert
alias QX:=Finset.prod_insert
alias QY:=Finset.card_union_le
alias QZ:=Finset.card_powersetCard
alias Y0:=Finset.sum_empty
alias Y1:=Finset.sum_singleton
alias Y2:=Finset.sum_subset
alias Y3:=Finset.sum_bij
alias Y4:=mem_powersetCard
alias Y5:=Nat.cast_nonneg
alias Y6:=Nat.cast_sub
alias Y7:=Nat.cast_add
alias Y8:=Nat.cast_zero
alias Y9:=Nat.cast_sum
alias Ya:=Nat.floor_le
alias Yb:=Nat.lt_floor_add_one
alias Yc:=Nat.le_floor
alias Yd:=Nat.floor_mono
alias Ye:=Nat.floor_eq_iff
alias Yf:=Nat.floor_of_nonpos
alias Yg:=Nat.card_Ico
alias Yh:=Nat.card_Icc
alias Yi:=Nat.pow_le_pow_right
alias Yj:=Nat.ceil_lt_add_one
alias Yk:=Nat.le_ceil
alias Yl:=Nat.ceil_le
alias Ym:=Nat.ceil_mono
alias Yn:=Nat.pos_of_ne_zero
alias Yo:=Nat.le_succ
alias Yp:=Nat.le_mul_of_pos_right
alias Yq:=Nat.strong_induction_on
alias Yr:=Nat.mod_lt
alias Ys:=Nat.le_div_iff_mul_le
alias Yt:=Nat.mul_le_mul_left
alias Yu:=Nat.mul_le_mul_right
alias Yv:=Nat.sub_le
alias Yw:=Nat.le_induction
alias Yx:=Int.fract_nonneg
alias Yy:=Int.fract_lt_one
alias Yz:=Int.floor_add_fract
alias YA:=Int.fract_add_intCast
alias YB:=Int.natCast_floor_eq_floor
alias YC:=Int.fract_eq_self
alias YD:=Int.cast_natCast
alias YE:=Int.fract_eq_zero_iff
alias YF:=Real.norm_eq_abs
alias YG:=Real.volume_Ioo
alias YH:=Real.volume_Ico
alias YI:=Real.volume_Ioc
alias YJ:=Real.abs_cos_le_one
alias YK:=Real.abs_sin_le_abs
alias YL:=Real.continuous_cos
alias YM:=Real.continuous_sin
alias YN:=Real.tendsto_log_atTop
alias YO:=Real.log_pos
alias YP:=Real.log_nonneg
alias YQ:=Real.log_nonpos
alias YR:=Real.log_pow
alias YS:=Real.log_mul
alias YT:=Real.log_inv
alias YU:=Real.log_exp
alias YV:=Real.log_one
alias YW:=Real.log_div
alias YX:=Real.log_le_log
alias YY:=Real.log_le_log_iff
alias YZ:=Real.log_lt_log_iff
alias Z0:=Real.le_log_iff_exp_le
alias Z1:=Real.log_le_sub_one_of_pos
alias Z2:=Real.pi_ne_zero
alias Z3:=Real.summable_nat_pow_inv
alias Z4:=Real.sin_sq_add_cos_sq
alias Z5:=Real.hasDerivAt_sin
alias Z6:=Real.exp_pos
alias Z7:=Real.exp_nat_mul
alias Z8:=Real.exp_log
alias Z9:=Real.exp_le_exp
alias Za:=Real.exp_lt_one_iff
alias Zb:=Real.exp_le_one_iff
alias Zc:=Real.sqrt_pos
alias Zd:=Real.sqrt_nonneg
alias Ze:=Real.sq_sqrt
alias Zf:=Real.mul_self_sqrt
alias Zg:=Real.le_sqrt
alias Zh:=Real.le_sqrt_of_sq_le
alias Zi:=Real.dist_eq
alias Zj:=Complex.norm_exp_ofReal_mul_I
alias Zk:=Complex.ofReal_ne_zero
alias Zl:=Complex.ofReal_mul
alias Zm:=Complex.exp_add
alias Zn:=Complex.norm_exp
alias Zo:=Complex.mul_re
alias Zp:=Complex.continuous_ofReal
alias Zq:=Complex.hasDerivAt_exp
alias Zr:=ENNReal.ofReal_ne_top
alias Zs:=ENNReal.ofReal_lt_top
alias Zt:=ENNReal.toReal_ofReal
alias Zu:=ENNReal.toReal_mono
alias Zv:=ENNReal.toReal_nonneg
alias Zw:=ENNReal.toReal_sum
alias Zx:=ENNReal.sum_lt_top
alias Zy:=Set.indicator_of_mem
alias Zz:=Set.indicator_of_notMem
alias ZA:=Set.indicator_nonneg
alias ZB:=Set.inter_eq_right
alias ZC:=Set.inter_comm
alias ZD:=Set.Ioc_union_Ioc_eq_Ioc
alias ZE:=Set.Ioc_disjoint_Ioc_of_le
alias ZF:=Set.disjoint_left
alias ZG:=Set.countable_range
alias ZH:=Set.inter_subset_left
alias ZI:=Set.mem_Ioo
alias ZJ:=Set.mem_image
alias ZK:=Set.mem_iUnion
alias ZL:=Set.mem_inter_iff
alias ZM:=Measurable.of_discrete
alias ZN:=Measurable.ite
alias ZO:=MeasurableSet.biUnion
alias ZP:=MeasurableSet.biInter
alias ZQ:=MeasurableSet.iInter
alias ZR:=IntegrableOn.of_bound
alias ZS:=Integrable.of_bound
alias ZT:=Integrable.mono'
alias ZU:=measurableSet_Ioo
alias ZV:=measurableSet_Ico
alias ZW:=measurableSet_Ioc
alias ZX:=measurableSet_lt
alias ZY:=measurableSet_le
alias ZZ:=measurable_const
alias K1:=measurable_id
alias K2:=measurable_pi_lambda
alias K3:=continuous_const
alias K4:=continuous_id
alias K5:=setIntegral_const
alias K6:=setIntegral_mono_on
alias K7:=setIntegral_mono_set
alias K8:=setIntegral_mono_ae_restrict
alias K9:=setIntegral_congr_fun
alias Ka:=setIntegral_indicator
alias Kb:=setIntegral_union
alias Kc:=setIntegral_le_integral
alias Kd:=integral_indicator
alias Ke:=integral_finsetSum
alias Kf:=integrable_finsetSum
alias Kg:=integrable_indicator_iff
alias Kh:=integrableOn_const
alias Ki:=integrable_const
alias Kj:=integral_const_mul
alias Kk:=integral_const
alias Kl:=integral_congr_ae
alias Kn:=integral_sub
alias Ko:=integral_add
alias Kq:=integral_mono
alias Kr:=integral_mono_ae
alias Ks:=integral_nonneg
alias Kt:=Ioo_ae_eq_Ioc
alias Ku:=eventually_ge_atTop
alias Kv:=eventually_gt_atTop
alias Kw:=eventually_atTop
alias Kx:=ae_restrict_mem
alias Ky:=ae_of_all
alias Kz:=tendsto_const_nhds
alias KA:=tendsto_inv_atTop_zero
alias KB:=tendsto_natCast_atTop_atTop
alias KC:=tendsto_atTop_atTop
alias KD:=tendsto_zero_iff_norm_tendsto_zero
alias KE:=tendsto_pow_atTop_nhds_zero_of_lt_one
alias KF:=tendsto_nhds_unique
alias KG:=Metric.tendsto_atTop
alias KH:=Metric.continuous_iff
alias KI:=nhdsWithin_le_nhds
alias KJ:=self_mem_nhdsWithin
alias KK:=gt_mem_nhds
alias KL:=ge_mem_nhds
alias KM:=measure_ne_top
alias KN:=measure_lt_top
alias KO:=measure_mono
alias KP:=measure_mono_null
alias KQ:=measure_biUnion_finset_le
alias KR:=Measure.restrict_apply'
alias KS:=probReal_univ
alias KT:=abs_of_nonneg
alias KU:=abs_of_pos
alias KV:=abs_add_le
alias KW:=abs_sub_le
alias KX:=abs_sub_comm
alias KY:=abs_sub_abs_le_abs_sub
alias KZ:=abs_nonneg
alias W0:=abs_mul
alias W1:=abs_div
alias W2:=abs_pow
alias W3:=abs_neg
alias W4:=abs_one
alias W5:=abs_zero
alias W6:=abs_le
alias W7:=abs_sub
alias W8:=add_le_add
alias W9:=mul_le_mul
alias Wa:=mul_nonneg
alias Wb:=div_nonneg
alias Wc:=div_le_iff₀
alias Wd:=le_div_iff₀
alias We:=le_div_iff₀'
alias Wf:=lt_div_iff₀
alias Wg:=div_lt_iff₀
alias Wh:=div_le_div_iff₀
alias Wi:=div_le_div_iff_of_pos_right
alias Wj:=div_le_div₀
alias Wk:=one_div_le_one_div_of_le
alias Wl:=one_le_inv₀
alias Wm:=one_le_pow₀
alias Wn:=inv_nonneg
alias Wo:=inv_pos
alias Wp:=pow_nonneg
alias Wq:=sq_nonneg
alias Wr:=sq_pos_of_pos
alias Ws:=sub_nonneg
alias Wt:=zero_le_one
alias Wu:=zero_lt_one
alias Wv:=smul_eq_mul
alias Ww:=nsmul_eq_mul
alias Wx:=one_smul
alias Wy:=div_eq_mul_inv
alias Wz:=one_div_mul_eq_div
alias WA:=mul_div_cancel₀
alias WB:=inv_mul_cancel₀
alias WC:=le_max_left
alias WD:=le_max_right
alias WE:=List.length_take_of_le
alias WF:=List.mem_of_mem_take
alias WG:=List.mem_of_mem_drop
alias WH:=List.length_drop
alias WI:=List.isChain_iff_getElem
alias WJ:=List.isChain_cons_cons
alias WK:=List.isChain_iff_pairwise
alias WL:=List.isChain_append
alias WM:=List.pairwise_iff_getElem
alias WN:=List.pairwise_cons
alias WO:=List.ext_getElem
alias WP:=List.getElem_ofFn
alias WQ:=List.getElem_mem
alias WR:=List.getElem_range
alias WS:=List.getElem_map
alias WT:=List.take_append_drop
alias WU:=List.take_succ_eq_append_getElem
alias WV:=List.take_length
alias WW:=List.take_take
alias WX:=List.length_ofFn
alias WY:=List.length_cons
alias WZ:=List.length_singleton
alias F0:=List.cons_ne_nil
alias F1:=List.map_cons
alias F2:=List.map_nil
alias F3:=List.mem_singleton
alias F4:=List.mem_cons
alias F5:=List.mem_ofFn
alias F6:=List.mem_map
alias F7:=List.prod_cons
alias F8:=List.prod_singleton
alias F9:=List.sum_cons
alias Fa:=List.reverseRecOn
alias Fb:=Function.iterate_add_apply
alias Fc:=Function.iterate_succ_apply'
alias Fd:=Function.iterate_succ_apply
alias Fe:=Function.iterate_zero
alias Ff:=Option.getD_some
alias Fg:=getElem?_pos
alias Fh:=Eventually.of_forall
alias Fi:=one_mul
alias Fj:=mul_one
alias Fk:=le_rfl
alias Fl:=lt_of_lt_of_le
alias Fm:=lt_of_le_of_ne
alias Fn:=le_trans
alias Fo:=mul_comm
alias Fp:=mul_assoc
alias Fq:=add_comm
alias Fr:=sub_zero
alias Fs:=add_zero
alias Ft:=zero_add
alias Fu:=mul_zero
alias Fv:=zero_mul
alias Fw:=pow_succ
alias Fx:=pow_zero
alias Fy:=one_pow
alias Fz:=inv_inv
alias FA:=one_div
alias FB:=inv_eq_one_div
alias FC:=mul_pos
alias FD:=div_pos
alias FE:=pow_pos
alias FF:=mul_lt_mul_of_pos_left
alias FG:=mul_lt_mul_of_pos_right
alias FH:=norm_nonneg
alias FI:=div_self
alias FJ:=mul_sub
alias FK:=sub_div
alias FL:=add_div
alias FM:=add_mul
alias FN:=mul_add
alias FO:=mul_div_assoc
alias FP:=mul_pow
alias FQ:=pow_mul
alias FR:=pow_le_one₀
alias FS:=pow_le_pow_of_le_one
alias FT:=neg_mul
alias FU:=sub_self
alias FV:=add_sub_cancel
alias FW:=le_abs_self
alias FX:=not_lt
alias FY:=eq_or_lt_of_le
alias FZ:=le_total
alias Q00:=one_div_pow
open Filter MeasureTheory ProbabilityTheory Real Set Finset
open scoped Topology ENNReal NNReal FourierTransform
lemma XB (z:ℂ) (hz:0 < z.re) :
 ∫ x in Ioi (0:ℝ),Complex.exp (-(z*(x:ℂ)))=z⁻¹:=by
 have H0:z≠0:=fun h=>by simp [h] at hz
 have H1:∀ x∈Ici (0:ℝ),
  HasDerivAt (fun t:ℝ=>-z⁻¹*Complex.exp (-(z*(t:ℂ))))
   (Complex.exp (-(z*(x:ℂ)))) x:=by
  intro x _
  have h1:HasDerivAt (fun t:ℝ=>-(z*(t:ℂ))) (-z) x:=by
   have h0:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 x:=Complex.ofRealCLM.hasDerivAt;simpa only [Pi.neg_def,Fj] using (h0.const_mul z).neg
  have h2:=(Zq _).comp x h1;have h3:=h2.const_mul (-z⁻¹)
  have H2:-z⁻¹*(Complex.exp (-(z*(x:ℂ)))*-z)=Complex.exp (-(z*(x:ℂ))):=by
   field_simp [H0]
  exact H2 ▸ h3
 have H3:Tendsto (fun t:ℝ=>-z⁻¹*Complex.exp (-(z*(t:ℂ)))) atTop (𝓝 0):=by
  have H4:Tendsto (fun t:ℝ=>-(z.re*t)) atTop atBot:=by
   have:=Filter.Tendsto.const_mul_atTop hz tendsto_id
   exact Filter.tendsto_neg_atTop_atBot.comp this
  have H5:Tendsto (fun t:ℝ=>‖Complex.exp (-(z*(t:ℂ)))‖) atTop (𝓝 0):=by
   have H6:(fun t:ℝ=>‖Complex.exp (-(z*(t:ℂ)))‖)=fun t:ℝ=>exp (-(z.re*t)):=by
    ext t;rw [Zn]
    simp
   rw [H6];exact Real.tendsto_exp_atBot.comp H4
  have H7:Tendsto (fun t:ℝ=>Complex.exp (-(z*(t:ℂ)))) atTop (𝓝 0) :=
   KD.mpr H5
  simpa using H7.const_mul (-z⁻¹)
 have H8:IntegrableOn (fun x:ℝ=>Complex.exp (-(z*(x:ℂ)))) (Ioi 0) volume:=by
  have H9:∀ x:ℝ,‖Complex.exp (-(z*(x:ℂ)))‖=exp (-z.re*x):=by
   intro x;rw [Zn];simp
  refine ZT (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0)
   (by fun_prop:Continuous fun x:ℝ=>Complex.exp (-(z*(x:ℂ)))).aestronglyMeasurable ?_
  filter_upwards with x
  rw [H9]
 have h:=integral_Ioi_of_hasDerivAt_of_tendsto' H1 H8 H3;simpa using h
lemma XY (γ:ℝ) (hγ:0 < γ) (ξ:ℝ) :
 𝓕 (fun x:ℝ=>(exp (-(2*π*γ*|x|)):ℂ)) ξ =
  ((γ/(π*(γ^2+ξ^2)):ℝ):ℂ):=by
 rw [Real.fourier_eq']
 let f:ℝ->ℂ:=fun x =>
  Complex.exp (((-2*π*inner ℝ x ξ:ℝ):ℂ)*Complex.I) • (exp (-(2*π*γ*|x|)):ℂ)
 have H0 (x:ℝ):f x=Complex.exp (-(2*π*((γ*|x| : ℝ)+(x*ξ:ℝ)*Complex.I))):=by
  simp only [f,RCLike.inner_apply,conj_trivial,Wv];rw [Complex.ofReal_exp,<- Zm];congr 1;push_cast;ring
 have H1:Integrable f volume:=by
  have H2:Integrable (fun x:ℝ=>exp (-(2*π*γ)*|x|)) volume:=by
   have H3:0<2*π*γ:=by positivity
   have H4:IntegrableOn (fun x:ℝ=>exp (-(2*π*γ)*x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr H3) 0
   have H5:IntegrableOn (fun x:ℝ=>exp (2*π*γ*x)) (Iic 0) volume:=by
    simpa [FT] using (integrableOn_exp_mul_Iic H3 0)
   have h1:IntegrableOn (fun x:ℝ=>exp (-(2*π*γ)*|x|)) (Ioi 0) volume :=
    H4.congr_fun (fun x hx=>by rw [KU hx]) measurableSet_Ioi
   have h2:IntegrableOn (fun x:ℝ=>exp (-(2*π*γ)*|x|)) (Iic 0) volume :=
    H5.congr_fun (fun x hx=>by rw [abs_of_nonpos hx];ring_nf) measurableSet_Iic
   rw [<- integrableOn_univ,<- Iic_union_Ioi (a:=(0:ℝ))];exact h2.union h1
  refine H2.mono' (by
   have hc:Continuous f:=by
    have H6:f=fun x=>Complex.exp (-(2*π*((γ*|x| : ℝ)+(x*ξ:ℝ)*Complex.I))) :=
     funext H0
    rw [H6];fun_prop
   exact hc.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [H0,Zn]
  have H7:(-(2*(π:ℂ)*((γ*|x| : ℝ)+(x*ξ:ℝ)*Complex.I))).re=-(2*π*γ)*|x| := by
   simp [Zo,Complex.ofReal_re,Complex.ofReal_im];ring
  rw [H7]
 change ∫ x:ℝ,f x=_
 rw [<- setIntegral_univ,<- Iic_union_Ioi (a:=(0:ℝ)),
  Kb (Iic_disjoint_Ioi Fk) measurableSet_Ioi H1.integrableOn H1.integrableOn]
 have H8:∫ x in Ioi (0:ℝ),f x=(2*π*((γ:ℂ)+(ξ:ℂ)*Complex.I))⁻¹:=by
  have H9:Set.EqOn f (fun x:ℝ=>Complex.exp (-((2*π*((γ:ℂ)+(ξ:ℂ)*Complex.I))*(x:ℂ)))) (Ioi 0):=by
   intro x hx;rw [H0,KU hx];congr 1;push_cast;ring
  rw [K9 measurableSet_Ioi H9];apply XB
  have:(2*(π:ℂ)*((γ:ℂ)+(ξ:ℂ)*Complex.I)).re=2*π*γ:=by
   simp [Zo]
  rw [this];positivity
 have Ha:∫ x in Iic (0:ℝ),f x=(2*π*((γ:ℂ)-(ξ:ℂ)*Complex.I))⁻¹:=by
  have Hb:∫ x in Iic (0:ℝ),f x=∫ x in Ioi (0:ℝ),f (-x):=by
   rw [MeasureTheory.integral_Iic_eq_integral_Iio];have Hc:MeasurePreserving Neg.neg (volume:Measure ℝ) volume:=Measure.measurePreserving_neg volume
   have Hd:Neg.neg ⁻¹' Iio (0:ℝ)=Ioi (0:ℝ):=by ext x;simp
   rw [<- Hd,<- Hc.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding f (Iio 0)]
  rw [Hb]
  have H9:Set.EqOn (fun x=>f (-x))
   (fun x:ℝ=>Complex.exp (-((2*π*((γ:ℂ)-(ξ:ℂ)*Complex.I))*(x:ℂ)))) (Ioi 0):=by
   intro x hx;change f (-x)=_;rw [H0 (-x),W3,KU hx];congr 1;push_cast;ring
  rw [K9 measurableSet_Ioi H9];apply XB
  have:(2*(π:ℂ)*((γ:ℂ)-(ξ:ℂ)*Complex.I)).re=2*π*γ:=by
   simp [Zo]
  rw [this];positivity
 rw [Ha,H8];have He:(π:ℂ)≠0:=Zk.mpr Z2
 have h1:((γ:ℂ)+(ξ:ℂ)*Complex.I)≠0:=by
  intro h;have:=congrArg Complex.re h;simp at this;linarith
 have h2:((γ:ℂ)-(ξ:ℂ)*Complex.I)≠0:=by
  intro h;have:=congrArg Complex.re h;simp at this;linarith
 have h3:((γ:ℂ)^2+(ξ:ℂ)^2)≠0:=by
  have:(γ^2+ξ^2:ℝ)≠0:=by positivity
  exact_mod_cast this
 push_cast;field_simp [He,h1,h2,h3];ring_nf;simp [Complex.I_sq]
lemma Jr (γ:ℝ≥0) (hγ:0 < γ) (t:ℝ) :
 charFun (cauchyMeasure 0 γ) t=((exp (-(γ:ℝ)*|t|):ℝ):ℂ):=by
 have hγpos:(0:ℝ) < γ:=by exact_mod_cast hγ
 have hγne:γ≠0:=hγ.ne'
 rw [charFun_apply_real,cauchyMeasure_of_scale_ne_zero 0 hγne,
  integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 γ)
   (Ky _ fun x=>by simp [cauchyPDF])]
 have H0 (x:ℝ):(cauchyPDF 0 γ x).toReal=(γ:ℝ)/(π*((γ:ℝ)^2+x^2)):=by
  rw [cauchyPDF,Zt (cauchyPDF_pos 0 hγne x).le,cauchyPDFReal_def',Fr];have hγr:(γ:ℝ)≠0:=hγpos.ne'
  have H1:(γ:ℝ)^2+x^2≠0:=by positivity
  rw [NNReal.coe_inv];field_simp [Z2,hγr,H1]
 let f:ℝ->ℂ:=fun x=>(exp (-(2*π*(γ:ℝ)*|x|)):ℂ)
 have H2:Continuous f:=by dsimp [f];fun_prop
 have H3:Integrable f volume:=by
  have H4:0<2*π*(γ:ℝ):=by positivity
  have H5:Integrable (fun x:ℝ=>exp (-(2*π*(γ:ℝ))*|x|)) volume:=by
   have H6:IntegrableOn (fun x:ℝ=>exp (-(2*π*(γ:ℝ))*x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr H4) 0
   have H7:IntegrableOn (fun x:ℝ=>exp (2*π*(γ:ℝ)*x)) (Iic 0) volume:=by
    simpa [FT] using (integrableOn_exp_mul_Iic H4 0)
   have h1:IntegrableOn (fun x:ℝ=>exp (-(2*π*(γ:ℝ))*|x|)) (Ioi 0) volume :=
    H6.congr_fun (fun x hx=>by rw [KU hx]) measurableSet_Ioi
   have h2:IntegrableOn (fun x:ℝ=>exp (-(2*π*(γ:ℝ))*|x|)) (Iic 0) volume :=
    H7.congr_fun (fun x hx=>by rw [abs_of_nonpos hx];ring_nf) measurableSet_Iic
   rw [<- integrableOn_univ,<- Iic_union_Ioi (a:=(0:ℝ))];exact h2.union h1
  have H8:f=fun x=>((exp (-(2*π*(γ:ℝ))*|x|):ℝ):ℂ):=by
   ext x;dsimp [f];congr 2;ring
  rw [H8];exact H5.ofReal
 have H9:𝓕 f=fun ξ:ℝ=>(cauchyPDFReal 0 γ ξ:ℂ):=by
  ext ξ;rw [XY γ hγpos ξ];have h1:=H0 ξ;rw [cauchyPDF,Zt (cauchyPDF_pos 0 hγne ξ).le] at h1;rw [<- h1]
 have Ha:Integrable (𝓕 f) volume:=by
  rw [H9];exact (integrable_cauchyPDFReal 0).ofReal
 have Hb:=congrFun (H2.fourierInv_fourier_eq H3 Ha) (t/(2*π));rw [H9,Real.fourierInv_eq'] at Hb
 have Hc:(∫ x:ℝ,(cauchyPDF 0 γ x).toReal • Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I)) =
  ∫ ξ:ℝ,Complex.exp (((2*π*inner ℝ ξ (t/(2*π)):ℝ):ℂ)*Complex.I) • (cauchyPDFReal 0 γ ξ:ℂ):=by
  apply Kl
  filter_upwards with x
  rw [cauchyPDF,Zt (cauchyPDF_pos 0 hγne x).le,RCLike.inner_apply,conj_trivial,
   Complex.real_smul,Wv,Fo]
  congr 2;have Hd:(π:ℂ)≠0:=Zk.mpr Z2;push_cast;field_simp [Hd]
 rw [Hc,Hb];dsimp [f];congr 1;rw [W1,KU (by positivity:(0:ℝ)<2*π)]
 have Hd:(2*π:ℝ)≠0:=by positivity
 field_simp [Hd]
lemma UQ (γ:ℝ≥0) (hγ:0 < γ) (c:ℝ) :
 (cauchyMeasure 0 γ (Iic c)).toReal =
  (1/π)*∫ t in Iic ((γ:ℝ)⁻¹*c),1/(1+t^2):=by
 have hγpos:(0:ℝ) < γ:=by exact_mod_cast hγ
 have hγne:γ≠0:=hγ.ne'
 have H0:(cauchyMeasure 0 γ (Iic c)).toReal=∫ x in Iic c,cauchyPDFReal 0 γ x:=by
  rw [cauchyMeasure_of_scale_ne_zero 0 hγne,withDensity_apply _ measurableSet_Iic]
  exact (integral_eq_lintegral_of_nonneg_ae
   (Ky _ fun x=>(cauchyPDF_pos 0 hγne x).le)
   (stronglyMeasurable_cauchyPDFReal 0 γ).aestronglyMeasurable).symm
 have H1:(fun x:ℝ=>(γ:ℝ)*x) '' Iic ((γ:ℝ)⁻¹*c)=Iic c:=by
  ext x;constructor
  . rintro ⟨t,ht,rfl⟩
    exact (Q0 ht hγpos.le).trans_eq (by field_simp [hγpos.ne'])
  . intro hx
    exact ⟨(γ:ℝ)⁻¹*x,Q0 hx (Wn.mpr hγpos.le),by field_simp [hγpos.ne']⟩
 have H2:∀ t∈Iic ((γ:ℝ)⁻¹*c),
  HasDerivWithinAt (fun x:ℝ=>(γ:ℝ)*x) (γ:ℝ) (Iic ((γ:ℝ)⁻¹*c)) t:=fun t _=>by
  simpa using ((hasDerivAt_id t).const_mul (γ:ℝ)).hasDerivWithinAt
 have H3:(∫ x in Iic c,cauchyPDFReal 0 γ x) =
  ∫ t in Iic ((γ:ℝ)⁻¹*c),|(γ:ℝ)| • cauchyPDFReal 0 γ ((γ:ℝ)*t):=by
  rw [<- H1]
  exact integral_image_eq_integral_abs_deriv_smul measurableSet_Iic H2
   (mul_right_injective₀ hγpos.ne').injOn (cauchyPDFReal 0 γ)
 have H4 (t:ℝ):|(γ:ℝ)| • cauchyPDFReal 0 γ ((γ:ℝ)*t)=(1/π)*(1/(1+t^2)):=by
  rw [KU hγpos,Wv,cauchyPDFReal_def',Fr];rw [NNReal.coe_inv,mul_div_cancel_left₀ _ hγpos.ne'];field_simp [Z2,hγpos.ne']
 rw [H0,H3];simp only [H4,Kj]
def RS (m:ℕ) (o:ℝ):ℝ :=
 ∑ k∈range m,(Int.fract (o*((k:ℝ)+1))-1/2)
def Rk (p:ℝ × ℕ):ℝ × ℕ :=
 (Int.fract p.1⁻¹,⌊p.1*(p.2:ℝ)⌋₊)
def Rp (p:ℝ × ℕ):ℝ :=
 let x:=Int.fract (p.1*(p.2:ℝ))
 x*(x-1)/(2*p.1)+x/2
lemma XM :
 IsProbabilityMeasure ((volume:Measure (ℝ × ℝ)).restrict (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)):=by
 constructor;rw [Measure.restrict_apply_univ,Measure.volume_eq_prod,Measure.prod_prod];simp [Real.volume_Icc]
lemma VG :
 (volume:Measure (ℝ × ℝ)).restrict (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) =
  volume.restrict (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1):=by
 let A:=Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1
 let B:=Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
 have H0:A⊆B:=Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self
 have hA:volume A=1:=by
  dsimp [A];rw [Measure.volume_eq_prod,Measure.prod_prod];simp [YH]
 have hB:volume B=1:=by
  dsimp [B];rw [Measure.volume_eq_prod,Measure.prod_prod];simp [Real.volume_Icc]
 apply Measure.restrict_congr_set;rw [ae_eq_set]
 refine ⟨by rw [sdiff_eq_empty.mpr H0,measure_empty],?_⟩
 rw [measure_sdiff H0 (ZV.prod ZV).nullMeasurableSet (by simp [hA]),
  hB,hA,tsub_self]
lemma X9
 (hchar:∃ γ:ℝ≥0,0 < γ∧∀ t:ℝ,
  Tendsto (fun n:ℕ =>
   charFun (((volume:Measure (ℝ × ℝ)).restrict (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)).map
    (fun p:ℝ × ℝ=>(1/log (n:ℝ)) *
     ∑ k∈range n,(Int.fract (p.2+p.1*(k:ℝ))-1/2))) t)
   atTop (𝓝 ((exp (-(γ:ℝ)*|t|):ℝ):ℂ))) :
 type_of% @Erdos1002.erdos_1002.variants.kesten:=by
 obtain ⟨γ,hγ,hLag⟩:=hchar
 have hγpos:0<(γ:ℝ):=by exact_mod_cast hγ
 have hγne:γ≠0:=hγ.ne'
 let μ:=(volume:Measure (ℝ × ℝ)).restrict (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
 have:IsProbabilityMeasure μ:=XM
 let X (n:ℕ) (p:ℝ × ℝ):ℝ:=(1/log (n:ℝ)) *
  ∑ k∈range n,(Int.fract (p.2+p.1*(k:ℝ))-1/2)
 let Y (n:ℕ) (p:ℝ × ℝ):ℝ:=(1/log (n:ℝ)) *
  ∑ k∈Finset.Icc 1 n,(1/2-Int.fract (p.2+p.1*(k:ℝ)))
 have hX (n:ℕ):Measurable (X n):=by
  dsimp [X]
  exact ZZ.mul (Qz _ fun _ _ =>
   (measurable_fract.comp (by fun_prop)).sub ZZ)
 have hY (n:ℕ):Measurable (Y n):=by
  dsimp [Y]
  exact ZZ.mul (Qz _ fun _ _ =>
   ZZ.sub (measurable_fract.comp (by fun_prop)))
 have H0 (n:ℕ) (hn:2<=n) (p:ℝ × ℝ):|Y n p+X n p| <= 1/log (n:ℝ):=by
  let a (k:ℕ):ℝ:=Int.fract (p.2+p.1*(k:ℝ))-1/2
  have H1:insert 0 (Finset.Icc 1 n)=range (n+1):=by
   ext i;simp only [QR,QO,QT];omega
  have H2:a 0+∑ k∈Finset.Icc 1 n,a k=(∑ k∈range n,a k)+a n:=by
   rw [<- QW (show 0∉Finset.Icc 1 n by simp),H1,QB]
  have H3:Y n p+X n p=(1/log (n:ℝ))*(a 0-a n):=by
   dsimp [X,Y]
   have H4:∑ k∈Finset.Icc 1 n,(1/2-Int.fract (p.2+p.1*(k:ℝ))) =
    -(∑ k∈Finset.Icc 1 n,a k):=by
    rw [<- Qj]
    exact Qf rfl fun _ _=>by dsimp [a];ring
   rw [H4,<- FN];congr 1;linarith
  have ha (k:ℕ):-(1/2:ℝ)<=a k∧a k<=1/2:=by
   dsimp [a];constructor <;> linarith [Yx (p.2+p.1*(k:ℝ)),
    Yy (p.2+p.1*(k:ℝ))]
  have H5:0<1/log (n:ℝ) :=
   one_div_pos.mpr (YO (by exact_mod_cast (show 1 < n by omega)))
  rw [H3,W0,KU H5]
  have H6:|a 0-a n| <= 1:=by rw [W6];constructor <;> linarith [(ha 0).1,(ha 0).2,(ha n).1,(ha n).2]
  simpa using Q0 H6 H5.le
 have H7 (t:ℝ):Tendsto (fun n=>charFun (μ.map (Y n)) t) atTop
  (𝓝 (charFun (cauchyMeasure 0 γ) t)):=by
  rw [Jr γ hγ t]
  have H8:Tendsto (fun n=>charFun (μ.map (X n)) (-t)) atTop
   (𝓝 ((exp (-(γ:ℝ)*|t|):ℝ):ℂ)):=by
   simpa [μ,X,VG,W3] using hLag (-t)
  have H9 (n:ℕ) (hn:2<=n) :
   ‖charFun (μ.map (Y n)) t-charFun (μ.map (X n)) (-t)‖<=|t| * (1/log (n:ℝ)):=by
   rw [charFun_apply_real,charFun_apply_real,
    integral_map (hY n).aemeasurable (by fun_prop),
    integral_map (hX n).aemeasurable (by fun_prop)]
   have Ha:Integrable (fun p=>Complex.exp ((t:ℂ)*(Y n p:ℂ)*Complex.I)) μ:=by
    refine ZT (Ki (1:ℝ))
     ((show Measurable fun p=>Complex.exp ((t:ℂ)*(Y n p:ℂ)*Complex.I) by
      have:=hY n;fun_prop).aestronglyMeasurable) (Ky _ fun p=>?_)
    rw [<- Zl,Zj]
   have Hb:Integrable (fun p=>Complex.exp (((-t:ℝ):ℂ)*(X n p:ℂ)*Complex.I)) μ:=by
    refine ZT (Ki (1:ℝ))
     ((show Measurable fun p=>Complex.exp (((-t:ℝ):ℂ)*(X n p:ℂ)*Complex.I) by
      have:=hX n;fun_prop).aestronglyMeasurable) (Ky _ fun p=>?_)
    rw [<- Zl,Zj]
   rw [<- Kn Ha Hb]
   have Hc (p:ℝ × ℝ):‖Complex.exp ((t:ℂ)*(Y n p:ℂ)*Complex.I) -
    Complex.exp (((-t:ℝ):ℂ)*(X n p:ℂ)*Complex.I)‖<=|t| * (1/log (n:ℝ)):=by
    have Hd:Complex.exp ((t:ℂ)*(Y n p:ℂ)*Complex.I) -
     Complex.exp (((-t:ℝ):ℂ)*(X n p:ℂ)*Complex.I) =
     (Complex.exp (Complex.I*(((t*(Y n p+X n p):ℝ):ℂ)))-1) *
     Complex.exp (((( -t*X n p:ℝ):ℂ))*Complex.I):=by
     rw [sub_mul,Fi,<- Zm];congr 1 <;> (congr 1;push_cast;ring)
    rw [Hd,norm_mul,Zj,Fj]
    calc
     ‖Complex.exp (Complex.I*((t*(Y n p+X n p):ℝ):ℂ))-1‖
      <= |t*(Y n p+X n p)| := by
       simpa [YF] using Real.norm_exp_I_mul_ofReal_sub_one_le (x:=t*(Y n p+X n p))
     _ = |t| * |Y n p+X n p| := W0 _ _
     _ <= |t| * (1/log (n:ℝ)):=Q0 (H0 n hn p) (KZ _)
   simpa using norm_integral_le_of_norm_le_const (μ:=μ) (Ky _ Hc)
  have He:Tendsto (fun n:ℕ=>(1:ℝ)/log (n:ℝ)) atTop (𝓝 0):=by
   simp only [FA];change Tendsto ((fun r:ℝ=>r⁻¹)∘log∘fun n:ℕ=>(n:ℝ)) atTop (𝓝 0);exact KA.comp (YN.comp KB)
  have Hf:Tendsto (fun n=>charFun (μ.map (Y n)) t-charFun (μ.map (X n)) (-t)) atTop (𝓝 0):=by
   apply KD.mpr
   refine Q8 Kz
    (by simpa using He.const_mul |t|) (Fh fun _=>FH _) ?_
   filter_upwards [Ku 2] with n hn
   simpa only [FA] using H9 n hn
  simpa using Hf.add H8
 refine ⟨(γ:ℝ)⁻¹,Wo.mpr hγpos,?_⟩;dsimp only;intro c
 let μn (n:ℕ):ProbabilityMeasure ℝ :=
  ⟨μ.map (Y n),Measure.isProbabilityMeasure_map (hY n).aemeasurable⟩
 let νp:ProbabilityMeasure ℝ:=⟨cauchyMeasure 0 γ,inferInstance⟩
 have Hg:Tendsto μn atTop (𝓝 νp) :=
  ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr H7
 have Hh:cauchyMeasure 0 γ (frontier (Iic c))=0:=by
  rw [frontier_Iic,cauchyMeasure_of_scale_ne_zero 0 hγne];exact withDensity_absolutelyContinuous volume _ (by simp)
 have Hi:Tendsto (fun n:ℕ=>(μ.map (Y n)) (Iic c)) atTop (𝓝 (cauchyMeasure 0 γ (Iic c))) :=
  ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' Hg Hh
 have hc:=(ENNReal.tendsto_toReal (KM (cauchyMeasure 0 γ) _)).comp Hi;rw [UQ γ hγ c] at hc
 convert hc using 1
 ext n;simp only [Function.comp_apply];rw [Measure.map_apply (hY n) measurableSet_Iic];dsimp [μ];rw [Measure.restrict_apply (measurableSet_Iic.preimage (hY n))];congr 2;ext ⟨o,β⟩;simp only [ZL,Set.mem_preimage,Set.mem_Iic,Set.mem_prod,Y,Set.mem_ofPred_eq]
 tauto
lemma XT (s:Finset ℝ) :
 Measurable (fun x:ℝ=>((s.filter (·<=x)).card:ℝ)):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih =>
  have h:(fun x:ℝ=>(((insert a s).filter (·<=x)).card:ℝ)) =
   (fun x=>(if a<=x then 1 else 0)+((s.filter (·<=x)).card:ℝ)):=by
   funext x
   by_cases hx:a<=x <;> simp [Qq,hx,ha,Y7,Fq]
  rw [h];exact (ZN measurableSet_Ici ZZ ZZ).add ih
lemma V8 (φ F:ℝ->ℂ) (hc:Continuous φ)
 (hb:∀ x,‖φ x‖<=1) (hF:∀ a b,(∫ x in a..b,φ x)=F b-F a)
 (k A:ℝ) (s:Finset ℝ) (b:ℝ) (hb0:0<=b) (hs:∀ u∈s,u∈Icc 0 b) :
 k • (∫ x in (0:ℝ)..b,φ (x*k+A-((s.filter (·<=x)).card:ℝ))) =
  F (b*k+A-s.card)-F A +
   ∑ u∈s,(F (u*k+A-((s.filter (·<=u)).card:ℝ)+1) -
    F (u*k+A-((s.filter (·<=u)).card:ℝ))):=by
 classical
 have H0 (u v B:ℝ):k • (∫ x in u..v,φ (x*k+B))=F (v*k+B)-F (u*k+B):=by
  simpa only [Fo k,hF] using
   (intervalIntegral.smul_integral_comp_mul_add (a:=u) (b:=v) φ k B)
 have H1 (S:Finset ℝ) (a d:ℝ) :
  IntervalIntegrable (fun x:ℝ=>φ (x*k+A-((S.filter (·<=x)).card:ℝ))) volume a d:=by
  apply intervalIntegrable_iff.mpr;apply ZR (C:=1) (by simp [uIoc])
  . exact (hc.measurable.comp (((K1.mul_const k).add_const A).sub
     (XT S))).aestronglyMeasurable
  . exact Fh fun x=>hb _
 induction s using Finset.induction_on_max generalizing b with
 | empty=>simpa using H0 0 b A
 | @insert u s hu ih =>
  have H2:u∉s:=fun h=>(hu u h).false;have H3:=(hs u (Qv _ _)).1;have H4:=(hs u (Qv _ _)).2
  have H5 (v) (hv:v∈s):v∈Icc 0 u :=
   ⟨(hs v (Finset.mem_insert_of_mem hv)).1,(hu v hv).le⟩
  have H6 (x:ℝ) (hx:x < u):(insert u s).filter (·<=x)=s.filter (·<=x):=by
   simp [Qq,not_le.mpr hx]
  have H7 (x:ℝ) (hx:u<=x):(insert u s).filter (·<=x)=insert u s:=by
   apply filter_true_of_mem;intro v hv;rcases QR.mp hv with rfl | hv
   . exact hx
   . exact (hu v hv).le.trans hx
  rw [<- intervalIntegral.integral_add_adjacent_intervals (H1 _ 0 u) (H1 _ u b),smul_add]
  have hL:=intervalIntegral.integral_congr_Ioo_of_le
   (f:=fun x:ℝ=>φ (x*k+A-(((insert u s).filter (·<=x)).card:ℝ)))
   (g:=fun x:ℝ=>φ (x*k+A-((s.filter (·<=x)).card:ℝ)))
   (μ:=volume) H3 (fun x hx=>by simp only [H6 x hx.2])
  have hR:=intervalIntegral.integral_congr_Ioo_of_le
   (f:=fun x:ℝ=>φ (x*k+A-(((insert u s).filter (·<=x)).card:ℝ)))
   (g:=fun x:ℝ=>φ (x*k+(A-((insert u s).card:ℝ))))
   (μ:=volume) H4 (fun x hx=>by simp only [H7 x hx.1.le,add_sub_assoc])
  rw [hL,hR,ih u H3 H5,H0,QW H2,H7 u Fk]
  have H8:(∑ v∈s,(F (v*k+A-(((insert u s).filter (·<=v)).card:ℝ)+1) -
   F (v*k+A-(((insert u s).filter (·<=v)).card:ℝ)))) =
   ∑ v∈s,(F (v*k+A-((s.filter (·<=v)).card:ℝ)+1) -
    F (v*k+A-((s.filter (·<=v)).card:ℝ))) :=
   Qf rfl fun v hv=>by rw [H6 v (hu v hv)]
  rw [H8,Qr H2,Y7,Nat.cast_one];simp only [<- add_sub_assoc];rw [show u*k+A-(s.card+1:ℝ)+1=u*k+A-s.card by ring]
  abel
lemma JX (x v:ℝ) (hx:x∈Ico (0:ℝ) 1) :
 Int.fract (x+v)=x+(1-Int.fract (-v))-(if Int.fract (-v)<=x then 1 else 0):=by
 by_cases hv:Int.fract v=0
 . have H0:Int.fract (-v)=0:=by
    rw [YE] at hv ⊢
    obtain ⟨z,hz⟩:=hv;exact ⟨-z,by push_cast;linarith⟩
   rw [H0,if_pos hx.1];obtain ⟨z,hz⟩:=YE.mp hv
   have:x+v=x+(z:ℝ):=by linarith
   rw [this,YA,YC.mpr hx];ring
 . have H1:0 < Int.fract v:=Fm (Yx v) (Ne.symm hv)
   have H0:Int.fract (-v)=1-Int.fract v:=Int.fract_neg hv;rw [H0]
   have H2:x+v=(x+Int.fract v)+(⌊v⌋:ℝ):=by
    have:=Yz v;linarith
   rw [H2,YA]
   split_ifs with h
   . have H3:1<=x+Int.fract v:=by linarith
     have H4:x+Int.fract v<2:=by linarith [hx.2,Yy v]
     have H5:⌊x+Int.fract v⌋=1:=Int.floor_eq_iff.mpr ⟨by norm_num;linarith,by norm_num;linarith⟩
     rw [Int.fract,H5];push_cast;ring
   . have H4:x+Int.fract v<1:=by linarith
     have H3:0<=x+Int.fract v:=by linarith [hx.1]
     rw [YC.mpr ⟨H3,H4⟩];ring
lemma XI (o:ℝ) (hα:Irrational o) (n:ℕ) (hn:0 < n) (lam:ℝ) :
 (∫ β in Ico (0:ℝ) 1,
  Complex.exp ((lam:ℂ)*((∑ k∈range n,(Int.fract (β+o*(k:ℝ))-1/2):ℝ):ℂ)*Complex.I)) =
 ((if lam=0 then (1:ℝ) else sin (lam/2)/(lam/2):ℝ):ℂ) *
  (((n:ℝ)⁻¹*∑ j∈range n,cos (lam*(RS (n-1-j) o-RS j o)):ℝ):ℂ):=by
 classical
 have H0:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
 by_cases hlam:lam=0
 . subst hlam
   simp [Measure.real,YH,WB H0]
 . simp only [if_neg hlam]
   let g (k:ℕ):ℝ:=Int.fract (-(o*(k:ℝ)))
   have H1:Function.Injective g:=by
    intro j k hjk
    by_contra h
    obtain ⟨z,hz⟩:=Int.fract_eq_fract.mp hjk
    have H2:(k:ℤ)-(j:ℤ)≠0:=by omega
    apply (hα.mul_intCast H2).ne_int z;push_cast;linarith [FJ o (k:ℝ) (j:ℝ)]
   let s:=(range n).image g
   have H3:s.card=n:=by rw [card_image_of_injective _ H1,Qc]
   let A:ℝ:=∑ u∈s,(1/2-u)
   have H4 (β:ℝ) (hβ:β∈Ico (0:ℝ) 1) :
    (∑ k∈range n,(Int.fract (β+o*(k:ℝ))-1/2)) =
     β*(n:ℝ)+A-((s.filter (·<=β)).card:ℝ):=by
    have h1:∑ k∈range n,(Int.fract (β+o*(k:ℝ))-1/2) =
     ∑ k∈range n,(β+(1/2-g k)-(if g k<=β then (1:ℝ) else 0)):=by
     apply Qf rfl;intro k _
     have:=JX β (o*(k:ℝ)) hβ
     dsimp [g];linarith
    rw [h1,Qh,Qi]
    have hA:∑ k∈range n,(1/2-g k)=A:=by
     dsimp [A,s];rw [Ql (fun _ _ _ _ h=>H1 h)]
    have hC:∑ k∈range n,(if g k<=β then (1:ℝ) else 0) =
     ((s.filter (·<=β)).card:ℝ):=by
     rw [<- Ql (f:=fun u:ℝ=>if u<=β then (1:ℝ) else 0)
      (g:=g) (fun _ _ _ _ h=>H1 h)]
     simp [s,sum_boole]
    rw [hA,hC];simp [Fo]
   let φ:ℝ->ℂ:=fun y=>Complex.exp ((lam:ℂ)*(y:ℂ)*Complex.I)
   let F:ℝ->ℂ:=fun y=>((lam:ℂ)*Complex.I)⁻¹*Complex.exp ((lam:ℂ)*(y:ℂ)*Complex.I)
   have H5:(lam:ℂ)*Complex.I≠0:=mul_ne_zero (Zk.mpr hlam) Complex.I_ne_zero
   have H6 (a b:ℝ):(∫ y in a..b,φ y)=F b-F a:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    . intro y _
      have h0:HasDerivAt (fun t:ℝ=>(lam:ℂ)*(t:ℂ)*Complex.I) ((lam:ℂ)*Complex.I) y:=by
       have:=(Complex.ofRealCLM.hasDerivAt (x:=y)).const_mul (lam:ℂ) |>.mul_const Complex.I
       simpa using this
      have h1:=((Zq _).comp y h0).const_mul ((lam:ℂ)*Complex.I)⁻¹
      have H7:((lam:ℂ)*Complex.I)⁻¹ *
       (Complex.exp ((lam:ℂ)*(y:ℂ)*Complex.I)*((lam:ℂ)*Complex.I))=φ y:=by
       dsimp [φ];rw [Fo (Complex.exp _),<- Fp,WB H5,Fi]
      exact H7 ▸ h1
    . exact (show Continuous φ by dsimp [φ];fun_prop).intervalIntegrable a b
   have H8:(∫ β in Ico (0:ℝ) 1,
    Complex.exp ((lam:ℂ)*((∑ k∈range n,(Int.fract (β+o*(k:ℝ))-1/2):ℝ):ℂ)*Complex.I)) =
    ∫ β in (0:ℝ)..1,φ (β*(n:ℝ)+A-((s.filter (·<=β)).card:ℝ)):=by
    rw [intervalIntegral.integral_of_le Wt,
     <- MeasureTheory.integral_Ico_eq_integral_Ioc]
    exact K9 ZV fun β hβ=>by rw [H4 β hβ]
   rw [H8]
   have hj:=V8 φ F (by dsimp [φ];fun_prop)
    (fun y=>by dsimp [φ];rw [<- Zl,Zj])
    H6 (n:ℝ) A s 1 Wt
    (fun u hu=>by
     obtain ⟨k,_,rfl⟩:=QU.mp hu
     exact ⟨Yx _,(Yy _).le⟩)
   rw [Fi,H3,add_sub_cancel_left,FU,Ft] at hj
   have H7 (j:ℕ) (hjmem:j∈range n) :
    g j*(n:ℝ)+A-((s.filter (·<=g j)).card:ℝ)+1/2 =
     RS (n-1-j) o-RS j o:=by
    have H9:j < n:=QT.mp hjmem;have Ha:g j∈Ico (0:ℝ) 1:=⟨Yx _,Yy _⟩;have h1:=(H4 (g j) Ha).symm
    have Hb:∑ k∈range n,(Int.fract (g j+o*(k:ℝ))-1/2) =
     RS (n-1-j) o-RS j o-1/2:=by
     have Hc (k:ℕ):Int.fract (g j+o*(k:ℝ)) =
      Int.fract (o*((k:ℝ)-(j:ℝ))):=by
      dsimp [g]
      have:Int.fract (-(o*(j:ℝ)))+o*(k:ℝ) =
       o*((k:ℝ)-(j:ℝ))-(⌊-(o*(j:ℝ))⌋:ℝ):=by
       have:=Yz (-(o*(j:ℝ)));linarith
      rw [this,sub_eq_add_neg,<- Int.cast_neg,YA]
     simp_rw [Hc]
     have Hd:range n=range j∪{j}∪Finset.Ico (j+1) n:=by
      ext k;simp only [QQ,QT,Qu,QP];omega
     have He:Disjoint (range j) {j}:=by simp
     have Hf:Disjoint (range j∪{j}) (Finset.Ico (j+1) n):=by
      rw [QV];intro k hk1 hk2;simp only [QQ,QT,Qu,QP] at hk1 hk2;omega
     rw [Hd,Qm Hf,Qm He,Y1]
     have Hg:Int.fract (o*((j:ℝ)-(j:ℝ)))-1/2=-(1/2:ℝ):=by simp
     have Hh:∑ k∈Finset.Ico (j+1) n,(Int.fract (o*((k:ℝ)-(j:ℝ)))-1/2) =
      RS (n-1-j) o:=by
      dsimp [RS]
      refine Y3 (fun k _=>k-(j+1)) ?_ ?_ ?_ ?_
      . intro k hk;simp only [QP,QT] at hk ⊢;omega
      . intro k₁ hk₁ k₂ hk₂ heq;simp only [QP] at hk₁ hk₂;omega
      . intro m hm;refine ⟨m+(j+1),?_,by omega⟩
        simp only [QP,QT] at hm ⊢;omega
      . intro k hk
        simp only [QP] at hk
        have Hi:((k-(j+1):ℕ):ℝ)+1=(k:ℝ)-(j:ℝ):=by
         rw [Y6 (by omega:j+1<=k)];push_cast;ring
        rw [Hi]
     have Hj:∑ k∈range j,(Int.fract (o*((k:ℝ)-(j:ℝ)))-1/2) =
      -RS j o:=by
      dsimp [RS];rw [<- Qj]
      refine Y3 (fun k _=>j-1-k) ?_ ?_ ?_ ?_
      . intro k hk;simp only [QT] at hk ⊢;omega
      . intro k₁ hk₁ k₂ hk₂ heq;simp only [QT] at hk₁ hk₂;omega
      . intro m hm
        have Hk:=QT.mp hm
        refine ⟨j-1-m,QT.mpr (by omega),by omega⟩
      . intro k hk
        simp only [QT] at hk
        have Hl:0 < j-k:=by omega
        have Hi:((j-1-k:ℕ):ℝ)+1=(j:ℝ)-(k:ℝ):=by
         rw [Y6 (by omega:k<=j-1),Y6 (by omega:1<=j)];push_cast;ring
        rw [Hi]
        have Hm:Int.fract (o*((j:ℝ)-(k:ℝ)))≠0:=by
         intro hz;obtain ⟨z,hz⟩:=YE.mp hz
         have H2:((j-k:ℕ):ℤ)≠0:=by exact_mod_cast Hl.ne'
         apply (hα.mul_intCast H2).ne_int z;rw [YD,Y6 hk.le];linarith
        have Hn:o*((k:ℝ)-(j:ℝ))=-(o*((j:ℝ)-(k:ℝ))):=by ring
        rw [Hn,Int.fract_neg Hm];ring
     rw [Hg,Hh,Hj];ring
    linarith
   have Ho (y:ℝ):F (y+1)-F y =
    ((sin (lam/2)/(lam/2):ℝ):ℂ)*Complex.exp ((lam:ℂ)*((y+1/2:ℝ):ℂ)*Complex.I):=by
    dsimp [F];rw [<- FJ]
    have Hp:Complex.exp ((lam:ℂ)*((y+1:ℝ):ℂ)*Complex.I) -
     Complex.exp ((lam:ℂ)*(y:ℂ)*Complex.I) =
     (Complex.exp (((lam/2:ℝ):ℂ)*Complex.I) -
      Complex.exp (-(((lam/2:ℝ):ℂ)*Complex.I))) *
     Complex.exp ((lam:ℂ)*((y+1/2:ℝ):ℂ)*Complex.I):=by
     rw [sub_mul,<- Zm,<- Zm];congr 1 <;> (congr 1;push_cast;ring)
    rw [Hp,<- Fp];congr 1
    have Hq:Complex.exp (((lam/2:ℝ):ℂ)*Complex.I) -
     Complex.exp (-(((lam/2:ℝ):ℂ)*Complex.I)) =
     2*Complex.I*(sin (lam/2):ℂ):=by
     rw [Complex.ofReal_sin,Complex.sin];field_simp [Complex.I_ne_zero];ring_nf;simp [Complex.I_sq];ring
    rw [Hq];push_cast;field_simp [H5,Zk.mpr hlam]
   have Hr:∑ u∈s,(F (u*(n:ℝ)+A-((s.filter (·<=u)).card:ℝ)+1) -
    F (u*(n:ℝ)+A-((s.filter (·<=u)).card:ℝ))) =
    ((sin (lam/2)/(lam/2):ℝ):ℂ) *
     ∑ j∈range n,Complex.exp ((lam:ℂ)*((RS (n-1-j) o-RS j o:ℝ):ℂ)*Complex.I):=by
    dsimp [s];rw [Ql (fun _ _ _ _ h=>H1 h),Qw];apply Qf rfl;intro j hjmem;rw [Ho,H7 j hjmem]
   rw [Hr] at hj
   have Hs:∑ j∈range n,
    Complex.exp ((lam:ℂ)*((RS (n-1-j) o-RS j o:ℝ):ℂ)*Complex.I) =
    ((∑ j∈range n,cos (lam*(RS (n-1-j) o-RS j o)):ℝ):ℂ):=by
    have Ht:∑ j∈range n,
     Complex.exp ((lam:ℂ)*((RS (n-1-j) o-RS j o:ℝ):ℂ)*Complex.I) =
     ∑ j∈range n,
     Complex.exp (-((lam:ℂ)*((RS (n-1-j) o-RS j o:ℝ):ℂ)*Complex.I)):=by
     refine Y3 (fun j _=>n-1-j) ?_ ?_ ?_ ?_
     . intro j hj;simp only [QT] at hj ⊢;omega
     . intro j₁ hj₁ j₂ hj₂ heq;simp only [QT] at hj₁ hj₂;omega
     . intro j hj
       have Hu:=QT.mp hj
       refine ⟨n-1-j,QT.mpr (by omega),by omega⟩
     . intro j hj
       have H9:j < n:=QT.mp hj
       have Hv:n-1-(n-1-j)=j:=by omega
       rw [Hv];congr 1;push_cast;ring
    have h2:(2:ℂ)*∑ j∈range n,
     Complex.exp ((lam:ℂ)*((RS (n-1-j) o-RS j o:ℝ):ℂ)*Complex.I) =
     (2:ℂ)*((∑ j∈range n,cos (lam*(RS (n-1-j) o-RS j o)):ℝ):ℂ):=by
     rw [two_mul]
     nth_rw 2 [Ht]
     rw [<- Qi,Complex.ofReal_sum,Qw];apply Qf rfl;intro j _;rw [Complex.ofReal_cos,Complex.cos];push_cast;ring_nf
    exact mul_left_cancel₀ (by norm_num:(2:ℂ)≠0) h2
   rw [Hs] at hj
   have Hw:(n:ℂ)*(∫ β in (0:ℝ)..1,φ (β*(n:ℝ)+A-((s.filter (·<=β)).card:ℝ))) =
    ((sin (lam/2)/(lam/2):ℝ):ℂ) *
     ((∑ j∈range n,cos (lam*(RS (n-1-j) o-RS j o)):ℝ):ℂ):=by
    simpa [Complex.real_smul] using hj
   have Hx:(n:ℂ)≠0:=by exact_mod_cast hn.ne'
   calc
    ∫ β in (0:ℝ)..1,φ (β*(n:ℝ)+A-((s.filter (·<=β)).card:ℝ))
     = (n:ℂ)⁻¹*((n:ℂ)*∫ β in (0:ℝ)..1,φ (β*(n:ℝ)+A-((s.filter (·<=β)).card:ℝ))):=by
      rw [inv_mul_cancel_left₀ Hx]
    _ = _ := by rw [Hw];push_cast;ring
lemma Ua {y:ℝ} (hy:0<=y):(⌊y⌋₊:ℝ)+Int.fract y=y:=by
 have h1:(⌊y⌋₊:ℝ)=(⌊y⌋:ℝ):=by
  rw [<- YD];congr 1;exact YB hy
 rw [h1];exact Yz y
lemma UU {o:ℝ} (hα:Irrational o) (hα0:0 < o) (m:ℕ) :
 RS m o+RS ⌊o*(m:ℝ)⌋₊ (Int.fract o⁻¹)=Rp (o,m):=by
 set m':=⌊o*(m:ℝ)⌋₊
 set a:=⌊o⁻¹⌋₊
 set α':=Int.fract o⁻¹
 set x:=Int.fract (o*(m:ℝ))
 have H0:(m':ℝ)+x=o*(m:ℝ):=Ua (by positivity);have H1:(a:ℝ)+α'=o⁻¹:=Ua (Wn.mpr hα0.le)
 have H2:∑ k∈range m,⌊o*((k:ℝ)+1)⌋₊ =
  ∑ l∈range m',(m-⌊o⁻¹*((l:ℝ)+1)⌋₊):=by
  let S:=(range m ×ˢ range m').filter
   (fun p=>((p.2:ℝ)+1)<=o*((p.1:ℝ)+1))
  have hL:S.card=∑ k∈range m,⌊o*((k:ℝ)+1)⌋₊:=by
   rw [Qs,QH,sum_product];apply Qf rfl;intro k hk
   have H3:⌊o*((k:ℝ)+1)⌋₊<=m':=by
    apply Yd
    have H4:((k:ℝ)+1)<=(m:ℝ):=by exact_mod_cast (QT.mp hk)
    exact Q0 H4 hα0.le
   have H5:(range m').filter (fun l:ℕ=>((l:ℝ)+1)<=o*((k:ℝ)+1)) =
    range ⌊o*((k:ℝ)+1)⌋₊:=by
    ext l;simp only [QS,QT];constructor
    . rintro ⟨_,hle⟩
      have:l+1<=⌊o*((k:ℝ)+1)⌋₊:=Yc (by exact_mod_cast hle)
      omega
    . intro hl
      refine ⟨Fl hl H3,?_⟩
      have h1:(l+1:ℕ)<=⌊o*((k:ℝ)+1)⌋₊:=by omega
      exact (by exact_mod_cast h1:((l:ℝ)+1)<=(⌊o*((k:ℝ)+1)⌋₊:ℝ)).trans
       (Ya (by positivity))
   rw [<- QH,H5,Qb,Qc,Wv,Fj]
  have hR:S.card=∑ l∈range m',(m-⌊o⁻¹*((l:ℝ)+1)⌋₊):=by
   rw [Qs,QH,sum_product_right];apply Qf rfl;intro l hl
   have H6:(l:ℝ)+1<=o*(m:ℝ):=by
    have h1:(l+1:ℕ)<=m':=QT.mp hl
    exact (by exact_mod_cast h1:((l:ℝ)+1)<=(m':ℝ)).trans
     (Ya (by positivity))
   have H7:⌊o⁻¹*((l:ℝ)+1)⌋₊<=m:=by
    apply Nat.floor_le_of_le;rw [inv_mul_le_iff₀ hα0];exact H6
   have H8:o⁻¹*((l:ℝ)+1)≠(⌊o⁻¹*((l:ℝ)+1)⌋₊:ℝ):=by
    intro heq
    have h1:o*(⌊o⁻¹*((l:ℝ)+1)⌋₊:ℝ)=(l:ℝ)+1:=by
     have:=congrArg (o*·) heq
     simpa [<- Fp,mul_inv_cancel₀ hα0.ne'] using this.symm
    have H9:(⌊o⁻¹*((l:ℝ)+1)⌋₊:ℤ)≠0:=by
     intro hz
     have Ha:(⌊o⁻¹*((l:ℝ)+1)⌋₊:ℝ)=0:=by exact_mod_cast hz
     rw [Ha,Fu] at h1;linarith
    exact (hα.mul_intCast H9).ne_int ((l+1:ℕ):ℤ) (by push_cast;linarith)
   have H5:(range m).filter (fun k:ℕ=>((l:ℝ)+1)<=o*((k:ℝ)+1)) =
    Finset.Ico ⌊o⁻¹*((l:ℝ)+1)⌋₊ m:=by
    ext k;simp only [QS,QT,QP];constructor
    . rintro ⟨H4,hle⟩
      refine ⟨?_,H4⟩;have h1:o⁻¹*((l:ℝ)+1)<=(k:ℝ)+1:=(inv_mul_le_iff₀ hα0).mpr hle
      have Hb:(⌊o⁻¹*((l:ℝ)+1)⌋₊:ℝ)<(k:ℝ)+1:=by
       have:=Fm (Ya (by positivity)) H8.symm
       linarith
      have:⌊o⁻¹*((l:ℝ)+1)⌋₊ < k+1:=by exact_mod_cast Hb
      omega
    . rintro ⟨hlo,H4⟩
      refine ⟨H4,?_⟩;rw [<- inv_mul_le_iff₀ hα0];have h1:o⁻¹*((l:ℝ)+1)<(⌊o⁻¹*((l:ℝ)+1)⌋₊:ℝ)+1:=Yb _
      have h2:(⌊o⁻¹*((l:ℝ)+1)⌋₊:ℝ)+1<=(k:ℝ)+1:=by exact_mod_cast (by omega:⌊o⁻¹*((l:ℝ)+1)⌋₊+1<=k+1)
      linarith
   rw [<- QH,H5,Qb,Yg,Wv,Fj]
  exact hL.symm.trans hR
 have Hc:∑ k∈range m,(⌊o*((k:ℝ)+1)⌋₊:ℝ) =
  ∑ l∈range m',((m:ℝ)-(⌊o⁻¹*((l:ℝ)+1)⌋₊:ℝ)):=by
  have h1:((∑ k∈range m,⌊o*((k:ℝ)+1)⌋₊:ℕ):ℝ) =
   ((∑ l∈range m',(m-⌊o⁻¹*((l:ℝ)+1)⌋₊):ℕ):ℝ):=by exact_mod_cast H2
  rw [Y9,Y9] at h1;rw [h1];apply Qf rfl;intro l hl
  have Hd:⌊o⁻¹*((l:ℝ)+1)⌋₊<=m:=by
   apply Nat.floor_le_of_le;rw [inv_mul_le_iff₀ hα0];have h1:(l+1:ℕ)<=m':=QT.mp hl;exact (by exact_mod_cast h1:((l:ℝ)+1)<=(m':ℝ)).trans (Ya (by positivity))
  exact Y6 Hd
 have He (N:ℕ):∑ k∈range N,((k:ℝ)+1)=(N:ℝ)*((N:ℝ)+1)/2:=by
  induction N with
  | zero=>simp
  | succ N ih=>rw [QB,ih];push_cast;ring
 have Hf:∑ k∈range m,(⌊o*((k:ℝ)+1)⌋₊:ℝ) =
  o*((m:ℝ)*((m:ℝ)+1)/2)-(m:ℝ)/2-RS m o:=by
  have Hg (k:ℕ):(⌊o*((k:ℝ)+1)⌋₊:ℝ) =
   o*((k:ℝ)+1)-1/2-(Int.fract (o*((k:ℝ)+1))-1/2):=by
   linarith [Ua (by positivity:0<=o*((k:ℝ)+1))]
  simp_rw [Hg,Qh,<- Qw,He];simp [RS];ring
 have Hh:∑ l∈range m',((m:ℝ)-(⌊o⁻¹*((l:ℝ)+1)⌋₊:ℝ)) =
  (m:ℝ)*(m':ℝ)-o⁻¹*((m':ℝ)*((m':ℝ)+1)/2)+(m':ℝ)/2+RS m' α':=by
  have Hg (l:ℕ):(⌊o⁻¹*((l:ℝ)+1)⌋₊:ℝ) =
   (a:ℝ)*((l:ℝ)+1)+(⌊α'*((l:ℝ)+1)⌋₊:ℝ):=by
   have Hi:o⁻¹*((l:ℝ)+1)=α'*((l:ℝ)+1)+((a*(l+1):ℕ):ℝ):=by
    rw [<- H1];push_cast;ring
   have Hj:0<=α'*((l:ℝ)+1):=Wa (Yx _) (by positivity);rw [Hi,Nat.floor_add_natCast Hj];push_cast;ring
  have Hk (l:ℕ):(⌊α'*((l:ℝ)+1)⌋₊:ℝ) =
   α'*((l:ℝ)+1)-1/2-(Int.fract (α'*((l:ℝ)+1))-1/2):=by
   have Hj:0<=α'*((l:ℝ)+1):=Wa (Yx o⁻¹) (by positivity);linarith [Ua Hj]
  rw [Qh];simp_rw [Hg,Hk,Qi,Qh,<- Qw,He];simp only [Qb,Qc,Ww]
  have hD:∑ l∈range m',Int.fract (α'*((l:ℝ)+1))-(m':ℝ)*(1/2)=RS m' α':=by
   simp [RS,Qh]
  rw [hD]
  have:(a:ℝ)*((m':ℝ)*((m':ℝ)+1)/2)+α'*((m':ℝ)*((m':ℝ)+1)/2) =
   o⁻¹*((m':ℝ)*((m':ℝ)+1)/2):=by
   rw [<- FM,H1]
  linarith
 rw [Hf,Hh] at Hc
 have Hl:RS m o+RS m' α' =
  o*((m:ℝ)*((m:ℝ)+1)/2)-(m:ℝ)/2-(m:ℝ)*(m':ℝ) +
   o⁻¹*((m':ℝ)*((m':ℝ)+1)/2)-(m':ℝ)/2:=by linarith
 rw [Hl];dsimp [Rp];change _ = x*(x-1)/(2*o)+x/2
 have Hm:(m:ℝ)=((m':ℝ)+x)/o:=by
  rw [eq_div_iff hα0.ne'];linarith
 rw [Hm];field_simp [hα0.ne'];ring
lemma VT {o:ℝ} (hα:Irrational o):Irrational (Int.fract o⁻¹):=by
 have H0:Irrational o⁻¹:=hα.inv;rw [Int.fract];exact H0.sub_intCast ⌊o⁻¹⌋
lemma UA {o:ℝ} (hα:Irrational o) :
 0 < Int.fract o⁻¹∧Int.fract o⁻¹<1:=by
 have H0:=VT hα;exact ⟨Fm (Yx _) H0.ne_zero.symm,Yy _⟩
lemma XQ {o:ℝ} (hα:Irrational o) (hα0:0 < o) (hα1:o<1) :
 ∀ (R m:ℕ),m<=R ->
  RS m o=∑ r∈range R,(-1:ℝ)^r*Rp (Rk^[r] (o,m)):=by
 intro R
 induction R generalizing o with
 | zero =>
  intro m hm
  have H0:m=0:=by omega
  subst H0;simp [RS]
 | succ R ih =>
  intro m hm;rw [sum_range_succ'];simp only [Fe,id_eq,Fx,Fi,Fd];have H1:=UU hα hα0 m
  by_cases H0:m=0
  . subst H0
    have H2:Rk (o,0)=(Int.fract o⁻¹,0):=by simp [Rk]
    have H3:Rp (o,0)=0:=by simp [Rp]
    have H4:=VT hα;have H5:=UA hα;have H6:=ih H4 H5.1 H5.2 0 (Nat.zero_le R)
    have H7:RS 0 (Int.fract o⁻¹)=0:=by simp [RS]
    have H8:∑ k∈range R,(-1:ℝ)^(k+1)*Rp (Rk^[k] (Rk (o,0)))=0:=by
     rw [H2]
     have H9:∑ k∈range R,(-1:ℝ)^(k+1)*Rp (Rk^[k] (Int.fract o⁻¹,0)) =
      -(∑ k∈range R,(-1:ℝ)^k*Rp (Rk^[k] (Int.fract o⁻¹,0))):=by
      rw [<- Qj];apply Qf rfl;intro k _;rw [Fw];ring
     rw [H9,<- H6,H7,neg_zero]
    rw [H8,H3,Ft];simp [RS]
  . have Ha:(0:ℝ)<(m:ℝ):=by exact_mod_cast Yn H0
    have Hb:⌊o*(m:ℝ)⌋₊ < m:=by
     apply (Nat.floor_lt (by positivity)).mpr;nlinarith
    have Hc:⌊o*(m:ℝ)⌋₊<=R:=by omega
    have H4:=VT hα;have H5:=UA hα;have H6:=ih H4 H5.1 H5.2 ⌊o*(m:ℝ)⌋₊ Hc
    have H9:∑ k∈range R,(-1:ℝ)^(k+1)*Rp (Rk^[k] (Rk (o,m))) =
     -(∑ k∈range R,(-1:ℝ)^k*Rp (Rk^[k] (Int.fract o⁻¹,⌊o*(m:ℝ)⌋₊))):=by
     rw [<- Qj];apply Qf rfl;intro k _;dsimp [Rk];rw [Fw];ring
    rw [H9,<- H6];linarith
lemma kesten_of_cos_limit
 (hcos:∃ γ:ℝ≥0,0 < γ∧∀ t:ℝ,
  Tendsto (fun n:ℕ=>∫ o in Ico (0:ℝ) 1,
   (n:ℝ)⁻¹*∑ j∈range n,
    cos (t*((RS (n-1-j) o-RS j o)/log (n:ℝ))))
   atTop (𝓝 (exp (-(γ:ℝ)*|t|)))) :
 type_of% @Erdos1002.erdos_1002.variants.kesten:=by
 obtain ⟨γ,hγ,hlim⟩:=hcos;refine X9 ⟨γ,hγ,fun t=>?_⟩
 let L0 (n:ℕ):ℝ :=
  let L1:=t/log (n:ℝ)
  if L1=0 then 1 else sin (L1/2)/(L1/2)
 have H0:Tendsto L0 atTop (𝓝 1):=by
  have H1:Tendsto (fun n:ℕ=>t/log (n:ℝ)/2) atTop (𝓝 0):=by
   have H2:Tendsto (fun n:ℕ=>(log (n:ℝ))⁻¹) atTop (𝓝 0) :=
    KA.comp (YN.comp KB)
   have h:=(H2.const_mul t).div_const 2;simpa [Wy] using h
  have h1:HasDerivAt sin 1 0:=by simpa using Z5 0
  have H3:Tendsto (fun x:ℝ=>if x=0 then (1:ℝ) else sin x/x) (𝓝 0) (𝓝 1):=by
   rw [Metric.tendsto_nhds_nhds];intro q hε;have hd:=(hasDerivAt_iff_tendsto_slope_zero.mp h1);rw [Metric.tendsto_nhdsWithin_nhds] at hd;obtain ⟨z,hδ,hball⟩:=hd q hε;refine ⟨z,hδ,fun x hx=>?_⟩
   by_cases hx0:x=0
   . simp [hx0,hε]
   . simp only [if_neg hx0]
     have H4:=hball (by simp [hx0]) hx;simpa [Wv,div_eq_inv_mul] using H4
  have H5:=H3.comp H1;refine H5.congr' (Fh fun n=>?_);dsimp [L0,Function.comp]
  by_cases h0:t/log (n:ℝ)=0
  . simp [h0]
  . have H6:t/log (n:ℝ)/2≠0:=div_ne_zero h0 two_ne_zero
    simp [h0,H6]
 have H7:=(Zp.continuousAt.tendsto.comp H0).mul
  (Zp.continuousAt.tendsto.comp (hlim t))
 rw [Complex.ofReal_one,Fi] at H7;apply H7.congr'
 filter_upwards [Ku 2] with n hn
 have H8:0 < n:=by omega
 let X (p:ℝ × ℝ):ℝ:=(1/log (n:ℝ)) *
  ∑ k∈range n,(Int.fract (p.2+p.1*(k:ℝ))-1/2)
 have H9:Measurable X:=by
  dsimp [X]
  exact ZZ.mul (Qz _ fun _ _ =>
   (measurable_fract.comp (by fun_prop)).sub ZZ)
 rw [charFun_apply_real,integral_map H9.aemeasurable (by fun_prop)];rw [Measure.volume_eq_prod,<- Measure.prod_restrict]
 have Ha:Integrable (fun p:ℝ × ℝ=>Complex.exp ((t:ℂ)*(X p:ℂ)*Complex.I))
  (volume.restrict (Ico (0:ℝ) 1) |>.prod (volume.restrict (Ico (0:ℝ) 1))):=by
  refine ZT (Ki (1:ℝ))
   ((show Measurable fun p:ℝ × ℝ=>Complex.exp ((t:ℂ)*(X p:ℂ)*Complex.I) by
    fun_prop).aestronglyMeasurable) (Ky _ fun p=>?_)
  rw [<- Zl,Zj]
 rw [integral_prod _ Ha]
 have Hb:∀ᵐ o ∂(volume.restrict (Ico (0:ℝ) 1)),Irrational o:=by
  have Hc:(volume:Measure ℝ) (Set.range ((↑):ℚ->ℝ))=0:=Set.Countable.measure_zero (ZG _) _
  have Hd:{o:ℝ | ¬ Irrational o}⊆Set.range ((↑):ℚ->ℝ):=fun o h=>by
   simpa [Irrational] using h
  have h0:(volume:Measure ℝ) {o:ℝ | ¬ Irrational o}=0:=KP Hd Hc
  have h1:(volume.restrict (Ico (0:ℝ) 1)) {o:ℝ | ¬ Irrational o}=0:=by
   rw [KR]
   . exact KP ZH h0
   . exact ZV
  exact (ae_iff.mpr (by simpa using h1))
 have He:(∫ o in Ico (0:ℝ) 1,∫ β in Ico (0:ℝ) 1,
  Complex.exp ((t:ℂ)*(X (o,β):ℂ)*Complex.I)) =
  ∫ o in Ico (0:ℝ) 1,((L0 n:ℂ) *
   (((n:ℝ)⁻¹*∑ j∈range n,
    cos (t*((RS (n-1-j) o-RS j o)/log (n:ℝ))):ℝ):ℂ)):=by
  apply Kl
  filter_upwards [Hb] with o hα
  have Hf (β:ℝ):(t:ℂ)*(X (o,β):ℂ)*Complex.I =
   ((t/log (n:ℝ):ℝ):ℂ) *
    ((∑ k∈range n,(Int.fract (β+o*(k:ℝ))-1/2):ℝ):ℂ)*Complex.I:=by
   dsimp [X];push_cast;ring
  simp_rw [Hf];rw [XI o hα n H8 (t/log (n:ℝ))];congr 2;congr 1;apply Qf rfl;intro j _;congr 1;ring
 rw [He,Kj];simp only [Function.comp_apply];congr 1;exact integral_ofReal.symm
def RJ (x:ℝ):ℝ:=Int.fract x⁻¹
def Ry (o:ℝ) (r:ℕ):ℕ:=⌊(RJ^[r] o)⁻¹⌋₊
def RH (o:ℝ) (r:ℕ):ℝ :=
 ∏ k∈range (r+1),RJ^[k] o
structure Mat2N where
 a:ℕ
 b:ℕ
 c:ℕ
 d:ℕ
deriving DecidableEq
def Mat2N.mul (M N:Mat2N):Mat2N where
 a:=M.a*N.a+M.b*N.c
 b:=M.a*N.b+M.b*N.d
 c:=M.c*N.a+M.d*N.c
 d:=M.c*N.b+M.d*N.d
def Mat2N.one:Mat2N:=⟨1,0,0,1⟩
def Mat2N.step (a:ℕ):Mat2N:=⟨0,1,1,a⟩
lemma Mat2N.mul_one (M:Mat2N):M.mul Mat2N.one=M:=by
 cases M;simp [Mat2N.mul,Mat2N.one]
lemma Mat2N.one_mul (M:Mat2N):Mat2N.one.mul M=M:=by
 cases M;simp [Mat2N.mul,Mat2N.one]
lemma Mat2N.mul_assoc (A B C:Mat2N):(A.mul B).mul C=A.mul (B.mul C):=by
 cases A;cases B;cases C
 simp only [Mat2N.mul,Mat2N.mk.injEq]
 refine ⟨by ring,by ring,by ring,by ring⟩
def RE:List ℕ->Mat2N
 | []=>Mat2N.one
 | a :: w=>(Mat2N.step a).mul (RE w)
lemma Jt (w₁ w₂:List ℕ):RE (w₁ ++ w₂)=(RE w₁).mul (RE w₂):=by
 induction w₁ with
 | nil=>simp [RE,Mat2N.one_mul]
 | cons a w₁ ih=>simp [RE,ih,Mat2N.mul_assoc]
lemma UP (a:ℕ):RE [a]=Mat2N.step a:=by
 simp [RE,Mat2N.mul_one]
lemma X0 (w:List ℕ) (a:ℕ) :
 RE (w ++ [a]) =
  ⟨(RE w).b,(RE w).a+(RE w).b*a,
   (RE w).d,(RE w).c+(RE w).d*a⟩:=by
 rw [Jt,UP];simp [Mat2N.mul,Mat2N.step]
lemma Rb (w:List ℕ) :
 ((RE w).a:ℤ)*((RE w).d:ℤ) -
  ((RE w).b:ℤ)*((RE w).c:ℤ)=(-1:ℤ)^w.length:=by
 induction w with
 | nil=>simp [RE,Mat2N.one]
 | cons a w ih =>
  simp only [RE,Mat2N.mul,Mat2N.step,WY,Fw];push_cast;linarith
def Mat2N.mobius (M:Mat2N) (x:ℝ):ℝ :=
 ((M.a:ℝ)*x+(M.b:ℝ))/((M.c:ℝ)*x+(M.d:ℝ))
lemma Mat2N.mobius_step {a:ℕ} {x:ℝ} :
 (Mat2N.step a).mobius x=1/((a:ℝ)+x):=by
 simp [Mat2N.mobius,Mat2N.step,Fq]
lemma Mat2N.mobius_mul (A B:Mat2N) (x:ℝ)
 (hB:(B.c:ℝ)*x+(B.d:ℝ)≠0) :
 (A.mul B).mobius x=A.mobius (B.mobius x):=by
 dsimp [Mat2N.mobius,Mat2N.mul];push_cast;field_simp [hB];ring
def Rt (o:ℝ) (m:ℕ):List ℕ :=
 (List.range m).map (Ry o)
lemma Jc (o:ℝ) (m:ℕ):(Rt o m).length=m:=by
 simp [Rt]
lemma JG (o:ℝ) (m:ℕ) :
 Rt o (m+1)=Rt o m ++ [Ry o m]:=by
 simp [Rt,List.range_succ]
lemma JN (o:ℝ) (m:ℕ) :
 Rt o (m+1)=Ry o 0 :: Rt (RJ o) m:=by
 unfold Rt;rw [List.range_succ_eq_map,F1,List.map_map];rfl
lemma JY (o:ℝ) (m k:ℕ) :
 Rt o (m+k)=Rt o m ++ Rt (RJ^[m] o) k:=by
 induction k with
 | zero=>simp [Rt]
 | succ k ih =>
  rw [<- Nat.add_assoc,JG,ih,JG,List.append_assoc];congr 2;simp [Ry,Nat.add_comm m k,Fb]
lemma Uy {o:ℝ} (hα:Irrational o):Irrational (RJ o):=by
 rw [RJ,Int.fract];exact hα.inv.sub_intCast ⌊o⁻¹⌋
lemma Xt {o:ℝ} (hα:Irrational o) (r:ℕ) :
 Irrational (RJ^[r] o):=by
 induction r with
 | zero=>simpa using hα
 | succ r ih=>rw [Fc];exact Uy ih
lemma Jp {o:ℝ} (hα:Irrational o):RJ o∈Ioo (0:ℝ) 1:=by
 have H0:=Uy hα;exact ⟨Fm (Yx _) H0.ne_zero.symm,Yy _⟩
lemma XZ {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ) :
 RJ^[r] o∈Ioo (0:ℝ) 1:=by
 cases r with
 | zero=>simpa using h01
 | succ r=>rw [Fc];exact Jp (Xt hα r)
lemma Rc {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ) :
 1<=Ry o r:=by
 have hm:=XZ hα h01 r;exact Yc (by simpa using (Wl hm.1).mpr hm.2.le)
lemma Ur {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ) :
 (Ry o r:ℝ)+RJ^[r+1] o=(RJ^[r] o)⁻¹:=by
 have hm:=XZ hα h01 r
 have h1:(⌊(RJ^[r] o)⁻¹⌋₊:ℝ)=(⌊(RJ^[r] o)⁻¹⌋:ℝ):=by
  rw [<- YD];congr 1;exact YB (Wn.mpr hm.1.le)
 rw [Ry,Fc,RJ,h1];exact Yz _
def Ri (w:List ℕ):Prop:=∀ a∈w,1<=a
lemma US {w₁ w₂:List ℕ} (h₁:Ri w₁) (h₂:Ri w₂) :
 Ri (w₁ ++ w₂):=by
 intro a ha;rcases List.mem_append.mp ha with h | h;exact h₁ a h;exact h₂ a h
lemma Uj {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (m:ℕ) :
 Ri (Rt o m):=by
 intro a ha;obtain ⟨r,_,rfl⟩:=F6.mp ha;exact Rc hα h01 r
lemma UX {w:List ℕ} (hw:Ri w):1<=(RE w).d:=by
 induction w using Fa with
 | nil=>simp [RE,Mat2N.one]
 | append_singleton w a ih =>
  have ha:1<=a:=hw a (by simp);have H0:Ri w:=fun b hb=>hw b (by simp [hb]);have hq:=ih H0;rw [X0];dsimp only;nlinarith
lemma Xz {w:List ℕ} (hw:Ri w) :
 (RE w).c<=(RE w).d:=by
 induction w using Fa with
 | nil=>simp [RE,Mat2N.one]
 | append_singleton w a _ =>
  have ha:1<=a:=hw a (by simp);rw [X0];dsimp only;nlinarith
lemma Xi {w:List ℕ} (_hw:Ri w) {a b:ℕ} (ha:1<=a) (hb:1<=b) :
 2*(RE w).d<=(RE (w ++ [a,b])).d:=by
 have H0:w ++ [a,b]=(w ++ [a]) ++ [b]:=by simp
 rw [H0,X0,X0];dsimp only;have h2:(RE w).d<=(RE w).d*a:=Yp _ (by omega)
 have h3:(RE w).d<=((RE w).c+(RE w).d*a)*b :=
  (Fn h2 (Nat.le_add_left _ _)).trans (Yp _ (by omega))
 omega
lemma Vr {w₁ w₂:List ℕ} :
 (RE w₁).d*(RE w₂).d<=(RE (w₁ ++ w₂)).d:=by
 rw [Jt];simp only [Mat2N.mul];omega
lemma Xd {w:List ℕ} (hw:Ri w) :
 2^(w.length/2)<=(RE w).d:=by
 induction hn:w.length using Yq generalizing w with
 | _ n ih =>
  match w with
  | []=>simp [<- hn,RE,Mat2N.one]
  | [a] =>
   have ha:1<=a:=hw a (by simp);simp only [WZ] at hn;rw [<- hn,UP];simpa [Mat2N.step] using ha
  | a :: b :: w' =>
   have H0:(a :: b :: w').length=w'.length+2:=by simp
   have H1:Ri w':=fun x hx=>hw x (by simp [hx]);have ha:1<=a:=hw a (by simp);have hb:1<=b:=hw b (by simp);have H2:=ih w'.length (by omega) H1 rfl
   have H3:2*(RE w').d<=(RE (a :: b :: w')).d:=by
    have H4:=UX H1;have H5:(RE w').c<=(RE w').d:=Xz H1;have h2:=Xi (w:=[]) (fun _ h=>by simp at h) ha hb;have H6:a :: b :: w'=[a,b] ++ w':=rfl;rw [H6]
    calc
     2*(RE w').d
      <= (RE [a,b]).d*(RE w').d:=by
       have H7:2<=(RE [a,b]).d:=by simpa [RE,Mat2N.one] using h2
       exact Yu _ H7
     _ <= (RE ([a,b] ++ w')).d:=Vr
   rw [<- hn,H0,show (w'.length+2)/2=w'.length/2+1 by omega,Fw,Fo];exact (Yt 2 H2).trans H3
lemma UI {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (m:ℕ) :
 (RE (Rt o m)).mobius (RJ^[m] o)=o:=by
 induction m generalizing o with
 | zero=>simp [Rt,RE,Mat2N.one,Mat2N.mobius]
 | succ m ih =>
  rw [JN,RE];have h1:=Jp hα;have H0:=Uy hα;have H1:Ri (Rt (RJ o) m):=Uj H0 h1 m
  have H2:(0:ℝ)<((RE (Rt (RJ o) m)).d:ℝ):=by
   exact_mod_cast UX H1
  have H3:=(XZ H0 h1 m).1
  have H4:((RE (Rt (RJ o) m)).c:ℝ)*RJ^[m] (RJ o) +
   ((RE (Rt (RJ o) m)).d:ℝ)≠0:=by positivity
  rw [Fd,Mat2N.mobius_mul _ _ _ H4,ih H0 h1,Mat2N.mobius_step];have H5:=Ur hα h01 0;change (Ry o 0:ℝ)+RJ o=o⁻¹ at H5;rw [H5,FA,Fz]
lemma JI {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (m:ℕ) :
 (∏ k∈range m,RJ^[k] o) =
  1/(((RE (Rt o m)).d:ℝ) +
   ((RE (Rt o m)).c:ℝ)*RJ^[m] o):=by
 induction m with
 | zero=>simp [Rt,RE,Mat2N.one]
 | succ m ih =>
  rw [prod_range_succ,ih,JG,X0];dsimp only;have H0:=(XZ hα h01 m).1;have H1:=(XZ hα h01 (m+1)).1;have H2:=Ur hα h01 m;have hw:=Uj hα h01 m
  have H3:(0:ℝ)<((RE (Rt o m)).d:ℝ):=by
   exact_mod_cast UX hw
  have H4:(1:ℝ)<=(Ry o m:ℝ):=by exact_mod_cast Rc hα h01 m
  have H5:((RE (Rt o m)).d:ℝ) +
   ((RE (Rt o m)).c:ℝ)*RJ^[m] o≠0:=by positivity
  have H6:(((RE (Rt o m)).c+(RE (Rt o m)).d*Ry o m:ℕ):ℝ) +
   ((RE (Rt o m)).d:ℝ)*RJ^[m+1] o≠0:=by
   push_cast;positivity
  rw [Wz,div_eq_div_iff H5 H6];push_cast
  have H7:RJ^[m] o*((Ry o m:ℝ)+RJ^[m+1] o)=1:=by
   rw [H2,mul_inv_cancel₀ H0.ne']
  nlinarith
def JU (x:ℝ):ℝ :=
 if x∈Ioo (0:ℝ) 1 then ((1+x)*log 2)⁻¹ else 0
def μG:Measure ℝ :=
 volume.withDensity (fun x=>ENNReal.ofReal (JU x))
lemma XU (x:ℝ):0<=JU x:=by
 dsimp [JU]
 split_ifs with h
 . have H0:0 < log 2:=YO (by norm_num)
   have h1:0<1+x:=by linarith [h.1]
   positivity
 . exact Fk
lemma Xf:Measurable JU:=by
 exact ZN ZU (by fun_prop) ZZ
lemma VJ:∫ x in Ioo (0:ℝ) 1,((1+x)*log 2)⁻¹=1:=by
 have H0:log 2≠0:=(YO (by norm_num)).ne';rw [<- Q5,<- intervalIntegral.integral_of_le Wt]
 have H1:∀ x∈Set.uIcc (0:ℝ) 1,
  HasDerivAt (fun t:ℝ=>log (1+t)/log 2) (((1+x)*log 2)⁻¹) x:=by
  intro x hx;rw [Set.uIcc_of_le Wt] at hx
  have H2:1+x≠0:=by linarith [hx.1]
  have h1:HasDerivAt (fun t:ℝ=>1+t) 1 x:=by simpa using (hasDerivAt_id x).const_add 1
  have h2:=(h1.log H2).div_const (log 2)
  have H3:1/(1+x)/log 2=((1+x)*log 2)⁻¹:=by
   rw [FA,Wy,mul_inv]
  exact H3 ▸ h2
 have H4:ContinuousOn (fun x:ℝ=>((1+x)*log 2)⁻¹) (Set.uIcc 0 1):=by
  rw [Set.uIcc_of_le Wt];intro x hx
  have H2:(1+x)*log 2≠0:=by
   have:0 < log 2:=YO (by norm_num)
   nlinarith [hx.1]
  exact ((continuousAt_const.add continuousAt_id).mul continuousAt_const).inv₀ H2 |>.continuousWithinAt
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H1 (H4.intervalIntegrable)];rw [show (1:ℝ)+1=2 by norm_num,FI H0]
 simp
lemma J4:IsProbabilityMeasure μG:=by
 constructor;rw [μG,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
 have H0:Integrable JU volume:=by
  have H1:IntegrableOn (fun x:ℝ=>((1+x)*log 2)⁻¹) (Ioo 0 1) volume:=by
   apply ZR (by simp [YG])
   . exact (show Measurable fun x:ℝ=>((1+x)*log 2)⁻¹ by fun_prop).aestronglyMeasurable
   . filter_upwards [Kx ZU] with x hx
     have H2:0 < log 2:=YO (by norm_num)
     have h1:1<=1+x:=by linarith [hx.1]
     rw [YF,KU (by positivity)];exact inv_le_inv₀ (by positivity) H2 |>.mpr (by nlinarith)
  have H3:JU=(Ioo (0:ℝ) 1).indicator (fun x=>((1+x)*log 2)⁻¹):=by
   ext x;simp [JU,Set.indicator]
  rw [H3];exact H1.integrable_indicator ZU
 rw [<- ofReal_integral_eq_lintegral_ofReal H0 (Ky _ XU)]
 have H4:∫ x:ℝ,JU x=1:=by
  have H3:JU=(Ioo (0:ℝ) 1).indicator (fun x=>((1+x)*log 2)⁻¹):=by
   ext x;simp [JU,Set.indicator]
  rw [H3,Kd ZU];exact VJ
 rw [H4,ENNReal.ofReal_one]
lemma Jq {f:ℝ->ℝ} :
 ∫ x,f x ∂μG=∫ x in Ioo (0:ℝ) 1,((1+x)*log 2)⁻¹*f x:=by
 rw [μG,integral_withDensity_eq_integral_toReal_smul
  (Xf.ennreal_ofReal) (Ky _ fun _=>Zs)]
 have H0:(fun x=>(ENNReal.ofReal (JU x)).toReal • f x) =
  (Ioo (0:ℝ) 1).indicator (fun x=>((1+x)*log 2)⁻¹*f x):=by
  ext x;rw [Zt (XU x),Wv,JU,Set.indicator]
  split_ifs <;> simp
 rw [H0,Kd ZU]
lemma Vm {f:ℝ->ℝ} :
 ∫ x in Ico (0:ℝ) 1,f x=∫ x,(log 2*(1+x))*f x ∂μG:=by
 rw [Jq,Q6];apply K9 ZU;intro x hx;have H0:log 2≠0:=(YO (by norm_num)).ne'
 have h1:1+x≠0:=by linarith [hx.1]
 field_simp [H0,h1]
def Ro (g:ℝ->ℝ) (x:ℝ):ℝ :=
 ∑' k:ℕ,((1+x)/((x+((k:ℝ)+1))*(x+((k:ℝ)+2)))) *
  g (1/(x+((k:ℝ)+1)))
lemma X4 {x:ℝ} (hx:0<=x) (k:ℕ) :
 0<=(1+x)/((x+((k:ℝ)+1))*(x+((k:ℝ)+2))):=by
 positivity
lemma XA {x:ℝ} (hx:0<=x) :
 HasSum (fun k:ℕ=>(1+x)/((x+((k:ℝ)+1))*(x+((k:ℝ)+2)))) 1:=by
 rw [hasSum_iff_tendsto_nat_of_nonneg (X4 hx)]
 have H0 (N:ℕ):∑ k∈range N,(1+x)/((x+((k:ℝ)+1))*(x+((k:ℝ)+2))) =
  1-(1+x)/(x+((N:ℝ)+1)):=by
  induction N with
  | zero =>
   have h1:x+1≠0:=by linarith
   simp [Fq (1:ℝ) x,FI h1]
  | succ N ih =>
   rw [QB,ih]
   have h1:x+((N:ℝ)+1)≠0:=by positivity
   have h2:x+((N:ℝ)+2)≠0:=by positivity
   push_cast;field_simp [h1,h2];ring
 simp_rw [H0]
 have H1:Tendsto (fun N:ℕ=>(1+x)/(x+((N:ℝ)+1))) atTop (𝓝 0):=by
  have H2:Tendsto (fun N:ℕ=>x+((N:ℝ)+1)) atTop atTop :=
   tendsto_atTop_add_const_left _ x (KB.atTop_add Kz)
  have hi:Tendsto (fun N:ℕ=>(x+((N:ℝ)+1))⁻¹) atTop (𝓝 0) :=
   KA.comp H2
  simpa [Wy] using hi.const_mul (1+x)
 simpa using Kz.sub H1
lemma Uf {g:ℝ->ℝ} {B:ℝ} (hg:∀ u∈Icc (0:ℝ) 1,|g u| <= B)
 {x:ℝ} (hx:x∈Icc (0:ℝ) 1) :
 Summable (fun k:ℕ=>((1+x)/((x+((k:ℝ)+1))*(x+((k:ℝ)+2)))) *
  g (1/(x+((k:ℝ)+1)))):=by
 have H0:=hx.1;have hB:0<=B:=Fn (KZ _) (hg 0 ⟨Fk,Wt⟩)
 refine Summable.of_norm_bounded (g:=fun k:ℕ =>
  B*((1+x)/((x+((k:ℝ)+1))*(x+((k:ℝ)+2)))))
  ((XA H0).summable.mul_left B) (fun k=>?_)
 rw [YF,W0,KT (X4 H0 k),Fo]
 have hu:1/(x+((k:ℝ)+1))∈Icc (0:ℝ) 1 :=
  ⟨by positivity,div_le_one_of_le₀ (by linarith [H0,(Y5 k:(0:ℝ)<=k)]) (by positivity)⟩
 exact Q1 (hg _ hu) (X4 H0 k)
lemma Jk {g:ℝ->ℝ} {B:ℝ} (hg:∀ u∈Icc (0:ℝ) 1,|g u| <= B)
 {x:ℝ} (hx:x∈Icc (0:ℝ) 1):|Ro g x| <= B:=by
 have H0:=hx.1;have H1:=Uf hg hx;have hB:0<=B:=Fn (KZ _) (hg 0 ⟨Fk,Wt⟩)
 calc
  |Ro g x|
   = ‖∑' k:ℕ,((1+x)/((x+((k:ℝ)+1))*(x+((k:ℝ)+2)))) *
    g (1/(x+((k:ℝ)+1)))‖:=rfl
  _ <= ∑' k:ℕ,‖((1+x)/((x+((k:ℝ)+1))*(x+((k:ℝ)+2)))) *
   g (1/(x+((k:ℝ)+1)))‖:=norm_tsum_le_tsum_norm H1.norm
  _ <= ∑' k:ℕ,B*((1+x)/((x+((k:ℝ)+1))*(x+((k:ℝ)+2)))):=by
   apply Summable.tsum_le_tsum _ H1.norm ((XA H0).summable.mul_left B);intro k;rw [YF,W0,KT (X4 H0 k),Fo]
   have hu:1/(x+((k:ℝ)+1))∈Icc (0:ℝ) 1 :=
    ⟨by positivity,div_le_one_of_le₀ (by linarith [H0,(Y5 k:(0:ℝ)<=k)]) (by positivity)⟩
   exact Q1 (hg _ hu) (X4 H0 k)
  _ = B*∑' k:ℕ,(1+x)/((x+((k:ℝ)+1))*(x+((k:ℝ)+2))):=tsum_mul_left
  _ = B:=by rw [(XA H0).tsum_eq,Fj]
lemma VE :
 (∑' k:ℕ,(1:ℝ)/(((k:ℝ)+2)^3))<=53/216:=by
 have H0:Summable (fun k:ℕ=>(1:ℝ)/(((k:ℝ)+2)^3)):=by
  have h:=(Z3.mpr (by decide:1<3)).comp_injective
   (fun a b (hab:a+2=b+2)=>by omega)
  exact h.congr (fun k=>by simp [Function.comp,FA])
 have H1:HasSum (fun k:ℕ=>(1:ℝ)/(((k:ℝ)+3)*((k:ℝ)+4))) (1/3):=by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k=>by positivity)]
  have H2 (N:ℕ):∑ k∈range N,(1:ℝ)/(((k:ℝ)+3)*((k:ℝ)+4)) =
   1/3-1/((N:ℝ)+3):=by
   induction N with
   | zero=>simp
   | succ N ih =>
    rw [QB,ih];push_cast
    have h1:(N:ℝ)+3≠0:=by positivity
    have h2:(N:ℝ)+4≠0:=by positivity
    field_simp [h1,h2];ring
  simp_rw [H2]
  have H3:Tendsto (fun N:ℕ=>(1:ℝ)/((N:ℝ)+3)) atTop (𝓝 0):=by
   simp only [FA];change Tendsto ((fun r:ℝ=>r⁻¹)∘fun N:ℕ=>(N:ℝ)+3) atTop (𝓝 0);exact KA.comp (KB.atTop_add Kz)
  simpa using Kz.sub H3
 have H4:Summable (fun k:ℕ=>(1:ℝ)/((((k+1:ℕ):ℝ)+2)^3)) :=
  H0.comp_injective (add_left_injective 1)
 have H5:Summable (fun k:ℕ=>(1:ℝ)/((((k+2:ℕ):ℝ)+2)^3)) :=
  H0.comp_injective (add_left_injective 2)
 have H6:(∑' k:ℕ,(1:ℝ)/(((k:ℝ)+2)^3)) =
  1/8+1/27+∑' k:ℕ,(1:ℝ)/((((k+2:ℕ):ℝ)+2)^3):=by
  rw [H0.tsum_eq_zero_add,H4.tsum_eq_zero_add]
  have h0:(1:ℝ)/(((0:ℕ):ℝ)+2)^3=1/8:=by norm_num
  have h1:(1:ℝ)/((((0+1:ℕ):ℝ)+2)^3)=1/27:=by norm_num
  rw [h0,h1,<- add_assoc]
 have H7:(∑' k:ℕ,(1:ℝ)/((((k+2:ℕ):ℝ)+2)^3))<=(1/4)*(1/3):=by
  rw [<- H1.tsum_eq,<- tsum_mul_left];apply Summable.tsum_le_tsum _ H5 (H1.summable.mul_left _);intro k;have hk:(0:ℝ)<=(k:ℝ):=Y5 k;push_cast
  have h1:(0:ℝ)<((k:ℝ)+2+2)^3:=by positivity
  have h2:(0:ℝ)<4*(((k:ℝ)+3)*((k:ℝ)+4)):=by positivity
  rw [one_div_mul_one_div,Wh h1 h2];nlinarith
 linarith
lemma JQ {x:ℝ} (hx:x∈Icc (0:ℝ) 1) :
 (∑' k:ℕ,(1+x)/((x+((k:ℝ)+1))^3*(x+((k:ℝ)+2))))<=253/432:=by
 have H0:=hx.1;have H1:=hx.2
 have H2:Summable (fun k:ℕ=>(1+x)/((x+((k:ℝ)+1))^3*(x+((k:ℝ)+2)))):=by
  refine Summable.of_nonneg_of_le (fun k=>by positivity) (fun k=>?_)
   ((XA H0).summable)
  have h1:1<=(x+((k:ℝ)+1))^2:=by nlinarith [H0,(Y5 k:(0:ℝ)<=k)]
  have h2:0<(x+((k:ℝ)+1))*(x+((k:ℝ)+2)):=by positivity
  rw [Wh (by positivity) h2]
  have:(1+x)*((x+((k:ℝ)+1))*(x+((k:ℝ)+2)))*1 <=
   (1+x)*((x+((k:ℝ)+1))*(x+((k:ℝ)+2)))*(x+((k:ℝ)+1))^2 :=
   Q0 h1 (by positivity)
  linarith
 have H3:HasSum (fun k:ℕ=>(1:ℝ)/(((k:ℝ)+4)*((k:ℝ)+5))) (1/4):=by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k=>by positivity)]
  have H4 (N:ℕ):∑ k∈range N,(1:ℝ)/(((k:ℝ)+4)*((k:ℝ)+5)) =
   1/4-1/((N:ℝ)+4):=by
   induction N with
   | zero=>simp
   | succ N ih =>
    rw [QB,ih];push_cast
    have h1:(N:ℝ)+4≠0:=by positivity
    have h2:(N:ℝ)+5≠0:=by positivity
    field_simp [h1,h2];ring
  simp_rw [H4]
  have H5:Tendsto (fun N:ℕ=>(1:ℝ)/((N:ℝ)+4)) atTop (𝓝 0):=by
   simp only [FA];change Tendsto ((fun r:ℝ=>r⁻¹)∘fun N:ℕ=>(N:ℝ)+4) atTop (𝓝 0);exact KA.comp (KB.atTop_add Kz)
  simpa using Kz.sub H5
 have H6:Summable (fun k:ℕ=>(1+x)/((x+(((k+1:ℕ):ℝ)+1))^3*(x+(((k+1:ℕ):ℝ)+2)))) :=
  H2.comp_injective (add_left_injective 1)
 have H7:Summable (fun k:ℕ=>(1+x)/((x+(((k+2:ℕ):ℝ)+1))^3*(x+(((k+2:ℕ):ℝ)+2)))) :=
  H2.comp_injective (add_left_injective 2)
 have H8:Summable (fun k:ℕ=>(1+x)/((x+(((k+3:ℕ):ℝ)+1))^3*(x+(((k+3:ℕ):ℝ)+2)))) :=
  H2.comp_injective (add_left_injective 3)
 have H9:(∑' k:ℕ,(1+x)/((x+((k:ℝ)+1))^3*(x+((k:ℝ)+2)))) =
  (1+x)/((x+1)^3*(x+2)) +
  (1+x)/((x+2)^3*(x+3)) +
  (1+x)/((x+3)^3*(x+4)) +
  ∑' k:ℕ,(1+x)/((x+(((k+3:ℕ):ℝ)+1))^3*(x+(((k+3:ℕ):ℝ)+2))):=by
  rw [H2.tsum_eq_zero_add,H6.tsum_eq_zero_add]
  have Ha:(∑' k:ℕ,(1+x)/((x+((((k+1)+1:ℕ):ℝ)+1))^3*(x+((((k+1)+1:ℕ):ℝ)+2)))) =
   (1+x)/((x+3)^3*(x+4)) +
   ∑' k:ℕ,(1+x)/((x+(((k+3:ℕ):ℝ)+1))^3*(x+(((k+3:ℕ):ℝ)+2))):=by
   have Hb:=H7.tsum_eq_zero_add
   have Hc:(fun k:ℕ=>(1+x)/((x+((((k+1)+1:ℕ):ℝ)+1))^3*(x+((((k+1)+1:ℕ):ℝ)+2)))) =
    (fun k:ℕ=>(1+x)/((x+(((k+2:ℕ):ℝ)+1))^3*(x+(((k+2:ℕ):ℝ)+2)))):=rfl
   rw [Hc,Hb]
   have h0:(1+x)/((x+(((0+2:ℕ):ℝ)+1))^3*(x+(((0+2:ℕ):ℝ)+2))) =
    (1+x)/((x+3)^3*(x+4)):=by push_cast;ring_nf
   rw [h0]
  rw [Ha]
  have Hd:(1+x)/((x+(((0:ℕ):ℝ)+1))^3*(x+(((0:ℕ):ℝ)+2))) =
   (1+x)/((x+1)^3*(x+2)):=by simp
  have He:(1+x)/((x+(((0+1:ℕ):ℝ)+1))^3*(x+(((0+1:ℕ):ℝ)+2))) =
   (1+x)/((x+2)^3*(x+3)):=by push_cast;ring_nf
  rw [Hd,He];ring
 rw [H9]
 have Hf:(1+x)/((x+1)^3*(x+2))<=1/2:=by
  rw [Wh (by positivity) (by norm_num:(0:ℝ)<2)]
  have Hg:1<=(x+1)^2:=by nlinarith
  have h2:2<=x+2:=by linarith
  nlinarith [W9 Hg h2 (by norm_num) (by positivity)]
 have Hh:(1+x)/((x+2)^3*(x+3))<=1/24:=by
  rw [Wh (by positivity) (by norm_num:(0:ℝ)<24)]
  have h3:8+12*x<=(x+2)^3:=by nlinarith [Wq x,Wa (Wq x) H0]
  have h4:3<=x+3:=by linarith
  nlinarith [W9 h3 h4 (by norm_num) (by positivity)]
 have Hi:(1+x)/((x+3)^3*(x+4))<=1/108:=by
  rw [Wh (by positivity) (by norm_num:(0:ℝ)<108)]
  have h3:27+27*x<=(x+3)^3:=by nlinarith [Wq x,Wa (Wq x) H0]
  have h4:4<=x+4:=by linarith
  nlinarith [W9 h3 h4 (by norm_num) (by positivity)]
 have Hj:(∑' k:ℕ,(1+x)/((x+(((k+3:ℕ):ℝ)+1))^3*(x+(((k+3:ℕ):ℝ)+2)))) <=
  (1/8)*(1/4):=by
  rw [<- H3.tsum_eq,<- tsum_mul_left];apply Summable.tsum_le_tsum _ H8 (H3.summable.mul_left _);intro k;have hk:(0:ℝ)<=(k:ℝ):=Y5 k;push_cast;rw [one_div_mul_one_div,Wh (by positivity) (by positivity)]
  have Hk:1+x<=2:=by linarith
  have h4:(k:ℝ)+4<=x+((k:ℝ)+3+1):=by linarith
  have h5:(k:ℝ)+5<=x+((k:ℝ)+3+2):=by linarith
  have Hg:16<=(x+((k:ℝ)+3+1))^2:=by nlinarith
  have Hl:16*((k:ℝ)+4)<=(x+((k:ℝ)+3+1))^3:=by
   calc
    16*((k:ℝ)+4)<=(x+((k:ℝ)+3+1))^2*(x+((k:ℝ)+3+1)) :=
     W9 Hg h4 (by positivity) (by positivity)
    _ = (x+((k:ℝ)+3+1))^3:=by ring
  have Hm:16*((k:ℝ)+4)*((k:ℝ)+5) <=
   (x+((k:ℝ)+3+1))^3*(x+((k:ℝ)+3+2)) :=
   W9 Hl h5 (by positivity) (by positivity)
  have Hn:(1+x)*(8*(((k:ℝ)+4)*((k:ℝ)+5))) <=
   16*((k:ℝ)+4)*((k:ℝ)+5):=by
   have hp:(0:ℝ)<=((k:ℝ)+4)*((k:ℝ)+5):=by positivity
   nlinarith
  linarith
 linarith
theorem JR {g:ℝ->ℝ} {M:ℝ} (hM:0<=M)
 (hLip:∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|g u-g v| <= M*|u-v|) :
 ∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,
  |Ro g x-Ro g y| <= (5/6:ℝ)*M*|x-y| := by
 have hB:∀ u∈Icc (0:ℝ) 1,|g u| <= |g 0| + M:=by
  intro u hu;have h1:=hLip u hu 0 ⟨Fk,Wt⟩;rw [Fr,KT hu.1] at h1;have h2:|g u| - |g 0| <= |g u-g 0| := KY _ _;nlinarith [hu.2]
 suffices hle:∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,x<=y ->
  |Ro g x-Ro g y| <= (5/6:ℝ)*M*(y-x) by
  intro x hx y hy;rcases FZ x y with hxy | hyx
  . rw [KX x y,KT (Ws.mpr hxy)];exact hle x hx y hy hxy
  . rw [KX (Ro g x),KT (Ws.mpr hyx)];exact hle y hy x hx hyx
 intro x hx y hy hxy;have H0:=hx.1;have H1:=hx.2;have H2:=hy.1;have H3:=hy.2
 let w (z:ℝ) (k:ℕ):ℝ:=(1+z)/((z+((k:ℝ)+1))*(z+((k:ℝ)+2)))
 let s (z:ℝ) (k:ℕ):ℝ:=(1+z)/(z+((k:ℝ)+1))
 let a (z:ℝ) (k:ℕ):ℝ:=g (1/(z+((k:ℝ)+1)))
 have H4 (z:ℝ) (hz:0<=z) (k:ℕ):w z k=s z k-s z (k+1):=by
  dsimp [w,s];push_cast
  have h1:z+((k:ℝ)+1)≠0:=by positivity
  have h2:z+((k:ℝ)+2)≠0:=by positivity
  field_simp [h1,h2];ring
 have H5:=Uf hB hx;have H6:=Uf hB hy
 have H7 (N:ℕ) :
  (∑ k∈range N,w x k*a x k)-(∑ k∈range N,w y k*a y k) =
   (∑ k∈range N,w x k*(a x k-a y k)) +
   (∑ k∈range N,(s x (k+1)-s y (k+1))*(a y (k+1)-a y k)) -
   (s x N-s y N)*a y N:=by
  induction N with
  | zero =>
   simp only [Qt,Y0,FU,Ft,zero_sub,
    Y8,s]
   have h1:1+x≠0:=by linarith
   have h2:1+y≠0:=by linarith
   rw [show x+1=1+x by ring,show y+1=1+y by ring,
    FI h1,FI h2]
   ring
  | succ N ih =>
   rw [QB,QB,QB,QB];have H8:=H4 x H0 N;have H9:=H4 y H2 N
   rw [show (∑ k∈range N,w x k*a x k+w x N*a x N) -
    (∑ k∈range N,w y k*a y k+w y N*a y N) =
    ((∑ k∈range N,w x k*a x k)-(∑ k∈range N,w y k*a y k)) +
    (w x N*a x N-w y N*a y N) by ring,ih,H8,H9]
   ring
 have Ha:Tendsto (fun N:ℕ=>(∑ k∈range N,w x k*a x k) -
  (∑ k∈range N,w y k*a y k)) atTop (𝓝 (Ro g x-Ro g y)) :=
  H5.hasSum.tendsto_sum_nat.sub H6.hasSum.tendsto_sum_nat
 have Hb:Tendsto (fun N:ℕ=>(s x N-s y N)*a y N) atTop (𝓝 0):=by
  apply KD.mpr
  have Hc (N:ℕ):‖(s x N-s y N)*a y N‖<=(|g 0| + M)*(2/((N:ℝ)+1)+2/((N:ℝ)+1)):=by
   rw [YF,W0]
   have Hd:1/(y+((N:ℝ)+1))∈Icc (0:ℝ) 1 :=
    ⟨by positivity,div_le_one_of_le₀ (by linarith [(Y5 N:(0:ℝ)<=N)]) (by positivity)⟩
   have He:|a y N| <= |g 0| + M:=hB _ Hd
   have Hf (z:ℝ) (hz:z∈Icc (0:ℝ) 1):|s z N| <= 2/((N:ℝ)+1):=by
    have Hg:=hz.1;have Hh:=hz.2;dsimp [s];rw [KT (by positivity)];exact Wj (by positivity) (by linarith) (by positivity) (by linarith)
   have Hi:|s x N-s y N| <= 2/((N:ℝ)+1)+2/((N:ℝ)+1) :=
    (W7 _ _).trans (W8 (Hf x hx) (Hf y hy))
   rw [Fo];exact W9 He Hi (KZ _) (by positivity)
  have h0:Tendsto (fun N:ℕ=>(|g 0| + M)*(2/((N:ℝ)+1)+2/((N:ℝ)+1))) atTop (𝓝 0):=by
   have hi:Tendsto (fun N:ℕ=>(2:ℝ)/((N:ℝ)+1)) atTop (𝓝 0):=by
    have h1:Tendsto (fun N:ℕ=>((N:ℝ)+1)⁻¹) atTop (𝓝 0) :=
     KA.comp (KB.atTop_add Kz)
    simpa [Wy] using h1.const_mul 2
   simpa using (hi.add hi).const_mul (|g 0| + M)
  exact Q8 Kz h0
   (Fh fun _=>FH _) (Fh Hc)
 have Hj (N:ℕ) :
  |(∑ k∈range N,w x k*a x k)-(∑ k∈range N,w y k*a y k)| <=
   (5/6:ℝ)*M*(y-x)+|(s x N-s y N)*a y N| := by
  rw [H7 N]
  have Hk:|∑ k∈range N,w x k*(a x k-a y k)| <=
   (253/432:ℝ)*M*(y-x):=by
   have Hl:Summable (fun k:ℕ=>(1+x)/((x+((k:ℝ)+1))^3*(x+((k:ℝ)+2)))):=by
    refine Summable.of_nonneg_of_le (fun k=>by positivity) (fun k=>?_)
     ((XA H0).summable)
    have h1:1<=(x+((k:ℝ)+1))^2:=by nlinarith [(Y5 k:(0:ℝ)<=k)]
    rw [Wh (by positivity) (by positivity)]
    have:(1+x)*((x+((k:ℝ)+1))*(x+((k:ℝ)+2)))*1 <=
     (1+x)*((x+((k:ℝ)+1))*(x+((k:ℝ)+2)))*(x+((k:ℝ)+1))^2 :=
     Q0 h1 (by positivity)
    linarith
   calc
    |∑ k∈range N,w x k*(a x k-a y k)|
     <= ∑ k∈range N,|w x k*(a x k-a y k)| := Q9 _ _
    _ <= ∑ k∈range N,(M*(y-x))*((1+x)/((x+((k:ℝ)+1))^3*(x+((k:ℝ)+2)))):=by
     apply Qa;intro k _;rw [W0,KT (X4 H0 k)]
     have Hm:1/(x+((k:ℝ)+1))∈Icc (0:ℝ) 1 :=
      ⟨by positivity,div_le_one_of_le₀ (by linarith [(Y5 k:(0:ℝ)<=k)]) (by positivity)⟩
     have Hd:1/(y+((k:ℝ)+1))∈Icc (0:ℝ) 1 :=
      ⟨by positivity,div_le_one_of_le₀ (by linarith [(Y5 k:(0:ℝ)<=k)]) (by positivity)⟩
     have Hn:|a x k-a y k| <= M*((y-x)/((x+((k:ℝ)+1))*(y+((k:ℝ)+1)))):=by
      have h1:=hLip _ Hm _ Hd
      have h2:1/(x+((k:ℝ)+1))-1/(y+((k:ℝ)+1)) =
       (y-x)/((x+((k:ℝ)+1))*(y+((k:ℝ)+1))):=by
       have Ho:x+((k:ℝ)+1)≠0:=by positivity
       have Hp:y+((k:ℝ)+1)≠0:=by positivity
       field_simp [Ho,Hp];ring
      rw [h2,KT (Wb (Ws.mpr hxy) (by positivity))] at h1;exact h1
     have Hq:(y-x)/((x+((k:ℝ)+1))*(y+((k:ℝ)+1))) <=
      (y-x)/((x+((k:ℝ)+1))^2):=by
      apply Q3 (Ws.mpr hxy) (by positivity);nlinarith [(Y5 k:(0:ℝ)<=k)]
     calc
      w x k*|a x k-a y k|
       <= w x k*(M*((y-x)/((x+((k:ℝ)+1))^2))) :=
        Q0 (Hn.trans (Q0 Hq hM))
         (X4 H0 k)
      _ = (M*(y-x))*((1+x)/((x+((k:ℝ)+1))^3*(x+((k:ℝ)+2)))):=by
       dsimp [w]
       have h1:x+((k:ℝ)+1)≠0:=by positivity
       have h2:x+((k:ℝ)+2)≠0:=by positivity
       field_simp [h1,h2]
    _ = (M*(y-x))*∑ k∈range N,(1+x)/((x+((k:ℝ)+1))^3*(x+((k:ℝ)+2))):=by
     rw [<- Qw]
    _ <= (M*(y-x))*∑' k:ℕ,(1+x)/((x+((k:ℝ)+1))^3*(x+((k:ℝ)+2))):=by
     apply Q0 (Hl.sum_le_tsum (range N) (fun k _=>by positivity))
      (Wa hM (Ws.mpr hxy))
    _ <= (M*(y-x))*(253/432) :=
     Q0 (JQ hx) (Wa hM (Ws.mpr hxy))
    _ = (253/432:ℝ)*M*(y-x):=by ring
  have Hr:|∑ k∈range N,(s x (k+1)-s y (k+1))*(a y (k+1)-a y k)| <=
   (53/216:ℝ)*M*(y-x):=by
   have Hs:Summable (fun k:ℕ=>(1:ℝ)/(((k:ℝ)+2)^3)):=by
    have h:=(Z3.mpr (by decide:1<3)).comp_injective
     (fun a b (hab:a+2=b+2)=>by omega)
    exact h.congr (fun k=>by simp [Function.comp,FA])
   calc
    |∑ k∈range N,(s x (k+1)-s y (k+1))*(a y (k+1)-a y k)|
     <= ∑ k∈range N,|(s x (k+1)-s y (k+1))*(a y (k+1)-a y k)| :=
      Q9 _ _
    _ <= ∑ k∈range N,(M*(y-x))*((1:ℝ)/(((k:ℝ)+2)^3)):=by
     apply Qa;intro k _;rw [W0]
     have Ht:s x (k+1)-s y (k+1) =
      -((k:ℝ)+1)*(y-x)/((x+((k:ℝ)+2))*(y+((k:ℝ)+2))):=by
      dsimp [s];push_cast
      have h1:x+((k:ℝ)+2)≠0:=by positivity
      have h2:y+((k:ℝ)+2)≠0:=by positivity
      field_simp [h1,h2];ring
     have Hu:|s x (k+1)-s y (k+1)| =
      (((k:ℝ)+1)*(y-x))/((x+((k:ℝ)+2))*(y+((k:ℝ)+2))):=by
      rw [Ht,W1,KU (by positivity:0<(x+((k:ℝ)+2))*(y+((k:ℝ)+2)))];rw [FT,W3,KT (Wa (by positivity) (Ws.mpr hxy))]
     have Hv:1/(y+(((k+1:ℕ):ℝ)+1))∈Icc (0:ℝ) 1 :=
      ⟨by positivity,div_le_one_of_le₀ (by linarith [(Y5 (k+1):(0:ℝ)<=(k+1:ℕ))]) (by positivity)⟩
     have Hw:1/(y+((k:ℝ)+1))∈Icc (0:ℝ) 1 :=
      ⟨by positivity,div_le_one_of_le₀ (by linarith [(Y5 k:(0:ℝ)<=k)]) (by positivity)⟩
     have Hx:|a y (k+1)-a y k| <= M/((y+((k:ℝ)+2))*(y+((k:ℝ)+1))):=by
      have h1:=hLip _ Hv _ Hw
      have h2:1/(y+(((k+1:ℕ):ℝ)+1))-1/(y+((k:ℝ)+1)) =
       -(1/((y+((k:ℝ)+2))*(y+((k:ℝ)+1)))):=by
       have Hy:y+(((k+1:ℕ):ℝ)+1)=y+((k:ℝ)+2):=by push_cast;ring
       rw [Hy]
       have Hz:y+((k:ℝ)+2)≠0:=by positivity
       have HA:y+((k:ℝ)+1)≠0:=by positivity
       field_simp [Hz,HA];ring
      rw [h2,W3,
       KU (show 0<1/((y+((k:ℝ)+2))*(y+((k:ℝ)+1))) by positivity)] at h1
      simpa only [a,mul_one_div] using h1
     have HB:0<=(((k:ℝ)+1)*(y-x))/((x+((k:ℝ)+2))*(y+((k:ℝ)+2))) :=
      Wb (Wa (by positivity) (Ws.mpr hxy)) (by positivity)
     calc
      |s x (k+1)-s y (k+1)| * |a y (k+1)-a y k|
       <= ((((k:ℝ)+1)*(y-x))/((x+((k:ℝ)+2))*(y+((k:ℝ)+2)))) *
        (M/((y+((k:ℝ)+2))*(y+((k:ℝ)+1)))):=by
        rw [Hu];exact Q0 Hx HB
      _ = (M*(y-x)*((k:ℝ)+1)) /
       ((x+((k:ℝ)+2))*(y+((k:ℝ)+2))*((y+((k:ℝ)+2))*(y+((k:ℝ)+1)))):=by
       have h1:x+((k:ℝ)+2)≠0:=by positivity
       have h2:y+((k:ℝ)+2)≠0:=by positivity
       have h3:y+((k:ℝ)+1)≠0:=by positivity
       field_simp [h1,h2,h3]
      _ <= (M*(y-x))/(((k:ℝ)+2)^3):=by
       have HC:0<(x+((k:ℝ)+2))*(y+((k:ℝ)+2)) *
        ((y+((k:ℝ)+2))*(y+((k:ℝ)+1))):=by positivity
       rw [Wh HC (by positivity)]
       have HD:(k:ℝ)+1<=y+((k:ℝ)+1):=by linarith
       have HE:(k:ℝ)+2<=x+((k:ℝ)+2):=by linarith
       have HF:(k:ℝ)+2<=y+((k:ℝ)+2):=by linarith
       have HG:((k:ℝ)+2)^3<=(x+((k:ℝ)+2))*(y+((k:ℝ)+2))*(y+((k:ℝ)+2)):=by
        have HH:((k:ℝ)+2)^2<=(x+((k:ℝ)+2))*(y+((k:ℝ)+2)):=by nlinarith
        have HI:((k:ℝ)+2)^2*((k:ℝ)+2) <=
         ((x+((k:ℝ)+2))*(y+((k:ℝ)+2)))*(y+((k:ℝ)+2)) :=
         W9 HH HF (by positivity) (by positivity)
        linarith
       have HJ:((k:ℝ)+2)^3*((k:ℝ)+1) <=
        (x+((k:ℝ)+2))*(y+((k:ℝ)+2))*((y+((k:ℝ)+2))*(y+((k:ℝ)+1))):=by
        have HK:=W9 HG HD (by positivity) (by positivity);linarith
       have HL:0<=M*(y-x):=Wa hM (Ws.mpr hxy);nlinarith
      _ = (M*(y-x))*((1:ℝ)/(((k:ℝ)+2)^3)):=by ring
    _ = (M*(y-x))*∑ k∈range N,(1:ℝ)/(((k:ℝ)+2)^3):=by rw [<- Qw]
    _ <= (M*(y-x))*∑' k:ℕ,(1:ℝ)/(((k:ℝ)+2)^3) :=
     Q0 (Hs.sum_le_tsum (range N) (fun _ _=>by positivity))
      (Wa hM (Ws.mpr hxy))
    _ <= (M*(y-x))*(53/216) :=
     Q0 VE (Wa hM (Ws.mpr hxy))
    _ = (53/216:ℝ)*M*(y-x):=by ring
  have HM:|((∑ k∈range N,w x k*(a x k-a y k)) +
   (∑ k∈range N,(s x (k+1)-s y (k+1))*(a y (k+1)-a y k))) -
   (s x N-s y N)*a y N| <=
   |∑ k∈range N,w x k*(a x k-a y k)| +
   |∑ k∈range N,(s x (k+1)-s y (k+1))*(a y (k+1)-a y k)| +
   |(s x N-s y N)*a y N| :=
   (W7 _ _).trans (W8 (KV _ _) Fk)
  have HD:(253/432:ℝ)+53/216<=5/6:=by norm_num
  have HL:0<=M*(y-x):=Wa hM (Ws.mpr hxy);nlinarith
 have HN:Tendsto (fun N:ℕ=>|(∑ k∈range N,w x k*a x k) -
  (∑ k∈range N,w y k*a y k)|) atTop (𝓝 |Ro g x-Ro g y|) :=
  continuous_abs.continuousAt.tendsto.comp Ha
 have HO:Tendsto (fun N:ℕ=>(5/6:ℝ)*M*(y-x)+|(s x N-s y N)*a y N|)
  atTop (𝓝 ((5/6:ℝ)*M*(y-x))):=by
  simpa using Kz.add (continuous_abs.continuousAt.tendsto.comp Hb)
 exact le_of_tendsto_of_tendsto HN HO (Fh Hj)
lemma Ub {g:ℝ->ℝ} {M:ℝ} (hM:0<=M)
 (hLip:∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|g u-g v| <= M*|u-v|) :
 ∀ k:ℕ,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,
  |Ro^[k] g x-Ro^[k] g y| <= (5/6:ℝ)^k*M*|x-y| := by
 intro k
 induction k with
 | zero=>simpa using hLip
 | succ k ih =>
  intro x hx y hy;rw [Fc];have h1:=JR (Wa (by positivity:(0:ℝ)<=(5/6:ℝ)^k) hM) ih x hx y hy;simpa [Fw,Fp,mul_left_comm,Fo] using h1
instance:IsProbabilityMeasure μG:=J4
def RG (x:ℝ):ℝ:=max 0 (min 1 x)
lemma Jl (x:ℝ):RG x∈Icc (0:ℝ) 1:=by
 dsimp [RG];exact ⟨WC _ _,max_le Wt (min_le_left _ _)⟩
lemma Jy {x:ℝ} (hx:x∈Icc (0:ℝ) 1):RG x=x:=by
 dsimp [RG];rw [min_eq_right hx.2,max_eq_right hx.1]
lemma Uo:Continuous RG :=
 K3.max (K3.min K4)
lemma XR {g:ℝ->ℝ} {M:ℝ} (hM:0<=M)
 (hLip:∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|g u-g v| <= M*|u-v|) :
 Measurable (g∘RG):=by
 have hc:Continuous (g∘RG):=by
  rw [KH];intro x o hε;have H0:=(KH.mp Uo) x (o/(M+1)) (by positivity);obtain ⟨q,hδ,hδ'⟩:=H0;refine ⟨q,hδ,fun y hy=>?_⟩;have h1:=hδ' y hy;rw [Zi] at h1 ⊢
  calc
   |g (RG y)-g (RG x)|
    <= M*|RG y-RG x| := hLip _ (Jl y) _ (Jl x)
   _ <= (M+1)*|RG y-RG x| := by nlinarith [KZ (RG y-RG x)]
   _ < (M+1)*(o/(M+1)):=FF h1 (by positivity)
   _ = o:=WA o (by positivity)
 exact hc.measurable
lemma JM {g:ℝ->ℝ} {M:ℝ} (hM:0<=M)
 (hLip:∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|g u-g v| <= M*|u-v|)
 {u:ℝ} (hu:u∈Icc (0:ℝ) 1):|g u| <= |g 0| + M:=by
 have h1:=hLip u hu 0 ⟨Fk,Wt⟩;rw [Fr,KT hu.1] at h1;have h2:|g u| - |g 0| <= |g u-g 0| := KY _ _;nlinarith [hu.2]
lemma XW:Measurable (fun x:ℝ=>(⌊x⌋:ℤ)):=by
 refine measurable_to_countable' fun n=>?_
 have:(fun x:ℝ=>(⌊x⌋:ℤ)) ⁻¹' {n}=Ico (n:ℝ) ((n:ℝ)+1):=by ext x;simp
 rw [this];exact ZV
lemma UM:Measurable RJ:=by
 have H0:RJ=fun x=>x⁻¹-((⌊x⁻¹⌋:ℤ):ℝ):=by ext x;rfl
 rw [H0]
 exact measurable_inv.sub ((ZM (f:=((↑):ℤ->ℝ))).comp
  (XW.comp measurable_inv))
lemma Xr (k:ℕ):Measurable (RJ^[k]) :=
 UM.iterate k
lemma Ue (r:ℕ):Measurable (fun o=>Ry o r):=by
 have H0:(fun o=>Ry o r)=fun o=>(⌊(RJ^[r] o)⁻¹⌋:ℤ).toNat:=by
  ext o;dsimp only [Ry]
  by_cases h:0<=(RJ^[r] o)⁻¹
  . have h1:=YB h
    rw [<- h1,Int.toNat_natCast]
  . push Not at h
    rw [Yf h.le];have H1:⌊(RJ^[r] o)⁻¹⌋<0:=Int.floor_lt.mpr (by simpa using h);omega
 rw [H0]
 exact (ZM (f:=Int.toNat)).comp
  (XW.comp (Xr r).inv)
lemma UB:∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)),Irrational x:=by
 have H0:volume (Set.range ((↑):ℚ->ℝ))=0:=(ZG _).measure_zero volume
 have H1:{x:ℝ | ¬ Irrational x}⊆Set.range ((↑):ℚ->ℝ):=fun x hx=>by
  simpa [Irrational,Set.mem_range] using hx
 have h0:volume.restrict (Ioo (0:ℝ) 1) {x:ℝ | ¬ Irrational x}=0:=by
  rw [KR ZU];exact KP (ZH.trans H1) H0
 exact ae_iff.mpr h0
lemma J7:∀ᵐ x ∂μG,Irrational x:=by
 rw [μG,ae_withDensity_iff (Xf.ennreal_ofReal)]
 have H0:volume {x:ℝ | ¬ Irrational x}=0:=by
  have h1:volume (Set.range ((↑):ℚ->ℝ))=0:=(ZG _).measure_zero volume;exact KP (fun x hx=>by simpa [Irrational,Set.mem_range] using hx) h1
 filter_upwards [ae_iff.mpr H0] with x hx _
 exact hx
lemma JS:∀ᵐ x ∂μG,x∈Ioo (0:ℝ) 1:=by
 rw [μG,ae_withDensity_iff (Xf.ennreal_ofReal)]
 filter_upwards with x hx
 by_contra hnot
 apply hx;simp [JU,hnot]
lemma Vi {g:ℝ->ℝ} {M:ℝ} (hM:0<=M)
 (hLip:∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|g u-g v| <= M*|u-v|) :
 AEStronglyMeasurable g μG:=by
 refine (XR hM hLip).aestronglyMeasurable.congr ?_
 filter_upwards [JS] with x hx
 exact congrArg g (Jy ⟨hx.1.le,hx.2.le⟩)
lemma Uu {g:ℝ->ℝ} {M:ℝ} (hM:0<=M)
 (hLip:∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|g u-g v| <= M*|u-v|) :
 Integrable g μG:=by
 refine ZS (Vi hM hLip) (|g 0| + M) ?_
 filter_upwards [JS] with x hx
 exact JM hM hLip ⟨hx.1.le,hx.2.le⟩
lemma Je:(1/2:ℝ)<=log 2:=by
 have h1:=Z1 (by norm_num:(0:ℝ)<1/2);rw [YW one_ne_zero (by norm_num),YV,zero_sub] at h1;linarith
lemma JA:log 2<=1:=by
 linarith [Z1 (by norm_num:(0:ℝ)<2)]
lemma Jv {s:Set ℝ} (hs:s⊆Ioo (0:ℝ) 1) :
 μG s<=ENNReal.ofReal ((log 2)⁻¹)*volume s:=by
 rw [μG,withDensity_apply' _ s]
 have H0:∀ᵐ x ∂(volume.restrict s),x∈Ioo (0:ℝ) 1 :=
  ae_mono (Measure.restrict_mono hs Fk) (Kx ZU)
 calc
  ∫⁻ x in s,ENNReal.ofReal (JU x)
   <= ∫⁻ _x in s,ENNReal.ofReal ((log 2)⁻¹):=by
    apply lintegral_mono_ae
    filter_upwards [H0] with x hx
    apply ENNReal.ofReal_le_ofReal;simp only [JU,hx,↓reduceIte];have H1:0 < log 2:=YO (by norm_num)
    have h1:0<1+x:=by linarith [hx.1]
    exact inv_le_inv₀ (by positivity) H1 |>.mpr (by nlinarith [hx.1])
  _ = ENNReal.ofReal ((log 2)⁻¹)*volume s:=by
   rw [setLIntegral_const]
def JD (x:ℝ):ℝ≥0:=⟨JU x,XU x⟩
lemma VX :
 μG=volume.withDensity (fun x=>(JD x:ℝ≥0∞)):=by
 unfold μG;congr 1;ext x;exact ENNReal.ofReal_eq_coe_nnreal (XU x)
lemma VB:Measurable JD :=
 Xf.subtype_mk
lemma UD {s:Set ℝ} (hs:MeasurableSet s) (hsub:s⊆Ioo (0:ℝ) 1) (f:ℝ->ℝ) :
 ∫ x in s,f x ∂μG=∫ x in s,((1+x)*log 2)⁻¹*f x:=by
 rw [VX,
  setIntegral_withDensity_eq_setIntegral_smul₀ VB.aemeasurable f hs]
 apply K9 hs;intro x hx;change JU x*f x=_;simp only [JU,hsub hx,↓reduceIte]
lemma UC {f:ℝ->ℝ} :
 Integrable f μG↔IntegrableOn (fun x=>((1+x)*log 2)⁻¹*f x) (Ioo (0:ℝ) 1) volume:=by
 rw [VX,integrable_withDensity_iff_integrable_smul₀ VB.aemeasurable]
 have H0:(fun x=>JD x • f x) =
  (Ioo (0:ℝ) 1).indicator (fun x=>((1+x)*log 2)⁻¹*f x):=by
  ext x;change JU x*f x=_;simp only [JU,Set.indicator]
  split_ifs <;> simp
 rw [H0,Kg ZU]
lemma VZ {f:ℝ->ℝ} :
 IntegrableOn f (Ico (0:ℝ) 1) volume↔IntegrableOn f (Ioo (0:ℝ) 1) volume :=
 ⟨fun h=>h.congr_set_ae Ioo_ae_eq_Ico,fun h=>h.congr_set_ae Ioo_ae_eq_Ico.symm⟩
lemma VM {f:ℝ->ℝ} :
 IntegrableOn f (Ioc (0:ℝ) 1) volume↔IntegrableOn f (Ioo (0:ℝ) 1) volume :=
 ⟨fun h=>h.congr_set_ae Kt,fun h=>h.congr_set_ae Kt.symm⟩
lemma V5 {f:ℝ->ℝ} :
 IntegrableOn f (Ico (0:ℝ) 1) volume↔Integrable f μG:=by
 rw [UC,VZ];have H0:0 < log 2:=YO (by norm_num);constructor
 . intro hf
   refine ZT (hf.norm.const_mul (log 2)⁻¹)
    ((show Measurable (fun x:ℝ=>((1+x)*log 2)⁻¹) by fun_prop).aestronglyMeasurable.mul
     hf.aestronglyMeasurable) ?_
   filter_upwards [Kx ZU] with x hx
   have H1:0<1+x:=by linarith [hx.1]
   rw [YF,W0,KU (by positivity)]
   have h1:((1+x)*log 2)⁻¹<=(log 2)⁻¹ :=
    inv_le_inv₀ (by positivity) H0 |>.mpr (by nlinarith [hx.1])
   exact Q1 h1 (KZ _)
 . intro hf
   have H2:IntegrableOn (fun x=>(log 2*(1+x))*(((1+x)*log 2)⁻¹*f x))
    (Ioo (0:ℝ) 1) volume:=by
    refine ZT (hf.norm.const_mul (2*log 2))
     ((show Measurable (fun x:ℝ=>log 2*(1+x)) by fun_prop).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) ?_
    filter_upwards [Kx ZU] with x hx
    have H1:0<1+x:=by linarith [hx.1]
    rw [YF,W0,KU (by positivity)];exact Q1 (by nlinarith [hx.2]) (KZ _)
   refine H2.congr_fun (fun x hx=>?_) ZU
   have h1:1+x≠0:=by linarith [hx.1]
   field_simp [H0.ne',h1]
lemma V0 {ι:Type*} [Countable ι]
 {μ:Measure ℝ} {s:ι->Set ℝ} {f:ℝ->ℝ}
 (hm:∀ i,MeasurableSet (s i))
 (hdisj:Pairwise fun i j=>Disjoint (s i) (s j))
 (hmeas:AEStronglyMeasurable f (μ.restrict (⋃ i,s i)))
 (hint:∀ i,IntegrableOn f (s i) μ)
 (hsum:Summable fun i=>∫ x in s i,‖f x‖ ∂μ) :
 IntegrableOn f (⋃ i,s i) μ:=by
 refine ⟨hmeas,?_⟩;rw [HasFiniteIntegral,lintegral_iUnion hm hdisj]
 have H0 (i:ι):∫⁻ x in s i,‖f x‖ₑ ∂μ=ENNReal.ofReal (∫ x in s i,‖f x‖ ∂μ) :=
  (ofReal_integral_norm_eq_lintegral_enorm (hint i)).symm
 simp_rw [H0];rw [<- ENNReal.ofReal_tsum_of_nonneg (fun i=>Ks fun _=>FH _) hsum];exact Zs
def Rq (k:ℕ):Set ℝ:=Ioo (1/((k:ℝ)+2)) (1/((k:ℝ)+1))
def Rj (k:ℕ) (u:ℝ):ℝ:=1/(u+((k:ℝ)+1))
lemma UK {k:ℕ} {u:ℝ} (hu:0<=u):Rj k u∈Icc (0:ℝ) 1:=by
 dsimp only [Rj];have hk:(0:ℝ)<=(k:ℝ):=Y5 k
 exact ⟨by positivity,div_le_one_of_le₀ (by linarith) (by positivity)⟩
lemma XV (k:ℕ):Rj k '' Ioo (0:ℝ) 1=Rq k:=by
 ext x;simp only [ZJ,ZI,Rj,Rq];constructor
 . rintro ⟨u,⟨hu0,hu1⟩,rfl⟩
   exact ⟨one_div_lt_one_div_of_lt (by positivity) (by linarith),
    one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
 . rintro ⟨h1,h2⟩
   have H0:0 < x:=lt_trans (by positivity) h1;refine ⟨x⁻¹-((k:ℝ)+1),⟨?_,?_⟩,?_⟩
   . have:((k:ℝ)+1) < x⁻¹:=by rw [lt_inv_comm₀ (by positivity) H0];simpa [FA] using h2
     linarith
   . have:x⁻¹<((k:ℝ)+2):=by rw [inv_lt_comm₀ H0 (by positivity)];simpa [FA] using h1
     linarith
   . rw [show x⁻¹-((k:ℝ)+1)+((k:ℝ)+1)=x⁻¹ by ring,FA,Fz]
lemma UV {k:ℕ} {u:ℝ} (hu:u∈Ioo (0:ℝ) 1) :
 RJ (Rj k u)=u:=by
 unfold RJ Rj
 rw [FA,Fz,show u+((k:ℝ)+1)=u+((k+1:ℤ):ℝ) by push_cast;ring,
  YA]
 exact YC.mpr ⟨hu.1.le,hu.2⟩
lemma Vp:Pairwise fun i j=>Disjoint (Rq i) (Rq j):=by
 intro i j hij;rw [ZF];intro x hi hj;rcases lt_or_gt_of_ne hij with hlt | hgt
 . have H0:(i:ℝ)+2<=(j:ℝ)+1:=by exact_mod_cast (show i+2<=j+1 by omega)
   have:1/((j:ℝ)+1)<=1/((i:ℝ)+2):=Wk (by positivity) H0
   linarith [hi.1,hj.2]
 . have H0:(j:ℝ)+2<=(i:ℝ)+1:=by exact_mod_cast (show j+2<=i+1 by omega)
   have:1/((i:ℝ)+1)<=1/((j:ℝ)+2):=Wk (by positivity) H0
   linarith [hi.2,hj.1]
lemma XL (k:ℕ):Rq k⊆Ioo (0:ℝ) 1:=fun x hx =>
 ⟨lt_trans (by positivity) hx.1,
  Fl hx.2 (div_le_one_of_le₀ (by linarith [(Y5 k:(0:ℝ)<=k)]) (by positivity))⟩
lemma V6 {x:ℝ} (hx:Irrational x) (h01:x∈Ioo (0:ℝ) 1) :
 ∃ k:ℕ,x∈Rq k:=by
 have hd:1<=Ry x 0:=Rc hx h01 0;refine ⟨Ry x 0-1,?_⟩;have H0:=Ur hx h01 0;change (Ry x 0:ℝ)+RJ x=x⁻¹ at H0;have hT:=Jp hx
 have hk:((Ry x 0-1:ℕ):ℝ)+1=(Ry x 0:ℝ):=by rw [Y6 hd];push_cast;ring
 have H1:((Ry x 0-1:ℕ):ℝ)+2=(Ry x 0:ℝ)+1:=by rw [Y6 hd];push_cast;ring
 rw [Rq,ZI,hk,H1];have H2:=h01.1
 exact ⟨by rw [FA,inv_lt_comm₀ (by positivity) H2];linarith [hT.2],
  by rw [FA,lt_inv_comm₀ H2 (by positivity)];linarith [hT.1]⟩
lemma VS (k:ℕ) (g h:ℝ->ℝ) :
 ∫ x in Rq k,g x*h (RJ x) ∂μG =
  ∫ u,(((1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2)))) *
   g (Rj k u))*h u ∂μG:=by
 rw [UD (by exact ZU:MeasurableSet (Rq k)) (XL k),
  Jq,<- XV k]
 have H0:∀ u∈Ioo (0:ℝ) 1,
  HasDerivWithinAt (Rj k) (-(1/(u+((k:ℝ)+1))^2)) (Ioo 0 1) u:=by
  intro u hu;have hk:(0:ℝ)<=(k:ℝ):=Y5 k
  have H1:u+((k:ℝ)+1)≠0:=by linarith [hu.1]
  have h1:HasDerivAt (fun t:ℝ=>t+((k:ℝ)+1)) 1 u:=by
   simpa using (hasDerivAt_id u).add_const ((k:ℝ)+1)
  have H2:=h1.inv H1
  have H3:(fun t:ℝ=>t+((k:ℝ)+1))⁻¹=Rj k:=by
   ext t;simp [Rj,FA]
  rw [H3] at H2
  have H4:-(1:ℝ)/(u+((k:ℝ)+1))^2=-(1/(u+((k:ℝ)+1))^2):=by ring
  exact (H4 ▸ H2).hasDerivWithinAt
 have H5:Set.InjOn (Rj k) (Ioo 0 1):=by
  intro u hu v hv huv;simp only [Rj,FA,inv_inj] at huv;linarith
 rw [Q7 ZU H0 H5];apply K9 ZU;intro u hu;have H6:=hu.1;have hk:(0:ℝ)<=(k:ℝ):=Y5 k;dsimp only
 rw [Wv,W3,KU (by positivity:0<1/(u+((k:ℝ)+1))^2),
  UV hu]
 dsimp only [Rj]
 have h1:u+((k:ℝ)+1)≠0:=by positivity
 have h2:u+((k:ℝ)+2)≠0:=by positivity
 have h3:1+u≠0:=by linarith
 have H7:log 2≠0:=(YO (by norm_num)).ne';rw [show 1+1/(u+((k:ℝ)+1))=(u+((k:ℝ)+2))/(u+((k:ℝ)+1)) by field_simp [h1];ring];field_simp [h1,h2,h3,H7]
lemma Vq {g h:ℝ->ℝ} {Bg Bh:ℝ}
 (hg_m:Measurable g) (hh_m:Measurable h)
 (hg:∀ u∈Icc (0:ℝ) 1,|g u| <= Bg) (hh:∀ u∈Icc (0:ℝ) 1,|h u| <= Bh) :
 ∫ x,g x*h (RJ x) ∂μG=∫ u,Ro g u*h u ∂μG:=by
 have H0:0<=Bg:=Fn (KZ _) (hg 0 ⟨Fk,Wt⟩);have H1:0<=Bh:=Fn (KZ _) (hh 0 ⟨Fk,Wt⟩)
 let L0 (N:ℕ) (x:ℝ):ℝ :=
  ∑ k∈range N,(Rq k).indicator (fun y=>g y*h (RJ y)) x
 let L1 (N:ℕ) (u:ℝ):ℝ :=
  (∑ k∈range N,((1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2)))) *
   g (Rj k u))*h u
 have H2 (N:ℕ):∫ x,L0 N x ∂μG=∫ u,L1 N u ∂μG:=by
  have H3 (k:ℕ):Integrable ((Rq k).indicator (fun y=>g y*h (RJ y))) μG:=by
   have hm:Measurable ((Rq k).indicator (fun y=>g y*h (RJ y))) :=
    (hg_m.mul (hh_m.comp UM)).indicator ZU
   refine ZS hm.aestronglyMeasurable (Bg*Bh) ?_
   filter_upwards [JS] with x hx
   rw [YF]
   by_cases hxk:x∈Rq k
   . rw [Zy hxk,W0]
     exact W9 (hg x ⟨hx.1.le,hx.2.le⟩) (hh _ ⟨Yx _,(Yy _).le⟩)
      (KZ _) H0
   . rw [Zz hxk,W5];positivity
  have H4 (k:ℕ):Integrable (fun u =>
   (((1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2))))*g (Rj k u))*h u) μG:=by
   have hm:Measurable (fun u =>
    (((1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2))))*g (Rj k u))*h u) :=
    ((show Measurable (fun u:ℝ=>(1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2)))) by fun_prop).mul
     (hg_m.comp (show Measurable (Rj k) by unfold Rj;fun_prop))).mul hh_m
   refine ZS hm.aestronglyMeasurable (Bg*Bh) ?_
   filter_upwards [JS] with u hu
   have hk:(0:ℝ)<=(k:ℝ):=Y5 k
   have H5:(1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2)))<=1:=by
    rw [div_le_one (by nlinarith [hu.1])];nlinarith [hu.1,hu.2]
   rw [YF,W0,W0,KT (X4 hu.1.le k)]
   calc
    (1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2)))*|g (Rj k u)| * |h u|
     <= 1*Bg*Bh:=W9 (W9 H5 (hg _ (UK hu.1.le)) (KZ _) Wt)
      (hh u ⟨hu.1.le,hu.2.le⟩) (KZ _) (by positivity)
    _ = Bg*Bh:=by ring
  dsimp only [L0,L1];simp_rw [Qx];rw [Ke _ (fun k _=>H3 k),Ke _ (fun k _=>H4 k)];apply Qf rfl;intro k _;rw [Kd (by exact ZU:MeasurableSet (Rq k))];exact VS k g h
 have H6:Tendsto (fun N=>∫ x,L0 N x ∂μG) atTop (𝓝 (∫ x,g x*h (RJ x) ∂μG)):=by
  apply tendsto_integral_of_dominated_convergence (fun _=>Bg*Bh)
  . intro N
    exact (Qz _ fun k _ =>
     (hg_m.mul (hh_m.comp UM)).indicator ZU).aestronglyMeasurable
  . exact Ki _
  . intro N
    filter_upwards [JS] with x hx
    rw [YF]
    by_cases hex:∃ k∈range N,x∈Rq k
    . obtain ⟨k₀,hk₀,hxk₀⟩:=hex
      have H7:L0 N x=g x*h (RJ x):=by
       dsimp only [L0];rw [QF k₀]
       . exact Zy hxk₀ _
       . intro k _ hne;exact Zz (Set.disjoint_right.mp (Vp hne) hxk₀) _
       . intro hnot;exact absurd hk₀ hnot
      rw [H7,W0]
      exact W9 (hg x ⟨hx.1.le,hx.2.le⟩) (hh _ ⟨Yx _,(Yy _).le⟩)
       (KZ _) H0
    . push Not at hex
      have H7:L0 N x=0:=QG fun k hk=>Zz (hex k hk) _;rw [H7,W5];positivity
  . filter_upwards [J7,JS] with x hirr hx
    obtain ⟨k₀,hxk₀⟩:=V6 hirr hx;apply Kz.congr'
    filter_upwards [Kv k₀] with N hN
    dsimp only [L0];symm;rw [QF k₀]
    . exact Zy hxk₀ _
    . intro k _ hne;exact Zz (Set.disjoint_right.mp (Vp hne) hxk₀) _
    . intro hnot;exact absurd (QT.mpr hN) hnot
 have H8:Tendsto (fun N=>∫ u,L1 N u ∂μG) atTop (𝓝 (∫ u,Ro g u*h u ∂μG)):=by
  apply tendsto_integral_of_dominated_convergence (fun _=>Bg*Bh)
  . intro N
    have H9 (k:ℕ):Measurable (fun u:ℝ =>
     ((1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2))))*g (Rj k u)) :=
     (show Measurable (fun u:ℝ=>(1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2)))) by fun_prop).mul
      (hg_m.comp (show Measurable (Rj k) by unfold Rj;fun_prop))
    exact ((Qz _ fun k _=>H9 k).mul hh_m).aestronglyMeasurable
  . exact Ki _
  . intro N
    filter_upwards [JS] with u hu
    rw [YF,W0]
    have Ha:|∑ k∈range N,((1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2)))) *
     g (Rj k u)| <= Bg:=by
     calc
      _ <= ∑ k∈range N,|((1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2)))) *
       g (Rj k u)| := Q9 _ _
      _ <= ∑ k∈range N,Bg*((1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2)))):=by
       apply Qa;intro k _;rw [W0,KT (X4 hu.1.le k),Fo];exact Q1 (hg _ (UK hu.1.le)) (X4 hu.1.le k)
      _ = Bg*∑ k∈range N,(1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2))):=by
       rw [<- Qw]
      _ <= Bg*∑' k:ℕ,(1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2))) :=
       Q0 ((XA hu.1.le).summable.sum_le_tsum _
        (fun k _=>X4 hu.1.le k)) H0
      _ = Bg:=by rw [(XA hu.1.le).tsum_eq,Fj]
    exact W9 Ha (hh u ⟨hu.1.le,hu.2.le⟩) (KZ _) H0
  . filter_upwards [JS] with u hu
    exact (Uf hg ⟨hu.1.le,hu.2.le⟩).hasSum.tendsto_sum_nat.mul_const (h u)
 exact KF (H6.congr H2) H8
theorem X1:MeasurePreserving RJ μG μG:=by
 refine ⟨UM,?_⟩;ext s hs;rw [Measure.map_apply UM hs];rw [<- ENNReal.toReal_eq_toReal_iff' (KM _ _) (KM _ _)]
 have h1:=Vq (g:=fun _=>(1:ℝ)) (h:=s.indicator (fun _=>(1:ℝ)))
  (Bg:=1) (Bh:=1) ZZ (ZZ.indicator hs)
  (fun _ _=>by simp) (fun u _=>by by_cases h:u∈s <;> simp [h])
 have H0:∀ u∈Ioo (0:ℝ) 1,Ro (fun _=>(1:ℝ)) u=1:=fun u hu=>by
  simpa [Ro] using (XA hu.1.le).tsum_eq
 have H1:∫ x,(1:ℝ)*s.indicator (fun _=>(1:ℝ)) (RJ x) ∂μG=(μG (RJ ⁻¹' s)).toReal:=by
  have H2:(fun x=>(1:ℝ)*s.indicator (fun _=>(1:ℝ)) (RJ x)) =
   (RJ ⁻¹' s).indicator (fun _=>(1:ℝ)):=by
   ext x;by_cases hx:RJ x∈s <;> simp [Set.indicator,hx]
  rw [H2,Kd (hs.preimage UM),K5,Wv,Fj];rfl
 have H3:∫ u,Ro (fun _=>(1:ℝ)) u*s.indicator (fun _=>(1:ℝ)) u ∂μG=(μG s).toReal:=by
  have H4:∫ u,Ro (fun _=>(1:ℝ)) u*s.indicator (fun _=>(1:ℝ)) u ∂μG =
   ∫ u,s.indicator (fun _=>(1:ℝ)) u ∂μG:=by
   apply Kl;filter_upwards [JS] with u hu;rw [H0 u hu,Fi]
  rw [H4,Kd hs,K5,Wv,Fj];rfl
 linarith
lemma Vb (k:ℕ):MeasurePreserving (RJ^[k]) μG μG :=
 X1.iterate k
lemma XS {f:ℝ->ℝ} (hf:AEStronglyMeasurable f μG) (k:ℕ) :
 ∫ x,f (RJ^[k] x) ∂μG=∫ x,f x ∂μG:=by
 have H0:=Vb k
 have:=integral_map H0.measurable.aemeasurable (by rw [H0.map_eq];exact hf)
 rw [H0.map_eq] at this;exact this.symm
lemma J9 (M:ℕ) (y:ℝ):|max (-(M:ℝ)) (min (M:ℝ) y)| <= |y| := by
 have hM:(0:ℝ)<=(M:ℝ):=Y5 M;rcases FZ y (-(M:ℝ)) with h1 | h1
 . rw [min_eq_right (by linarith),max_eq_left h1,W3,KT hM,abs_of_nonpos (by linarith)]
   linarith
 . rcases FZ y (M:ℝ) with h2 | h2
   . rw [min_eq_right h2,max_eq_right h1]
   . rw [min_eq_left h2,max_eq_right (by linarith),KT hM,KT (by linarith)]
     exact h2
lemma U3 {g h:ℝ->ℝ} {Bg:ℝ}
 (hg_m:Measurable g) (hg:∀ u∈Icc (0:ℝ) 1,|g u| <= Bg)
 (hh:Integrable h μG) :
 ∫ x,g x*h (RJ x) ∂μG=∫ u,Ro g u*h u ∂μG:=by
 have H0:0<=Bg:=Fn (KZ _) (hg 0 ⟨Fk,Wt⟩)
 let h':ℝ->ℝ:=hh.aestronglyMeasurable.mk h
 have H1:Measurable h':=hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable;have H2:h =ᵐ[μG] h':=hh.aestronglyMeasurable.ae_eq_mk
 have H3:(fun x=>h (RJ x)) =ᵐ[μG] (fun x=>h' (RJ x)) :=
  X1.quasiMeasurePreserving.ae_eq_comp H2
 have H4 (M:ℕ):∫ x,g x*max (-(M:ℝ)) (min (M:ℝ) (h' (RJ x))) ∂μG =
  ∫ u,Ro g u*max (-(M:ℝ)) (min (M:ℝ) (h' u)) ∂μG:=by
  refine Vq (Bh:=(M:ℝ)) hg_m
   (ZZ.max (ZZ.min H1)) hg (fun u _=>?_)
  rw [W6];exact ⟨WC _ _,max_le (by linarith [Y5 (α:=ℝ) M]) (min_le_left _ _)⟩
 have H5:Tendsto (fun M:ℕ=>∫ x,g x*max (-(M:ℝ)) (min (M:ℝ) (h' (RJ x))) ∂μG)
  atTop (𝓝 (∫ x,g x*h' (RJ x) ∂μG)):=by
  apply tendsto_integral_of_dominated_convergence (fun x=>Bg*|h' (RJ x)|)
  . intro M
    exact (hg_m.mul ((ZZ.max (ZZ.min H1)).comp UM)).aestronglyMeasurable
  . exact (X1.integrable_comp_of_integrable (hh.congr H2).norm).const_mul Bg
  . intro M
    filter_upwards [JS] with x hx
    rw [YF,W0];exact W9 (hg x ⟨hx.1.le,hx.2.le⟩) (J9 M _) (KZ _) H0
  . filter_upwards with x
    apply Kz.congr'
    filter_upwards [Ku (⌈|h' (RJ x)|⌉₊)] with M hM
    have H6:|h' (RJ x)| <= (M:ℝ):=(Yk _).trans (by exact_mod_cast hM);rw [min_eq_right (Fn (FW _) H6),max_eq_right (by linarith [neg_abs_le (h' (RJ x))])]
 have H7:Tendsto (fun M:ℕ=>∫ u,Ro g u*max (-(M:ℝ)) (min (M:ℝ) (h' u)) ∂μG)
  atTop (𝓝 (∫ u,Ro g u*h' u ∂μG)):=by
  have H8:AEStronglyMeasurable (Ro g) μG:=by
   have H9 (k:ℕ):Measurable (fun u:ℝ =>
    ((1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2))))*g (Rj k u)) :=
    (show Measurable (fun u:ℝ=>(1+u)/((u+((k:ℝ)+1))*(u+((k:ℝ)+2)))) by fun_prop).mul
     (hg_m.comp (show Measurable (Rj k) by unfold Rj;fun_prop))
   exact aestronglyMeasurable_of_tendsto_ae atTop (fun N=>(Qz _ fun k _=>H9 k).aestronglyMeasurable)
    (by filter_upwards [JS] with u hu
        exact (Uf hg ⟨hu.1.le,hu.2.le⟩).hasSum.tendsto_sum_nat)
  apply tendsto_integral_of_dominated_convergence (fun u=>Bg*|h' u|)
  . intro M;exact H8.mul (ZZ.max (ZZ.min H1)).aestronglyMeasurable
  . exact (hh.congr H2).norm.const_mul Bg
  . intro M
    filter_upwards [JS] with u hu
    rw [YF,W0];exact W9 (Jk hg ⟨hu.1.le,hu.2.le⟩) (J9 M _) (KZ _) H0
  . filter_upwards with u
    apply Kz.congr'
    filter_upwards [Ku (⌈|h' u|⌉₊)] with M hM
    have H6:|h' u| <= (M:ℝ):=(Yk _).trans (by exact_mod_cast hM);rw [min_eq_right (Fn (FW _) H6),max_eq_right (by linarith [neg_abs_le (h' u)])]
 have Ha:=KF (H5.congr H4) H7
 calc
  ∫ x,g x*h (RJ x) ∂μG
   = ∫ x,g x*h' (RJ x) ∂μG:=Kl (H3.mono fun x hx=>by dsimp only at hx ⊢;rw [hx])
  _ = ∫ u,Ro g u*h' u ∂μG:=Ha
  _ = ∫ u,Ro g u*h u ∂μG:=Kl (H2.mono fun u hu=>by dsimp only;rw [hu])
lemma Vk {g:ℝ->ℝ} {M:ℝ} (hM:0<=M)
 (hLip:∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|g u-g v| <= M*|u-v|)
 (k:ℕ) {x:ℝ} (hx:x∈Icc (0:ℝ) 1) :
 |Ro^[k] g x-∫ y,g y ∂μG| <= (5/6:ℝ)^k*M:=by
 have H0:=Ub hM hLip k
 have H1:∀ j:ℕ,∫ y,Ro^[j] g y ∂μG=∫ y,g y ∂μG:=by
  intro j
  induction j with
  | zero=>rfl
  | succ j ih =>
   rw [Fc];have H2:=Ub hM hLip j;have H3:0<=(5/6:ℝ)^j*M:=Wa (by positivity) hM
   let gj:ℝ->ℝ:=(Ro^[j] g)∘RG
   have H4:∀ u∈Icc (0:ℝ) 1,|gj u| <= |Ro^[j] g 0| + (5/6:ℝ)^j*M:=fun u hu=>by
    dsimp only [gj];rw [Function.comp_apply,Jy hu];exact JM H3 H2 hu
   have H5:=U3 (h:=fun _=>(1:ℝ)) (XR H3 H2) H4 (Ki 1)
   have h1:∫ y,Ro (Ro^[j] g) y ∂μG=∫ y,Ro gj y*1 ∂μG:=by
    apply Kl;filter_upwards [JS] with u hu;rw [Fj];dsimp only [Ro];apply tsum_congr;intro n;have H6:1/(u+((n:ℝ)+1))∈Icc (0:ℝ) 1:=UK hu.1.le;dsimp only [gj,Function.comp_apply];rw [Jy H6]
   have h2:∫ y,gj y*1 ∂μG=∫ y,Ro^[j] g y ∂μG:=by
    apply Kl;filter_upwards [JS] with u hu;dsimp only [gj];rw [Function.comp_apply,Jy ⟨hu.1.le,hu.2.le⟩,Fj]
   rw [h1,<- H5,h2,ih]
 rw [<- H1 k]
 have H7:Integrable (Ro^[k] g) μG :=
  Uu (Wa (by positivity) hM) H0
 have H8:Ro^[k] g x-∫ y,Ro^[k] g y ∂μG =
  ∫ y,(Ro^[k] g x-Ro^[k] g y) ∂μG:=by
  rw [Kn (Ki _) H7,Kk,KS,Wx]
 rw [H8]
 calc
  |∫ y,(Ro^[k] g x-Ro^[k] g y) ∂μG|
   <= ∫ y,|Ro^[k] g x-Ro^[k] g y| ∂μG:=Q4
  _ <= ∫ _y,(5/6:ℝ)^k*M ∂μG:=by
   apply Kr ((Ki _).sub H7).abs (Ki _)
   filter_upwards [JS] with y hy
   have H9:|x-y| <= 1:=by rw [W6];constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
   exact (H0 x hx y ⟨hy.1.le,hy.2.le⟩).trans
    ((Q0 H9 (Wa (by positivity) hM)).trans_eq (Fj _))
  _ = (5/6:ℝ)^k*M:=by rw [Kk,KS,Wx]
lemma Vd {h:ℝ->ℝ} (hh:Integrable h μG) (k:ℕ) :
 ∀ {g:ℝ->ℝ} {M:ℝ},0<=M ->
  (∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|g u-g v| <= M*|u-v|) ->
  ∫ x,g x*h (RJ^[k] x) ∂μG=∫ u,Ro^[k] g u*h u ∂μG:=by
 induction k with
 | zero=>intros;simp
 | succ k ih =>
  intro g M hM hLip
  have H0:(fun x=>g x*h (RJ^[k+1] x))=(fun x=>g x*(h∘RJ^[k]) (RJ x)):=by
   ext x;simp [Fd]
  rw [H0]
  have H1:Integrable (h∘RJ^[k]) μG :=
   (Vb k).integrable_comp_of_integrable hh
  let g0:ℝ->ℝ:=g∘RG
  have H2:∀ u∈Icc (0:ℝ) 1,|g0 u| <= |g 0| + M:=fun u hu=>by
   dsimp only [g0];rw [Function.comp_apply,Jy hu];exact JM hM hLip hu
  have H3:∫ x,g x*(h∘RJ^[k]) (RJ x) ∂μG =
   ∫ x,g0 x*(h∘RJ^[k]) (RJ x) ∂μG:=by
   apply Kl;filter_upwards [JS] with x hx;dsimp only [g0,Function.comp_apply];rw [Jy ⟨hx.1.le,hx.2.le⟩]
  have H4:∫ u,Ro g0 u*(h∘RJ^[k]) u ∂μG =
   ∫ u,Ro g u*h (RJ^[k] u) ∂μG:=by
   apply Kl;filter_upwards [JS] with u hu;congr 1;dsimp only [Ro];apply tsum_congr;intro n;have H5:1/(u+((n:ℝ)+1))∈Icc (0:ℝ) 1:=UK hu.1.le;dsimp only [g0,Function.comp_apply];rw [Jy H5]
  rw [H3,U3 (XR hM hLip) H2 H1,H4,Fd];exact ih (Wa (by norm_num) hM) (JR hM hLip)
def RI (w:List ℕ):Set ℝ:=(RE w).mobius '' Ioo (0:ℝ) 1
lemma Uk {w:List ℕ} (hw:Ri w) {u v:ℝ} (hu:0<=u) (hv:0<=v) :
 (RE w).mobius u-(RE w).mobius v =
  ((-1:ℝ)^w.length*(u-v)) /
   ((((RE w).c:ℝ)*u+((RE w).d:ℝ)) *
    (((RE w).c:ℝ)*v+((RE w).d:ℝ))):=by
 have hq:(0:ℝ)<((RE w).d:ℝ):=by exact_mod_cast UX hw
 have H0:((RE w).c:ℝ)*u+((RE w).d:ℝ)≠0:=by positivity
 have H1:((RE w).c:ℝ)*v+((RE w).d:ℝ)≠0:=by positivity
 have H2:((RE w).a:ℝ)*((RE w).d:ℝ) -
  ((RE w).b:ℝ)*((RE w).c:ℝ)=(-1:ℝ)^w.length:=by
  exact_mod_cast Rb w
 dsimp only [Mat2N.mobius];field_simp [H0,H1];nlinarith
lemma Xq {w:List ℕ} (hw:Ri w) {u:ℝ} (hu:u∈Ioo (0:ℝ) 1) :
 (RE w).mobius u∈Ioo (0:ℝ) 1:=by
 induction w generalizing u with
 | nil=>simpa [RE,Mat2N.one,Mat2N.mobius] using hu
 | cons a w ih =>
  have ha:1<=a:=hw a (by simp);have H0:Ri w:=fun b hb=>hw b (by simp [hb]);have H1:=ih H0 hu
  have H2:(0:ℝ)<((RE w).d:ℝ):=by exact_mod_cast UX H0
  have H3:((RE w).c:ℝ)*u+((RE w).d:ℝ)≠0:=by have:=hu.1;positivity
  rw [RE,Mat2N.mobius_mul _ _ _ H3,Mat2N.mobius_step]
  have H4:(1:ℝ)<=(a:ℝ):=by exact_mod_cast ha
  have H5:0<(a:ℝ)+(RE w).mobius u:=by linarith [H1.1]
  exact ⟨by positivity,(div_lt_one H5).mpr (by linarith [H1.1])⟩
lemma UJ {w:List ℕ} (hw:Ri w):RI w⊆Ioo (0:ℝ) 1:=by
 rintro _ ⟨u,hu,rfl⟩;exact Xq hw hu
lemma XO {w:List ℕ} (hw:Ri w) :
 Set.InjOn (RE w).mobius (Ioo (0:ℝ) 1):=by
 intro u hu v hv huv;have H0:=Uk hw hu.1.le hv.1.le;rw [huv,FU] at H0
 have hq:(0:ℝ)<((RE w).d:ℝ):=by exact_mod_cast UX hw
 have H1:0<((RE w).c:ℝ)*u+((RE w).d:ℝ):=by have:=hu.1;positivity
 have H2:0<((RE w).c:ℝ)*v+((RE w).d:ℝ):=by have:=hv.1;positivity
 have H3:(-1:ℝ)^w.length*(u-v)=0 :=
  (div_eq_zero_iff.mp H0.symm).resolve_right (FC H1 H2).ne'
 have:u-v=0:=(mul_eq_zero.mp H3).resolve_left (pow_ne_zero _ (by norm_num))
 linarith
lemma JF {w:List ℕ} (hw:Ri w) :
 RI w=Ioo (min ((RE w).mobius 0) ((RE w).mobius 1))
  (max ((RE w).mobius 0) ((RE w).mobius 1)):=by
 have hq:(0:ℝ)<((RE w).d:ℝ):=by exact_mod_cast UX hw
 have H0:ContinuousOn (RE w).mobius (Icc (0:ℝ) 1):=by
  intro u hu
  have H1:((RE w).c:ℝ)*u+((RE w).d:ℝ)≠0:=by have:=hu.1;positivity
  exact (((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
   ((continuousAt_const.mul continuousAt_id).add continuousAt_const) H1).continuousWithinAt
 rcases Nat.even_or_odd w.length with ⟨k,hk⟩ | ⟨k,hk⟩
 . have H2:(-1:ℝ)^w.length=1:=by rw [hk,<- two_mul,FQ];norm_num
   have H3:StrictMonoOn (RE w).mobius (Icc 0 1):=by
    intro u hu v hv huv;have h1:=Uk hw hv.1 hu.1;rw [H2,Fi] at h1
    have H4:0<((RE w).c:ℝ)*v+((RE w).d:ℝ):=by have:=hv.1;positivity
    have H5:0<((RE w).c:ℝ)*u+((RE w).d:ℝ):=by have:=hu.1;positivity
    linarith [FD (sub_pos.mpr huv) (FC H4 H5)]
   have H6:=H3 ⟨Fk,Wt⟩ ⟨Wt,Fk⟩ Wu;rw [min_eq_left H6.le,max_eq_right H6.le];ext y;constructor
   . rintro ⟨u,hu,rfl⟩
     exact ⟨H3 ⟨Fk,Wt⟩ ⟨hu.1.le,hu.2.le⟩ hu.1,
      H3 ⟨hu.1.le,hu.2.le⟩ ⟨Wt,Fk⟩ hu.2⟩
   . intro hy
     obtain ⟨u,hu,rfl⟩:=intermediate_value_Icc Wt H0 ⟨hy.1.le,hy.2.le⟩
     exact ⟨u,⟨Fm hu.1 fun h=>by rw [<- h] at hy;exact lt_irrefl _ hy.1,
      Fm hu.2 fun h=>by rw [h] at hy;exact lt_irrefl _ hy.2⟩,rfl⟩
 . have H2:(-1:ℝ)^w.length=-1:=by rw [hk,Fw,FQ];norm_num
   have H7:StrictAntiOn (RE w).mobius (Icc 0 1):=by
    intro u hu v hv huv;have h1:=Uk hw hu.1 hv.1;rw [H2,neg_one_mul] at h1
    have H4:0<((RE w).c:ℝ)*u+((RE w).d:ℝ):=by have:=hu.1;positivity
    have H5:0<((RE w).c:ℝ)*v+((RE w).d:ℝ):=by have:=hv.1;positivity
    linarith [FD (show 0 < -(u-v) by linarith) (FC H4 H5)]
   have H8:=H7 ⟨Fk,Wt⟩ ⟨Wt,Fk⟩ Wu;rw [min_eq_right H8.le,max_eq_left H8.le];ext y;constructor
   . rintro ⟨u,hu,rfl⟩
     exact ⟨H7 ⟨hu.1.le,hu.2.le⟩ ⟨Wt,Fk⟩ hu.2,
      H7 ⟨Fk,Wt⟩ ⟨hu.1.le,hu.2.le⟩ hu.1⟩
   . intro hy
     obtain ⟨u,hu,rfl⟩:=intermediate_value_Icc' Wt H0 ⟨hy.1.le,hy.2.le⟩
     exact ⟨u,⟨Fm hu.1 fun h=>by rw [<- h] at hy;exact lt_irrefl _ hy.2,
      Fm hu.2 fun h=>by rw [h] at hy;exact lt_irrefl _ hy.1⟩,rfl⟩
lemma XK {w:List ℕ} (hw:Ri w):MeasurableSet (RI w):=by
 rw [JF hw];exact ZU
lemma V7 {w:List ℕ} (hw:Ri w) {u:ℝ} (hu:u∈Ioo (0:ℝ) 1) :
 RJ^[w.length] ((RE w).mobius u)=u ∧
  Rt ((RE w).mobius u) w.length=w:=by
 induction w generalizing u with
 | nil=>simp [RE,Mat2N.one,Mat2N.mobius,Rt]
 | cons a w ih =>
  have ha:1<=a:=hw a (by simp);have H0:Ri w:=fun b hb=>hw b (by simp [hb]);have H1:=Xq H0 hu
  have H2:(0:ℝ)<((RE w).d:ℝ):=by exact_mod_cast UX H0
  have H3:((RE w).c:ℝ)*u+((RE w).d:ℝ)≠0:=by have:=hu.1;positivity
  have H4:(RE (a :: w)).mobius u=1/((a:ℝ)+(RE w).mobius u):=by
   rw [RE,Mat2N.mobius_mul _ _ _ H3,Mat2N.mobius_step]
  have H5:((RE (a :: w)).mobius u)⁻¹=(a:ℝ)+(RE w).mobius u:=by
   rw [H4,FA,Fz]
  have H6:RJ ((RE (a :: w)).mobius u)=(RE w).mobius u:=by
   unfold RJ
   rw [H5,show (a:ℝ)+(RE w).mobius u=(RE w).mobius u+((a:ℤ):ℝ) by push_cast;ring,
    YA]
   exact YC.mpr ⟨H1.1.le,H1.2⟩
  have H7:Ry ((RE (a :: w)).mobius u) 0=a:=by
   unfold Ry;simp only [Fe,id_eq,H5];rw [Ye (by linarith [H1.1,(Y5 a:(0:ℝ)<=a)])]
   exact ⟨by linarith [H1.1],by linarith [H1.2]⟩
  have ⟨hT',hP'⟩:=ih H0 hu
  exact ⟨by rw [WY,Fd,H6];exact hT',
   by rw [WY,JN,H7,H6,hP']⟩
lemma Xb {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1)
 {w:List ℕ} (hw:Ri w) :
 o∈RI w↔Rt o w.length=w:=by
 constructor
 . rintro ⟨u,hu,rfl⟩;exact (V7 hw hu).2
 . intro hp
   refine ⟨RJ^[w.length] o,XZ hα h01 w.length,?_⟩;have H0:=UI hα h01 w.length;rwa [hp] at H0
lemma Jj {w₁ w₂:List ℕ} (h₁:Ri w₁) (h₂:Ri w₂)
 (hlen:w₁.length=w₂.length) (hne:w₁≠w₂) :
 Disjoint (RI w₁) (RI w₂):=by
 rw [ZF]
 rintro x ⟨u₁,hu₁,rfl⟩ ⟨u₂,hu₂,hx⟩
 have H0:=(V7 h₁ hu₁).2;have H1:=(V7 h₂ hu₂).2;rw [hx,<- hlen] at H1;exact hne (H0.symm.trans H1)
lemma X7 {w:List ℕ} (hw:Ri w) {u:ℝ} (hu:u∈Ioo (0:ℝ) 1) :
 HasDerivWithinAt (RE w).mobius
  ((-1:ℝ)^w.length/(((RE w).c:ℝ)*u+((RE w).d:ℝ))^2)
  (Ioo 0 1) u:=by
 have hq:(0:ℝ)<((RE w).d:ℝ):=by exact_mod_cast UX hw
 have H0:((RE w).c:ℝ)*u+((RE w).d:ℝ)≠0:=by have:=hu.1;positivity
 have H1:HasDerivAt (fun t:ℝ=>((RE w).a:ℝ)*t+((RE w).b:ℝ))
  ((RE w).a:ℝ) u:=by
  simpa using ((hasDerivAt_id u).const_mul ((RE w).a:ℝ)).add_const ((RE w).b:ℝ)
 have hd:HasDerivAt (fun t:ℝ=>((RE w).c:ℝ)*t+((RE w).d:ℝ))
  ((RE w).c:ℝ) u:=by
  simpa using ((hasDerivAt_id u).const_mul ((RE w).c:ℝ)).add_const ((RE w).d:ℝ)
 have H2:=H1.div hd H0
 have H3:((RE w).a:ℝ)*((RE w).d:ℝ) -
  ((RE w).b:ℝ)*((RE w).c:ℝ)=(-1:ℝ)^w.length:=by
  exact_mod_cast Rb w
 have H4:(((RE w).a:ℝ)*(((RE w).c:ℝ)*u+((RE w).d:ℝ)) -
  (((RE w).a:ℝ)*u+((RE w).b:ℝ))*((RE w).c:ℝ)) /
  (((RE w).c:ℝ)*u+((RE w).d:ℝ))^2 =
  (-1:ℝ)^w.length/(((RE w).c:ℝ)*u+((RE w).d:ℝ))^2:=by
  congr 1;linarith
 exact (H4 ▸ H2).hasDerivWithinAt
lemma VL {w:List ℕ} (hw:Ri w) (F:ℝ->ℝ) :
 ∫ x in RI w,F x =
  ∫ u in Ioo (0:ℝ) 1,
   (1/(((RE w).c:ℝ)*u+((RE w).d:ℝ))^2) *
    F ((RE w).mobius u):=by
 rw [RI,Q7 ZU
  (fun u hu=>X7 hw hu) (XO hw)]
 apply K9 ZU;intro u hu
 have hq:(0:ℝ)<((RE w).d:ℝ):=by exact_mod_cast UX hw
 have H0:0<(((RE w).c:ℝ)*u+((RE w).d:ℝ))^2:=by have:=hu.1;positivity
 dsimp only;rw [Wv,W1,W2,W3,W4,Fy,KU H0]
lemma XP {w:List ℕ} (hw:Ri w) :
 (volume (RI w)).toReal =
  1/(((RE w).d:ℝ)*(((RE w).c:ℝ)+((RE w).d:ℝ))):=by
 rw [JF hw,YG]
 have hq:(0:ℝ)<((RE w).d:ℝ):=by exact_mod_cast UX hw
 have H0:max ((RE w).mobius 0) ((RE w).mobius 1) -
  min ((RE w).mobius 0) ((RE w).mobius 1) =
  |(RE w).mobius 1-(RE w).mobius 0| := by
  rcases FZ ((RE w).mobius 0) ((RE w).mobius 1) with h | h
  . rw [max_eq_right h,min_eq_left h,KT (Ws.mpr h)]
  . rw [max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
 rw [H0,Uk hw Wt Fk];simp only [Fr,Fj,Fu,Ft]
 have H1:0<(((RE w).c:ℝ)+((RE w).d:ℝ))*((RE w).d:ℝ):=by positivity
 rw [W1,W2,W3,W4,Fy,KU H1,Zt (by positivity)];ring
lemma JP {β γ:ℝ} (hβ:β∈Icc (0:ℝ) 1) (hγ:γ∈Icc (0:ℝ) 1) :
 (∀ u∈Icc (0:ℝ) 1,(1/2:ℝ)<=(1+u)/((1+β*u)*(1+γ*u)) ∧
  (1+u)/((1+β*u)*(1+γ*u))<=2) ∧
 (∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,
  |(1+u)/((1+β*u)*(1+γ*u))-(1+v)/((1+β*v)*(1+γ*v))| <=
   4*|u-v|):=by
 have hβ0:=hβ.1;have hβ1:=hβ.2;have hγ0:=hγ.1;have hγ1:=hγ.2;constructor
 . intro u hu;have H0:=hu.1;have H1:=hu.2
   have H2:1<=1+β*u:=by nlinarith
   have H3:1<=1+γ*u:=by nlinarith
   have H4:1+β*u<=1+u:=by nlinarith
   have H5:1+γ*u<=2:=by nlinarith
   exact ⟨by rw [Wh (by norm_num) (by positivity)];nlinarith,
    by rw [Wc (by positivity)];nlinarith⟩
 . intro u hu v hv;have H0:=hu.1;have H1:=hu.2;have H6:=hv.1;have H7:=hv.2
   have H2:1<=1+β*u:=by nlinarith
   have H3:1<=1+γ*u:=by nlinarith
   have H8:1<=1+β*v:=by nlinarith
   have H9:1<=1+γ*v:=by nlinarith
   have Ha:(1+u)/((1+β*u)*(1+γ*u))-(1+v)/((1+β*v)*(1+γ*v)) =
    ((u-v)*(1-β-γ-β*γ*(u+v+u*v))) /
     (((1+β*u)*(1+γ*u))*((1+β*v)*(1+γ*v))):=by
    have h1:(1+β*u)*(1+γ*u)≠0:=by positivity
    have h2:(1+β*v)*(1+γ*v)≠0:=by positivity
    field_simp [h1,h2];ring
   rw [Ha,W1,W0,KU (by positivity:0<((1+β*u)*(1+γ*u))*((1+β*v)*(1+γ*v)))]
   have Hb:|1-β-γ-β*γ*(u+v+u*v)| <= 4:=by
    rw [W6];have Hc:0<=β*γ:=Wa hβ0 hγ0
    have Hd:β*γ<=1:=by nlinarith
    have He:0<=u+v+u*v:=by nlinarith
    have Hf:u+v+u*v<=3:=by nlinarith
    constructor <;> nlinarith
   have Hg:1<=((1+β*u)*(1+γ*u))*((1+β*v)*(1+γ*v)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le H2 H3) (one_le_mul_of_one_le_of_one_le H8 H9)
   calc
    _ <= |u-v| * |1-β-γ-β*γ*(u+v+u*v)| / 1 :=
     Q3 (Wa (KZ _) (KZ _)) Wu Hg
    _ = |u-v| * |1-β-γ-β*γ*(u+v+u*v)| := div_one _
    _ <= |u-v| * 4:=Q0 Hb (KZ _)
    _ = 4*|u-v| := Fo _ _
lemma Vy {w:List ℕ} (hw:Ri w) :
 (RE w).a+(RE w).c<=(RE w).b+(RE w).d:=by
 cases w with
 | nil=>simp [RE,Mat2N.one]
 | cons a w =>
  have H0:Ri w:=fun b hb=>hw b (by simp [hb])
  have hp:(RE (a :: w)).a<=(RE (a :: w)).b:=by
   simp only [RE,Mat2N.mul,Mat2N.step,Fv,Ft,Fi];exact Xz H0
  have hq:=Xz hw;omega
lemma VI {ν:Measure ℝ} {w:List ℕ} {β γ c:ℝ}
 (hβ:β∈Icc (0:ℝ) 1) (hγ:γ∈Icc (0:ℝ) 1) (k:ℕ)
 (hpush:∀ F:ℝ->ℝ,∫ x in RI w,F (RJ^[w.length] x) ∂ν =
  c*∫ u,((1+u)/((1+β*u)*(1+γ*u)))*F u ∂μG)
 {h:ℝ->ℝ} (hh:Integrable h μG) :
 |(∫ x in RI w,h (RJ^[w.length+k] x) ∂ν) -
  (ν (RI w)).toReal*∫ u,h u ∂μG| <=
  8*(5/6:ℝ)^k*(ν (RI w)).toReal*∫ u,|h u| ∂μG:=by
 let K (u:ℝ):ℝ:=(1+u)/((1+β*u)*(1+γ*u))
 have ⟨hKbnd,hKlip⟩:=JP hβ hγ;have H0:Integrable K μG:=Uu (by norm_num:(0:ℝ)<=4) hKlip
 have hνw:(ν (RI w)).toReal=c*∫ u,K u ∂μG:=by
  have h1:=hpush (fun _=>(1:ℝ));simp only [Fj,K5,Wv] at h1;exact h1
 have H1:(1/2:ℝ)<=∫ u,K u ∂μG:=by
  calc
   (1/2:ℝ)=∫ _u,(1/2:ℝ) ∂μG:=by rw [Kk,KS,Wx]
   _ <= ∫ u,K u ∂μG:=by
    apply Kr (Ki _) H0
    filter_upwards [JS] with u hu;exact (hKbnd u ⟨hu.1.le,hu.2.le⟩).1
 have H2:0 < ∫ u,K u ∂μG:=by linarith
 let g (u:ℝ):ℝ:=K u/∫ y,K y ∂μG
 have H3:∫ u,g u ∂μG=1:=by dsimp only [g];rw [integral_div,FI H2.ne']
 have H4:∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|g u-g v| <= 8*|u-v| := by
  intro u hu v hv;dsimp only [g];rw [<- FK,W1,KU H2]
  calc
   |K u-K v| / ∫ y,K y ∂μG
    <= (4*|u-v|)/(1/2):=Wj (by positivity) (hKlip u hu v hv) (by norm_num) H1
   _ = 8*|u-v| := by ring
 have H5:(fun x=>h (RJ^[w.length+k] x))=(fun x=>(h∘RJ^[k]) (RJ^[w.length] x)):=by
  ext x;simp [Nat.add_comm w.length k,Fb]
 rw [H5,hpush (h∘RJ^[k])]
 have H6:c*∫ u,K u*(h∘RJ^[k]) u ∂μG =
  (ν (RI w)).toReal*∫ u,g u*h (RJ^[k] u) ∂μG:=by
  rw [hνw,Fp];congr 1;dsimp only [g,Function.comp_apply]
  have:(fun u=>K u/(∫ y,K y ∂μG)*h (RJ^[k] u)) =
   (fun u=>(∫ y,K y ∂μG)⁻¹*(K u*h (RJ^[k] u))):=by ext u;ring
  rw [this,Kj,<- Fp,mul_inv_cancel₀ H2.ne',Fi]
 rw [H6,Vd hh k (by norm_num:(0:ℝ)<=8) H4];have H7:=Ub (by norm_num:(0:ℝ)<=8) H4 k
 have H8:0<=(5/6:ℝ)^k*8:=by positivity
 have H9:=Vi H8 H7
 have Ha:Integrable (fun u=>Ro^[k] g u*h u) μG:=by
  refine ZT (hh.norm.const_mul (1+(5/6:ℝ)^k*8)) (H9.mul hh.aestronglyMeasurable) ?_
  filter_upwards [JS] with u hu
  rw [YF,W0];have Hb:=Vk (by norm_num:(0:ℝ)<=8) H4 k ⟨hu.1.le,hu.2.le⟩;rw [H3] at Hb
  have Hc:|Ro^[k] g u| <= 1+(5/6:ℝ)^k*8:=by
   have:=KY (Ro^[k] g u) 1;simp only [W4] at this;linarith
  exact Q1 Hc (KZ _)
 have Hd:Integrable (fun u=>(Ro^[k] g u-1)*h u) μG:=by
  have:(fun u=>(Ro^[k] g u-1)*h u)=fun u=>Ro^[k] g u*h u-h u:=by ext u;ring
  rw [this];exact Ha.sub hh
 have He:(ν (RI w)).toReal*(∫ u,Ro^[k] g u*h u ∂μG) -
  (ν (RI w)).toReal*(∫ u,h u ∂μG) =
  (ν (RI w)).toReal*∫ u,(Ro^[k] g u-1)*h u ∂μG:=by
  rw [<- FJ,<- Kn Ha hh];congr 1;apply Kl;filter_upwards with u;ring
 rw [He,W0,KT Zv]
 calc
  (ν (RI w)).toReal*|∫ u,(Ro^[k] g u-1)*h u ∂μG|
   <= (ν (RI w)).toReal*∫ u,|(Ro^[k] g u-1)*h u| ∂μG :=
    Q0 Q4 Zv
  _ <= (ν (RI w)).toReal*∫ u,(8*(5/6:ℝ)^k)*|h u| ∂μG:=by
   apply Q0 _ Zv;apply Kr Hd.abs (hh.norm.const_mul _)
   filter_upwards [JS] with u hu
   rw [W0];have Hb:=Vk (by norm_num:(0:ℝ)<=8) H4 k ⟨hu.1.le,hu.2.le⟩;rw [H3] at Hb;exact Q1 (by linarith) (KZ _)
  _ = 8*(5/6:ℝ)^k*(ν (RI w)).toReal*∫ u,|h u| ∂μG:=by
   rw [Kj];ring
theorem Uv {w:List ℕ} (hw:Ri w) (k:ℕ)
 {h:ℝ->ℝ} (hh:Integrable h μG) :
 |(∫ x in RI w,h (RJ^[w.length+k] x) ∂μG) -
  (μG (RI w)).toReal*∫ u,h u ∂μG| <=
  8*(5/6:ℝ)^k*(μG (RI w)).toReal*∫ u,|h u| ∂μG:=by
 let M:=RE w
 have H0:(0:ℝ)<(M.d:ℝ):=by exact_mod_cast UX hw
 have H1:(M.c:ℝ)<=(M.d:ℝ):=by exact_mod_cast Xz hw
 have H2:(M.a:ℝ)+(M.c:ℝ)<=(M.b:ℝ)+(M.d:ℝ):=by
  exact_mod_cast Vy hw
 have H3:(0:ℝ)<(M.b:ℝ)+(M.d:ℝ):=by positivity
 let β:ℝ:=(M.c:ℝ)/(M.d:ℝ)
 let γ:ℝ:=((M.a:ℝ)+(M.c:ℝ))/((M.b:ℝ)+(M.d:ℝ))
 let c:ℝ:=1/((M.d:ℝ)*((M.b:ℝ)+(M.d:ℝ)))
 refine VI (ν:=μG) (β:=β) (γ:=γ) (c:=c)
  ⟨by positivity,(div_le_one H0).mpr H1⟩
  ⟨by positivity,(div_le_one H3).mpr H2⟩ k (fun F=>?_) hh
 rw [UD (XK hw) (UJ hw),
  VL hw,Jq,<- Kj]
 apply K9 ZU;intro u hu;dsimp only;rw [(V7 hw hu).1];have H4:=hu.1
 have H5:(M.c:ℝ)*u+(M.d:ℝ)≠0:=by positivity
 have H6:((M.a:ℝ)+(M.c:ℝ))*u+((M.b:ℝ)+(M.d:ℝ))≠0:=by positivity
 have H7:1+u≠0:=by linarith
 have H8:log 2≠0:=(YO (by norm_num)).ne'
 rw [show 1+M.mobius u=(((M.a:ℝ)+(M.c:ℝ))*u+((M.b:ℝ)+(M.d:ℝ))) /
  ((M.c:ℝ)*u+(M.d:ℝ)) by dsimp only [Mat2N.mobius];field_simp [H5];ring,
  show 1+β*u=((M.c:ℝ)*u+(M.d:ℝ))/(M.d:ℝ) by dsimp only [β];field_simp [H0.ne'];ring,
  show 1+γ*u=(((M.a:ℝ)+(M.c:ℝ))*u+((M.b:ℝ)+(M.d:ℝ))) /
   ((M.b:ℝ)+(M.d:ℝ)) by dsimp only [γ];field_simp [H3.ne'];ring]
 dsimp only [c,M] at H5 H6 H0 H3 ⊢;field_simp [H5,H6,H7,H8,H0.ne',H3.ne']
theorem XC {w:List ℕ} (hw:Ri w) (k:ℕ)
 {h:ℝ->ℝ} (hh:Integrable h μG) :
 |(∫ x in RI w,h (RJ^[w.length+k] x)) -
  (volume (RI w)).toReal*∫ u,h u ∂μG| <=
  8*(5/6:ℝ)^k*(volume (RI w)).toReal*∫ u,|h u| ∂μG:=by
 let M:=RE w
 have H0:(0:ℝ)<(M.d:ℝ):=by exact_mod_cast UX hw
 have H1:(M.c:ℝ)<=(M.d:ℝ):=by exact_mod_cast Xz hw
 let β:ℝ:=(M.c:ℝ)/(M.d:ℝ)
 let c:ℝ:=log 2/(M.d:ℝ)^2
 have H2:0 < log 2:=YO (by norm_num)
 refine VI (ν:=volume) (β:=β) (γ:=β) (c:=c)
  ⟨by positivity,(div_le_one H0).mpr H1⟩
  ⟨by positivity,(div_le_one H0).mpr H1⟩ k (fun F=>?_) hh
 rw [VL hw,Jq,<- Kj];apply K9 ZU;intro u hu;dsimp only;rw [(V7 hw hu).1];have H3:=hu.1
 have H4:(M.c:ℝ)*u+(M.d:ℝ)≠0:=by positivity
 have H5:1+u≠0:=by linarith
 rw [show 1+β*u=((M.c:ℝ)*u+(M.d:ℝ))/(M.d:ℝ) by dsimp only [β];field_simp [H0.ne'];ring];dsimp only [c,M] at H4 H0 ⊢;field_simp [H4,H5,H2.ne',H0.ne']
theorem J6 (k:ℕ) {h:ℝ->ℝ} (hh:Integrable h μG) :
 |(∫ x in Ico (0:ℝ) 1,h (RJ^[k] x))-∫ u,h u ∂μG| <=
  8*(5/6:ℝ)^k*∫ u,|h u| ∂μG:=by
 have h0:=XC (w:=[]) (fun _ h=>by simp at h) k hh
 have H0:RI []=Ioo (0:ℝ) 1:=by
  ext x;simp [RI,RE,Mat2N.one,Mat2N.mobius]
 have H1:(volume (RI [])).toReal=1:=by
  rw [H0,YG,Fr,Zt Wt]
 rw [H1,Fi,Fj,H0,List.length_nil,Ft] at h0;rwa [Q6]
def Rw {m:ℕ} (f:Fin m->ℕ):List ℕ:=List.ofFn (fun i:Fin m=>f i+1)
lemma Uh {m:ℕ} (f:Fin m->ℕ):Ri (Rw f):=by
 intro a ha;rw [Rw,F5] at ha;obtain ⟨i,rfl⟩:=ha;omega
lemma Ji {m:ℕ} (f:Fin m->ℕ):(Rw f).length=m:=by simp [Rw]
lemma Un {m:ℕ}:Function.Injective (Rw (m:=m)):=by
 intro f g hfg;ext i
 have H0:(Rw f)[i.1]'(by rw [Ji];exact i.2) =
  (Rw g)[i.1]'(by rw [Ji];exact i.2):=by simp [hfg]
 simp only [Rw,WP,Fin.eta] at H0;omega
lemma X5 (m:ℕ) :
 ∀ᵐ x ∂μG,x∈⋃ f:Fin m->ℕ,RI (Rw f):=by
 filter_upwards [J7,JS] with x hirr hx
 rw [ZK]
 let f:Fin m->ℕ:=fun i=>Ry x i.1-1
 refine ⟨f,(Xb hirr hx (Uh f)).mpr ?_⟩;rw [Ji];apply WO
 . simp [Jc,Ji]
 . intro i h1 h2
   simp only [Rt,Rw,WS,WR,WP,f];have hd:=Rc hirr hx i;omega
lemma VR (m:ℕ) :
 ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)),x∈⋃ f:Fin m->ℕ,RI (Rw f):=by
 filter_upwards [UB,Kx ZU] with x hirr hx
 rw [ZK]
 let f:Fin m->ℕ:=fun i=>Ry x i.1-1
 refine ⟨f,(Xb hirr hx (Uh f)).mpr ?_⟩;rw [Ji];apply WO
 . simp [Jc,Ji]
 . intro i h1 h2
   simp only [Rt,Rw,WS,WR,WP,f];have hd:=Rc hirr hx i;omega
lemma V2 (m:ℕ) :
 Pairwise fun f g:Fin m->ℕ=>Disjoint (RI (Rw f)) (RI (Rw g)) :=
 fun f g hfg=>Jj (Uh f) (Uh g)
  (by simp [Ji]) (fun heq=>hfg (Un heq))
lemma Vn (m:ℕ) :
 (⋃ f:Fin m->ℕ,RI (Rw f)) =ᵐ[μG] Set.univ:=by
 show ∀ᵐ x ∂μG,_
 filter_upwards [X5 m] with x hx
 exact propext ⟨fun _=>trivial,fun _=>hx⟩
lemma Va (m:ℕ) :
 (⋃ f:Fin m->ℕ,RI (Rw f)) =ᵐ[volume] Ioo (0:ℝ) 1:=by
 have H0:(⋃ f:Fin m->ℕ,RI (Rw f))⊆Ioo (0:ℝ) 1 :=
  Set.iUnion_subset fun f=>UJ (Uh f)
 rw [ae_eq_set];constructor
 . rw [Set.sdiff_eq_empty.mpr H0];exact measure_empty
 . have h0:volume.restrict (Ioo (0:ℝ) 1) (⋃ f:Fin m->ℕ,RI (Rw f))ᶜ=0 :=
    ae_iff.mp (VR m)
   rw [KR ZU] at h0;rwa [Set.sdiff_eq,ZC]
lemma Vt (m:ℕ) {F:ℝ->ℝ} (hF:Integrable F μG) :
 ∫ x,F x ∂μG=∑' f:Fin m->ℕ,∫ x in RI (Rw f),F x ∂μG:=by
 rw [<- setIntegral_univ,<- setIntegral_congr_set (Vn m)]
 exact integral_iUnion (fun f=>XK (Uh f))
  (V2 m) hF.integrableOn
lemma Xm {ν:Measure ℝ} {S:Set ℝ} (m k:ℕ) {F h:ℝ->ℝ} {Φ:List ℕ->ℝ}
 (hconst:∀ w,Ri w->w.length=m->∀ x∈RI w,F x=Φ w)
 (hU_ae:(⋃ f:Fin m->ℕ,RI (Rw f)) =ᵐ[ν] S)
 (hF:IntegrableOn F S ν) (hprod:IntegrableOn (fun x=>F x*h (RJ^[m+k] x)) S ν)
 (hcyl:∀ f:Fin m->ℕ,
  |(∫ x in RI (Rw f),h (RJ^[m+k] x) ∂ν) -
   (ν (RI (Rw f))).toReal*∫ u,h u ∂μG| <=
   8*(5/6:ℝ)^k*(ν (RI (Rw f))).toReal*∫ u,|h u| ∂μG) :
 |(∫ x in S,F x*h (RJ^[m+k] x) ∂ν)-(∫ x in S,F x ∂ν)*(∫ u,h u ∂μG)| <=
  8*(5/6:ℝ)^k*(∫ x in S,|F x| ∂ν)*(∫ u,|h u| ∂μG):=by
 have H0 (f:Fin m->ℕ) :
  ∫ x in RI (Rw f),|F x| ∂ν=|Φ (Rw f)| * (ν (RI (Rw f))).toReal:=by
  have h1:∫ x in RI (Rw f),|F x| ∂ν=∫ _x in RI (Rw f),|Φ (Rw f)| ∂ν :=
   K9 (XK (Uh f))
    (fun x hx=>by rw [hconst _ (Uh f) (Ji f) x hx])
  rw [h1,K5,Wv,Fo];rfl
 have H1 (f:Fin m->ℕ) :
  ∫ x in RI (Rw f),F x ∂ν=Φ (Rw f)*(ν (RI (Rw f))).toReal:=by
  have h1:∫ x in RI (Rw f),F x ∂ν=∫ _x in RI (Rw f),Φ (Rw f) ∂ν :=
   K9 (XK (Uh f))
    (fun x hx=>hconst _ (Uh f) (Ji f) x hx)
  rw [h1,K5,Wv,Fo];rfl
 have H2:HasSum (fun f:Fin m->ℕ=>|Φ (Rw f)| * (ν (RI (Rw f))).toReal)
  (∫ x in S,|F x| ∂ν):=by
  have h1:=hasSum_integral_iUnion (μ:=ν) (f:=fun x=>|F x|)
   (fun f=>XK (Uh f))
   (V2 m) (IntegrableOn.congr_set_ae hF.abs hU_ae)
  rw [setIntegral_congr_set hU_ae] at h1;exact h1.congr_fun fun f=>(H0 f).symm
 have H3:HasSum (fun f:Fin m->ℕ=>Φ (Rw f)*(ν (RI (Rw f))).toReal)
  (∫ x in S,F x ∂ν):=by
  have h1:=hasSum_integral_iUnion (μ:=ν) (f:=F)
   (fun f=>XK (Uh f))
   (V2 m) (hF.congr_set_ae hU_ae)
  rw [setIntegral_congr_set hU_ae] at h1;exact h1.congr_fun fun f=>(H1 f).symm
 have H4:HasSum (fun f:Fin m->ℕ =>
  Φ (Rw f)*(∫ x in RI (Rw f),h (RJ^[m+k] x) ∂ν))
  (∫ x in S,F x*h (RJ^[m+k] x) ∂ν):=by
  have h1:=hasSum_integral_iUnion (μ:=ν) (f:=fun x=>F x*h (RJ^[m+k] x))
   (fun f=>XK (Uh f))
   (V2 m) (hprod.congr_set_ae hU_ae)
  rw [setIntegral_congr_set hU_ae] at h1
  refine h1.congr_fun fun f=>?_
  rw [<- Kj];apply K9 (XK (Uh f));intro x hx;dsimp only;rw [hconst _ (Uh f) (Ji f) x hx]
 have H5:HasSum (fun f:Fin m->ℕ =>
  Φ (Rw f)*((∫ x in RI (Rw f),h (RJ^[m+k] x) ∂ν) -
   (ν (RI (Rw f))).toReal*∫ u,h u ∂μG))
  ((∫ x in S,F x*h (RJ^[m+k] x) ∂ν)-(∫ x in S,F x ∂ν)*(∫ u,h u ∂μG)) :=
  (H4.sub (H3.mul_right (∫ u,h u ∂μG))).congr_fun fun f=>by ring
 have H6:HasSum (fun f:Fin m->ℕ =>
  8*(5/6:ℝ)^k*(|Φ (Rw f)| * (ν (RI (Rw f))).toReal)*∫ u,|h u| ∂μG)
  (8*(5/6:ℝ)^k*(∫ x in S,|F x| ∂ν)*(∫ u,|h u| ∂μG)) :=
  (H2.mul_left (8*(5/6:ℝ)^k)).mul_right (∫ u,|h u| ∂μG)
 have H7 (f:Fin m->ℕ) :
  ‖Φ (Rw f)*((∫ x in RI (Rw f),h (RJ^[m+k] x) ∂ν) -
   (ν (RI (Rw f))).toReal*∫ u,h u ∂μG)‖ <=
  8*(5/6:ℝ)^k*(|Φ (Rw f)| * (ν (RI (Rw f))).toReal)*∫ u,|h u| ∂μG:=by
  rw [YF,W0]
  calc
   |Φ (Rw f)| * |(∫ x in RI (Rw f),h (RJ^[m+k] x) ∂ν) -
    (ν (RI (Rw f))).toReal*∫ u,h u ∂μG|
    <= |Φ (Rw f)| * (8*(5/6:ℝ)^k*(ν (RI (Rw f))).toReal*∫ u,|h u| ∂μG) :=
     Q0 (hcyl f) (KZ _)
   _ = 8*(5/6:ℝ)^k*(|Φ (Rw f)| * (ν (RI (Rw f))).toReal)*∫ u,|h u| ∂μG:=by ring
 have H8:Summable (fun f:Fin m->ℕ =>
  ‖Φ (Rw f)*((∫ x in RI (Rw f),h (RJ^[m+k] x) ∂ν) -
   (ν (RI (Rw f))).toReal*∫ u,h u ∂μG)‖) :=
  Summable.of_nonneg_of_le (fun _=>FH _) H7 H6.summable
 rw [<- H5.tsum_eq,<- H6.tsum_eq];exact (norm_tsum_le_tsum_norm H8).trans (Summable.tsum_le_tsum H7 H8 H6.summable)
theorem XJ (m k:ℕ) {F h:ℝ->ℝ} {Φ:List ℕ->ℝ}
 (hconst:∀ w,Ri w->w.length=m->∀ x∈RI w,F x=Φ w)
 (hF:Integrable F μG) (hh:Integrable h μG) :
 Integrable (fun x=>F x*h (RJ^[m+k] x)) μG ∧
 |(∫ x,F x*h (RJ^[m+k] x) ∂μG)-(∫ x,F x ∂μG)*(∫ u,h u ∂μG)| <=
  8*(5/6:ℝ)^k*(∫ x,|F x| ∂μG)*(∫ u,|h u| ∂μG):=by
 have H0:Integrable (fun x=>F x*h (RJ^[m+k] x)) μG:=by
  have hm:AEStronglyMeasurable (fun x=>F x*h (RJ^[m+k] x)) μG :=
   hF.aestronglyMeasurable.mul
    ((Vb (m+k)).integrable_comp_of_integrable hh).aestronglyMeasurable
  have H1 (f:Fin m->ℕ) :
   ∫ x in RI (Rw f),|F x| ∂μG=|Φ (Rw f)| * (μG (RI (Rw f))).toReal:=by
   have h1:∫ x in RI (Rw f),|F x| ∂μG=∫ _x in RI (Rw f),|Φ (Rw f)| ∂μG :=
    K9 (XK (Uh f))
     (fun x hx=>by rw [hconst _ (Uh f) (Ji f) x hx])
   rw [h1,K5,Wv,Fo];rfl
  have H2:Summable (fun f:Fin m->ℕ=>|Φ (Rw f)| * (μG (RI (Rw f))).toReal):=by
   have h1:=hasSum_integral_iUnion (μ:=μG) (f:=fun x=>|F x|)
    (fun f=>XK (Uh f))
    (V2 m) hF.abs.integrableOn
   exact (h1.congr_fun fun f=>(H1 f).symm).summable
  have H3:IntegrableOn (fun x=>F x*h (RJ^[m+k] x))
   (⋃ f:Fin m->ℕ,RI (Rw f)) μG:=by
   refine V0
    (fun f=>XK (Uh f))
    (V2 m) hm.restrict (fun f=>?_) ?_
   . have hc:=((Vb (m+k)).integrable_comp_of_integrable hh).const_mul (Φ (Rw f))
     exact hc.integrableOn.congr_fun (fun x hx=>by
      dsimp only [Function.comp_apply];rw [hconst _ (Uh f) (Ji f) x hx])
      (XK (Uh f))
   . refine Summable.of_nonneg_of_le (fun _=>Ks fun _=>FH _) (fun f=>?_)
      (H2.mul_right (9*∫ u,|h u| ∂μG))
     have H4:∫ x in RI (Rw f),‖F x*h (RJ^[m+k] x)‖ ∂μG =
      |Φ (Rw f)| * ∫ x in RI (Rw f),|h (RJ^[m+k] x)| ∂μG:=by
      rw [<- Kj];apply K9 (XK (Uh f));intro x hx;dsimp only;rw [YF,W0,hconst _ (Uh f) (Ji f) x hx]
     rw [H4];have H5:=Uv (Uh f) k hh.abs;rw [Ji] at H5
     have H6:∫ x in RI (Rw f),|h (RJ^[m+k] x)| ∂μG <=
      9*(μG (RI (Rw f))).toReal*∫ u,|h u| ∂μG:=by
      have h1:=(FW _).trans H5;have H7:(5/6:ℝ)^k<=1:=FR (by norm_num) (by norm_num);have hI:0<=∫ u,|h u| ∂μG:=Ks fun _=>KZ _;have hμ0:0<=(μG (RI (Rw f))).toReal:=Zv;have hμI:0<=(μG (RI (Rw f))).toReal*∫ u,|h u| ∂μG:=Wa hμ0 hI
      have h2:∫ u,|(|h u|)| ∂μG=∫ u,|h u| ∂μG:=by simp [abs_abs]
      rw [h2] at h1
      have H8:8*(5/6:ℝ)^k*(μG (RI (Rw f))).toReal*∫ u,|h u| ∂μG <=
       8*(μG (RI (Rw f))).toReal*∫ u,|h u| ∂μG:=by
       have:8*(5/6:ℝ)^k*((μG (RI (Rw f))).toReal*∫ u,|h u| ∂μG) <=
        8*((μG (RI (Rw f))).toReal*∫ u,|h u| ∂μG):=by nlinarith
       linarith
      linarith
     calc
      _ <= |Φ (Rw f)| * (9*(μG (RI (Rw f))).toReal*∫ u,|h u| ∂μG) :=
       Q0 H6 (KZ _)
      _ = |Φ (Rw f)| * (μG (RI (Rw f))).toReal*(9*∫ u,|h u| ∂μG):=by ring
  rw [<- integrableOn_univ];exact H3.congr_set_ae (Vn m).symm
 refine ⟨H0,?_⟩
 have H9:=Xm (ν:=μG) (S:=Set.univ) m k hconst
  (Vn m) hF.integrableOn H0.integrableOn (fun f=>by
   have hm:=Uv (Uh f) k hh
   rwa [Ji] at hm)
 simpa only [setIntegral_univ] using H9
theorem VO (m k:ℕ) {F h:ℝ->ℝ} {Φ:List ℕ->ℝ}
 (hconst:∀ w,Ri w->w.length=m->∀ x∈RI w,F x=Φ w)
 (hF:IntegrableOn F (Ico (0:ℝ) 1) volume) (hh:Integrable h μG) :
 |(∫ x in Ico (0:ℝ) 1,F x*h (RJ^[m+k] x)) -
  (∫ x in Ico (0:ℝ) 1,F x)*(∫ u,h u ∂μG)| <=
  8*(5/6:ℝ)^k*(∫ x in Ico (0:ℝ) 1,|F x|)*(∫ u,|h u| ∂μG):=by
 have H0:IntegrableOn (fun x=>F x*h (RJ^[m+k] x)) (Ico (0:ℝ) 1) volume :=
  V5.mpr
   (XJ m k hconst (V5.mp hF) hh).1
 have H1:=Xm (ν:=volume) (S:=Ioo (0:ℝ) 1) m k hconst
  (Va m) (VZ.mp hF) (VZ.mp H0)
  (fun f=>by have hm:=XC (Uh f) k hh;rwa [Ji] at hm)
 simpa only [<- Q6] using H1
theorem Xp {r s:ℕ} (hrs:r < s) {u v:ℕ->ℝ}
 (hu:Integrable (fun x=>u (Ry x 0)) μG)
 (hv:Integrable (fun x=>v (Ry x 0)) μG) :
 |(∫ x,u (Ry x r)*v (Ry x s) ∂μG) -
  (∫ x,u (Ry x 0) ∂μG)*(∫ x,v (Ry x 0) ∂μG)| <=
  8*(5/6:ℝ)^(s-r-1) *
   (∫ x,|u (Ry x 0)| ∂μG)*(∫ x,|v (Ry x 0)| ∂μG):=by
 have H0:∫ x,u (Ry x r)*v (Ry x s) ∂μG =
  ∫ x,u (Ry x 0)*v (Ry (RJ^[1+(s-r-1)] x) 0) ∂μG:=by
  have hm:AEStronglyMeasurable (fun x=>u (Ry x 0)*v (Ry x (s-r))) μG :=
   (((ZM (f:=u)).comp (Ue 0)).mul
    ((ZM (f:=v)).comp (Ue (s-r)))).aestronglyMeasurable
  have h1:=XS hm r
  have h2:(fun x=>u (Ry (RJ^[r] x) 0)*v (Ry (RJ^[r] x) (s-r))) =
   (fun x=>u (Ry x r)*v (Ry x s)):=by
   ext x;simp only [Ry,<- Fb,Ft,
    show s-r+r=s by omega]
  rw [h2] at h1;rw [h1];congr 1;ext x;simp only [Ry,Fe,id_eq,show 1+(s-r-1)=s-r by omega]
 rw [H0]
 have H1:∀ w,Ri w->w.length=1->∀ x∈RI w,u (Ry x 0)=u w.head!:=by
  intro w hw hlen x hx
  cases w with
  | nil=>simp at hlen
  | cons a w' =>
   simp only [WY,Nat.succ.injEq,List.length_eq_zero_iff] at hlen;subst hlen;obtain ⟨y,hy,rfl⟩:=hx;have hp:=(V7 hw hy).2
   simp only [Rt,WZ,List.range_one,F1,F2,
    List.cons.injEq,and_true] at hp
   simp [hp]
 exact (XJ 1 (s-r-1) H1 hu hv).2
theorem Xv {g:ℕ} (r:List ℕ) (u:ℕ->ℝ)
 (hu0:∀ a,0<=u a) (hu1:∀ a,u a<=1)
 (hsep:r.IsChain (fun i j=>i+g+1<=j)) :
 |(∫ x,(r.map (fun idx=>u (Ry x idx))).prod ∂μG) -
  (∫ x,u (Ry x 0) ∂μG)^r.length| <=
  ((1+8*(5/6:ℝ)^g)^r.length-1)*(∫ x,u (Ry x 0) ∂μG)^r.length:=by
 have H0:Integrable (fun x=>u (Ry x 0)) μG:=by
  refine ZS ((ZM (f:=u)).comp (Ue 0)).aestronglyMeasurable 1 ?_
  filter_upwards with x;rw [YF,KT (hu0 _)];exact hu1 _
 have H1:0<=∫ x,u (Ry x 0) ∂μG:=Ks fun _=>hu0 _
 let o:ℝ:=8*(5/6:ℝ)^g
 have hε0:0<=o:=by positivity
 induction r using Fa with
 | nil=>simp [KS]
 | append_singleton r k ih =>
  cases r with
  | nil =>
   simp only [List.nil_append,List.map_singleton,F8,WZ,pow_one]
   have H2:∫ x,u (Ry x k) ∂μG=∫ x,u (Ry x 0) ∂μG:=by
    simpa [Ry] using XS H0.aestronglyMeasurable k
   rw [H2,FU,W5];nlinarith
  | cons r₀ r' =>
   have H3:(r₀ :: r').IsChain (fun i j=>i+g+1<=j):=(WL.mp hsep).1;have H4:=ih H3
   let m0:ℕ:=(r₀ :: r').getLast (F0 _ _)
   have H5:m0+g+1<=k :=
    (WL.mp hsep).2.2 m0 (List.getLast?_eq_some_getLast (F0 _ _)) k rfl
   have H6:∀ idx∈(r₀ :: r'),idx<=m0:=by
    have H7:∀ (l:List ℕ),l.IsChain (fun i j=>i+g+1<=j) ->
     ∀ (hne:l≠[]),∀ idx∈l,idx<=l.getLast hne:=by
     intro l hl
     induction l with
     | nil=>intro hne;exact absurd rfl hne
     | cons a t iht =>
      intro _ idx hidx
      cases t with
      | nil=>simp only [F3] at hidx;simp [hidx]
      | cons b t' =>
       have H8:=WJ.mp hl;change idx<=(b :: t').getLast (F0 _ _);rcases F4.mp hidx with rfl | ht
       . have hb:=iht H8.2 (F0 _ _) b (by simp);omega
       . exact iht H8.2 (F0 _ _) idx ht
    exact H7 (r₀ :: r') H3 (F0 _ _)
   let F (x:ℝ):ℝ:=((r₀ :: r').map (fun idx=>u (Ry x idx))).prod
   have H9 (x:ℝ):0<=F x:=List.prod_nonneg (by intro y hy;obtain ⟨i,_,rfl⟩:=F6.mp hy;exact hu0 _)
   have Ha (x:ℝ):F x<=1:=by
    have Hb:∀ l:List ℕ,(l.map (fun idx=>u (Ry x idx))).prod<=1:=by
     intro l;induction l with
     | nil=>simp
     | cons a t iht =>
      simp only [F1,F7]
      have h0:0<=(t.map (fun idx=>u (Ry x idx))).prod :=
       List.prod_nonneg (by intro y hy;obtain ⟨i,_,rfl⟩:=F6.mp hy;exact hu0 _)
      nlinarith [hu0 (Ry x a),hu1 (Ry x a)]
    exact Hb (r₀ :: r')
   have Hc:Integrable F μG:=by
    have Hb:∀ l:List ℕ,Measurable (fun x=>(l.map (fun idx=>u (Ry x idx))).prod):=by
     intro l;induction l with
     | nil=>simp [ZZ]
     | cons a t iht =>
      simp only [F1,F7];exact ((ZM (f:=u)).comp (Ue a)).mul iht
    refine ZS (Hb (r₀ :: r')).aestronglyMeasurable 1 ?_
    filter_upwards with x;rw [YF,KT (H9 x)];exact Ha x
   have Hd:∀ w,Ri w->w.length=m0+1->∀ x∈RI w,
    F x=((r₀ :: r').map (fun idx=>u (w[idx]?.getD 0))).prod:=by
    intro w hw hlen x hx;obtain ⟨y,hy,rfl⟩:=hx;have hp:=(V7 hw hy).2;rw [hlen] at hp;dsimp only [F];congr 1;apply List.map_congr_left;intro idx hidx;have He:idx < m0+1:=Nat.lt_succ_of_le (H6 idx hidx)
    have Hf:idx < w.length:=by omega
    have h1:w[idx]?.getD 0=w[idx]'Hf:=by simp [Hf]
    have h2:(Rt ((RE w).mobius y) (m0+1))[idx]'(by rw [Jc];exact He) =
     Ry ((RE w).mobius y) idx:=by simp [Rt]
    have h3:(Rt ((RE w).mobius y) (m0+1))[idx]'(by rw [Jc];exact He)=w[idx]'Hf:=by
     simp [hp]
    rw [h1,<- h3,h2]
   let d:ℕ:=k-(m0+1)
   have Hg:g<=d:=by omega
   have Hh:(m0+1)+d=k:=by omega
   have Hi:=(XJ (m0+1) d Hd Hc H0).2
   have Hj:(fun x=>(((r₀ :: r') ++ [k]).map (fun idx=>u (Ry x idx))).prod) =
    (fun x=>F x*u (Ry (RJ^[(m0+1)+d] x) 0)):=by
    ext x;simp only [F,List.map_append,List.map_singleton,List.prod_append,F8,
     Ry,Fe,id_eq,Hh]
   rw [Hj,List.length_append,WZ];have Hk:∫ x,|F x| ∂μG=∫ x,F x ∂μG:=Kl (Ky _ fun x=>KT (H9 x))
   have Hl:∫ x,|u (Ry x 0)| ∂μG=∫ x,u (Ry x 0) ∂μG :=
    Kl (Ky _ fun x=>KT (hu0 _))
   rw [Hk,Hl] at Hi;have Hm:(5/6:ℝ)^d<=(5/6:ℝ)^g:=FS (by norm_num) (by norm_num) Hg;have Hn:0<=∫ x,F x ∂μG:=Ks H9
   have Ho:|(∫ x,F x*u (Ry (RJ^[(m0+1)+d] x) 0) ∂μG) -
    (∫ x,F x ∂μG)*(∫ x,u (Ry x 0) ∂μG)| <=
    o*(∫ x,F x ∂μG)*(∫ x,u (Ry x 0) ∂μG) :=
    Hi.trans (by nlinarith [Wa Hn H1])
   have Hp:∫ x,F x ∂μG<=(1+o)^(r₀ :: r').length*(∫ x,u (Ry x 0) ∂μG)^(r₀ :: r').length:=by
    have:=(FW _).trans H4;dsimp only [F];nlinarith
   have Hq:(∫ x,F x*u (Ry (RJ^[(m0+1)+d] x) 0) ∂μG) -
    (∫ x,u (Ry x 0) ∂μG)^((r₀ :: r').length+1) =
    ((∫ x,F x*u (Ry (RJ^[(m0+1)+d] x) 0) ∂μG) -
     (∫ x,F x ∂μG)*(∫ x,u (Ry x 0) ∂μG)) +
    ((∫ x,F x ∂μG)-(∫ x,u (Ry x 0) ∂μG)^(r₀ :: r').length)*(∫ x,u (Ry x 0) ∂μG):=by
    rw [Fw];ring
   rw [Hq]
   calc
    _ <= |(∫ x,F x*u (Ry (RJ^[(m0+1)+d] x) 0) ∂μG) -
     (∫ x,F x ∂μG)*(∫ x,u (Ry x 0) ∂μG)| +
     |(∫ x,F x ∂μG)-(∫ x,u (Ry x 0) ∂μG)^(r₀ :: r').length| * (∫ x,u (Ry x 0) ∂μG) :=
     (KV _ _).trans (by rw [W0,KT H1])
    _ <= o*(∫ x,F x ∂μG)*(∫ x,u (Ry x 0) ∂μG) +
     ((1+o)^(r₀ :: r').length-1)*(∫ x,u (Ry x 0) ∂μG)^(r₀ :: r').length *
      (∫ x,u (Ry x 0) ∂μG) :=
     W8 Ho (Q1 H4 H1)
    _ <= o*((1+o)^(r₀ :: r').length*(∫ x,u (Ry x 0) ∂μG)^(r₀ :: r').length) *
     (∫ x,u (Ry x 0) ∂μG) +
     ((1+o)^(r₀ :: r').length-1)*(∫ x,u (Ry x 0) ∂μG)^(r₀ :: r').length *
      (∫ x,u (Ry x 0) ∂μG):=by
     have:=Q1 (Q0 Hp hε0) H1;linarith
    _ = ((1+o)^((r₀ :: r').length+1)-1)*(∫ x,u (Ry x 0) ∂μG)^((r₀ :: r').length+1):=by
     rw [Fw,Fw];ring
lemma U0 (a:ℕ) (ha:1<=a) :
 RI [a]=Ioo (1/((a:ℝ)+1)) (1/(a:ℝ)):=by
 have hw:Ri [a]:=fun b hb=>by simp only [F3] at hb;omega
 rw [JF hw]
 have H0:(0:ℝ)<(a:ℝ):=by exact_mod_cast ha
 have H1:(RE [a]).mobius 0=1/(a:ℝ):=by simp [UP,Mat2N.mobius_step]
 have H2:(RE [a]).mobius 1=1/((a:ℝ)+1):=by simp [UP,Mat2N.mobius_step]
 have H3:1/((a:ℝ)+1)<1/(a:ℝ):=one_div_lt_one_div_of_lt H0 (by linarith);rw [H1,H2,min_eq_right H3.le,max_eq_left H3.le]
lemma Vu {a:ℕ} (ha:1<=a) :
 1/(log 2*((a:ℝ)+1)^2)<=(μG (RI [a])).toReal ∧
  (μG (RI [a])).toReal<=1/(log 2*(a:ℝ)*((a:ℝ)+2)):=by
 have hw:Ri [a]:=fun b hb=>by simp only [F3] at hb;omega
 have H0:(1:ℝ)<=(a:ℝ):=by exact_mod_cast ha
 have H1:0 < log 2:=YO (by norm_num)
 have H2:(volume (RI [a])).toReal=1/((a:ℝ)*((a:ℝ)+1)):=by
  rw [U0 a ha,YG,
   Zt (Ws.mpr (Wk (by positivity) (by linarith)))]
  field_simp;ring
 have hμeq:(μG (RI [a])).toReal=∫ x in RI [a],((1+x)*log 2)⁻¹:=by
  have h1:(μG (RI [a])).toReal=∫ _x in RI [a],(1:ℝ) ∂μG:=by
   rw [K5,Wv,Fj];rfl
  rw [h1,UD (XK hw) (UJ hw)];simp only [Fj]
 have H3:volume (RI [a]) < ⊤:=by rw [U0 a ha,YG];exact Zs
 have H4:IntegrableOn (fun x=>((1+x)*log 2)⁻¹) (RI [a]) volume:=by
  refine ZR H3 (by fun_prop:Measurable fun x:ℝ=>((1+x)*log 2)⁻¹).aestronglyMeasurable
   (log 2)⁻¹ ?_
  filter_upwards [Kx (XK hw)] with x hx
  have H5:=UJ hw hx
  have H6:0<1+x:=by linarith [H5.1]
  rw [YF,KU (by positivity)];exact (inv_le_inv₀ (by positivity) H1).mpr (by nlinarith [H5.1])
 rw [hμeq];constructor
 . have H7:∫ _x in RI [a],((1+1/(a:ℝ))*log 2)⁻¹ <=
    ∫ x in RI [a],((1+x)*log 2)⁻¹:=by
    apply K6 (Kh H3.ne) H4 (XK hw);intro x hx;rw [U0 a ha] at hx
    have H6:0<1+x:=by linarith [hx.1,(by positivity:(0:ℝ)<1/((a:ℝ)+1))]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
     (Q1 (by linarith [hx.2]) H1.le)
   rw [K5,Wv] at H7;change (volume (RI [a])).toReal*_ <= _ at H7;rw [H2] at H7;refine Fn ?_ H7;rw [show (1+1/(a:ℝ))*log 2=((a:ℝ)+1)*log 2/(a:ℝ) by field_simp,inv_div];field_simp;exact Fk
 . have H8:∫ x in RI [a],((1+x)*log 2)⁻¹ <=
    ∫ _x in RI [a],((1+1/((a:ℝ)+1))*log 2)⁻¹:=by
    apply K6 H4 (Kh H3.ne) (XK hw);intro x hx;rw [U0 a ha] at hx
    have H6:0<1+x:=by linarith [hx.1,(by positivity:(0:ℝ)<1/((a:ℝ)+1))]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
     (Q1 (by linarith [hx.1]) H1.le)
   rw [K5,Wv] at H8;change _ <= (volume (RI [a])).toReal*_ at H8;rw [H2] at H8
   refine H8.trans ?_
   rw [show (1+1/((a:ℝ)+1))*log 2=((a:ℝ)+2)*log 2/((a:ℝ)+1) by field_simp;ring,inv_div];field_simp;exact Fk
lemma VC {a:ℕ} (ha:1<=a) :
 |(μG (RI [a])).toReal-1/(log 2*(a:ℝ)^2)| <=
  3/(log 2*(a:ℝ)^3):=by
 have ⟨hlo,hhi⟩:=Vu ha
 have H0:(1:ℝ)<=(a:ℝ):=by exact_mod_cast ha
 have H1:0 < log 2:=YO (by norm_num);rw [W6];constructor
 . have H2:1/(log 2*(a:ℝ)^2)-1/(log 2*((a:ℝ)+1)^2) <=
    3/(log 2*(a:ℝ)^3):=by
    rw [show 1/(log 2*(a:ℝ)^2)-1/(log 2*((a:ℝ)+1)^2) =
     (2*(a:ℝ)+1)/(log 2*(a:ℝ)^2*((a:ℝ)+1)^2) by field_simp;ring,
     Wh (by positivity) (by positivity)]
    have H3:(2*(a:ℝ)+1)*(a:ℝ)^3<=3*((a:ℝ)^2*((a:ℝ)+1)^2):=by
     nlinarith [Wq ((a:ℝ)-1)]
    nlinarith
   linarith
 . have H4:1/(log 2*(a:ℝ)*((a:ℝ)+2))<=1/(log 2*(a:ℝ)^2) :=
    Wk (by positivity) (by nlinarith)
   linarith [(by positivity:(0:ℝ)<=3/(log 2*(a:ℝ)^3))]
lemma Vc {u:ℕ->ℝ} (hu:Integrable (fun x=>u (Ry x 0)) μG) :
 ∫ x,u (Ry x 0) ∂μG=∑' a:ℕ,u (a+1)*(μG (RI [a+1])).toReal:=by
 rw [Vt 1 hu]
 let e:(Fin 1->ℕ) ≃ ℕ:=⟨fun f=>f 0,fun a _=>a,fun f=>by ext i;fin_cases i;rfl,fun _=>rfl⟩
 rw [<- e.tsum_eq];apply tsum_congr;intro f
 have hw:Rw f=[f 0+1]:=by simp [Rw]
 have H0:Ri [f 0+1]:=fun b hb=>by simp only [F3] at hb;omega
 rw [hw]
 have H1:∫ x in RI [f 0+1],u (Ry x 0) ∂μG =
  ∫ _x in RI [f 0+1],u (f 0+1) ∂μG:=by
  apply K9 (XK H0);intro x hx;obtain ⟨y,hy,rfl⟩:=hx;have hp:=(V7 H0 hy).2
  simp only [Rt,WZ,List.range_one,F1,F2,
   List.cons.injEq,and_true] at hp
  dsimp only;rw [hp]
 rw [H1,K5,Wv,Fo];rfl
lemma J0 {L:ℝ} (hL:1<=L) (r:ℕ) :
 (μG {x:ℝ | L<(Ry x r:ℝ)}).toReal<=2/L:=by
 have H0:μG {x:ℝ | L<(Ry x r:ℝ)}=μG {x:ℝ | L<(Ry x 0:ℝ)}:=by
  have H1:{x:ℝ | L<(Ry x r:ℝ)}=(RJ^[r]) ⁻¹' {x:ℝ | L<(Ry x 0:ℝ)}:=by
   ext x;simp [Ry]
  have hm:MeasurableSet {x:ℝ | L<(Ry x 0:ℝ)} :=
   ZX ZZ ((ZM (f:=((↑):ℕ->ℝ))).comp (Ue 0))
  rw [H1,(Vb r).measure_preimage hm.nullMeasurableSet]
 rw [H0]
 have H2:{x:ℝ | L<(Ry x 0:ℝ)}∩Ioo (0:ℝ) 1⊆Ioo (0:ℝ) (1/L):=by
  rintro x ⟨hgt,hx0,_⟩;refine ⟨hx0,?_⟩
  have h1:(Ry x 0:ℝ)<=x⁻¹:=Ya (Wn.mpr hx0.le);rw [FA,lt_inv_comm₀ hx0 (by positivity)];exact Fl hgt h1
 have hμ1:μG {x:ℝ | L<(Ry x 0:ℝ)}=μG ({x:ℝ | L<(Ry x 0:ℝ)}∩Ioo (0:ℝ) 1):=by
  apply measure_congr;filter_upwards [JS] with x hx;exact propext ⟨fun h=>⟨h,hx⟩,fun h=>h.1⟩
 rw [hμ1];have H3:0 < log 2:=YO (by norm_num)
 have H4:μG ({x:ℝ | L<(Ry x 0:ℝ)}∩Ioo (0:ℝ) 1) <=
  ENNReal.ofReal ((log 2)⁻¹)*volume (Ioo (0:ℝ) (1/L)) :=
  (Jv Set.inter_subset_right).trans (Q0 (KO H2) zero_le)
 have H5:=Zu (by rw [YG];exact ENNReal.mul_ne_top Zr Zr) H4
 rw [YG,Fr,ENNReal.toReal_mul,Zt (by positivity),
  Zt (by positivity)] at H5
 have H6:(log 2)⁻¹<=2:=by
  rw [inv_le_comm₀ H3 (by norm_num)];linarith [Je]
 exact H5.trans (by calc (log 2)⁻¹*(1/L)<=2*(1/L):=Q1 H6 (by positivity)
  _ = 2/L:=by ring)
lemma Ve {L:ℝ} (hL:0<=L) :
 ∫ x,(if (Ry x 0:ℝ)<=L then ((Ry x 0:ℝ))^2 else 0) ∂μG<=2*L:=by
 let u (a:ℕ):ℝ:=if (a:ℝ)<=L then (a:ℝ)^2 else 0
 have H0:Integrable (fun x=>u (Ry x 0)) μG:=by
  refine ZS ((ZM (f:=u)).comp (Ue 0)).aestronglyMeasurable (L^2) ?_
  filter_upwards with x;dsimp only [u];split_ifs with h
  . rw [YF,KT (Wq _)];nlinarith [Y5 (α:=ℝ) (Ry x 0)]
  . simp;positivity
 change ∫ x,u (Ry x 0) ∂μG<=2*L;rw [Vc H0]
 have H1:∀ a:ℕ,⌊L⌋₊<=a->u (a+1)*(μG (RI [a+1])).toReal=0:=by
  intro a ha
  have H2:L<((a+1:ℕ):ℝ):=by
   have:(⌊L⌋₊:ℝ)<=(a:ℝ):=by exact_mod_cast ha
   have H3:=Yb L;push_cast;linarith
  dsimp only [u];rw [if_neg (not_le.mpr H2),Fv]
 rw [tsum_eq_sum (s:=range ⌊L⌋₊) (fun a ha=>H1 a (by simpa [QT] using ha))];have H4:0 < log 2:=YO (by norm_num)
 have H5:(log 2)⁻¹<=2:=by
  rw [inv_le_comm₀ H4 (by norm_num)];linarith [Je]
 calc
  ∑ a∈range ⌊L⌋₊,u (a+1)*(μG (RI [a+1])).toReal
   <= ∑ _a∈range ⌊L⌋₊,(2:ℝ):=by
    apply Qa;intro a _;dsimp only [u];split_ifs with h
    . have H6:=(Vu (a:=a+1) (by omega)).2
      calc
       ((a+1:ℕ):ℝ)^2*(μG (RI [a+1])).toReal
        <= ((a+1:ℕ):ℝ)^2*(1/(log 2*((a+1:ℕ):ℝ)*(((a+1:ℕ):ℝ)+2))) :=
         Q0 H6 (Wq _)
       _ <= (log 2)⁻¹:=by
        rw [mul_one_div,Wc (by positivity)]
        rw [show (log 2)⁻¹*(log 2*((a+1:ℕ):ℝ)*(((a+1:ℕ):ℝ)+2)) =
         ((a+1:ℕ):ℝ)*(((a+1:ℕ):ℝ)+2) by field_simp [H4.ne']]
        nlinarith
       _ <= 2:=H5
    . norm_num
  _ = 2*(⌊L⌋₊:ℝ):=by simp [Fo]
  _ <= 2*L:=Q0 (Ya hL) (by norm_num)
lemma VK {L₁ L₂:ℝ} (hL1:1<=L₁) (h12:L₁<=L₂) :
 ∫ x,(if L₁<(Ry x 0:ℝ)∧(Ry x 0:ℝ)<=L₂ then (Ry x 0:ℝ) else 0) ∂μG <=
  2*log (L₂/L₁)+2:=by
 let u (a:ℕ):ℝ:=if L₁<(a:ℝ)∧(a:ℝ)<=L₂ then (a:ℝ) else 0
 have H0:Integrable (fun x=>u (Ry x 0)) μG:=by
  refine ZS ((ZM (f:=u)).comp (Ue 0)).aestronglyMeasurable L₂ ?_
  filter_upwards with x;dsimp only [u];split_ifs with h
  . rw [YF,KT (Y5 _)];exact h.2
  . rw [YF,W5];linarith
 change ∫ x,u (Ry x 0) ∂μG<=2*log (L₂/L₁)+2;rw [Vc H0]
 have H1:∀ a:ℕ,⌊L₂⌋₊<=a->u (a+1)*(μG (RI [a+1])).toReal=0:=by
  intro a ha
  have H2:L₂<((a+1:ℕ):ℝ):=by
   have:(⌊L₂⌋₊:ℝ)<=(a:ℝ):=by exact_mod_cast ha
   have H3:=Yb L₂;push_cast;linarith
  dsimp only [u];rw [if_neg (fun hc=>(not_le.mpr H2) hc.2),Fv]
 rw [tsum_eq_sum (s:=range ⌊L₂⌋₊) (fun a ha=>H1 a (by simpa [QT] using ha))];have H4:0 < log 2:=YO (by norm_num)
 have H5:(log 2)⁻¹<=2:=by
  rw [inv_le_comm₀ H4 (by norm_num)];linarith [Je]
 have H6 (a:ℕ):u (a+1)*(μG (RI [a+1])).toReal <=
  if ⌊L₁⌋₊<=a then 2*(log ((a:ℝ)+3)-log ((a:ℝ)+2)) else 0:=by
  dsimp only [u]
  by_cases hcond:L₁<((a+1:ℕ):ℝ)∧((a+1:ℕ):ℝ)<=L₂
  . have H7:⌊L₁⌋₊<=a:=by
     by_contra H3;push Not at H3
     have:((a+1:ℕ):ℝ)<=L₁ :=
      (by exact_mod_cast (show a+1<=⌊L₁⌋₊ by omega):((a+1:ℕ):ℝ)<=(⌊L₁⌋₊:ℝ)).trans (Ya (by linarith))
     linarith [hcond.1]
    rw [if_pos hcond,if_pos H7];have H8:=(Vu (a:=a+1) (by omega)).2
    have H9:1/((a:ℝ)+3)<=log ((a:ℝ)+3)-log ((a:ℝ)+2):=by
     have h1:=Z1 (show 0<((a:ℝ)+2)/((a:ℝ)+3) by positivity);rw [YW (by positivity) (by positivity)] at h1
     have h2:((a:ℝ)+2)/((a:ℝ)+3)-1=-(1/((a:ℝ)+3)):=by field_simp;ring
     linarith
    calc
     ((a+1:ℕ):ℝ)*(μG (RI [a+1])).toReal
      <= ((a+1:ℕ):ℝ)*(1/(log 2*((a+1:ℕ):ℝ)*(((a+1:ℕ):ℝ)+2))) :=
       Q0 H8 (Y5 _)
     _ = (log 2)⁻¹*(1/((a:ℝ)+3)):=by push_cast;field_simp [H4.ne'];ring
     _ <= 2*(1/((a:ℝ)+3)):=Q1 H5 (by positivity)
     _ <= 2*(log ((a:ℝ)+3)-log ((a:ℝ)+2)) :=
      Q0 H9 (by norm_num)
  . rw [if_neg hcond,Fv]
    split_ifs
    . linarith [YX (by positivity:(0:ℝ)<(a:ℝ)+2) (by linarith:(a:ℝ)+2<=(a:ℝ)+3)]
    . exact Fk
 calc
  ∑ a∈range ⌊L₂⌋₊,u (a+1)*(μG (RI [a+1])).toReal
   <= ∑ a∈range ⌊L₂⌋₊,
    (if ⌊L₁⌋₊<=a then 2*(log ((a:ℝ)+3)-log ((a:ℝ)+2)) else 0) :=
    Qa fun a _=>H6 a
  _ = ∑ a∈Finset.Ico ⌊L₁⌋₊ ⌊L₂⌋₊,2*(log ((a:ℝ)+3)-log ((a:ℝ)+2)):=by
   rw [<- QH];congr 1;ext a;simp [QP,QT,and_comm]
  _ = 2*(log ((⌊L₂⌋₊:ℝ)+2)-log ((⌊L₁⌋₊:ℝ)+2)):=by
   rw [<- Qw];congr 1
   have Ha:∀ n:ℕ,⌊L₁⌋₊<=n ->
    ∑ a∈Finset.Ico ⌊L₁⌋₊ n,(log ((a:ℝ)+3)-log ((a:ℝ)+2)) =
     log ((n:ℝ)+2)-log ((⌊L₁⌋₊:ℝ)+2):=by
    intro n hn;induction n,hn using Yw with
    | base=>simp
    | succ n hn ih=>rw [QE hn,ih];push_cast;ring
   exact Ha ⌊L₂⌋₊ (Yd h12)
  _ <= 2*log (L₂/L₁)+2:=by
   have Hb:0 < L₂:=by linarith
   have Hc:((⌊L₂⌋₊:ℝ)+2)/((⌊L₁⌋₊:ℝ)+2)<=2*(L₂/L₁):=by
    have Hd:L₁<(⌊L₁⌋₊:ℝ)+1:=Yb L₁;have He:(⌊L₂⌋₊:ℝ)<=L₂:=Ya (by linarith);rw [Wc (by positivity)]
    rw [show 2*(L₂/L₁)*((⌊L₁⌋₊:ℝ)+2)=(2*L₂*((⌊L₁⌋₊:ℝ)+2))/L₁ by ring,
     Wd (by positivity)]
    nlinarith
   rw [<- YW (by positivity) (by positivity)];have Hf:=YX (by positivity) Hc;rw [YS (by norm_num) (by positivity)] at Hf;linarith [JA]
def Rl:ℝ:=∫ x,(-log x) ∂μG
lemma Up (k:ℕ):((k:ℝ)+1)^2*(1/2:ℝ)^k<=6*(3/4:ℝ)^k:=by
 induction k with
 | zero=>norm_num
 | succ k ih =>
  by_cases hk:k<4
  . interval_cases k <;> norm_num
  . have H0:(4:ℝ)<=(k:ℝ):=by exact_mod_cast Nat.le_of_not_lt hk
    have H1:((k:ℝ)+2)^2<=(3/2:ℝ)*((k:ℝ)+1)^2:=by nlinarith
    push_cast
    rw [show (((k:ℝ)+1)+1)^2=((k:ℝ)+2)^2 by ring,
     show (1/2:ℝ)^(k+1)=(1/2:ℝ)^k*(1/2) by rw [Fw],
     show (3/4:ℝ)^(k+1)=(3/4:ℝ)^k*(3/4) by rw [Fw]]
    calc
     ((k:ℝ)+2)^2*((1/2:ℝ)^k*(1/2))
      <= ((3/2:ℝ)*((k:ℝ)+1)^2)*((1/2:ℝ)^k*(1/2)) :=
       Q1 H1 (by positivity)
     _ = (3/4:ℝ)*(((k:ℝ)+1)^2*(1/2:ℝ)^k):=by ring
     _ <= (3/4:ℝ)*(6*(3/4:ℝ)^k):=Q0 ih (by norm_num)
     _ = 6*((3/4:ℝ)^k*(3/4)):=by ring
lemma VV:Integrable (fun x:ℝ=>(-log x)^2) μG ∧
 ∫ x,(-log x)^2 ∂μG<=48:=by
 have H0:IntegrableOn (fun x:ℝ=>(-log x)^2) (Ioo (0:ℝ) 1) volume ∧
  ∫ x in Ioo (0:ℝ) 1,(-log x)^2<=24:=by
  let S (k:ℕ):Set ℝ:=Ioc (exp (-((k:ℝ)+1))) (exp (-(k:ℝ)))
  have H1 (k:ℕ):MeasurableSet (S k):=ZW
  have H2:Pairwise fun i j=>Disjoint (S i) (S j):=by
   intro i j hij;rw [ZF];intro x hi hj;rcases lt_or_gt_of_ne hij with hlt | hgt
   . have H3:(i:ℝ)+1<=(j:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hlt
     linarith [hi.1,hj.2,Z9.mpr (show -(j:ℝ)<=-((i:ℝ)+1) by linarith)]
   . have H3:(j:ℝ)+1<=(i:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hgt
     linarith [hi.2,hj.1,Z9.mpr (show -(i:ℝ)<=-((j:ℝ)+1) by linarith)]
  have H4:(⋃ k:ℕ,S k)=Ioc (0:ℝ) 1:=by
   ext x;simp only [ZK,S,Set.mem_Ioc];constructor
   . rintro ⟨k,h1,h2⟩
     exact ⟨lt_trans (Z6 _) h1,h2.trans (Zb.mpr (by linarith [Y5 (α:=ℝ) k]))⟩
   . rintro ⟨Ha,Hb⟩
     refine ⟨⌊-log x⌋₊,?_,?_⟩
     . have h1:=Yb (-log x)
       rw [<- YZ (Z6 _) Ha,YU];linarith
     . have h1:=Ya (neg_nonneg.mpr (YQ Ha.le Hb))
       rw [<- YY Ha (Z6 _),YU];linarith
  have H5:exp (-1:ℝ)<=1/2:=by
   have h1:(2:ℝ) < exp 1:=by linarith [Real.add_one_lt_exp (one_ne_zero:(1:ℝ)≠0)]
   rw [Real.exp_neg,FA,inv_le_inv₀ (Z6 1) (by norm_num)];exact h1.le
  have H6:HasSum (fun k:ℕ=>6*(3/4:ℝ)^k) 24:=by
   have h1:=(hasSum_geometric_of_lt_one (by norm_num:(0:ℝ)<=3/4) (by norm_num:(3/4:ℝ)<1)).mul_left 6;norm_num at h1;exact h1
  have H7 (k:ℕ):IntegrableOn (fun x:ℝ=>(-log x)^2) (S k) volume ∧
   ∫ x in S k,‖(-log x)^2‖<=6*(3/4:ℝ)^k:=by
   have H8:volume (S k) < ⊤:=by rw [YI];exact Zs
   have H9:∀ x∈S k,‖(-log x)^2‖<=((k:ℝ)+1)^2:=by
    intro x hx;have Ha:0 < x:=lt_trans (Z6 _) hx.1;have Hb:x<=1:=hx.2.trans (Zb.mpr (by linarith [Y5 (α:=ℝ) k]));have Hc:0<=-log x:=neg_nonneg.mpr (YQ Ha.le Hb)
    have Hd:-log x<=(k:ℝ)+1:=by
     have:=Real.log_lt_log (Z6 _) hx.1;rw [YU] at this;linarith
    rw [YF,KT (Wq _)];nlinarith
   have hI:IntegrableOn (fun x:ℝ=>(-log x)^2) (S k) volume :=
    ZR H8 (by fun_prop:Measurable fun x:ℝ=>(-log x)^2).aestronglyMeasurable
     (((k:ℝ)+1)^2) (by filter_upwards [Kx (H1 k)] with x hx;exact H9 x hx)
   refine ⟨hI,?_⟩
   calc
    ∫ x in S k,‖(-log x)^2‖
     <= ∫ _x in S k,((k:ℝ)+1)^2:=K6 hI.norm (Kh H8.ne) (H1 k) H9
    _ = ((k:ℝ)+1)^2*(volume (S k)).toReal:=by rw [K5,Wv,Fo];rfl
    _ <= ((k:ℝ)+1)^2*(1/2:ℝ)^k:=by
     apply Q0 _ (Wq _);rw [YI,Zt (Ws.mpr (Z9.mpr (by linarith)))]
     calc
      exp (-(k:ℝ))-exp (-((k:ℝ)+1))
       <= exp (-(k:ℝ)):=sub_le_self _ (Z6 _).le
      _ = (exp (-1:ℝ))^k:=by rw [<- Z7];congr 1;ring
      _ <= (1/2:ℝ)^k:=pow_le_pow_left₀ (Z6 _).le H5 k
    _ <= 6*(3/4:ℝ)^k:=Up k
  have He:IntegrableOn (fun x:ℝ=>(-log x)^2) (Ioc (0:ℝ) 1) volume:=by
   rw [<- H4]
   exact V0 H1 H2
    (by fun_prop:Measurable fun x:ℝ=>(-log x)^2).aestronglyMeasurable
    (fun k=>(H7 k).1)
    (Summable.of_nonneg_of_le (fun _=>Ks fun _=>FH _) (fun k=>(H7 k).2) H6.summable)
  have Hf:∫ x in Ioc (0:ℝ) 1,(-log x)^2<=24:=by
   rw [<- H4,integral_iUnion H1 H2 (by rwa [H4]),<- H6.tsum_eq];apply Summable.tsum_le_tsum _ (hasSum_integral_iUnion H1 H2 (by rwa [H4])).summable H6.summable;intro k
   have h2:∫ x in S k,‖(-log x)^2‖=∫ x in S k,(-log x)^2 :=
    K9 (H1 k) (fun x _=>by rw [YF,KT (Wq _)])
   linarith [(H7 k).2]
  rw [Q5] at Hf;exact ⟨VM.mp He,Hf⟩
 have Hg:0 < log 2:=YO (by norm_num)
 have Hh:(log 2)⁻¹<=2:=by
  rw [inv_le_comm₀ Hg (by norm_num)];linarith [Je]
 have hμInt:Integrable (fun x:ℝ=>(-log x)^2) μG :=
  V5.mp (VZ.mpr H0.1)
 refine ⟨hμInt,?_⟩;rw [Jq]
 calc
  ∫ x in Ioo (0:ℝ) 1,((1+x)*log 2)⁻¹*(-log x)^2
   <= ∫ x in Ioo (0:ℝ) 1,(2:ℝ)*(-log x)^2:=by
    apply K6 (UC.mp hμInt) (H0.1.const_mul 2) ZU;intro x hx
    have Hi:0<1+x:=by linarith [hx.1]
    have h1:((1+x)*log 2)⁻¹<=(log 2)⁻¹ :=
     (inv_le_inv₀ (by positivity) Hg).mpr (by nlinarith [hx.1])
    exact Q1 (by linarith) (Wq _)
  _ = 2*∫ x in Ioo (0:ℝ) 1,(-log x)^2:=Kj _ _
  _ <= 48:=by linarith [H0.2]
lemma Xy:Integrable (fun x:ℝ=>-log x) μG:=by
 refine ZT ((Ki (1:ℝ)).add VV.1)
  (by fun_prop:Measurable fun x:ℝ=>-log x).aestronglyMeasurable ?_
 filter_upwards [JS] with x hx
 have H0:0<=-log x:=neg_nonneg.mpr (YQ hx.1.le hx.2.le);dsimp only [Pi.add_apply];rw [YF,KT H0];nlinarith [Wq (-log x-1)]
lemma JO:(1/8:ℝ)<=Rl:=by
 have H0:Ioo (1/4:ℝ) (1/2)⊆Ioo (0:ℝ) 1:=fun x hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩
 have H1:0 < log 2:=YO (by norm_num);unfold Rl;rw [Jq];have H2:=UC.mp Xy
 calc
  (1/8:ℝ)=∫ _x in Ioo (1/4:ℝ) (1/2),(1/2:ℝ):=by
   rw [K5,Wv];change (1/8:ℝ)=(volume (Ioo (1/4:ℝ) (1/2))).toReal*(1/2);rw [YG,Zt (by norm_num)];norm_num
  _ <= ∫ x in Ioo (1/4:ℝ) (1/2),((1+x)*log 2)⁻¹*(-log x):=by
   apply K6 (Kh vIoo)
    (H2.mono_set H0) ZU
   intro x hx
   have H3:0<1+x:=by linarith [hx.1]
   have H4:log 2<=-log x:=by
    have:=YX (by linarith [hx.1]) hx.2.le
    rw [YW one_ne_zero (by norm_num),YV,zero_sub] at this;linarith
   have hd:(2*log 2)⁻¹<=((1+x)*log 2)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
     (Q1 (by linarith [hx.2]) H1.le)
   calc
    (1/2:ℝ)=(2*log 2)⁻¹*log 2:=by field_simp [H1.ne']
    _ <= ((1+x)*log 2)⁻¹*(-log x) :=
     W9 hd H4 H1.le (by positivity)
  _ <= ∫ x in Ioo (0:ℝ) 1,((1+x)*log 2)⁻¹*(-log x):=by
   apply K7 H2 _ (Fh H0)
   filter_upwards [Kx ZU] with x hx
   have H3:0<1+x:=by linarith [hx.1]
   show 0<=((1+x)*log 2)⁻¹*(-log x)
   exact Wa (by positivity) (neg_nonneg.mpr (YQ hx.1.le hx.2.le))
lemma Xj (M:ℕ) {g:ℝ->ℝ} {Ψ:List ℕ->ℝ}
 (hg_m:Measurable g)
 (hg_const:∀ w,Ri w->w.length=M->∀ x∈RI w,g x=Ψ w)
 (hg_int:Integrable g μG) (hg_sq_int:Integrable (fun x=>(g x)^2) μG)
 (hg_mean:∫ x,g x ∂μG=0) (R:ℕ) :
 Integrable (fun x=>(∑ k∈range R,g (RJ^[k] x))^2) μG ∧
 ∫ x,(∑ k∈range R,g (RJ^[k] x))^2 ∂μG <=
  ((2*(M:ℝ)+1+96)*((∫ x,(g x)^2 ∂μG)+(∫ x,|g x| ∂μG)^2+1))*(R:ℝ):=by
 let Cg:ℝ:=(∫ x,(g x)^2 ∂μG)+(∫ x,|g x| ∂μG)^2+1
 have H0:0 < Cg:=by
  have h1:0<=∫ x,(g x)^2 ∂μG:=Ks (f:=fun x=>(g x)^2) fun x=>Wq (g x);linarith [Wq (∫ x,|g x| ∂μG)]
 have H1 (i j:ℕ):Integrable (fun x=>g (RJ^[i] x)*g (RJ^[j] x)) μG ∧
  |∫ x,g (RJ^[i] x)*g (RJ^[j] x) ∂μG| <=
   if i<=j+M∧j<=i+M then Cg
   else 8*Cg*(5/6:ℝ)^(max i j-min i j-M):=by
  have H2:Integrable (fun x=>(g (RJ^[i] x))^2) μG:=by
   simpa [Function.comp_def] using (Vb i).integrable_comp_of_integrable hg_sq_int
  have H3:Integrable (fun x=>(g (RJ^[j] x))^2) μG:=by
   simpa [Function.comp_def] using (Vb j).integrable_comp_of_integrable hg_sq_int
  have H4:Integrable (fun x=>g (RJ^[i] x)*g (RJ^[j] x)) μG:=by
   have hm:AEStronglyMeasurable (fun x=>g (RJ^[i] x)*g (RJ^[j] x)) μG :=
    ((hg_m.comp (Xr i)).mul (hg_m.comp (Xr j))).aestronglyMeasurable
   refine ZT (H2.add H3) hm ?_
   filter_upwards with x;dsimp only [Pi.add_apply];rw [YF,W0]
   nlinarith [Wq (|g (RJ^[i] x)| - |g (RJ^[j] x)|),sq_abs (g (RJ^[i] x)),sq_abs (g (RJ^[j] x))]
  refine ⟨H4,?_⟩
  split_ifs with hnear
  . calc
     |∫ x,g (RJ^[i] x)*g (RJ^[j] x) ∂μG|
      <= ∫ x,|g (RJ^[i] x)*g (RJ^[j] x)| ∂μG:=Q4
     _ <= ∫ x,((g (RJ^[i] x))^2+(g (RJ^[j] x))^2)/2 ∂μG:=by
      apply Kr H4.abs ((H2.add H3).div_const 2)
      filter_upwards with x;dsimp only [Pi.add_apply];rw [W0]
      nlinarith [Wq (|g (RJ^[i] x)| - |g (RJ^[j] x)|),sq_abs (g (RJ^[i] x)),sq_abs (g (RJ^[j] x))]
     _ = ∫ x,(g x)^2 ∂μG:=by
      rw [integral_div,Ko H2 H3,
       XS hg_sq_int.aestronglyMeasurable i,
       XS hg_sq_int.aestronglyMeasurable j];ring
     _ <= Cg:=by linarith [Wq (∫ x,|g x| ∂μG)]
  . clear H2 H3 H4
    wlog hle:i<=j generalizing i j
    . have H5:(fun x=>g (RJ^[i] x)*g (RJ^[j] x)) =
       (fun x=>g (RJ^[j] x)*g (RJ^[i] x)):=by ext x;ring
      rw [H5,max_comm,min_comm];exact this j i (fun h=>hnear ⟨h.2,h.1⟩) (by omega)
    have H6:i+M < j:=by omega
    have H7:M+(j-i-M)=j-i:=by omega
    have H8:∫ x,g (RJ^[i] x)*g (RJ^[j] x) ∂μG =
     ∫ x,g x*g (RJ^[M+(j-i-M)] x) ∂μG:=by
     have H9:AEStronglyMeasurable (fun x=>g x*g (RJ^[j-i] x)) μG :=
      (hg_m.mul (hg_m.comp (Xr (j-i)))).aestronglyMeasurable
     have h1:=XS H9 i
     have h2:(fun x=>g (RJ^[i] x)*g (RJ^[j-i] (RJ^[i] x))) =
      (fun x=>g (RJ^[i] x)*g (RJ^[j] x)):=by
      ext x;simp [<- Fb,show j-i+i=j by omega]
     rw [h2] at h1;rw [h1,H7]
    rw [H8];have Ha:=(XJ M (j-i-M) hg_const hg_int hg_int).2;rw [hg_mean,Fv,Fr] at Ha;rw [max_eq_right hle,min_eq_left hle]
    calc
     |∫ x,g x*g (RJ^[M+(j-i-M)] x) ∂μG|
      <= 8*(5/6:ℝ)^(j-i-M)*(∫ x,|g x| ∂μG)*(∫ u,|g u| ∂μG):=Ha
     _ = 8*(∫ x,|g x| ∂μG)^2*(5/6:ℝ)^(j-i-M):=by ring
     _ <= 8*Cg*(5/6:ℝ)^(j-i-M):=by
      have h0:0<=∫ x,(g x)^2 ∂μG:=Ks (f:=fun x=>(g x)^2) fun x=>Wq (g x)
      have h1:(∫ x,|g x| ∂μG)^2<=Cg:=by linarith
      have h2:0<=(5/6:ℝ)^(j-i-M):=by positivity
      nlinarith
 have Hb (x:ℝ):(∑ k∈range R,g (RJ^[k] x))^2 =
  ∑ i∈range R,∑ j∈range R,g (RJ^[i] x)*g (RJ^[j] x):=by
  rw [sq,Qx];apply Qf rfl;intro i _;rw [Qw]
 have Hc:Integrable (fun x=>(∑ k∈range R,g (RJ^[k] x))^2) μG:=by
  have:(fun x=>(∑ k∈range R,g (RJ^[k] x))^2) =
   fun x=>∑ i∈range R,∑ j∈range R,g (RJ^[i] x)*g (RJ^[j] x):=funext Hb
  rw [this];exact Kf _ fun i _=>Kf _ fun j _=>(H1 i j).1
 refine ⟨Hc,?_⟩;simp_rw [Hb];rw [Ke _ (fun i _=>Kf _ (fun j _=>(H1 i j).1))]
 calc
  ∑ i∈range R,∫ x,∑ j∈range R,g (RJ^[i] x)*g (RJ^[j] x) ∂μG
   = ∑ i∈range R,∑ j∈range R,∫ x,g (RJ^[i] x)*g (RJ^[j] x) ∂μG :=
    Qf rfl fun i _=>Ke _ fun j _=>(H1 i j).1
  _ <= ∑ i∈range R,∑ j∈range R,|∫ x,g (RJ^[i] x)*g (RJ^[j] x) ∂μG| :=
   Qa fun _ _=>Qa fun _ _=>FW _
  _ <= ∑ _i∈range R,((2*(M:ℝ)+1+96)*Cg):=by
   apply Qa;intro i _
   let L0:Finset ℕ:=(range R).filter (fun j=>i<=j+M∧j<=i+M)
   let L1:Finset ℕ:=(range R).filter (fun j=>i+M < j)
   let L2:Finset ℕ:=(range R).filter (fun j=>j+M < i)
   have Hd:∑ j∈range R,|∫ x,g (RJ^[i] x)*g (RJ^[j] x) ∂μG| <=
    (∑ _j∈L0,Cg)+(∑ j∈L1,8*Cg*(5/6:ℝ)^(j-(i+M))) +
    (∑ j∈L2,8*Cg*(5/6:ℝ)^(i-(j+M))):=by
    rw [<- Qp (range R) (fun j=>i<=j+M∧j<=i+M)]
    have h1:∑ j∈L0,|∫ x,g (RJ^[i] x)*g (RJ^[j] x) ∂μG| <= ∑ _j∈L0,Cg :=
     Qa fun j hj=>by
      have hb:=(H1 i j).2;rw [if_pos (QS.mp hj).2] at hb;exact hb
    have He:(range R).filter (fun j=>¬(i<=j+M∧j<=i+M))=L1∪L2:=by
     ext j;simp only [L1,L2,QS,QQ];constructor
     . intro ⟨hj,hnot⟩;by_cases h:i+M < j
       . left;exact ⟨hj,h⟩
       . right;exact ⟨hj,by omega⟩
     . rintro (⟨hj,h⟩ | ⟨hj,h⟩) <;> exact ⟨hj,by omega⟩
    have Hf:Disjoint L1 L2:=by
     rw [QV];intro j h1 h2
     have:=(QS.mp h1).2;have:=(QS.mp h2).2;omega
    rw [He,Qm Hf]
    have h2:∑ j∈L1,|∫ x,g (RJ^[i] x)*g (RJ^[j] x) ∂μG| <=
     ∑ j∈L1,8*Cg*(5/6:ℝ)^(j-(i+M)) :=
     Qa fun j hj=>by
      have Hg:=(QS.mp hj).2;have hb:=(H1 i j).2;rw [if_neg (by omega),show max i j-min i j-M=j-(i+M) by omega] at hb;exact hb
    have h3:∑ j∈L2,|∫ x,g (RJ^[i] x)*g (RJ^[j] x) ∂μG| <=
     ∑ j∈L2,8*Cg*(5/6:ℝ)^(i-(j+M)) :=
     Qa fun j hj=>by
      have Hg:=(QS.mp hj).2;have hb:=(H1 i j).2;rw [if_neg (by omega),show max i j-min i j-M=i-(j+M) by omega] at hb;exact hb
    linarith
   have Hh:(L0.card:ℝ)<=2*(M:ℝ)+1:=by
    have Hi:L0⊆Finset.Icc (i-M) (i+M):=fun j hj=>by
     have:=(QS.mp hj).2;simp only [QO];omega
    have Hj:L0.card<=2*M+1 :=
     (QI Hi).trans (by rw [Yh];omega)
    exact_mod_cast Hj
   have Hk:HasSum (fun k:ℕ=>(5/6:ℝ)^k) 6:=by
    have h1:=hasSum_geometric_of_lt_one (by norm_num:(0:ℝ)<=5/6) (by norm_num:(5/6:ℝ)<1);norm_num at h1;exact h1
   have Hl:∑ j∈L1,8*Cg*(5/6:ℝ)^(j-(i+M))<=8*Cg*6:=by
    rw [<- Qw];apply Q0 _ (by positivity)
    have Hm:Set.InjOn (fun j=>j-(i+M)) (L1:Set ℕ):=fun a ha b hb hab=>by
     dsimp only at hab
     have:=(QS.mp ha).2;have:=(QS.mp hb).2;omega
    rw [<- Ql (f:=fun k=>(5/6:ℝ)^k) (g:=fun j=>j-(i+M)) Hm];exact (Hk.summable.sum_le_tsum _ (fun _ _=>by positivity)).trans_eq Hk.tsum_eq
   have Hn:∑ j∈L2,8*Cg*(5/6:ℝ)^(i-(j+M))<=8*Cg*6:=by
    rw [<- Qw];apply Q0 _ (by positivity)
    have Hm:Set.InjOn (fun j=>i-(j+M)) (L2:Set ℕ):=fun a ha b hb hab=>by
     dsimp only at hab
     have:=(QS.mp ha).2;have:=(QS.mp hb).2;omega
    rw [<- Ql (f:=fun k=>(5/6:ℝ)^k) (g:=fun j=>i-(j+M)) Hm];exact (Hk.summable.sum_le_tsum _ (fun _ _=>by positivity)).trans_eq Hk.tsum_eq
   rw [Qb,Ww] at Hd;nlinarith
  _ = ((2*(M:ℝ)+1+96)*Cg)*(R:ℝ):=by simp [Fo]
theorem JT {z:ℝ} (hε:0 < z) :
 Tendsto (fun R:ℕ =>
  (μG {o:ℝ | z < |(-log (RH o (R-1)))/(R:ℝ)-Rl|}).toReal)
  atTop (𝓝 0):=by
 obtain ⟨m,hm⟩:∃ m:ℕ,(2:ℝ)/(4:ℝ)^m<=z/4:=by
  have H0:Tendsto (fun k:ℕ=>(2:ℝ)*(1/4:ℝ)^k) atTop (𝓝 0):=by
   simpa using (KE (by norm_num:(0:ℝ)<=1/4)
    (by norm_num:(1/4:ℝ)<1)).const_mul 2
  obtain ⟨m,hm⟩:=(H0.eventually (KK (by positivity:(0:ℝ) < z/4))).exists
  exact ⟨m,by simpa [Wy,FA,inv_pow] using hm.le⟩
 let M:ℕ:=2*m+1
 let Φ (w:List ℕ):ℝ :=
  match w with
  | []=>0
  | a :: w'=>log ((a:ℝ)+(RE w').mobius (1/2))
 let fM (x:ℝ):ℝ:=Φ (Rt x M)
 have H1 (x:ℝ) (hirr:Irrational x) (hx:x∈Ioo (0:ℝ) 1) :
  |(-log x)-fM x| <= 1/(4:ℝ)^m:=by
  have H2:=Ur hirr hx 0;change (Ry x 0:ℝ)+RJ x=x⁻¹ at H2
  have H3:-log x=log ((Ry x 0:ℝ)+RJ x):=by rw [<- YT,<- H2]
  have H4:fM x=log ((Ry x 0:ℝ)+(RE (Rt (RJ x) (2*m))).mobius (1/2)):=by
   dsimp only [fM];rw [JN x (2*m)]
  rw [H3,H4]
  let w':=Rt (RJ x) (2*m)
  have hT:=Jp hirr;have H5:=Uy hirr;have H6:Ri w':=Uj H5 hT (2*m)
  have H7:RJ x=(RE w').mobius (RJ^[2*m] (RJ x)) :=
   (UI H5 hT (2*m)).symm
  have hu:=XZ H5 hT (2*m)
  have hv:(1/2:ℝ)∈Ioo (0:ℝ) 1:=⟨by norm_num,by norm_num⟩
  have H8:|RJ x-(RE w').mobius (1/2)| <= 1/(4:ℝ)^m:=by
   rw [H7,Uk H6 hu.1.le hv.1.le]
   have H9:(2:ℝ)^m<=((RE w').d:ℝ):=by
    have hq:=Xd H6
    have Ha:w'.length/2=m:=by simp [w',Jc]
    rw [Ha] at hq;exact_mod_cast hq
   have Hb:(0:ℝ)<((RE w').d:ℝ):=Fl (by positivity) H9
   have Hc:(2:ℝ)^m<=((RE w').c:ℝ)*RJ^[2*m] (RJ x)+((RE w').d:ℝ):=by
    have:=hu.1;nlinarith [Y5 (α:=ℝ) (RE w').c]
   have Hd:(2:ℝ)^m<=((RE w').c:ℝ)*(1/2)+((RE w').d:ℝ):=by
    nlinarith [Y5 (α:=ℝ) (RE w').c]
   have He:(4:ℝ)^m<=(((RE w').c:ℝ)*RJ^[2*m] (RJ x)+((RE w').d:ℝ)) *
    (((RE w').c:ℝ)*(1/2)+((RE w').d:ℝ)):=by
    rw [show (4:ℝ)^m=(2:ℝ)^m*(2:ℝ)^m by rw [<- FP];norm_num];exact W9 Hc Hd (by positivity) (Fn (by positivity) Hc)
   have Hf:(0:ℝ)<(4:ℝ)^m:=by positivity
   have Hg:0<(((RE w').c:ℝ)*RJ^[2*m] (RJ x)+((RE w').d:ℝ)) *
    (((RE w').c:ℝ)*(1/2)+((RE w').d:ℝ)) :=
    Fl Hf He
   rw [W1,W0,W2,W3,W4,Fy,Fi,KU Hg];exact Wj Wt (by rw [W6];constructor <;> linarith [hu.1,hu.2]) Hf He
  have Hh:∀ {A B:ℝ},1<=A->1<=B->|log A-log B| <= |A-B| := by
   intro A B hA hB
   wlog hle:B<=A generalizing A B
   . rw [KX,KX A B];exact this hB hA (le_of_not_ge hle)
   rw [KT (Ws.mpr (YX (by linarith) hle)),
    KT (Ws.mpr hle),<- YW (by linarith) (by linarith)]
   have h1:=Z1 (show 0 < A/B by positivity);rw [show A/B-1=(A-B)/B by field_simp] at h1;exact h1.trans (div_le_self (Ws.mpr hle) hB)
  have Hc:(1:ℝ)<=(Ry x 0:ℝ):=by exact_mod_cast Rc hirr hx 0
  have Hi:=Xq H6 hv
  have Hj:=Hh (by linarith [hT.1]:1<=(Ry x 0:ℝ)+RJ x)
   (by linarith [Hi.1]:1<=(Ry x 0:ℝ)+(RE w').mobius (1/2))
  rw [show ((Ry x 0:ℝ)+RJ x)-((Ry x 0:ℝ)+(RE w').mobius (1/2)) =
   RJ x-(RE w').mobius (1/2) by ring] at Hj
  exact Hj.trans H8
 have Hk:∀ w,Ri w->w.length=M->∀ x∈RI w,fM x=Φ w:=by
  intro w hw Ha x hx;obtain ⟨y,hy,rfl⟩:=hx;dsimp only [fM];rw [<- Ha,(V7 hw hy).2]
 have Hl:Measurable fM:=by
  have Hm:Measurable (fun x:ℝ=>(fun i:Fin M=>Ry x i.1)) :=
   K2 _ fun i=>Ue i.1
  have Hn:fM=(fun v:Fin M->ℕ=>Φ (List.ofFn v))∘(fun x:ℝ=>(fun i:Fin M=>Ry x i.1)):=by
   ext x;simp only [Function.comp_apply,fM];congr 1;apply WO
   . simp [Jc,M]
   . intro i h1 h2;simp only [Rt,WS,WR,WP]
  rw [Hn];exact (ZM (f:=fun v:Fin M->ℕ=>Φ (List.ofFn v))).comp Hm
 have Ho:AEStronglyMeasurable fM μG:=Hl.aestronglyMeasurable
 have Hp:Integrable fM μG:=by
  refine ZT (Xy.add (Ki (1:ℝ))) Ho ?_
  filter_upwards [J7,JS] with x hirr hx
  have h1:=H1 x hirr hx;have h4:1/(4:ℝ)^m<=1:=div_le_one_of_le₀ (Wm (by norm_num)) (by positivity);have h0:0<=-log x:=neg_nonneg.mpr (YQ hx.1.le hx.2.le);dsimp only [Pi.add_apply];rw [YF];rw [W6] at h1 ⊢;constructor <;> linarith
 have Hq:Integrable (fun x=>(fM x)^2) μG:=by
  refine ZT ((VV.1.const_mul 2).add (Ki (2:ℝ)))
   (Ho.pow 2) ?_
  filter_upwards [J7,JS] with x hirr hx
  have h1:=H1 x hirr hx;have h4:1/(4:ℝ)^m<=1:=div_le_one_of_le₀ (Wm (by norm_num)) (by positivity);dsimp only [Pi.add_apply];rw [YF,KT (Wq _)]
  have Hr:|fM x-(-log x)| <= 1:=by rw [KX];linarith
  have Hs:(fM x-(-log x))^2<=1:=by nlinarith [W6.mp Hr]
  nlinarith [Wq (fM x-2*(-log x))]
 let μM:ℝ:=∫ x,fM x ∂μG
 let g (x:ℝ):ℝ:=fM x-μM
 have Ht:Measurable g:=Hl.sub ZZ
 have Hu:∀ w,Ri w->w.length=M->∀ x∈RI w,g x=Φ w-μM :=
  fun w hw Ha x hx=>by simp [g,Hk w hw Ha x hx]
 have Hv:Integrable g μG:=Hp.sub (Ki μM)
 have Hw:∫ x,g x ∂μG=0:=by
  dsimp only [g,μM];rw [Kn Hp (Ki _),Kk,KS,Wx,FU]
 have Hx:Integrable (fun x=>(g x)^2) μG:=by
  have Hy:(fun x=>(g x)^2)=fun x=>(fM x)^2-2*μM*fM x+μM^2:=by ext x;dsimp [g];ring
  rw [Hy];exact (Hq.sub (Hp.const_mul _)).add (Ki _)
 have Hz:|Rl-μM| <= 1/(4:ℝ)^m:=by
  dsimp only [Rl,μM];rw [<- Kn Xy Hp]
  calc
   |∫ x,(-log x-fM x) ∂μG|
    <= ∫ x,|-log x-fM x| ∂μG:=Q4
   _ <= ∫ _x,1/(4:ℝ)^m ∂μG:=by
    apply Kr (Xy.sub Hp).abs (Ki _)
    filter_upwards [J7,JS] with x hirr hx;exact H1 x hirr hx
   _ = 1/(4:ℝ)^m:=by rw [Kk,KS,Wx]
 let Cg:ℝ:=(∫ x,(g x)^2 ∂μG)+(∫ x,|g x| ∂μG)^2+1
 have HA (R:ℕ):=Xj M Ht Hu Hv Hx Hw R
 let L0:ℝ:=4*((2*(M:ℝ)+1+96)*Cg)/z^2
 have HB:∀ᶠ R:ℕ in atTop,
  (μG {o:ℝ | z < |(-log (RH o (R-1)))/(R:ℝ)-Rl|}).toReal <=
   L0/(R:ℝ):=by
  filter_upwards [Ku 1] with R hR
  have HC:(0:ℝ)<(R:ℝ):=by exact_mod_cast hR
  have HD:∀ᵐ o ∂μG,
   z < |(-log (RH o (R-1)))/(R:ℝ)-Rl| ->
    z/2 < |(∑ k∈range R,g (RJ^[k] o))/(R:ℝ)| := by
   filter_upwards [J7,JS] with o hirr hα hgt
   have hθ:-log (RH o (R-1))=∑ k∈range R,(-log (RJ^[k] o)):=by
    unfold RH
    rw [show R-1+1=R by omega,Real.log_prod (fun k _=>(XZ hirr hα k).1.ne'),
     <- Qj]
   have HE:|(-log (RH o (R-1)))/(R:ℝ)-Rl -
    (∑ k∈range R,g (RJ^[k] o))/(R:ℝ)| <= 2/(4:ℝ)^m:=by
    rw [hθ,show (∑ k∈range R,(-log (RJ^[k] o)))/(R:ℝ)-Rl -
     (∑ k∈range R,g (RJ^[k] o))/(R:ℝ) =
     (∑ k∈range R,(-log (RJ^[k] o)-fM (RJ^[k] o)))/(R:ℝ) -
     (Rl-μM) by
     simp only [g,Qh,Qb,Qc,Ww]
     field_simp [HC.ne'];ring]
    have h1:|(∑ k∈range R,(-log (RJ^[k] o)-fM (RJ^[k] o)))/(R:ℝ)| <=
     1/(4:ℝ)^m:=by
     rw [W1,KU HC,Wc HC]
     calc
      |∑ k∈range R,(-log (RJ^[k] o)-fM (RJ^[k] o))|
       <= ∑ k∈range R,|-log (RJ^[k] o)-fM (RJ^[k] o)| :=
        Q9 _ _
      _ <= ∑ _k∈range R,(1/(4:ℝ)^m) :=
       Qa fun k _=>H1 (RJ^[k] o) (Xt hirr k)
        (XZ hirr hα k)
      _ = (1/(4:ℝ)^m)*(R:ℝ):=by simp [Fo]
    calc
     _ <= |(∑ k∈range R,(-log (RJ^[k] o)-fM (RJ^[k] o)))/(R:ℝ)| +
      |Rl-μM| := W7 _ _
     _ <= 1/(4:ℝ)^m+1/(4:ℝ)^m:=W8 h1 Hz
     _ = 2/(4:ℝ)^m:=by ring
   have HF:=KY
    ((-log (RH o (R-1)))/(R:ℝ)-Rl)
    ((∑ k∈range R,g (RJ^[k] o))/(R:ℝ))
   linarith
  let S:={o:ℝ | z/2 < |(∑ k∈range R,g (RJ^[k] o))/(R:ℝ)|}
  have hμ_le:(μG {o:ℝ | z < |(-log (RH o (R-1)))/(R:ℝ)-Rl|}).toReal <=
   (μG S).toReal:=Zu (KM _ _) (measure_mono_ae HD)
  refine hμ_le.trans ?_
  have HG:Integrable (fun o=>(∑ k∈range R,g (RJ^[k] o))^2) μG :=
   (HA R).1
  have HH:MeasurableSet S:=by
   have hm:=Qz (range R) fun k _=>Ht.comp (Xr k);exact ZX ZZ (hm.div_const _).norm
  have HI:(z/2)^2*(R:ℝ)^2*(μG S).toReal <=
   ∫ o,(∑ k∈range R,g (RJ^[k] o))^2 ∂μG:=by
   calc
    (z/2)^2*(R:ℝ)^2*(μG S).toReal
     = ∫ _α in S,((z/2)^2*(R:ℝ)^2) ∂μG:=by rw [K5,Wv,Fo];rfl
    _ <= ∫ o in S,(∑ k∈range R,g (RJ^[k] o))^2 ∂μG:=by
     apply K8 (Kh (KM _ _)) HG.integrableOn
     filter_upwards [Kx HH] with o hα
     change z/2 < |(∑ k∈range R,g (RJ^[k] o))/(R:ℝ)| at hα;rw [W1,KU HC,Wf HC] at hα
     have HJ:0<=(z/2)*(R:ℝ):=by positivity
     have HK:=sq_le_sq' (by linarith) hα.le;rw [sq_abs] at HK;linarith
    _ <= ∫ o,(∑ k∈range R,g (RJ^[k] o))^2 ∂μG :=
     Kc HG (Ky _ fun _=>Wq _)
  have Hg:0<(z/2)^2*(R:ℝ)^2:=by positivity
  rw [<- We Hg] at HI
  refine (HI.trans (Q2 (HA R).2 Hg.le)).trans_eq ?_
  dsimp only [L0,Cg];field_simp [HC.ne',hε.ne'];ring
 have HL:Tendsto (fun R:ℕ=>L0/(R:ℝ)) atTop (𝓝 0):=by
  simpa [Wy] using (KA.comp KB).const_mul L0
 exact Q8 Kz HL
  (Fh fun _=>Zv) HB
def RN (o:ℝ) (j r:ℕ):ℕ:=(Rk^[r] (o,j)).2
def cfQ (o:ℝ) (r:ℕ):ℕ:=(RE (Rt o r)).d
def RF (o:ℝ) (r:ℕ):ℕ:=(RE (Rt o r)).c
def RL (o:ℝ):ℕ->ℕ
 | 0=>0
 | r+1=>RL o r+RF o r
def R8 (o:ℝ) (r M:ℕ):ℕ :=
 M*cfQ o r+RF o r*⌈(M:ℝ)*RJ^[r] o⌉₊+RL o r
lemma Ul (o:ℝ) (j r:ℕ):(Rk^[r] (o,j)).1=RJ^[r] o:=by
 induction r with
 | zero=>simp
 | succ r ih =>
  rw [Fc,Fc];dsimp only [Rk,RJ];rw [ih]
lemma Ra (o:ℝ) (j:ℕ):RN o j 0=j:=rfl
lemma R7 (o:ℝ) (j r:ℕ) :
 RN o j (r+1)=⌊RJ^[r] o*(RN o j r:ℝ)⌋₊:=by
 unfold RN;rw [Fc];dsimp only [Rk];rw [Ul]
lemma JJ {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) {j₁ j₂:ℕ}
 (hj:j₁<=j₂) (r:ℕ):RN o j₁ r<=RN o j₂ r:=by
 induction r with
 | zero=>exact hj
 | succ r ih =>
  rw [R7,R7];apply Yd;exact Q0 (by exact_mod_cast ih) (XZ hα h01 r).1.le
lemma Rr (o:ℝ):cfQ o 0=1:=by simp [cfQ,Rt,RE,Mat2N.one]
lemma JZ (o:ℝ):RF o 0=0:=by simp [RF,Rt,RE,Mat2N.one]
lemma R3 (o:ℝ) (r:ℕ):RF o (r+1)=cfQ o r:=by
 simp [RF,cfQ,JG,X0]
lemma Rs (o:ℝ) (r:ℕ):cfQ o (r+1)=RF o r+cfQ o r*Ry o r:=by
 simp [cfQ,RF,JG,X0]
lemma RA {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ):1<=cfQ o r :=
 UX (Uj hα h01 r)
lemma JB {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ) :
 RF o r<=cfQ o r :=
 Xz (Uj hα h01 r)
lemma Jw {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ) :
 2^(r/2)<=cfQ o r:=by
 have h:=Xd (Uj hα h01 r);simpa [cfQ,Jc] using h
lemma Ju {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ) :
 RL o (r+1)<=2*cfQ o r:=by
 induction r using Yq with
 | _ r ih =>
  match r with
  | 0=>simp [RL,JZ,Rr]
  | 1 =>
   have H0:=RA hα h01 1;simp only [RL,JZ,R3,Rr];omega
  | r+2 =>
   have h1:=ih r (by omega)
   have H1:cfQ o r<=cfQ o (r+1):=by
    rw [<- R3];exact JB hα h01 (r+1)
   have hd:1<=Ry o (r+1):=Rc hα h01 (r+1)
   have H2:cfQ o (r+1)+cfQ o r<=cfQ o (r+2):=by
    conv_rhs=>rw [Rs,R3]
    have:cfQ o (r+1)<=cfQ o (r+1)*Ry o (r+1):=Yp _ (by omega)
    omega
   simp only [RL,R3] at h1 ⊢;omega
lemma Uz {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ) :
 RL o r<=2*cfQ o r:=by
 cases r with
 | zero=>simp [RL]
 | succ r =>
  have h1:=Ju hα h01 r
  have h2:cfQ o r<=cfQ o (r+1):=by rw [<- R3];exact JB hα h01 (r+1)
  omega
lemma XH {y:ℝ} (hy:0<=y):(⌊y⌋₊:ℝ)+Int.fract y=y:=by
 have h1:(⌊y⌋₊:ℝ)=(⌊y⌋:ℝ):=by
  rw [<- YD];congr 1;exact YB hy
 rw [h1];exact Yz y
lemma VW {x:ℝ} (hx0:0<=x) (hfrac:0 < Int.fract x) :
 ⌈x⌉₊=⌊x⌋₊+1:=by
 have H0:=XH hx0
 have h1:(⌊x⌋₊:ℝ) < x:=by linarith
 have h2:x<=((⌊x⌋₊+1:ℕ):ℝ):=by push_cast;linarith [Yy x]
 rw [Nat.ceil_eq_iff (by omega)]
 exact ⟨by simpa using h1,h2⟩
lemma UO {o:ℝ} (hα:Irrational o) (r:ℕ) {M:ℕ} (hM:1<=M) :
 0 < Int.fract ((M:ℝ)*RJ^[r] o):=by
 have H0:=Xt hα r
 have H1:(M:ℤ)≠0:=by omega
 have H2:Int.fract ((M:ℝ)*RJ^[r] o)≠0:=by
  intro h0;rw [YE] at h0;obtain ⟨k,hk⟩:=h0
  have h1:(M:ℤ)*RJ^[r] o=(k:ℝ):=by exact_mod_cast hk.symm
  exact (H0.intCast_mul H1).ne_int k (by simpa [Fo] using h1)
 exact Fm (Yx _) H2.symm
theorem JK {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r j:ℕ) :
 ∀ {M:ℕ},1<=M->(M<=RN o j r↔R8 o r M<=j):=by
 induction r with
 | zero =>
  intro M _;simp [Ra,R8,Rr,JZ,RL]
 | succ r ih =>
  intro M hM;have hm:=XZ hα h01 r;have H0:=XZ hα h01 (r+1);have H1:0 < RJ^[r] o:=hm.1;have H2:0 < RJ^[r+1] o:=H0.1;have H3:=Ur hα h01 r;have hd:1<=Ry o r:=Rc hα h01 r
  let M':ℕ:=M*Ry o r+⌈(M:ℝ)*RJ^[r+1] o⌉₊
  have H4:1<=M':=by
   have:1<=M*Ry o r:=Nat.mul_pos hM hd
   omega
  have H5:M<=RN o j (r+1)↔M'<=RN o j r:=by
   rw [R7,Nat.le_floor_iff (by positivity)]
   have h1:(M:ℝ)<=RJ^[r] o*(RN o j r:ℝ) ↔
    (M:ℝ)*(RJ^[r] o)⁻¹<=(RN o j r:ℝ):=by
    constructor
    . intro h
      have:=Q1 h (Wo.mpr hm.1).le
      rwa [Fo (RJ^[r] o),Fp,mul_inv_cancel₀ hm.1.ne',Fj] at this
    . intro h
      have:=Q0 h hm.1.le
      rwa [<- Fp,Fo (RJ^[r] o) (M:ℝ),Fp,mul_inv_cancel₀ hm.1.ne',Fj] at this
   rw [h1,<- H3,FN]
   have h2:(M:ℝ)*(Ry o r:ℝ)+(M:ℝ)*RJ^[r+1] o<=(RN o j r:ℝ) ↔
    M*Ry o r+⌈(M:ℝ)*RJ^[r+1] o⌉₊<=RN o j r:=by
    constructor
    . intro h
      have H6:(M:ℝ)*RJ^[r+1] o<=((RN o j r-M*Ry o r:ℕ):ℝ):=by
       have H7:M*Ry o r<=RN o j r:=by
        have:((M*Ry o r:ℕ):ℝ)<=(RN o j r:ℝ):=by
         push_cast;nlinarith [H0.1,Y5 (α:=ℝ) M]
        exact_mod_cast this
       rw [Y6 H7];push_cast;linarith
      have H8:⌈(M:ℝ)*RJ^[r+1] o⌉₊<=RN o j r-M*Ry o r :=
       Yl.mpr H6
      have H7:M*Ry o r<=RN o j r:=by
       have:((M*Ry o r:ℕ):ℝ)<=(RN o j r:ℝ):=by
        push_cast;nlinarith [H0.1,Y5 (α:=ℝ) M]
       exact_mod_cast this
      omega
    . intro h
      have H8:=Yk ((M:ℝ)*RJ^[r+1] o)
      have H9:((M*Ry o r+⌈(M:ℝ)*RJ^[r+1] o⌉₊:ℕ):ℝ)<=(RN o j r:ℝ):=by
       exact_mod_cast h
      push_cast at H9;linarith
   exact h2
  rw [H5,ih H4]
  have Ha:⌈(M':ℝ)*RJ^[r] o⌉₊=M+1:=by
   have Hb:(Ry o r:ℝ)*RJ^[r] o=1-RJ^[r] o*RJ^[r+1] o:=by
    have Hc:((Ry o r:ℝ)+RJ^[r+1] o)*RJ^[r] o=1:=by
     rw [H3,WB hm.1.ne']
    linarith
   have hM'α:(M':ℝ)*RJ^[r] o =
    (M:ℝ)+RJ^[r] o*((⌈(M:ℝ)*RJ^[r+1] o⌉₊:ℝ)-(M:ℝ)*RJ^[r+1] o):=by
    dsimp only [M'];push_cast;linear_combination (M:ℝ)*Hb
   have Hd:=UO hα (r+1) hM;have He:=VW (by positivity:0<=(M:ℝ)*RJ^[r+1] o) Hd
   have Hf:(⌈(M:ℝ)*RJ^[r+1] o⌉₊:ℝ)-(M:ℝ)*RJ^[r+1] o =
    1-Int.fract ((M:ℝ)*RJ^[r+1] o):=by
    rw [He];push_cast;linarith [XH (by positivity:0<=(M:ℝ)*RJ^[r+1] o)]
   have Hg:0 < RJ^[r] o*(1-Int.fract ((M:ℝ)*RJ^[r+1] o)) :=
    FC hm.1 (by linarith [Yy ((M:ℝ)*RJ^[r+1] o)])
   have Hh:RJ^[r] o*(1-Int.fract ((M:ℝ)*RJ^[r+1] o))<1:=by
    nlinarith [hm.2,Hd]
   rw [Nat.ceil_eq_iff (by omega),hM'α,Hf];push_cast
   exact ⟨by linarith,by linarith⟩
  have Hi:R8 o r M'=R8 o (r+1) M:=by
   unfold R8;rw [Ha,Rs,R3,RL];dsimp only [M'];ring
  rw [Hi]
lemma VY {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1)
 {j r:ℕ} (hj:j < cfQ o r):RN o j r=0:=by
 by_contra hne
 have h1:1<=RN o j r:=Yn hne;have h2:=(JK hα h01 r j Fk).mp h1;unfold R8 at h2;omega
lemma Xl {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ)
 {M₁ M₂:ℕ} (h12:M₁ < M₂):R8 o r M₁ < R8 o r M₂:=by
 unfold R8;have hq:=RA hα h01 r;have hm:=(XZ hα h01 r).1
 have H0:⌈(M₁:ℝ)*RJ^[r] o⌉₊<=⌈(M₂:ℝ)*RJ^[r] o⌉₊ :=
  Ym (Q1 (by exact_mod_cast h12.le) hm.le)
 have H1:M₁*cfQ o r < M₂*cfQ o r:=Nat.mul_lt_mul_of_pos_right h12 (by omega)
 have H2:RF o r*⌈(M₁:ℝ)*RJ^[r] o⌉₊<=RF o r*⌈(M₂:ℝ)*RJ^[r] o⌉₊ :=
  Yt _ H0
 omega
lemma X6 {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ)
 {M:ℕ} (_hM:1<=M) :
 cfQ o r<=R8 o r (M+1)-R8 o r M ∧
  R8 o r (M+1)-R8 o r M<=cfQ o r+RF o r:=by
 have hm:=XZ hα h01 r
 have H0:⌈((M+1:ℕ):ℝ)*RJ^[r] o⌉₊<=⌈(M:ℝ)*RJ^[r] o⌉₊+1:=by
  apply Yl.mpr;have h1:=Yk ((M:ℝ)*RJ^[r] o);push_cast;linarith [hm.2]
 have H1:⌈(M:ℝ)*RJ^[r] o⌉₊<=⌈((M+1:ℕ):ℝ)*RJ^[r] o⌉₊ :=
  Ym (Q1 (by exact_mod_cast Yo M) hm.1.le)
 unfold R8
 have H2:(M+1)*cfQ o r=M*cfQ o r+cfQ o r:=by ring
 have H3:RF o r*⌈(M:ℝ)*RJ^[r] o⌉₊<=RF o r*⌈((M+1:ℕ):ℝ)*RJ^[r] o⌉₊ :=
  Yt _ H1
 have H4:RF o r*⌈((M+1:ℕ):ℝ)*RJ^[r] o⌉₊ <=
  RF o r*⌈(M:ℝ)*RJ^[r] o⌉₊+RF o r:=by
  calc
   _ <= RF o r*(⌈(M:ℝ)*RJ^[r] o⌉₊+1):=Yt _ H0
   _ = _ := by ring
 omega
lemma Uq {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ) :
 R8 o r 1<=4*cfQ o r:=by
 unfold R8;have hm:=XZ hα h01 r
 have H0:⌈(1:ℝ)*RJ^[r] o⌉₊<=1:=by
  rw [Fi];exact Yl.mpr (by simpa using hm.2.le)
 have H1:=JB hα h01 r;have hC:=Uz hα h01 r
 have H2:RF o r*⌈((1:ℕ):ℝ)*RJ^[r] o⌉₊<=RF o r:=by
  simpa using Yt (RF o r) H0
 omega
lemma VF {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ)
 {K₀ K₁:ℕ} (hK0:1<=K₀) (h01K:K₀<=K₁) :
 |((R8 o r K₁-R8 o r K₀:ℕ):ℝ) -
  ((K₁-K₀:ℕ):ℝ)*((cfQ o r:ℝ)+(RF o r:ℝ)*RJ^[r] o)| <=
  (RF o r:ℝ):=by
 have hm:=XZ hα h01 r;have H0:0 < RJ^[r] o:=hm.1;have H1:1<=K₁:=Fn hK0 h01K
 have H2:R8 o r K₀<=R8 o r K₁:=by
  rcases FY h01K with rfl | hlt
  . exact Fk
  . exact (Xl hα h01 r hlt).le
 rw [Y6 H2,Y6 h01K]
 have H3 (K:ℕ) (hK:1<=K):(⌈(K:ℝ)*RJ^[r] o⌉₊:ℝ) =
  (K:ℝ)*RJ^[r] o+(1-Int.fract ((K:ℝ)*RJ^[r] o)):=by
  have H4:=UO hα r hK;rw [VW (by positivity) H4];push_cast;linarith [XH (by positivity:0<=(K:ℝ)*RJ^[r] o)]
 unfold R8;push_cast;rw [H3 K₁ H1,H3 K₀ hK0]
 have H5:((K₁:ℝ)*(cfQ o r:ℝ)+(RF o r:ℝ)*((K₁:ℝ)*RJ^[r] o+(1-Int.fract ((K₁:ℝ)*RJ^[r] o)))+(RL o r:ℝ)) -
  ((K₀:ℝ)*(cfQ o r:ℝ)+(RF o r:ℝ)*((K₀:ℝ)*RJ^[r] o+(1-Int.fract ((K₀:ℝ)*RJ^[r] o)))+(RL o r:ℝ)) -
  ((K₁:ℝ)-(K₀:ℝ))*((cfQ o r:ℝ)+(RF o r:ℝ)*RJ^[r] o) =
  (RF o r:ℝ)*(Int.fract ((K₀:ℝ)*RJ^[r] o)-Int.fract ((K₁:ℝ)*RJ^[r] o)):=by
  ring
 rw [H5,W0,KT (Y5 _)]
 have H6:|Int.fract ((K₀:ℝ)*RJ^[r] o)-Int.fract ((K₁:ℝ)*RJ^[r] o)| <= 1:=by
  rw [W6];constructor <;> linarith [Yx ((K₀:ℝ)*RJ^[r] o),
   Yy ((K₀:ℝ)*RJ^[r] o),Yx ((K₁:ℝ)*RJ^[r] o),
   Yy ((K₁:ℝ)*RJ^[r] o)]
 exact (Q0 H6 (Y5 _)).trans_eq (Fj _)
def Jx (a x:ℝ):ℝ :=
 (2*x^3-3*x^2+(3*a-2*a^2)*x)/(12*a^2)
def Rf (a w:ℝ):ℝ:=(2*a*w^3+3*w^2+(3-2*a)*w)/12
def Re (a v:ℝ):ℝ:=(2*a*v^3-3*v^2+(3-2*a)*v)/12
def RD (a:ℝ):ℝ:=(-1+3*a-2*a^2)/(12*a^2)
lemma XX {a:ℝ} (ha:a≠0) (x:ℝ) :
 Jx a (x+a)-Jx a x=x*(x-1)/(2*a)+x/2:=by
 unfold Jx;field_simp [ha];ring
lemma Um {a:ℝ} (ha:a≠0) (v:ℝ) :
 Jx a (a*v)=Re a v:=by
 unfold Jx Re;field_simp [ha]
lemma Vs {a:ℝ} (ha:a≠0) (w:ℝ) :
 Jx a (1+a*w)=RD a+Rf a w:=by
 unfold Jx RD Rf;field_simp [ha];ring
lemma J5 (a w:ℝ):Rf a w-Re a w=w^2/2:=by
 unfold Rf Re;ring
lemma U7 {a:ℝ} (ha:a≠0) (u:ℝ) :
 (1-a*u)*((1-a*u)-1)/(2*a)+(1-a*u)/2 =
  (1-u-a*u+a*u^2)/2:=by
 field_simp [ha];ring
lemma UZ {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (j r:ℕ) :
 |Rp (Rk^[r] (o,j))| <= (Ry o r:ℝ)+1:=by
 unfold Rp;rw [Ul]
 set a:=RJ^[r] o
 have ha:=XZ hα h01 r
 set x:=Int.fract (a*((Rk^[r] (o,j)).2:ℝ))
 have H0:0<=x:=Yx _;have H1:x<1:=Yy _
 have H2:a⁻¹<=(Ry o r:ℝ)+1:=by
  have H3:=Ur hα h01 r;have h1:=(XZ hα h01 (r+1)).2;linarith
 have H4:|x*(x-1)| <= 1/4:=by
  rw [W6];constructor <;> nlinarith [Wq (x-1/2)]
 have h1:|x*(x-1)/(2*a)| <= ((Ry o r:ℝ)+1)/8:=by
  rw [W1,KU (by linarith [ha.1]:0<2*a)]
  calc
   |x*(x-1)| / (2*a)<=(1/4)/(2*a):=Q2 H4 (by linarith [ha.1])
   _ = a⁻¹/8:=by field_simp [ha.1.ne'];ring
   _ <= ((Ry o r:ℝ)+1)/8:=Q2 H2 (by norm_num)
 have h2:|x/2| <= 1/2:=by rw [W1,KU (by norm_num:(0:ℝ)<2),KT H0];linarith
 have hd:(0:ℝ)<=(Ry o r:ℝ):=Y5 _
 calc
  |x*(x-1)/(2*a)+x/2| <= |x*(x-1)/(2*a)| + |x/2| := KV _ _
  _ <= (Ry o r:ℝ)+1:=by linarith
theorem Vg {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1)
 (r:ℕ) {K:ℕ} (hK:1<=K) :
 ∑ j∈Finset.Ico (R8 o (r+1) K) (R8 o (r+1) (K+1)),
  Rp (Rk^[r] (o,j)) =
  (cfQ o r:ℝ)*RD (RJ^[r] o) +
  (cfQ o r:ℝ)*(Rf (RJ^[r] o) (1-Int.fract (((K+1:ℕ):ℝ)*RJ^[r+1] o)) -
   Rf (RJ^[r] o) (1-Int.fract ((K:ℝ)*RJ^[r+1] o))) +
  (cfQ o r:ℝ)*((1-Int.fract ((K:ℝ)*RJ^[r+1] o))^2/2) +
  (RF o r:ℝ)*((1-Int.fract (((K+1:ℕ):ℝ)*RJ^[r+1] o) -
   RJ^[r] o*Int.fract (((K+1:ℕ):ℝ)*RJ^[r+1] o) +
   RJ^[r] o*(Int.fract (((K+1:ℕ):ℝ)*RJ^[r+1] o))^2)/2):=by
 have hm:=XZ hα h01 r;have H0:=XZ hα h01 (r+1);have H1:0 < RJ^[r] o:=hm.1;have H2:0 < RJ^[r+1] o:=H0.1;have H3:=Ur hα h01 r;have hd:1<=Ry o r:=Rc hα h01 r
 let M0 (k:ℕ):ℕ:=k*Ry o r+⌈(k:ℝ)*RJ^[r+1] o⌉₊
 have H4 (k:ℕ) (hk:1<=k):1<=M0 k:=by
  have:1<=k*Ry o r:=Nat.mul_pos hk hd;dsimp only [M0];omega
 have H5:M0 K < M0 (K+1):=by
  dsimp only [M0]
  have H6:⌈(K:ℝ)*RJ^[r+1] o⌉₊<=⌈((K+1:ℕ):ℝ)*RJ^[r+1] o⌉₊ :=
   Ym (Q1 (by exact_mod_cast Yo K) H0.1.le)
  have H7:K*Ry o r+1<=(K+1)*Ry o r:=by
   rw [FM,Fi];omega
  omega
 have H8 (k:ℕ) (hk:1<=k):R8 o (r+1) k=R8 o r (M0 k):=by
  have H9:∀ j:ℕ,R8 o (r+1) k<=j↔R8 o r (M0 k)<=j:=by
   intro j;rw [<- JK hα h01 (r+1) j hk,<- JK hα h01 r j (H4 k hk),R7];rw [Nat.le_floor_iff (by positivity)]
   have h1:(k:ℝ)<=RJ^[r] o*(RN o j r:ℝ) ↔
    (k:ℝ)*(RJ^[r] o)⁻¹<=(RN o j r:ℝ):=by
    constructor
    . intro h
      have:=Q1 h (Wo.mpr hm.1).le
      rwa [Fo (RJ^[r] o),Fp,mul_inv_cancel₀ hm.1.ne',Fj] at this
    . intro h
      have:=Q0 h hm.1.le
      rwa [<- Fp,Fo (RJ^[r] o) (k:ℝ),Fp,mul_inv_cancel₀ hm.1.ne',Fj] at this
   rw [h1,<- H3,FN];constructor
   . intro h
     have Ha:k*Ry o r<=RN o j r:=by
      have:((k*Ry o r:ℕ):ℝ)<=(RN o j r:ℝ):=by
       push_cast;nlinarith [H0.1,Y5 (α:=ℝ) k]
      exact_mod_cast this
     have Hb:(k:ℝ)*RJ^[r+1] o<=((RN o j r-k*Ry o r:ℕ):ℝ):=by
      rw [Y6 Ha];push_cast;linarith
     have H6:=Yl.mpr Hb;dsimp only [M0];omega
   . intro h
     have H6:=Yk ((k:ℝ)*RJ^[r+1] o)
     have Hc:((k*Ry o r+⌈(k:ℝ)*RJ^[r+1] o⌉₊:ℕ):ℝ)<=(RN o j r:ℝ):=by
      exact_mod_cast h
     push_cast at Hc;linarith
  exact le_antisymm ((H9 _).mpr Fk) ((H9 _).mp Fk)
 have Hd (k:ℕ) (hk:1<=k) :
  (M0 k:ℝ)*RJ^[r] o=(k:ℝ)+RJ^[r] o*(1-Int.fract ((k:ℝ)*RJ^[r+1] o)):=by
  have He:(Ry o r:ℝ)*RJ^[r] o=1-RJ^[r] o*RJ^[r+1] o:=by
   have:((Ry o r:ℝ)+RJ^[r+1] o)*RJ^[r] o=1:=by rw [H3,WB hm.1.ne']
   linarith
  have Hf:=UO hα (r+1) hk;have Hg:=VW (by positivity:0<=(k:ℝ)*RJ^[r+1] o) Hf
  have Hh:(⌈(k:ℝ)*RJ^[r+1] o⌉₊:ℝ)-(k:ℝ)*RJ^[r+1] o =
   1-Int.fract ((k:ℝ)*RJ^[r+1] o):=by
   rw [Hg];push_cast;linarith [XH (by positivity:0<=(k:ℝ)*RJ^[r+1] o)]
  dsimp only [M0];push_cast;linear_combination (k:ℝ)*He+RJ^[r] o*Hh
 have Hi (M:ℕ) (hM_lo:M0 K<=M) (hM_hi:M < M0 (K+1)) :
  ⌊(M:ℝ)*RJ^[r] o⌋₊=K:=by
  have Hj:(K:ℝ)<=(M:ℝ)*RJ^[r] o:=by
   have h1:(M0 K:ℝ)*RJ^[r] o<=(M:ℝ)*RJ^[r] o :=
    Q1 (by exact_mod_cast hM_lo) hm.1.le
   rw [Hd K hK] at h1
   have h2:0<=RJ^[r] o*(1-Int.fract ((K:ℝ)*RJ^[r+1] o)) :=
    Wa hm.1.le (by linarith [Yy ((K:ℝ)*RJ^[r+1] o)])
   linarith
  have Hk:(M:ℝ)*RJ^[r] o<(K:ℝ)+1:=by
   have h1:((M+1:ℕ):ℝ)*RJ^[r] o<=(M0 (K+1):ℝ)*RJ^[r] o :=
    Q1 (by exact_mod_cast (show M+1<=M0 (K+1) by omega)) hm.1.le
   rw [Hd (K+1) (by omega)] at h1;have Hf:=UO hα (r+1) (show 1<=K+1 by omega);push_cast at h1 Hf;nlinarith [hm.1,Hf]
  rw [Ye (by positivity)];exact ⟨Hj,Hk⟩
 let f (M:ℕ):ℕ:=R8 o r M
 have Hl:∀ {a b:ℕ},a<=b->f a<=f b:=fun h=>by
  rcases FY h with rfl | HA
  . exact Fk
  . exact (Xl hα h01 r HA).le
 have Hm:∀ {a b:ℕ},a<=b->1<=a ->
  ∑ j∈Finset.Ico (f a) (f b),Rp (Rk^[r] (o,j)) =
   ∑ M∈Finset.Ico a b,((f (M+1)-f M:ℕ):ℝ)*Rp (RJ^[r] o,M):=by
  intro a b hab ha1
  induction b,hab using Yw with
  | base=>simp
  | succ b hab ih =>
   rw [QE hab,<- ih];have h1:=Hl hab;have h2:=Hl (Yo b);rw [<- QD _ h1 h2];congr 1
   have Hn:∀ j∈Finset.Ico (f b) (f (b+1)),
    Rp (Rk^[r] (o,j))=Rp (RJ^[r] o,b):=by
    intro j hj;have Ho:=(QP.mp hj).1;have Hp:=(QP.mp hj).2;have Hq:b<=RN o j r:=(JK hα h01 r j (by omega)).mpr Ho
    have Hr:RN o j r < b+1:=by
     by_contra hge;push Not at hge
     have h3:=(JK hα h01 r j (by omega)).mp hge;dsimp only [f] at Hp;omega
    have Hs:RN o j r=b:=by omega
    have Ht:Rk^[r] (o,j)=(RJ^[r] o,b) :=
     Prod.ext (Ul o j r) Hs
    rw [Ht]
   rw [Qf rfl Hn,Qb,Yg,Ww]
 rw [H8 K hK,H8 (K+1) (by omega),
  Hm H5.le (H4 K hK)]
 let M1:ℕ:=M0 (K+1)-1
 have Hu:M0 K<=M1:=by omega
 have Hv:M1+1=M0 (K+1):=by omega
 have Hw (M:ℕ) (hM_lo:M0 K<=M) (hM_hi:M < M0 (K+1)) :
  ⌈(M:ℝ)*RJ^[r] o⌉₊=K+1:=by
  have Hx:1<=M:=Fn (H4 K hK) hM_lo
  rw [VW (by positivity) (UO hα r Hx),
   Hi M hM_lo hM_hi]
 have Hy:⌈(M0 (K+1):ℝ)*RJ^[r] o⌉₊=K+2:=by
  have h1:=Hd (K+1) (by omega);have Hf:=UO hα (r+1) (show 1<=K+1 by omega)
  have Hz:⌊(M0 (K+1):ℝ)*RJ^[r] o⌋₊=K+1:=by
   rw [Ye (by positivity),h1];push_cast
   have h0:0 < RJ^[r] o*(1-Int.fract (((K:ℝ)+1)*RJ^[r+1] o)) :=
    FC hm.1 (by linarith [Yy (((K:ℝ)+1)*RJ^[r+1] o)])
   push_cast at Hf
   have HA:RJ^[r] o*(1-Int.fract (((K:ℝ)+1)*RJ^[r+1] o))<1:=by nlinarith [hm.2,Hf]
   exact ⟨by linarith,by linarith⟩
  rw [VW (by positivity) (UO hα r (H4 (K+1) (by omega))),Hz]
 have HB (M:ℕ) (hM_lo:M0 K<=M) (hM_hi:M < M0 (K+1)) :
  f (M+1)-f M=cfQ o r+if M=M1 then RF o r else 0:=by
  dsimp only [f,R8];rw [Hw M hM_lo hM_hi]
  by_cases Hs:M=M1
  . rw [if_pos Hs,show M+1=M0 (K+1) by omega,Hy]
    have h1:M0 (K+1)*cfQ o r=M*cfQ o r+cfQ o r:=by
     rw [show M0 (K+1)=M+1 by omega];ring
    have h2:RF o r*(K+2)=RF o r*(K+1)+RF o r:=by ring
    omega
  . rw [if_neg Hs,Hw (M+1) (by omega) (by omega)]
    have h1:(M+1)*cfQ o r=M*cfQ o r+cfQ o r:=by ring
    omega
 have HC:∑ M∈Finset.Ico (M0 K) (M0 (K+1)),((f (M+1)-f M:ℕ):ℝ)*Rp (RJ^[r] o,M) =
  (cfQ o r:ℝ)*(∑ M∈Finset.Ico (M0 K) (M0 (K+1)),Rp (RJ^[r] o,M)) +
  (RF o r:ℝ)*Rp (RJ^[r] o,M1):=by
  have HD:∀ M∈Finset.Ico (M0 K) (M0 (K+1)),
   ((f (M+1)-f M:ℕ):ℝ)*Rp (RJ^[r] o,M) =
    (cfQ o r:ℝ)*Rp (RJ^[r] o,M) +
    (if M=M1 then (RF o r:ℝ)*Rp (RJ^[r] o,M) else 0):=by
   intro M hM;have h1:=HB M (QP.mp hM).1 (QP.mp hM).2;rw [h1];split_ifs <;> push_cast <;> ring
  rw [Qf rfl HD,Qi,<- Qw,
   sum_ite_eq' (Finset.Ico (M0 K) (M0 (K+1))) M1,
   if_pos (QP.mpr ⟨Hu,by omega⟩)]
 rw [HC]
 have HE (M:ℕ) (hM:M∈Finset.Ico (M0 K) (M0 (K+1))) :
  Rp (RJ^[r] o,M) =
   Jx (RJ^[r] o) (((M+1:ℕ):ℝ)*RJ^[r] o-(K:ℝ)) -
   Jx (RJ^[r] o) ((M:ℝ)*RJ^[r] o-(K:ℝ)):=by
  have Hz:=Hi M (QP.mp hM).1 (QP.mp hM).2
  have HF:(⌊(M:ℝ)*RJ^[r] o⌋₊:ℝ)=(K:ℝ):=by exact_mod_cast Hz
  have HG:Int.fract (RJ^[r] o*(M:ℝ))=(M:ℝ)*RJ^[r] o-(K:ℝ):=by
   rw [Fo];linarith [XH (by positivity:0<=(M:ℝ)*RJ^[r] o),HF]
  unfold Rp;dsimp only;rw [HG]
  have HH:((M+1:ℕ):ℝ)*RJ^[r] o-(K:ℝ) =
   ((M:ℝ)*RJ^[r] o-(K:ℝ))+RJ^[r] o:=by push_cast;ring
  rw [HH,XX hm.1.ne']
 have HI:∑ M∈Finset.Ico (M0 K) (M0 (K+1)),Rp (RJ^[r] o,M) =
  Jx (RJ^[r] o) ((M0 (K+1):ℝ)*RJ^[r] o-(K:ℝ)) -
  Jx (RJ^[r] o) ((M0 K:ℝ)*RJ^[r] o-(K:ℝ)):=by
  rw [Qf rfl HE]
  have HJ:∀ {a b:ℕ} (F:ℕ->ℝ),a<=b->∑ M∈Finset.Ico a b,(F (M+1)-F M)=F b-F a:=by
   intro a b F hab;induction b,hab using Yw with
   | base=>simp
   | succ b hab ih=>rw [QE hab,ih];ring
  exact HJ (fun M=>Jx (RJ^[r] o) ((M:ℝ)*RJ^[r] o-(K:ℝ))) H5.le
 rw [HI,Hd (K+1) (by omega),Hd K hK];push_cast
 rw [show (K:ℝ)+1+RJ^[r] o*(1-Int.fract (((K:ℝ)+1)*RJ^[r+1] o))-(K:ℝ) =
  1+RJ^[r] o*(1-Int.fract (((K:ℝ)+1)*RJ^[r+1] o)) by ring,
  show (K:ℝ)+RJ^[r] o*(1-Int.fract ((K:ℝ)*RJ^[r+1] o))-(K:ℝ) =
   RJ^[r] o*(1-Int.fract ((K:ℝ)*RJ^[r+1] o)) by ring,
  Vs hm.1.ne',Um hm.1.ne']
 have HK:Rp (RJ^[r] o,M1) =
  (1-Int.fract (((K+1:ℕ):ℝ)*RJ^[r+1] o) -
   RJ^[r] o*Int.fract (((K+1:ℕ):ℝ)*RJ^[r+1] o) +
   RJ^[r] o*(Int.fract (((K+1:ℕ):ℝ)*RJ^[r+1] o))^2)/2:=by
  have HL:=Hi M1 Hu (by omega)
  have HM:(⌊(M1:ℝ)*RJ^[r] o⌋₊:ℝ)=(K:ℝ):=by exact_mod_cast HL
  have HN:Int.fract (RJ^[r] o*(M1:ℝ)) =
   1-RJ^[r] o*Int.fract (((K+1:ℕ):ℝ)*RJ^[r+1] o):=by
   have h1:Int.fract (RJ^[r] o*(M1:ℝ))=(M1:ℝ)*RJ^[r] o-(K:ℝ):=by
    rw [Fo];linarith [XH (by positivity:0<=(M1:ℝ)*RJ^[r] o),HM]
   have h2:(M1:ℝ)*RJ^[r] o=(M0 (K+1):ℝ)*RJ^[r] o-RJ^[r] o:=by
    have Hx:(M0 (K+1):ℝ)=(M1:ℝ)+1:=by
     have:(M0 (K+1):ℝ)=((M1+1:ℕ):ℝ):=by exact_mod_cast Hv.symm
     push_cast at this;exact this
    rw [Hx];ring
   rw [h1,h2,Hd (K+1) (by omega)];push_cast;ring
  unfold Rp;dsimp only;rw [HN];exact U7 hm.1.ne' _
 rw [HK];have HO:=J5 (RJ^[r] o) (1-Int.fract ((K:ℝ)*RJ^[r+1] o));push_cast;linear_combination (cfQ o r:ℝ)*HO
lemma U4 {β:ℝ} (hβ:Irrational β) (h01:β∈Ioo (0:ℝ) 1) (m:ℕ)
 {h:ℝ->ℝ} {L B:ℝ} (hL:0<=L) (hB:0<=B)
 (hBnd:∀ u∈Icc (0:ℝ) 1,|h u| <= B)
 (hLip:∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|h u-h v| <= L*|u-v|)
 (x₀:ℝ) :
 let Q:=cfQ β m
 |(∑ k∈range Q,h (Int.fract (x₀+(k:ℝ)*β))) -
  (Q:ℝ)*∫ u in Ioo (0:ℝ) 1,h u| <=
  2*L+4*B:=by
 intro Q
 let M:=RE (Rt β m)
 let P:ℕ:=M.b
 have hw:Ri (Rt β m):=Uj hβ h01 m;have H0:1<=Q:=RA hβ h01 m
 have H1:(0:ℝ)<(Q:ℝ):=by exact_mod_cast H0
 have H2:|(Q:ℝ)*β-(P:ℝ)| < 1/(Q:ℝ):=by
  have H3:=UI hβ h01 m;have H4:=XZ hβ h01 m
  have H5:(M.c:ℝ)*RJ^[m] β+(Q:ℝ)≠0:=by have:=H4.1;positivity
  have H6:(M.a:ℝ)*(Q:ℝ)-(P:ℝ)*(M.c:ℝ)=(-1:ℝ)^m:=by
   have:=Rb (Rt β m);rw [Jc] at this;exact_mod_cast this
  have H7:(Q:ℝ)*β-(P:ℝ)=(-1:ℝ)^m*RJ^[m] β/((M.c:ℝ)*RJ^[m] β+(Q:ℝ)):=by
   conv_lhs=>rw [<- H3]
   dsimp only [Mat2N.mobius,M,P,Q,cfQ] at H5 H6 ⊢;have H8:((RE (Rt β m)).c:ℝ)*RJ^[m] β+((RE (Rt β m)).d:ℝ)≠0:=H5;apply (eq_div_iff H8).mpr;rw [sub_mul,mul_div_assoc',div_mul_cancel₀ _ H8];linear_combination RJ^[m] β*H6
  rw [H7,W1,W0,W2,W3,W4,Fy,Fi,KU H4.1,
   KU (by have:=H4.1;positivity:0<(M.c:ℝ)*RJ^[m] β+(Q:ℝ))]
  calc
   RJ^[m] β/((M.c:ℝ)*RJ^[m] β+(Q:ℝ))
    < 1/((M.c:ℝ)*RJ^[m] β+(Q:ℝ)) :=
     div_lt_div_of_pos_right H4.2 (by have:=H4.1;positivity)
   _ <= 1/(Q:ℝ):=Wk H1 (by have:=H4.1;nlinarith [Y5 (α:=ℝ) M.c])
 let y:ℝ:=β-(P:ℝ)/(Q:ℝ)
 have hδ:|y| < 1/(Q:ℝ)^2:=by
  have h1:y=((Q:ℝ)*β-(P:ℝ))/(Q:ℝ):=by dsimp only [y];field_simp [H1.ne']
  rw [h1,W1,KU H1]
  calc
   |(Q:ℝ)*β-(P:ℝ)| / (Q:ℝ)<(1/(Q:ℝ))/(Q:ℝ):=div_lt_div_of_pos_right H2 H1
   _ = 1/(Q:ℝ)^2:=by ring
 let s:ℕ:=⌊(Q:ℝ)*Int.fract x₀⌋₊
 have H9:s < Q:=by
  have:(Q:ℝ)*Int.fract x₀<(Q:ℝ):=by nlinarith [Yy x₀]
  exact (Nat.floor_lt (Wa H1.le (Yx _))).mpr this
 let q:ℝ:=Int.fract x₀-(s:ℝ)/(Q:ℝ)
 have hθ0:0<=q:=by
  have Ha:=Ya (Wa H1.le (Yx x₀));dsimp only [q,s];rw [Ws,Wc H1];linarith
 have hθ1:q<1/(Q:ℝ):=by
  have Ha:=Yb ((Q:ℝ)*Int.fract x₀);dsimp only [q,s];rw [sub_lt_iff_lt_add,<- FL,Wf H1];linarith
 let L0 (k:ℕ):ℕ:=(s+k*P) % Q
 have Hb:Set.InjOn L0 (Finset.range Q:Set ℕ):=by
  intro k₁ hk₁ k₂ hk₂ H7;have Hc:k₁ < Q:=QT.mp hk₁;have Hd:k₂ < Q:=QT.mp hk₂
  have He:(M.a:ℤ)*(Q:ℤ)-(P:ℤ)*(M.c:ℤ)=(-1:ℤ)^m:=by
   have:=Rb (Rt β m);rw [Jc] at this;exact this
  have Hf:((s+k₁*P:ℕ):ℤ) ≡ ((s+k₂*P:ℕ):ℤ) [ZMOD (Q:ℤ)]:=by
   rw [Int.ModEq];exact_mod_cast H7
  have Hg:(Q:ℤ) ∣ (((k₁:ℤ)-(k₂:ℤ))*(P:ℤ)):=by
   have:=Int.ModEq.dvd Hf.symm
   convert this using 1;push_cast;ring
  have Hh:(Q:ℤ) ∣ ((k₁:ℤ)-(k₂:ℤ)):=by
   obtain ⟨c,hc⟩:=Hg;refine ⟨(M.a:ℤ)*((k₁:ℤ)-(k₂:ℤ))*(-1:ℤ)^m-(M.c:ℤ)*c*(-1:ℤ)^m,?_⟩
   have Hi:((-1:ℤ)^m)*((-1:ℤ)^m)=1:=by rw [<- FP];simp
   calc
    (k₁:ℤ)-(k₂:ℤ)=((k₁:ℤ)-(k₂:ℤ))*(((-1:ℤ)^m)*((-1:ℤ)^m)):=by rw [Hi,Fj]
    _ = ((k₁:ℤ)-(k₂:ℤ))*(((M.a:ℤ)*(Q:ℤ)-(P:ℤ)*(M.c:ℤ))*(-1:ℤ)^m):=by rw [He]
    _ = (Q:ℤ)*((M.a:ℤ)*((k₁:ℤ)-(k₂:ℤ))*(-1:ℤ)^m) -
     (((k₁:ℤ)-(k₂:ℤ))*(P:ℤ))*((M.c:ℤ)*(-1:ℤ)^m):=by ring
    _ = (Q:ℤ)*((M.a:ℤ)*((k₁:ℤ)-(k₂:ℤ))*(-1:ℤ)^m-(M.c:ℤ)*c*(-1:ℤ)^m):=by
     rw [hc];ring
  obtain ⟨t,ht⟩:=Hh
  have Hj:(Q:ℤ)≠0:=by omega
  have Hk:t=0:=by nlinarith
  rw [Hk,Fu] at ht;omega
 have Hl:(range Q).image L0=range Q:=by
  apply Finset.eq_of_subset_of_card_le
  . intro j hj;obtain ⟨k,_,rfl⟩:=QU.mp hj
    exact QT.mpr (Yr _ (by omega))
  . rw [QK Hb]
 have Hm:IntegrableOn h (Ioo (0:ℝ) 1) volume:=by
  have Hn:AEStronglyMeasurable h (volume.restrict (Ioo (0:ℝ) 1)):=by
   refine (XR hL hLip).aestronglyMeasurable.congr ?_
   filter_upwards [Kx ZU] with u hu
   exact congrArg h (Jy ⟨hu.1.le,hu.2.le⟩)
  refine ZR vIooLt Hn B ?_
  filter_upwards [Kx ZU] with u hu
  exact hBnd u ⟨hu.1.le,hu.2.le⟩
 have Ho:∫ u in Ioo (0:ℝ) 1,h u =
  ∑ j∈range Q,∫ u in Ioo ((j:ℝ)/(Q:ℝ)) (((j:ℝ)+1)/(Q:ℝ)),h u:=by
  have Hp:∀ n:ℕ,n<=Q ->
   ∫ u in Ioo (0:ℝ) ((n:ℝ)/(Q:ℝ)),h u =
    ∑ j∈range n,∫ u in Ioo ((j:ℝ)/(Q:ℝ)) (((j:ℝ)+1)/(Q:ℝ)),h u:=by
   intro n hn
   induction n with
   | zero=>simp
   | succ n ih =>
    rw [QB,<- ih (by omega)]
    have Hq:(0:ℝ)<=(n:ℝ)/(Q:ℝ):=by positivity
    have Hr:(n:ℝ)/(Q:ℝ)<=((n:ℝ)+1)/(Q:ℝ) :=
     Q2 (by linarith) H1.le
    have Hs:((n:ℝ)+1)/(Q:ℝ)<=1:=by
     rw [div_le_one H1]
     have h1:((n+1:ℕ):ℝ)<=(Q:ℝ):=by exact_mod_cast hn
     push_cast at h1;exact h1
    have Ht:Ioo (0:ℝ) ((n:ℝ)/(Q:ℝ))⊆Ioo (0:ℝ) 1 :=
     Ioo_subset_Ioo_right (Hr.trans Hs)
    have Hu:Ioo ((n:ℝ)/(Q:ℝ)) (((n:ℝ)+1)/(Q:ℝ))⊆Ioo (0:ℝ) 1 :=
     Ioo_subset_Ioo Hq Hs
    have Hv:IntegrableOn h (Ioc (0:ℝ) ((n:ℝ)/(Q:ℝ))) volume :=
     (Hm.mono_set Ht).congr_set_ae Kt.symm
    have Hw:IntegrableOn h (Ioc ((n:ℝ)/(Q:ℝ)) (((n:ℝ)+1)/(Q:ℝ))) volume :=
     (Hm.mono_set Hu).congr_set_ae Kt.symm
    rw [show ((n+1:ℕ):ℝ)/(Q:ℝ)=((n:ℝ)+1)/(Q:ℝ) by push_cast;rfl,
     <- Q5,<- Q5,
     <- Q5,<- ZD Hq Hr,
     Kb (ZE Fk) ZW Hv Hw]
  simpa [FI H1.ne'] using Hp Q Fk
 rw [Ho,Qw]
 have Hx:∑ j∈range Q,(Q:ℝ)*∫ u in Ioo ((j:ℝ)/(Q:ℝ)) (((j:ℝ)+1)/(Q:ℝ)),h u =
  ∑ k∈range Q,(Q:ℝ)*∫ u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),h u:=by
  conv_lhs=>rw [<- Hl]
  exact Ql Hb
 rw [Hx,<- Qh]
 have Hy (k:ℕ) (hk:k∈range Q) :
  |h (Int.fract (x₀+(k:ℝ)*β)) -
   (Q:ℝ)*∫ u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),h u| <=
   (if L0 k=0∨L0 k=Q-1 then 2*B else 2*L/(Q:ℝ)):=by
  have Hz:k < Q:=QT.mp hk;have HA:L0 k < Q:=Yr _ (by omega)
  have HB:Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ))⊆Ioo (0:ℝ) 1 :=
   Ioo_subset_Ioo (by positivity) ((div_le_one H1).mpr (by exact_mod_cast (show L0 k+1<=Q by omega)))
  have HC:(volume (Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)))).toReal=1/(Q:ℝ):=by
   rw [YG,show ((L0 k:ℝ)+1)/(Q:ℝ)-(L0 k:ℝ)/(Q:ℝ)=1/(Q:ℝ) by ring,
    Zt (by positivity)]
  have HD:h (Int.fract (x₀+(k:ℝ)*β)) -
   (Q:ℝ)*∫ u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),h u =
   (Q:ℝ)*∫ u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),
    (h (Int.fract (x₀+(k:ℝ)*β))-h u):=by
   have HE:∫ u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),
    (h (Int.fract (x₀+(k:ℝ)*β))-h u) =
    (∫ _u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),h (Int.fract (x₀+(k:ℝ)*β))) -
    ∫ u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),h u :=
    Kn (Kh vIoo) (Hm.mono_set HB)
   rw [HE,K5,Wv,FJ];change _ = (Q:ℝ)*((volume _).toReal*_)-_;rw [HC,<- Fp,mul_one_div_cancel H1.ne',Fi]
  rw [HD,W0,KU H1]
  split_ifs with hbdry
  . calc
     (Q:ℝ)*|∫ u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),
      (h (Int.fract (x₀+(k:ℝ)*β))-h u)|
      <= (Q:ℝ)*∫ u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),
       |h (Int.fract (x₀+(k:ℝ)*β))-h u| :=
       Q0 Q4 H1.le
     _ <= (Q:ℝ)*∫ _u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),(2*B):=by
      apply Q0 _ H1.le
      apply K6
       ((Kh vIoo).sub (Hm.mono_set HB)).abs
       (Kh vIoo) ZU
      intro u hu;have HF:=HB hu
      exact ((W7 _ _).trans (W8 (hBnd _ ⟨Yx _,(Yy _).le⟩)
       (hBnd u ⟨HF.1.le,HF.2.le⟩))).trans_eq (by ring)
     _ = 2*B:=by
      rw [K5,Wv];change (Q:ℝ)*((volume _).toReal*(2*B))=_;rw [HC,<- Fp,mul_one_div_cancel H1.ne',Fi]
  ·
   have HG:1<=L0 k:=by omega
   have HH:L0 k+1 < Q:=by omega
   let L1:ℝ:=(L0 k:ℝ)/(Q:ℝ)+q
   have HI:Int.fract (x₀+(k:ℝ)*β)=L1+(k:ℝ)*y:=by
    have HJ:∃ z:ℤ,(x₀+(k:ℝ)*β)-(L1+(k:ℝ)*y)=(z:ℝ):=by
     refine ⟨⌊x₀⌋+((s+k*P)/Q:ℕ),?_⟩;have HK:=Nat.div_add_mod (s+k*P) Q
     have HL:(s:ℝ)/(Q:ℝ)+(k:ℝ)*((P:ℝ)/(Q:ℝ)) =
      (((s+k*P)/Q:ℕ):ℝ)+(L0 k:ℝ)/(Q:ℝ):=by
      have h1:(s:ℝ)+(k:ℝ)*(P:ℝ)=(Q:ℝ)*(((s+k*P)/Q:ℕ):ℝ)+(L0 k:ℝ):=by
       exact_mod_cast HK.symm
      calc
       (s:ℝ)/(Q:ℝ)+(k:ℝ)*((P:ℝ)/(Q:ℝ))
        = ((s:ℝ)+(k:ℝ)*(P:ℝ))/(Q:ℝ):=by ring
       _ = (((s+k*P)/Q:ℕ):ℝ)+(L0 k:ℝ)/(Q:ℝ):=by
        rw [h1,FL,mul_div_cancel_left₀ _ H1.ne']
     have HM:x₀=(⌊x₀⌋:ℝ)+Int.fract x₀:=(Yz x₀).symm;dsimp only [L1,q,y];rw [Int.cast_add,YD];linarith
    obtain ⟨z,hz⟩:=HJ
    have HN:0<=L1+(k:ℝ)*y:=by
     have hkδ:|(k:ℝ)*y| < 1/(Q:ℝ):=by
      rw [W0,KT (Y5 k)]
      calc
       (k:ℝ)*|y| <= (k:ℝ)*(1/(Q:ℝ)^2):=Q0 hδ.le (Y5 k)
       _ < (Q:ℝ)*(1/(Q:ℝ)^2):=FG (by exact_mod_cast Hz) (by positivity)
       _ = 1/(Q:ℝ):=by field_simp [H1.ne']
     have HO:1/(Q:ℝ)<=(L0 k:ℝ)/(Q:ℝ) :=
      Q2 (by exact_mod_cast HG) H1.le
     linarith [(W6.mp hkδ.le).1]
    have HP:L1+(k:ℝ)*y<1:=by
     have hkδ:|(k:ℝ)*y| < 1/(Q:ℝ):=by
      rw [W0,KT (Y5 k)]
      calc
       (k:ℝ)*|y| <= (k:ℝ)*(1/(Q:ℝ)^2):=Q0 hδ.le (Y5 k)
       _ < (Q:ℝ)*(1/(Q:ℝ)^2):=FG (by exact_mod_cast Hz) (by positivity)
       _ = 1/(Q:ℝ):=by field_simp [H1.ne']
     have HQ:(L0 k:ℝ)/(Q:ℝ)<=((Q:ℝ)-2)/(Q:ℝ):=by
      apply Q2 _ H1.le
      have:(L0 k:ℝ)+2<=(Q:ℝ):=by exact_mod_cast (show L0 k+2<=Q by omega)
      linarith
     have h1:((Q:ℝ)-2)/(Q:ℝ)+1/(Q:ℝ)+1/(Q:ℝ)=1:=by field_simp [H1.ne'];ring
     linarith [(W6.mp hkδ.le).2,hθ1]
    have HR:x₀+(k:ℝ)*β=(L1+(k:ℝ)*y)+(z:ℝ):=by linarith
    rw [HR,YA];exact YC.mpr ⟨HN,HP⟩
   calc
    (Q:ℝ)*|∫ u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),
     (h (Int.fract (x₀+(k:ℝ)*β))-h u)|
     <= (Q:ℝ)*∫ u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),
      |h (Int.fract (x₀+(k:ℝ)*β))-h u| :=
      Q0 Q4 H1.le
    _ <= (Q:ℝ)*∫ _u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),(2*L/(Q:ℝ)):=by
     apply Q0 _ H1.le
     apply K6
      ((Kh vIoo).sub (Hm.mono_set HB)).abs
      (Kh vIoo) ZU
     intro u hu;have HF:=HB hu
     have HS:|Int.fract (x₀+(k:ℝ)*β)-u| <= 2/(Q:ℝ):=by
      rw [HI]
      have hkδ:|(k:ℝ)*y| <= 1/(Q:ℝ):=by
       rw [W0,KT (Y5 k)]
       calc
        (k:ℝ)*|y| <= (k:ℝ)*(1/(Q:ℝ)^2):=Q0 hδ.le (Y5 k)
        _ <= (Q:ℝ)*(1/(Q:ℝ)^2):=Q1 (by exact_mod_cast Hz.le) (by positivity)
        _ = 1/(Q:ℝ):=by field_simp [H1.ne']
      have h1:|L1-u| <= 1/(Q:ℝ):=by
       rw [W6];dsimp only [L1]
       have HT:((L0 k:ℝ)+1)/(Q:ℝ)=(L0 k:ℝ)/(Q:ℝ)+1/(Q:ℝ):=by ring
       rw [HT] at hu;constructor <;> linarith [hu.1,hu.2,hθ0,hθ1]
      calc
       |L1+(k:ℝ)*y-u| = |(L1-u)+(k:ℝ)*y| := by ring_nf
       _ <= |L1-u| + |(k:ℝ)*y| := KV _ _
       _ <= 1/(Q:ℝ)+1/(Q:ℝ):=W8 h1 hkδ
       _ = 2/(Q:ℝ):=by ring
     calc
      |h (Int.fract (x₀+(k:ℝ)*β))-h u|
       <= L*|Int.fract (x₀+(k:ℝ)*β)-u| :=
        hLip _ ⟨Yx _,(Yy _).le⟩ u ⟨HF.1.le,HF.2.le⟩
      _ <= L*(2/(Q:ℝ)):=Q0 HS hL
      _ = 2*L/(Q:ℝ):=by ring
    _ = 2*L/(Q:ℝ):=by
     rw [K5,Wv];change (Q:ℝ)*((volume _).toReal*(2*L/(Q:ℝ)))=_;rw [HC,<- Fp,mul_one_div_cancel H1.ne',Fi]
 calc
  |∑ k∈range Q,(h (Int.fract (x₀+(k:ℝ)*β)) -
   (Q:ℝ)*∫ u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),h u)|
   <= ∑ k∈range Q,|h (Int.fract (x₀+(k:ℝ)*β)) -
    (Q:ℝ)*∫ u in Ioo ((L0 k:ℝ)/(Q:ℝ)) (((L0 k:ℝ)+1)/(Q:ℝ)),h u| :=
    Q9 _ _
  _ <= ∑ k∈range Q,(if L0 k=0∨L0 k=Q-1 then 2*B else 2*L/(Q:ℝ)) :=
   Qa Hy
  _ <= ∑ k∈range Q,((if L0 k=0∨L0 k=Q-1 then 2*B else 0)+2*L/(Q:ℝ)):=by
   apply Qa;intro k _;have HU:0<=2*L/(Q:ℝ):=Wb (Wa (by norm_num) hL) H1.le
   split_ifs <;> linarith
  _ = (∑ k∈(range Q).filter (fun k=>L0 k=0∨L0 k=Q-1),(2*B)) +
   (Q:ℝ)*(2*L/(Q:ℝ)):=by
   rw [Qi,<- QH];congr 1;rw [Qb,Qc,Ww]
  _ <= 2*(2*B)+2*L:=by
   rw [Qb,Ww,WA _ H1.ne']
   have HV:((range Q).filter (fun k=>L0 k=0∨L0 k=Q-1)).card<=2:=by
    have HW:((range Q).filter (fun k=>L0 k=0∨L0 k=Q-1)).image L0⊆{0,Q-1}:=by
     intro j hj;obtain ⟨k,hk,rfl⟩:=QU.mp hj;simpa using (QS.mp hk).2
    have HX:Set.InjOn L0 (((Finset.range Q).filter (fun k=>L0 k=0∨L0 k=Q-1)):Set ℕ) :=
     Hb.mono (by intro k hk;exact Finset.mem_coe.mpr (QS.mp hk).1)
    rw [<- QK HX];exact (QI HW).trans (card_le_two)
   have HY:(((range Q).filter (fun k=>L0 k=0∨L0 k=Q-1)).card:ℝ)<=2:=by
    exact_mod_cast HV
   nlinarith
  _ = 2*L+4*B:=by ring
theorem UN {β:ℝ} (hβ:Irrational β) (h01:β∈Ioo (0:ℝ) 1) (m:ℕ)
 {h:ℝ->ℝ} {L B:ℝ} (hL:0<=L) (hB:0<=B)
 (hBnd:∀ u∈Icc (0:ℝ) 1,|h u| <= B)
 (hLip:∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|h u-h v| <= L*|u-v|)
 (K₀ N:ℕ) :
 let Q:=cfQ β m
 |(∑ k∈range N,h (Int.fract (((K₀+k:ℕ):ℝ)*β))) -
  (N:ℝ)*∫ u in Ioo (0:ℝ) 1,h u| <=
  ((N:ℝ)/(Q:ℝ))*(2*L+4*B)+2*(Q:ℝ)*B:=by
 intro Q;have H0:1<=Q:=RA hβ h01 m
 have H1:(0:ℝ)<(Q:ℝ):=by exact_mod_cast H0
 let a:=N/Q
 let b:=N % Q
 have hN:N=a*Q+b:=(Nat.div_add_mod' N Q).symm;have H2:b < Q:=Yr N (by omega)
 have H3:|∫ u in Ioo (0:ℝ) 1,h u| <= B:=by
  have H4:IntegrableOn h (Ioo (0:ℝ) 1) volume:=by
   refine ZR vIooLt
    ((XR hL hLip).aestronglyMeasurable.congr (by
     filter_upwards [Kx ZU] with u hu
     exact congrArg h (Jy ⟨hu.1.le,hu.2.le⟩))) B ?_
   filter_upwards [Kx ZU] with u hu;exact hBnd u ⟨hu.1.le,hu.2.le⟩
  calc
   |∫ u in Ioo (0:ℝ) 1,h u| <= ∫ u in Ioo (0:ℝ) 1,|h u| := Q4
   _ <= ∫ _u in Ioo (0:ℝ) 1,B :=
    K6 H4.abs (Kh vIoo)
     ZU (fun u hu=>hBnd u ⟨hu.1.le,hu.2.le⟩)
   _ = B:=by
    rw [K5,Wv];change (volume (Ioo (0:ℝ) 1)).toReal*B=B;rw [YG,Fr,Zt Wt,Fi]
 have H5:∀ (t:ℕ),
  |(∑ k∈range (t*Q),h (Int.fract (((K₀+k:ℕ):ℝ)*β))) -
   ((t*Q:ℕ):ℝ)*∫ u in Ioo (0:ℝ) 1,h u| <=
   (t:ℝ)*(2*L+4*B):=by
  intro t
  induction t with
  | zero=>simp
  | succ t ih =>
   rw [Nat.succ_mul,QC];have H6:=U4 hβ h01 m hL hB hBnd hLip (((K₀+t*Q:ℕ):ℝ)*β)
   have H7 (k:ℕ):Int.fract (((K₀+(t*Q+k):ℕ):ℝ)*β) =
    Int.fract (((K₀+t*Q:ℕ):ℝ)*β+(k:ℝ)*β):=by
    congr 1;push_cast;ring
   simp_rw [H7]
   have H8:(∑ k∈range (t*Q),h (Int.fract (((K₀+k:ℕ):ℝ)*β))) +
    (∑ k∈range Q,h (Int.fract (((K₀+t*Q:ℕ):ℝ)*β+(k:ℝ)*β))) -
    ((t*Q+Q:ℕ):ℝ)*∫ u in Ioo (0:ℝ) 1,h u =
    ((∑ k∈range (t*Q),h (Int.fract (((K₀+k:ℕ):ℝ)*β))) -
     ((t*Q:ℕ):ℝ)*∫ u in Ioo (0:ℝ) 1,h u) +
    ((∑ k∈range Q,h (Int.fract (((K₀+t*Q:ℕ):ℝ)*β+(k:ℝ)*β))) -
     (Q:ℝ)*∫ u in Ioo (0:ℝ) 1,h u):=by
    push_cast;ring
   rw [H8]
   calc
    _ <= |(∑ k∈range (t*Q),h (Int.fract (((K₀+k:ℕ):ℝ)*β))) -
     ((t*Q:ℕ):ℝ)*∫ u in Ioo (0:ℝ) 1,h u| +
     |(∑ k∈range Q,h (Int.fract (((K₀+t*Q:ℕ):ℝ)*β+(k:ℝ)*β))) -
      (Q:ℝ)*∫ u in Ioo (0:ℝ) 1,h u| := KV _ _
    _ <= (t:ℝ)*(2*L+4*B)+(2*L+4*B):=W8 ih H6
    _ = ((t+1:ℕ):ℝ)*(2*L+4*B):=by push_cast;ring
 have H9:|(∑ k∈range b,h (Int.fract (((K₀+(a*Q+k):ℕ):ℝ)*β))) -
  (b:ℝ)*∫ u in Ioo (0:ℝ) 1,h u| <= 2*(Q:ℝ)*B:=by
  calc
   _ <= |∑ k∈range b,h (Int.fract (((K₀+(a*Q+k):ℕ):ℝ)*β))| +
    |(b:ℝ)*∫ u in Ioo (0:ℝ) 1,h u| := W7 _ _
   _ <= (∑ k∈range b,|h (Int.fract (((K₀+(a*Q+k):ℕ):ℝ)*β))|) +
    (b:ℝ)*B:=by
    apply W8 (Q9 _ _);rw [W0,KT (Y5 b)];exact Q0 H3 (Y5 b)
   _ <= (∑ _k∈range b,B)+(b:ℝ)*B :=
    W8 (Qa fun _ _=>hBnd _ ⟨Yx _,(Yy _).le⟩) Fk
   _ = 2*(b:ℝ)*B:=by rw [Qb,Qc,Ww];ring
   _ <= 2*(Q:ℝ)*B:=by
    have:(b:ℝ)<=(Q:ℝ):=by exact_mod_cast H2.le
    nlinarith
 have Ha:(∑ k∈range N,h (Int.fract (((K₀+k:ℕ):ℝ)*β))) -
  (N:ℝ)*∫ u in Ioo (0:ℝ) 1,h u =
  ((∑ k∈range (a*Q),h (Int.fract (((K₀+k:ℕ):ℝ)*β))) -
   ((a*Q:ℕ):ℝ)*∫ u in Ioo (0:ℝ) 1,h u) +
  ((∑ k∈range b,h (Int.fract (((K₀+(a*Q+k):ℕ):ℝ)*β))) -
   (b:ℝ)*∫ u in Ioo (0:ℝ) 1,h u):=by
  conv_lhs=>rw [hN]
  rw [QC];push_cast;ring
 have Hb:(a:ℝ)<=(N:ℝ)/(Q:ℝ):=by
  rw [Wd H1];exact_mod_cast (by omega:a*Q<=N)
 rw [Ha]
 calc
  _ <= (a:ℝ)*(2*L+4*B)+2*(Q:ℝ)*B :=
   (KV _ _).trans (W8 (H5 a) H9)
  _ <= ((N:ℝ)/(Q:ℝ))*(2*L+4*B)+2*(Q:ℝ)*B :=
   W8 (Q1 Hb (by linarith)) Fk
def RW (o:ℝ) (n j r:ℕ):ℝ :=
 Rp (Rk^[r] (o,n-1-j))-Rp (Rk^[r] (o,j))
lemma R6 {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (n j r:ℕ) :
 |RW o n j r| <= 2*((Ry o r:ℝ)+1):=by
 unfold RW;exact (W7 _ _).trans (by linarith [UZ hα h01 (n-1-j) r,UZ hα h01 j r])
lemma Xk {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1)
 {n j r:ℕ} (hj:j < n) (hn:n<=cfQ o r):RW o n j r=0:=by
 have h1:RN o j r=0:=VY hα h01 (by omega);have h2:RN o (n-1-j) r=0:=VY hα h01 (by omega);have H0:Rk^[r] (o,j)=(RJ^[r] o,0):=Prod.ext (Ul o j r) h1;have H1:Rk^[r] (o,n-1-j)=(RJ^[r] o,0):=Prod.ext (Ul o (n-1-j) r) h2;simp [RW,H0,H1]
lemma XD {a w:ℝ} (ha0:0 < a) (ha1:a<1) (hw0:0<=w) (hw1:w<=1) :
 |Rf a w| <= 1:=by
 have H0:0<=w^2∧w^2<=1:=⟨Wq w,by nlinarith⟩
 have H1:0<=w^3∧w^3<=1:=⟨Wp hw0 3,by nlinarith⟩
 unfold Rf;rw [W6];constructor <;> nlinarith
lemma U2 {a u:ℝ} (ha0:0 < a) (ha1:a<1) (hu0:0<=u) (hu1:u<=1) :
 |(1-u-a*u+a*u^2)/2| <= 1:=by
 have:1-u-a*u+a*u^2=(1-u)*(1-a*u):=by ring
 rw [this,W1,KU (by norm_num:(0:ℝ)<2),W0]
 have H0:|1-u| <= 1:=by rw [W6];constructor <;> linarith
 have H1:|1-a*u| <= 1:=by rw [W6];constructor <;> nlinarith
 nlinarith [KZ (1-u),KZ (1-a*u)]
lemma Jf {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ) :
 let q:=cfQ o r
 let q':=RF o r
 let L0:ℝ->ℝ:=fun u=>(q:ℝ)*((1-u)^2/2) +
  (q':ℝ)*((1-u-RJ^[r] o*u+RJ^[r] o*u^2)/2)
 let L1:ℝ:=(q:ℝ)*RD (RJ^[r] o)+∫ u in Ioo (0:ℝ) 1,L0 u
 (∀ u∈Icc (0:ℝ) 1,|L0 u| <= 2*(q:ℝ)) ∧
 (∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|L0 u-L0 v| <= 2*(q:ℝ)*|u-v|) ∧
 |L1| <= 2*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ):=by
 intro q q' L0 L1;have hm:=XZ hα h01 r;have H0:q'<=q:=JB hα h01 r
 have H1:q<=cfQ o (r+1):=by
  change cfQ o r<=cfQ o (r+1);rw [<- R3 o r];exact JB hα h01 (r+1)
 have H2:1<=Ry o r:=Rc hα h01 r
 have H3:∀ u∈Icc (0:ℝ) 1,|L0 u| <= 2*(q:ℝ):=by
  intro u hu;dsimp only [L0];have H4:=hu.1;have H5:=hu.2
  have h1:|(1-u)^2/2| <= 1:=by rw [W6];constructor <;> nlinarith
  have h2:|(1-u-RJ^[r] o*u+RJ^[r] o*u^2)/2| <= 1 :=
   U2 hm.1 hm.2 H4 H5
  have H6:(q':ℝ)<=(q:ℝ):=by exact_mod_cast H0
  calc
   _ <= |(q:ℝ)*((1-u)^2/2)| + |(q':ℝ)*((1-u-RJ^[r] o*u+RJ^[r] o*u^2)/2)| :=
    KV _ _
   _ <= (q:ℝ)*1+(q':ℝ)*1:=by
    rw [W0 (q:ℝ),W0 (q':ℝ),
     show |(q:ℝ)| = (q:ℝ) from KT (Y5 q),
     show |(q':ℝ)| = (q':ℝ) from KT (Y5 q')]
    exact W8 (Q0 h1 (Y5 q))
     (Q0 h2 (Y5 q'))
   _ <= 2*(q:ℝ):=by linarith
 have H7:∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|L0 u-L0 v| <= 2*(q:ℝ)*|u-v| := by
  intro u hu v hv;dsimp only [L0];have H4:=hu.1;have H5:=hu.2;have H8:=hv.1;have H9:=hv.2
  have h1:|(1-u)^2/2-(1-v)^2/2| <= |u-v| := by
   rw [show (1-u)^2/2-(1-v)^2/2=(u-v)*((u+v-2)/2) by ring,W0]
   have:|(u+v-2)/2| <= 1:=by rw [W6];constructor <;> linarith
   exact (Q0 this (KZ _)).trans_eq (Fj _)
  have h2:|(1-u-RJ^[r] o*u+RJ^[r] o*u^2)/2 -
   (1-v-RJ^[r] o*v+RJ^[r] o*v^2)/2| <= |u-v| := by
   rw [show (1-u-RJ^[r] o*u+RJ^[r] o*u^2)/2 -
    (1-v-RJ^[r] o*v+RJ^[r] o*v^2)/2 =
    (u-v)*((-1-RJ^[r] o+RJ^[r] o*(u+v))/2) by ring,W0]
   have:|(-1-RJ^[r] o+RJ^[r] o*(u+v))/2| <= 1:=by
    rw [W6];constructor <;> nlinarith [hm.1,hm.2]
   exact (Q0 this (KZ _)).trans_eq (Fj _)
  have H6:(q':ℝ)<=(q:ℝ):=by exact_mod_cast H0
  have Ha:(q:ℝ)*((1-u)^2/2)+(q':ℝ)*((1-u-RJ^[r] o*u+RJ^[r] o*u^2)/2) -
   ((q:ℝ)*((1-v)^2/2)+(q':ℝ)*((1-v-RJ^[r] o*v+RJ^[r] o*v^2)/2)) =
   (q:ℝ)*((1-u)^2/2-(1-v)^2/2) +
   (q':ℝ)*((1-u-RJ^[r] o*u+RJ^[r] o*u^2)/2 -
    (1-v-RJ^[r] o*v+RJ^[r] o*v^2)/2):=by ring
  rw [Ha]
  calc
   _ <= (q:ℝ)*|u-v| + (q':ℝ)*|u-v| := by
    refine (KV _ _).trans ?_
    rw [W0 (q:ℝ),W0 (q':ℝ),
     show |(q:ℝ)| = (q:ℝ) from KT (Y5 q),
     show |(q':ℝ)| = (q':ℝ) from KT (Y5 q')]
    exact W8 (Q0 h1 (Y5 q))
     (Q0 h2 (Y5 q'))
   _ <= 2*(q:ℝ)*|u-v| := by nlinarith [KZ (u-v)]
 have Hb:|L1| <= 2*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ):=by
  have Hc:(RJ^[r] o)⁻¹<=(Ry o r:ℝ)+1:=by
   linarith [Ur hα h01 r,(XZ hα h01 (r+1)).2]
  have Hd:|RD (RJ^[r] o)| <= ((Ry o r:ℝ)+1)^2/4:=by
   unfold RD;rw [W1,KU (by have:=hm.1;positivity:0<12*(RJ^[r] o)^2)]
   have He:|-1+3*RJ^[r] o-2*(RJ^[r] o)^2| <= 3:=by
    rw [W6];constructor <;> nlinarith [hm.1,hm.2]
   calc
    _ <= 3/(12*(RJ^[r] o)^2):=Q2 He (by have:=hm.1;positivity)
    _ = (RJ^[r] o)⁻¹^2/4:=by field_simp [hm.1.ne'];ring
    _ <= ((Ry o r:ℝ)+1)^2/4:=by
     apply Q2 _ (by norm_num)
     have:0<=(RJ^[r] o)⁻¹:=(Wo.mpr hm.1).le
     nlinarith
  have Hf:(q:ℝ)*((Ry o r:ℝ)+1)<=2*(cfQ o (r+1):ℝ):=by
   have h1:q*Ry o r<=cfQ o (r+1):=by dsimp only [q];rw [Rs];omega
   have Hg:(q:ℝ)*(Ry o r:ℝ)<=(cfQ o (r+1):ℝ):=by exact_mod_cast h1
   have Hh:(q:ℝ)<=(cfQ o (r+1):ℝ):=by exact_mod_cast H1
   linarith
  have Hi:|∫ u in Ioo (0:ℝ) 1,L0 u| <= 2*(q:ℝ):=by
   have Hj:IntegrableOn L0 (Ioo (0:ℝ) 1) volume:=by
    refine ZR vIooLt
     ((XR (by positivity) H7).aestronglyMeasurable.congr (by
      filter_upwards [Kx ZU] with u hu
      exact congrArg L0 (Jy ⟨hu.1.le,hu.2.le⟩))) (2*(q:ℝ)) ?_
    filter_upwards [Kx ZU] with u hu;exact H3 u ⟨hu.1.le,hu.2.le⟩
   calc
    _ <= ∫ u in Ioo (0:ℝ) 1,|L0 u| := Q4
    _ <= ∫ _u in Ioo (0:ℝ) 1,(2*(q:ℝ)) :=
     K6 Hj.abs (Kh vIoo)
      ZU (fun u hu=>H3 u ⟨hu.1.le,hu.2.le⟩)
    _ = 2*(q:ℝ):=by
     rw [K5,Wv];change (volume (Ioo (0:ℝ) 1)).toReal*_ = _;rw [YG,Fr,Zt Wt,Fi]
  have Hk:(q:ℝ)<=(cfQ o (r+1):ℝ):=by exact_mod_cast H1
  have Hl:(1:ℝ)<=(Ry o r:ℝ):=by exact_mod_cast H2
  calc
   |L1| <= (q:ℝ)*|RD (RJ^[r] o)| + |∫ u in Ioo (0:ℝ) 1,L0 u| := by
    dsimp only [L1];exact (KV _ _).trans (by rw [W0,KT (Y5 q)])
   _ <= (q:ℝ)*(((Ry o r:ℝ)+1)^2/4)+2*(q:ℝ) :=
    W8 (Q0 Hd (Y5 q)) Hi
   _ <= 2*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ):=by nlinarith
 exact ⟨H3,H7,Hb⟩
lemma VU {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1)
 (r m a b:ℕ) (hab:a<=b) :
 let q:=cfQ o r
 let q':=RF o r
 let Q:=cfQ (RJ^[r+1] o) m
 let L0:ℝ->ℝ:=fun u=>(q:ℝ)*((1-u)^2/2) +
  (q':ℝ)*((1-u-RJ^[r] o*u+RJ^[r] o*u^2)/2)
 let L1:ℝ:=(q:ℝ)*RD (RJ^[r] o)+∫ u in Ioo (0:ℝ) 1,L0 u
 let N:ℝ:=((b-a:ℕ):ℝ)/((cfQ o (r+1):ℝ)+(q:ℝ)*RJ^[r+1] o)
 |(∑ j∈Finset.Ico a b,Rp (Rk^[r] (o,j)))-N*L1| <=
  24*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ) +
  24*((b-a:ℕ):ℝ)/(Q:ℝ)+4*(Q:ℝ)*(q:ℝ):=by
 intro q q' Q L0 L1 N;have hm:=XZ hα h01 r;have H0:=XZ hα h01 (r+1);have H1:=Xt hα (r+1);have H2:1<=q:=RA hα h01 r;have H3:1<=cfQ o (r+1):=RA hα h01 (r+1);have H4:q'<=q:=JB hα h01 r
 have H5:q<=cfQ o (r+1):=by
  change cfQ o r<=cfQ o (r+1);rw [<- R3 o r];exact JB hα h01 (r+1)
 have H6:1<=Q:=RA H1 H0 m
 have H7:(0:ℝ)<(Q:ℝ):=by exact_mod_cast H6
 have H8:1<=Ry o r:=Rc hα h01 r
 have H9:(0:ℝ)<(cfQ o (r+1):ℝ)+(q:ℝ)*RJ^[r+1] o:=by
  have:=H0.1;positivity
 obtain ⟨hhBnd,hhLip,hmeanF_le⟩:=Jf hα h01 r
 let K₀:ℕ:=RN o a (r+1)+1
 let K₁:ℕ:=RN o b (r+1)
 have Ha:1<=K₀:=by omega
 by_cases hshort:K₁<=K₀
 ·
  have Hb:b-a<=6*cfQ o (r+1):=by
   have Hc:K₀=1∨R8 o (r+1) (K₀-1)<=a:=by
    by_cases h0:RN o a (r+1)=0
    . left;omega
    . right;exact (JK hα h01 (r+1) a (by omega)).mp (by omega)
   have Hd:b < R8 o (r+1) (K₁+1):=by
    by_contra Hk;push Not at Hk
    have:=(JK hα h01 (r+1) b (by omega)).mpr Hk;omega
   have He:=Uq hα h01 (r+1);have Hf:=(X6 hα h01 (r+1) Ha).2;have Hg:=JB hα h01 (r+1)
   have Hh:R8 o (r+1) (K₁+1)<=R8 o (r+1) (K₀+1):=by
    rcases FY hshort with heq | HA
    . rw [heq]
    . exact (Xl hα h01 (r+1) (by omega)).le
   by_cases Hw:K₀=1
   . have h1:R8 o (r+1) (K₀+1)<=R8 o (r+1) 1+(cfQ o (r+1)+RF o (r+1)):=by
      rw [Hw];have Hi:=(X6 hα h01 (r+1) Fk).2
      have Hj:R8 o (r+1) 1<=R8 o (r+1) (1+1) :=
       (Xl hα h01 (r+1) (by omega)).le
      omega
     omega
   . have Hk:R8 o (r+1) (K₀-1)<=a:=Hc.resolve_left Hw
     have Hl:=(X6 hα h01 (r+1) (show 1<=K₀-1 by omega)).2
     have Hm:R8 o (r+1) K₀-R8 o (r+1) (K₀-1)<=cfQ o (r+1)+RF o (r+1):=by
      simpa [show K₀-1+1=K₀ by omega] using Hl
     have Hn:R8 o (r+1) (K₀-1)<=R8 o (r+1) K₀ :=
      (Xl hα h01 (r+1) (by omega)).le
     have Hj:R8 o (r+1) K₀<=R8 o (r+1) (K₀+1) :=
      (Xl hα h01 (r+1) (by omega)).le
     omega
  have Ho:|∑ j∈Finset.Ico a b,Rp (Rk^[r] (o,j))| <=
   6*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ):=by
   calc
    _ <= ∑ j∈Finset.Ico a b,|Rp (Rk^[r] (o,j))| := Q9 _ _
    _ <= ∑ _j∈Finset.Ico a b,((Ry o r:ℝ)+1) :=
     Qa fun j _=>UZ hα h01 j r
    _ = ((b-a:ℕ):ℝ)*((Ry o r:ℝ)+1):=by rw [Qb,Yg,Ww]
    _ <= (6*(cfQ o (r+1):ℝ))*((Ry o r:ℝ)+1) :=
     Q1 (by exact_mod_cast Hb) (by positivity)
    _ = 6*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ):=by ring
  have Hp:N<=6:=by
   dsimp only [N];rw [Wc H9]
   have h1:((b-a:ℕ):ℝ)<=6*(cfQ o (r+1):ℝ):=by exact_mod_cast Hb
   have Hq:0<=(q:ℝ)*RJ^[r+1] o:=Wa (Y5 q) H0.1.le;linarith
  have Hr:0<=N:=Wb (Y5 _) H9.le
  calc
   _ <= |∑ j∈Finset.Ico a b,Rp (Rk^[r] (o,j))| + N*|L1| :=
    (W7 _ _).trans (by rw [W0,KT Hr])
   _ <= 6*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ) +
    6*(2*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ)) :=
    W8 Ho (W9 Hp hmeanF_le (KZ _) (by norm_num))
   _ <= 24*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ) +
    24*((b-a:ℕ):ℝ)/(Q:ℝ)+4*(Q:ℝ)*(q:ℝ):=by
    have h0:0<=((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ):=by positivity
    have h1:0<=24*((b-a:ℕ):ℝ)/(Q:ℝ):=by positivity
    have h2:0<=4*(Q:ℝ)*(q:ℝ):=by positivity
    linarith
 ·
  push Not at hshort
  let J₀:=R8 o (r+1) K₀
  let J₁:=R8 o (r+1) K₁
  have Hs:a<=J₀:=by
   by_contra HA;push Not at HA
   have:=(JK hα h01 (r+1) a Ha).mpr HA.le;omega
  have Ht:J₀<=J₁:=(Xl hα h01 (r+1) hshort).le;have Hu:J₁<=b:=(JK hα h01 (r+1) b (by omega)).mp Fk
  have Hv:J₀-a<=4*cfQ o (r+1):=by
   by_cases h0:RN o a (r+1)=0
   . have Hw:K₀=1:=by omega
     have:=Uq hα h01 (r+1);dsimp only [J₀];rw [Hw];omega
   . have Hk:=(JK hα h01 (r+1) a (by omega:1<=RN o a (r+1))).mp Fk
     have Hx:=(X6 hα h01 (r+1) (by omega:1<=RN o a (r+1))).2;have Hy:=JB hα h01 (r+1);dsimp only [J₀,K₀];omega
  have Hz:b-J₁<=2*cfQ o (r+1):=by
   have HA:b < R8 o (r+1) (K₁+1):=by
    by_contra Hk;push Not at Hk
    have:=(JK hα h01 (r+1) b (by omega)).mpr Hk;omega
   have Hx:=(X6 hα h01 (r+1) (by omega:1<=K₁)).2;have Hy:=JB hα h01 (r+1);dsimp only [J₁];omega
  let M:ℕ:=K₁-K₀
  have HB:|(M:ℝ)-N| <= 7:=by
   have HC:=VF hα h01 (r+1) Ha hshort.le
   have HD:((b-a:ℕ):ℝ)-((J₁-J₀:ℕ):ℝ)=((J₀-a:ℕ):ℝ)+((b-J₁:ℕ):ℝ):=by
    have HE:J₁-J₀<=b-a:=by omega
    have HF:(b-a)-(J₁-J₀)=(J₀-a)+(b-J₁):=by omega
    rw [<- Y6 HE,HF];push_cast;rfl
   have HG:|((b-a:ℕ):ℝ)-(M:ℝ)*((cfQ o (r+1):ℝ)+(q:ℝ)*RJ^[r+1] o)| <=
    7*((cfQ o (r+1):ℝ)+(q:ℝ)*RJ^[r+1] o):=by
    rw [R3] at HC
    have h1:((b-a:ℕ):ℝ)-(M:ℝ)*((cfQ o (r+1):ℝ)+(q:ℝ)*RJ^[r+1] o) =
     (((J₀-a:ℕ):ℝ)+((b-J₁:ℕ):ℝ)) +
     (((J₁-J₀:ℕ):ℝ)-(M:ℝ)*((cfQ o (r+1):ℝ)+(q:ℝ)*RJ^[r+1] o)):=by linarith
    rw [h1]
    have HH:|((J₀-a:ℕ):ℝ)+((b-J₁:ℕ):ℝ)| <= 6*(cfQ o (r+1):ℝ):=by
     rw [KT (by positivity)];exact_mod_cast (by omega:(J₀-a)+(b-J₁)<=6*cfQ o (r+1))
    have HI:(q:ℝ)<=(cfQ o (r+1):ℝ):=by exact_mod_cast H5
    calc
     _ <= |((J₀-a:ℕ):ℝ)+((b-J₁:ℕ):ℝ)| +
      |((J₁-J₀:ℕ):ℝ)-(M:ℝ)*((cfQ o (r+1):ℝ)+(q:ℝ)*RJ^[r+1] o)| := KV _ _
     _ <= 6*(cfQ o (r+1):ℝ)+(q:ℝ):=W8 HH HC
     _ <= 7*((cfQ o (r+1):ℝ)+(q:ℝ)*RJ^[r+1] o):=by
      have Hq:0<=(q:ℝ)*RJ^[r+1] o:=Wa (Y5 q) H0.1.le;linarith
   rw [KX]
   have HJ:N-(M:ℝ)=(((b-a:ℕ):ℝ)-(M:ℝ)*((cfQ o (r+1):ℝ)+(q:ℝ)*RJ^[r+1] o)) /
    ((cfQ o (r+1):ℝ)+(q:ℝ)*RJ^[r+1] o):=by dsimp only [N];field_simp [H9.ne']
   rw [HJ,W1,KU H9,Wc H9];exact HG
  have HK:∑ j∈Finset.Ico a b,Rp (Rk^[r] (o,j)) =
   (∑ j∈Finset.Ico a J₀,Rp (Rk^[r] (o,j))) +
   (∑ j∈Finset.Ico J₀ J₁,Rp (Rk^[r] (o,j))) +
   (∑ j∈Finset.Ico J₁ b,Rp (Rk^[r] (o,j))):=by
   rw [QD _ Hs Ht,
    QD _ (Hs.trans Ht) Hu]
  have HL:∑ j∈Finset.Ico J₀ J₁,Rp (Rk^[r] (o,j)) =
   (M:ℝ)*((q:ℝ)*RD (RJ^[r] o)) +
   (q:ℝ)*(Rf (RJ^[r] o) (1-Int.fract ((K₁:ℝ)*RJ^[r+1] o)) -
    Rf (RJ^[r] o) (1-Int.fract ((K₀:ℝ)*RJ^[r+1] o))) +
   (∑ k∈range M,L0 (Int.fract (((K₀+k:ℕ):ℝ)*RJ^[r+1] o))) +
   (q':ℝ)*((1-Int.fract ((K₁:ℝ)*RJ^[r+1] o) -
    RJ^[r] o*Int.fract ((K₁:ℝ)*RJ^[r+1] o) +
    RJ^[r] o*(Int.fract ((K₁:ℝ)*RJ^[r+1] o))^2)/2 -
    (1-Int.fract ((K₀:ℝ)*RJ^[r+1] o) -
     RJ^[r] o*Int.fract ((K₀:ℝ)*RJ^[r+1] o) +
     RJ^[r] o*(Int.fract ((K₀:ℝ)*RJ^[r+1] o))^2)/2):=by
   have HM:∀ k₁:ℕ,K₀<=k₁ ->
    ∑ j∈Finset.Ico (R8 o (r+1) K₀) (R8 o (r+1) k₁),
     Rp (Rk^[r] (o,j)) =
    ((k₁-K₀:ℕ):ℝ)*((q:ℝ)*RD (RJ^[r] o)) +
    (q:ℝ)*(Rf (RJ^[r] o) (1-Int.fract ((k₁:ℝ)*RJ^[r+1] o)) -
     Rf (RJ^[r] o) (1-Int.fract ((K₀:ℝ)*RJ^[r+1] o))) +
    (∑ k∈range (k₁-K₀),L0 (Int.fract (((K₀+k:ℕ):ℝ)*RJ^[r+1] o))) +
    (q':ℝ)*((1-Int.fract ((k₁:ℝ)*RJ^[r+1] o) -
     RJ^[r] o*Int.fract ((k₁:ℝ)*RJ^[r+1] o) +
     RJ^[r] o*(Int.fract ((k₁:ℝ)*RJ^[r+1] o))^2)/2 -
     (1-Int.fract ((K₀:ℝ)*RJ^[r+1] o) -
      RJ^[r] o*Int.fract ((K₀:ℝ)*RJ^[r+1] o) +
      RJ^[r] o*(Int.fract ((K₀:ℝ)*RJ^[r+1] o))^2)/2):=by
    intro k₁ hk₁
    induction k₁,hk₁ using Yw with
    | base=>simp
    | succ k₁ hk₁ ih =>
     have h1:R8 o (r+1) K₀<=R8 o (r+1) k₁:=by
      rcases FY hk₁ with rfl | HA;· exact Fk
      . exact (Xl hα h01 (r+1) HA).le
     have h2:R8 o (r+1) k₁<=R8 o (r+1) (k₁+1) :=
      (Xl hα h01 (r+1) (Nat.lt_succ_self k₁)).le
     rw [<- QD _ h1 h2,ih,
      Vg hα h01 r (by omega:1<=k₁),
      show k₁+1-K₀=(k₁-K₀)+1 by omega,QB,
      show K₀+(k₁-K₀)=k₁ by omega]
     dsimp only [L0,q,q'];push_cast;ring
   exact HM K₁ hshort.le
  have HN:(M:ℝ)<=((b-a:ℕ):ℝ)/(cfQ o (r+1):ℝ):=by
   have h1:M*cfQ o (r+1)<=J₁-J₀:=by
    have HO:∀ k₁:ℕ,K₀<=k₁->(k₁-K₀)*cfQ o (r+1) <=
     R8 o (r+1) k₁-R8 o (r+1) K₀:=by
     intro k₁ hk₁;induction k₁,hk₁ using Yw with
     | base=>simp
     | succ k₁ hk₁ ih =>
      have hs:=(X6 hα h01 (r+1) (by omega:1<=k₁)).1
      have HE:R8 o (r+1) K₀<=R8 o (r+1) k₁:=by
       rcases FY hk₁ with rfl | HA;· exact Fk
       . exact (Xl hα h01 (r+1) HA).le
      have HA:R8 o (r+1) k₁ < R8 o (r+1) (k₁+1) :=
       Xl hα h01 (r+1) (Nat.lt_succ_self k₁)
      rw [show k₁+1-K₀=(k₁-K₀)+1 by omega,FM,Fi];omega
    exact HO K₁ hshort.le
   have h2:M*cfQ o (r+1)<=b-a:=h1.trans (by omega);rw [Wd (by exact_mod_cast H3)];exact_mod_cast h2
  have HP:((M:ℝ)/(Q:ℝ))*(2*(2*(q:ℝ))+4*(2*(q:ℝ)))+2*(Q:ℝ)*(2*(q:ℝ)) <=
   12*((b-a:ℕ):ℝ)/(Q:ℝ)+4*(Q:ℝ)*(q:ℝ):=by
   have HI:(q:ℝ)<=(cfQ o (r+1):ℝ):=by exact_mod_cast H5
   have h1:(M:ℝ)*(q:ℝ)<=((b-a:ℕ):ℝ):=by
    calc
     (M:ℝ)*(q:ℝ)<=(((b-a:ℕ):ℝ)/(cfQ o (r+1):ℝ))*(cfQ o (r+1):ℝ) :=
      W9 HN HI (Y5 q) (by positivity)
     _ = ((b-a:ℕ):ℝ):=div_mul_cancel₀ _ (by positivity)
   have h2:((M:ℝ)/(Q:ℝ))*(12*(q:ℝ))<=12*((b-a:ℕ):ℝ)/(Q:ℝ):=by
    rw [div_mul_eq_mul_div,Wi H7];linarith
   linarith
  have HQ:|(∑ k∈range M,L0 (Int.fract (((K₀+k:ℕ):ℝ)*RJ^[r+1] o))) -
   (M:ℝ)*∫ u in Ioo (0:ℝ) 1,L0 u| <=
   12*((b-a:ℕ):ℝ)/(Q:ℝ)+4*(Q:ℝ)*(q:ℝ):=by
   have h1:|(∑ k∈range M,L0 (Int.fract (((K₀+k:ℕ):ℝ)*RJ^[r+1] o))) -
    (M:ℝ)*∫ u in Ioo (0:ℝ) 1,L0 u| <=
    ((M:ℝ)/(Q:ℝ))*(2*(2*(q:ℝ))+4*(2*(q:ℝ)))+2*(Q:ℝ)*(2*(q:ℝ)) :=
    UN H1 H0 m (h:=L0) (L:=2*(q:ℝ)) (B:=2*(q:ℝ))
     (by positivity) (by positivity) hhBnd hhLip K₀ M
   exact h1.trans HP
  have HR (w:ℝ) (hw:w∈Icc (0:ℝ) 1):|Rf (RJ^[r] o) w| <= 1 :=
   XD hm.1 hm.2 hw.1 hw.2
  have HS (u:ℝ) (hu:u∈Icc (0:ℝ) 1) :
   |(1-u-RJ^[r] o*u+RJ^[r] o*u^2)/2| <= 1 :=
   U2 hm.1 hm.2 hu.1 hu.2
  have HT:|∑ j∈Finset.Ico a J₀,Rp (Rk^[r] (o,j))| <=
   4*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ):=by
   calc
    _ <= ∑ j∈Finset.Ico a J₀,|Rp (Rk^[r] (o,j))| := Q9 _ _
    _ <= ∑ _j∈Finset.Ico a J₀,((Ry o r:ℝ)+1) :=
     Qa fun j _=>UZ hα h01 j r
    _ = ((J₀-a:ℕ):ℝ)*((Ry o r:ℝ)+1):=by rw [Qb,Yg,Ww]
    _ <= (4*(cfQ o (r+1):ℝ))*((Ry o r:ℝ)+1) :=
     Q1 (by exact_mod_cast Hv) (by positivity)
    _ = 4*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ):=by ring
  have HU:|∑ j∈Finset.Ico J₁ b,Rp (Rk^[r] (o,j))| <=
   2*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ):=by
   calc
    _ <= ∑ j∈Finset.Ico J₁ b,|Rp (Rk^[r] (o,j))| := Q9 _ _
    _ <= ∑ _j∈Finset.Ico J₁ b,((Ry o r:ℝ)+1) :=
     Qa fun j _=>UZ hα h01 j r
    _ = ((b-J₁:ℕ):ℝ)*((Ry o r:ℝ)+1):=by rw [Qb,Yg,Ww]
    _ <= (2*(cfQ o (r+1):ℝ))*((Ry o r:ℝ)+1) :=
     Q1 (by exact_mod_cast Hz) (by positivity)
    _ = 2*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ):=by ring
  have HV:(∑ j∈Finset.Ico a b,Rp (Rk^[r] (o,j)))-N*L1 =
   (∑ j∈Finset.Ico a J₀,Rp (Rk^[r] (o,j))) +
   (∑ j∈Finset.Ico J₁ b,Rp (Rk^[r] (o,j))) +
   ((M:ℝ)-N)*L1 +
   (q:ℝ)*(Rf (RJ^[r] o) (1-Int.fract ((K₁:ℝ)*RJ^[r+1] o)) -
    Rf (RJ^[r] o) (1-Int.fract ((K₀:ℝ)*RJ^[r+1] o))) +
   (q':ℝ)*((1-Int.fract ((K₁:ℝ)*RJ^[r+1] o) -
    RJ^[r] o*Int.fract ((K₁:ℝ)*RJ^[r+1] o) +
    RJ^[r] o*(Int.fract ((K₁:ℝ)*RJ^[r+1] o))^2)/2 -
    (1-Int.fract ((K₀:ℝ)*RJ^[r+1] o) -
     RJ^[r] o*Int.fract ((K₀:ℝ)*RJ^[r+1] o) +
     RJ^[r] o*(Int.fract ((K₀:ℝ)*RJ^[r+1] o))^2)/2) +
   ((∑ k∈range M,L0 (Int.fract (((K₀+k:ℕ):ℝ)*RJ^[r+1] o))) -
    (M:ℝ)*∫ u in Ioo (0:ℝ) 1,L0 u):=by
   rw [HK,HL];dsimp only [L1];ring
  rw [HV]
  have HW:|(q:ℝ)*(Rf (RJ^[r] o) (1-Int.fract ((K₁:ℝ)*RJ^[r+1] o)) -
   Rf (RJ^[r] o) (1-Int.fract ((K₀:ℝ)*RJ^[r+1] o)))| <= 2*(q:ℝ):=by
   rw [W0,KT (Y5 q)]
   have h1:=HR (1-Int.fract ((K₁:ℝ)*RJ^[r+1] o))
    ⟨by linarith [Yy ((K₁:ℝ)*RJ^[r+1] o)],by linarith [Yx ((K₁:ℝ)*RJ^[r+1] o)]⟩
   have h2:=HR (1-Int.fract ((K₀:ℝ)*RJ^[r+1] o))
    ⟨by linarith [Yy ((K₀:ℝ)*RJ^[r+1] o)],by linarith [Yx ((K₀:ℝ)*RJ^[r+1] o)]⟩
   exact (Q0 ((W7 _ _).trans (W8 h1 h2)) (Y5 q)).trans_eq (by ring)
  have HX:|(q':ℝ)*((1-Int.fract ((K₁:ℝ)*RJ^[r+1] o) -
   RJ^[r] o*Int.fract ((K₁:ℝ)*RJ^[r+1] o) +
   RJ^[r] o*(Int.fract ((K₁:ℝ)*RJ^[r+1] o))^2)/2 -
   (1-Int.fract ((K₀:ℝ)*RJ^[r+1] o) -
    RJ^[r] o*Int.fract ((K₀:ℝ)*RJ^[r+1] o) +
    RJ^[r] o*(Int.fract ((K₀:ℝ)*RJ^[r+1] o))^2)/2)| <= 2*(q:ℝ):=by
   rw [W0,KT (Y5 q')]
   have h1:=HS (Int.fract ((K₁:ℝ)*RJ^[r+1] o))
    ⟨Yx _,(Yy _).le⟩
   have h2:=HS (Int.fract ((K₀:ℝ)*RJ^[r+1] o))
    ⟨Yx _,(Yy _).le⟩
   have HI:(q':ℝ)<=(q:ℝ):=by exact_mod_cast H4
   calc
    _ <= (q':ℝ)*(1+1):=Q0 ((W7 _ _).trans (W8 h1 h2)) (Y5 q')
    _ <= 2*(q:ℝ):=by linarith
  have HY:|((M:ℝ)-N)*L1| <= 14*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ):=by
   rw [W0]
   calc
    _ <= 7*(2*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ)) :=
     W9 HB hmeanF_le (KZ _) (by norm_num)
    _ = 14*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ):=by ring
  have HZ:∀ x₁ x₂ x₃ x₄ x₅ x₆:ℝ,
   |x₁+x₂+x₃+x₄+x₅+x₆| <= |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| := by
   intro x₁ x₂ x₃ x₄ x₅ x₆
   linarith [KV (x₁+x₂+x₃+x₄+x₅) x₆,KV (x₁+x₂+x₃+x₄) x₅,
    KV (x₁+x₂+x₃) x₄,KV (x₁+x₂) x₃,KV x₁ x₂]
  have HI:(q:ℝ)<=(cfQ o (r+1):ℝ):=by exact_mod_cast H5
  have H00:(1:ℝ)<=(Ry o r:ℝ):=by exact_mod_cast H8
  have H01:12*((b-a:ℕ):ℝ)/(Q:ℝ)<=24*((b-a:ℕ):ℝ)/(Q:ℝ) :=
   Q2 (Q1 (by norm_num) (Y5 _)) H7.le
  calc
   _ <= |∑ j∈Finset.Ico a J₀,Rp (Rk^[r] (o,j))| +
    |∑ j∈Finset.Ico J₁ b,Rp (Rk^[r] (o,j))| +
    |((M:ℝ)-N)*L1| +
    |(q:ℝ)*(Rf (RJ^[r] o) (1-Int.fract ((K₁:ℝ)*RJ^[r+1] o)) -
     Rf (RJ^[r] o) (1-Int.fract ((K₀:ℝ)*RJ^[r+1] o)))| +
    |(q':ℝ)*((1-Int.fract ((K₁:ℝ)*RJ^[r+1] o) -
     RJ^[r] o*Int.fract ((K₁:ℝ)*RJ^[r+1] o) +
     RJ^[r] o*(Int.fract ((K₁:ℝ)*RJ^[r+1] o))^2)/2 -
     (1-Int.fract ((K₀:ℝ)*RJ^[r+1] o) -
      RJ^[r] o*Int.fract ((K₀:ℝ)*RJ^[r+1] o) +
      RJ^[r] o*(Int.fract ((K₀:ℝ)*RJ^[r+1] o))^2)/2)| +
    |(∑ k∈range M,L0 (Int.fract (((K₀+k:ℕ):ℝ)*RJ^[r+1] o))) -
     (M:ℝ)*∫ u in Ioo (0:ℝ) 1,L0 u| := HZ _ _ _ _ _ _
   _ <= 4*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ) +
    2*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ) +
    14*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ) +
    2*(q:ℝ)+2*(q:ℝ) +
    (12*((b-a:ℕ):ℝ)/(Q:ℝ)+4*(Q:ℝ)*(q:ℝ)) :=
    W8 (W8 (W8 (W8 (W8 HT HU) HY) HW) HX) HQ
   _ <= 24*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ) +
    24*((b-a:ℕ):ℝ)/(Q:ℝ)+4*(Q:ℝ)*(q:ℝ):=by
    have H02:4*(q:ℝ)<=4*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ) :=
     calc
      4*(q:ℝ)<=4*(cfQ o (r+1):ℝ):=by linarith
      _ = 4*1*(cfQ o (r+1):ℝ):=by ring
      _ <= 4*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ) :=
       Q1 (by linarith) (Y5 _)
    linarith only [H02,H01]
lemma Ui (a b:ℕ) (f g:ℕ->ℝ) {C₁ C₂ B:ℝ}
 (hC1:0<=C₁) (hC2:0<=C₂) (hB:0<=B)
 (hgB:∀ j∈Finset.Ico a b,|g j| <= B)
 (hf:∀ u v,a<=u->u<=v->v<=b->|∑ j∈Finset.Ico u v,f j| <= C₁+C₂*((v-u:ℕ):ℝ)) :
 |∑ j∈Finset.Ico a b,f j*g j| <=
  B*((((Finset.Ico a b).filter (fun j=>j+1 < b∧g (j+1)≠g j)).card+1:ℕ)*C₁ +
   C₂*((b-a:ℕ):ℝ)):=by
 induction hn:b-a using Yq generalizing a with
 | _ d ih =>
  rw [<- hn]
  by_cases hab:b<=a
  . have h0:Finset.Ico a b=∅:=Finset.Ico_eq_empty_of_le hab
    rw [h0,Y0,W5];exact Wa hB (add_nonneg (Wa (Y5 _) hC1) (Wa hC2 (Y5 _)))
  . push Not at hab
    let J:=(Finset.Ico a b).filter (fun j=>j+1 < b∧g (j+1)≠g j)
    by_cases hJ:J=∅
    ·
     have H0:∀ j,a<=j->j < b->g j=g a:=by
      intro j hj_lo
      induction j,hj_lo using Yw with
      | base=>intro _;rfl
      | succ k hk ihk =>
       intro hk1
       have H1:k∉J:=by rw [hJ];simp
       have H2:k∈Finset.Ico a b:=QP.mpr ⟨hk,by omega⟩
       have H3:¬(k+1 < b∧g (k+1)≠g k):=fun hc=>H1 (QS.mpr ⟨H2,hc⟩)
       have H4:g (k+1)=g k:=by by_contra hne;exact H3 ⟨hk1,hne⟩
       rw [H4,ihk (by omega)]
     rw [Qf rfl (fun j hj=>by rw [H0 j (QP.mp hj).1 (QP.mp hj).2]),
      <- Qx,W0,Fo]
     have H5:J.card=0:=by rw [hJ];simp
     change |g a| * |∑ j∈Finset.Ico a b,f j| <= B*(((J.card+1:ℕ):ℝ)*C₁+C₂*((b-a:ℕ):ℝ));rw [H5];push_cast;have H6:=hgB a (QP.mpr ⟨Fk,hab⟩);have H7:=hf a b Fk hab.le Fk
     have h1:|g a| * |∑ j∈Finset.Ico a b,f j| <= B*(C₁+C₂*((b-a:ℕ):ℝ)) :=
      W9 H6 H7 (KZ _) hB
     linarith
    ·
     have H8:J.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hJ
     let c:=J.min' H8
     have H9:c∈J:=Finset.min'_mem J H8;have Ha:c∈Finset.Ico a b:=(QS.mp H9).1;have Hb:a<=c:=(QP.mp Ha).1;have Hc:c+1 < b:=(QS.mp H9).2.1
     have Hd:∀ j,a<=j->j < c+1->g j=g a:=by
      intro j hj_lo
      induction j,hj_lo using Yw with
      | base=>intro _;rfl
      | succ k hk ihk =>
       intro hk1
       have He:k < c:=by omega
       have H1:k∉J:=fun hkJ=>not_le_of_gt He (Finset.min'_le J k hkJ)
       have H2:k∈Finset.Ico a b:=QP.mpr ⟨hk,by omega⟩
       have H4:g (k+1)=g k:=by
        by_contra hne;exact H1 (QS.mpr ⟨H2,by omega,hne⟩)
       rw [H4,ihk (by omega)]
     have hL:|∑ j∈Finset.Ico a (c+1),f j*g j| <=
      B*(C₁+C₂*(((c+1)-a:ℕ):ℝ)):=by
      rw [Qf rfl (fun j hj=>by rw [Hd j (QP.mp hj).1 (QP.mp hj).2]),
       <- Qx,W0,Fo]
      exact W9 (hgB a (QP.mpr ⟨Fk,hab⟩))
       (hf a (c+1) Fk (by omega) (by omega)) (KZ _) hB
     have hR:=ih (b-(c+1)) (by omega) (c+1)
      (fun j hj=>hgB j (QP.mpr ⟨Fn (by omega) (QP.mp hj).1,(QP.mp hj).2⟩))
      (fun u v hu huv hv=>hf u v (by omega) huv hv) rfl
     let L0:=(Finset.Ico (c+1) b).filter (fun j=>j+1 < b∧g (j+1)≠g j)
     have Hf:L0.card+1<=J.card:=by
      have Hg:insert c L0⊆J:=by
       intro j hj;rcases QR.mp hj with rfl | hjR
       . exact H9
       . have h1:=QS.mp hjR
         have h2:=QP.mp h1.1
         exact QS.mpr ⟨QP.mpr ⟨by omega,h2.2⟩,h1.2⟩
      have Hh:c∉L0:=by simp [L0]
      have:=QI Hg
      rwa [Qr Hh] at this
     rw [<- QD _ (show a<=c+1 by omega) Hc.le]
     change |∑ j∈Finset.Ico a (c+1),f j*g j+∑ j∈Finset.Ico (c+1) b,f j*g j| <=
      B*(((J.card+1:ℕ):ℝ)*C₁+C₂*((b-a:ℕ):ℝ))
     calc
      _ <= |∑ j∈Finset.Ico a (c+1),f j*g j| + |∑ j∈Finset.Ico (c+1) b,f j*g j| := KV _ _
      _ <= B*(C₁+C₂*(((c+1)-a:ℕ):ℝ)) +
       B*(((L0.card+1:ℕ):ℝ)*C₁+C₂*((b-(c+1):ℕ):ℝ)):=W8 hL hR
      _ = B*(((L0.card+2:ℕ):ℝ)*C₁+C₂*((b-a:ℕ):ℝ)):=by
       have Hi:(((c+1)-a:ℕ):ℝ)+((b-(c+1):ℕ):ℝ)=((b-a:ℕ):ℝ):=by
        have Hj:(c+1-a)+(b-(c+1))=b-a:=by omega
        rw [<- Y7,Hj]
       push_cast;linear_combination B*C₂*Hi
      _ <= B*(((J.card+1:ℕ):ℝ)*C₁+C₂*((b-a:ℕ):ℝ)):=by
       have Hk:((L0.card+2:ℕ):ℝ)<=((J.card+1:ℕ):ℝ):=by exact_mod_cast (by omega:L0.card+2<=J.card+1)
       have:((L0.card+2:ℕ):ℝ)*C₁<=((J.card+1:ℕ):ℝ)*C₁ :=
        Q1 Hk hC1
       nlinarith
lemma Jb {h:ℕ->ℕ} (hmono:∀ {i j},i<=j->h i<=h j) (n:ℕ) :
 ((range n).filter (fun j=>j+1 < n∧h (j+1)≠h j)).card<=h (n-1):=by
 cases n with
 | zero=>simp
 | succ m =>
  have H0:∀ k:ℕ,((range k).filter (fun j=>h (j+1)≠h j)).card<=h k:=by
   intro k;induction k with
   | zero=>simp
   | succ k ih =>
    rw [range_add_one,Qq]
    split_ifs with hne
    . rw [Qr (by simp)]
      have H1:h k<=h (k+1):=hmono (Yo k);have H2:h k < h (k+1):=Fm H1 (Ne.symm hne);omega
    . have H1:h k<=h (k+1):=hmono (Yo k)
      omega
  have H3:(range (m+1)).filter (fun j=>j+1 < m+1∧h (j+1)≠h j) ⊆
   (range m).filter (fun j=>h (j+1)≠h j):=by
   intro j hj;simp only [QS,QT] at hj ⊢;exact ⟨by omega,hj.2.2⟩
  simpa using (QI H3).trans (H0 m)
theorem U8 {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1)
 {n r s:ℕ} (hn:1<=n) (hrs:r < s) :
 |(n:ℝ)⁻¹*∑ j∈range n,RW o n j r*RW o n j s| <=
  3200*((Ry o r:ℝ)+1)*((Ry o s:ℝ)+1)*(1/2:ℝ)^((s-r)/4):=by
 have H0:(0:ℝ)<(n:ℝ):=by exact_mod_cast hn
 by_cases hsmall:n<=cfQ o s
 . have H1:∑ j∈range n,RW o n j r*RW o n j s=0 :=
    QG fun j hj=>by rw [Xk hα h01 (QT.mp hj) hsmall,Fu]
   rw [H1,Fu,W5];positivity
 push Not at hsmall
 by_cases hclose:s-r<=8
 . have H2:(1/4:ℝ)<=(1/2:ℝ)^((s-r)/4):=by
    have H3:(s-r)/4<=2:=by omega
    calc
     (1/4:ℝ)=(1/2:ℝ)^2:=by norm_num
     _ <= (1/2:ℝ)^((s-r)/4):=FS (by norm_num) (by norm_num) H3
   calc
    |(n:ℝ)⁻¹*∑ j∈range n,RW o n j r*RW o n j s|
     = (n:ℝ)⁻¹*|∑ j∈range n,RW o n j r*RW o n j s| := by
      rw [W0,KU (Wo.mpr H0)]
    _ <= (n:ℝ)⁻¹*∑ j∈range n,|RW o n j r*RW o n j s| :=
     Q0 (Q9 _ _) (Wn.mpr H0.le)
    _ <= (n:ℝ)⁻¹*∑ _j∈range n,(4*((Ry o r:ℝ)+1)*((Ry o s:ℝ)+1)):=by
     apply Q0 _ (Wn.mpr H0.le);apply Qa;intro j _;rw [W0]
     calc
      _ <= (2*((Ry o r:ℝ)+1))*(2*((Ry o s:ℝ)+1)) :=
       W9 (R6 hα h01 n j r) (R6 hα h01 n j s) (KZ _) (by positivity)
      _ = 4*((Ry o r:ℝ)+1)*((Ry o s:ℝ)+1):=by ring
    _ = 4*((Ry o r:ℝ)+1)*((Ry o s:ℝ)+1):=by
     rw [Qb,Qc,Ww,<- Fp,WB H0.ne',Fi]
    _ <= 3200*((Ry o r:ℝ)+1)*((Ry o s:ℝ)+1)*(1/2:ℝ)^((s-r)/4):=by
     have H4:0<=((Ry o r:ℝ)+1)*((Ry o s:ℝ)+1):=by positivity
     nlinarith
 push Not at hclose
 let m:ℕ:=(s-r-1)/2
 let Q:ℕ:=cfQ (RJ^[r+1] o) m
 have H5:=Xt hα (r+1);have H6:=XZ hα h01 (r+1);have H7:1<=Q:=RA H5 H6 m
 have H8:(0:ℝ)<(Q:ℝ):=by exact_mod_cast H7
 have H9:1<=cfQ o s:=RA hα h01 s
 have Ha:(0:ℝ)<(cfQ o s:ℝ):=by exact_mod_cast H9
 let C₁:ℝ:=48*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ)+8*(Q:ℝ)*(cfQ o r:ℝ)
 let C₂:ℝ:=48/(Q:ℝ)
 have Hb (u v:ℕ) (hu:0<=u) (huv:u<=v) (hv:v<=n) :
  |∑ j∈Finset.Ico u v,RW o n j r| <= C₁+C₂*((v-u:ℕ):ℝ):=by
  have Hc:∑ j∈Finset.Ico u v,Rp (Rk^[r] (o,n-1-j)) =
   ∑ k∈Finset.Ico (n-v) (n-u),Rp (Rk^[r] (o,k)):=by
   refine Y3 (fun j _=>n-1-j) ?_ ?_ ?_ ?_
   . intro j hj;simp only [QP] at hj ⊢;omega
   . intro j₁ hj₁ j₂ hj₂ heq;simp only [QP] at hj₁ hj₂;omega
   . intro k hk;simp only [QP] at hk
     exact ⟨n-1-k,QP.mpr ⟨by omega,by omega⟩,by omega⟩
   . intro _ _;rfl
  have Hd:∑ j∈Finset.Ico u v,RW o n j r =
   (∑ k∈Finset.Ico (n-v) (n-u),Rp (Rk^[r] (o,k))) -
   (∑ j∈Finset.Ico u v,Rp (Rk^[r] (o,j))):=by
   unfold RW;rw [Qh,Hc]
  rw [Hd];have h1:=VU hα h01 r m (n-v) (n-u) (by omega);have h2:=VU hα h01 r m u v huv
  have He:(n-u)-(n-v)=v-u:=by omega
  simp only [He] at h1
  have Hf:=KW (∑ k∈Finset.Ico (n-v) (n-u),Rp (Rk^[r] (o,k)))
   (((v-u:ℕ):ℝ)/((cfQ o (r+1):ℝ)+(cfQ o r:ℝ)*RJ^[r+1] o) *
    ((cfQ o r:ℝ)*RD (RJ^[r] o) +
     ∫ x in Ioo (0:ℝ) 1,
      ((cfQ o r:ℝ)*((1-x)^2/2) +
       (RF o r:ℝ)*((1-x-RJ^[r] o*x+RJ^[r] o*x^2)/2))))
   (∑ j∈Finset.Ico u v,Rp (Rk^[r] (o,j)))
  rw [KX ((((v-u:ℕ):ℝ)/_)*_)] at Hf;dsimp only [C₁,C₂,Q]
  calc
   _ <= (24*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ) +
    24*((v-u:ℕ):ℝ)/(cfQ (RJ^[r+1] o) m:ℝ) +
    4*(cfQ (RJ^[r+1] o) m:ℝ)*(cfQ o r:ℝ)) +
    (24*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ) +
     24*((v-u:ℕ):ℝ)/(cfQ (RJ^[r+1] o) m:ℝ) +
     4*(cfQ (RJ^[r+1] o) m:ℝ)*(cfQ o r:ℝ)):=Hf.trans (W8 h1 h2)
   _ = 48*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ) +
    8*(cfQ (RJ^[r+1] o) m:ℝ)*(cfQ o r:ℝ) +
    48/(cfQ (RJ^[r+1] o) m:ℝ)*((v-u:ℕ):ℝ):=by ring
 have Hg:=Ui 0 n (fun j=>RW o n j r) (fun j=>RW o n j s)
  (by positivity) (by positivity) (by positivity:0<=2*((Ry o s:ℝ)+1))
  (fun j _=>R6 hα h01 n j s) Hb
 rw [Nat.Ico_zero_eq_range,Nat.sub_zero] at Hg
 have Hh:((range n).filter (fun j=>j+1 < n∧RW o n (j+1) s≠RW o n j s)).card+1 <=
  3*(n/cfQ o s):=by
  let J1:=(range n).filter (fun j=>j+1 < n∧RN o (j+1) s≠RN o j s)
  let J2:=(range n).filter (fun j=>j+1 < n∧RN o (n-1-(j+1)) s≠RN o (n-1-j) s)
  have Hi:(range n).filter (fun j=>j+1 < n∧RW o n (j+1) s≠RW o n j s)⊆J1∪J2:=by
   intro j hj;have ⟨hjr,hj1,hne⟩:=QS.mp hj
   by_contra hnot
   simp only [J1,J2,QQ,QS,not_or,not_and,not_not] at hnot;have Hj:RN o (j+1) s=RN o j s:=hnot.1 hjr hj1;have Hk:RN o (n-1-(j+1)) s=RN o (n-1-j) s:=hnot.2 hjr hj1;apply hne;unfold RW
   have Hl:Rk^[s] (o,j+1)=Rk^[s] (o,j) :=
    Prod.ext (by rw [Ul,Ul]) Hj
   have Hm:Rk^[s] (o,n-1-(j+1))=Rk^[s] (o,n-1-j) :=
    Prod.ext (by rw [Ul,Ul]) Hk
   rw [Hl,Hm]
  have Hn:J1.card<=RN o (n-1) s :=
   Jb (fun h=>JJ hα h01 h s) n
  have Ho:J2.card<=RN o (n-1) s:=by
   have Hp:J2.image (fun j=>n-2-j)⊆J1:=by
    intro k hk;obtain ⟨j,hj,rfl⟩:=QU.mp hk;have ⟨hjr,hj1,hne⟩:=QS.mp hj
    refine QS.mpr ⟨QT.mpr (by omega),by omega,?_⟩
    rw [show n-2-j+1=n-1-j by omega,show n-2-j=n-1-(j+1) by omega];exact hne.symm
   have Hq:Set.InjOn (fun j=>n-2-j) (J2:Set ℕ):=by
    intro j₁ hj₁ j₂ hj₂ heq;have h1:=(QS.mp hj₁).2.1;have h2:=(QS.mp hj₂).2.1;dsimp only at heq;omega
   rw [<- QK Hq];exact (QI Hp).trans Hn
  have Hr:RN o (n-1) s<=n/cfQ o s:=by
   by_cases h0:RN o (n-1) s=0
   . rw [h0];exact Nat.zero_le _
   . have Hs:=(JK hα h01 s (n-1) (Yn h0)).mp Fk
     unfold R8 at Hs
     have Ht:RN o (n-1) s*cfQ o s<=n :=
      (le_of_add_le_left (le_of_add_le_left Hs)).trans (Yv n 1)
     exact (Ys (by omega)).mpr Ht
  have Hu:1<=n/cfQ o s :=
   (Ys (by omega:0 < cfQ o s)).mpr (by rw [Fi];omega)
  have Hv:=(QI Hi).trans (QY J1 J2);omega
 have Hw:(2:ℝ)^(m/2)<=(Q:ℝ):=by exact_mod_cast Jw H5 H6 m
 have Hx:1/(Q:ℝ)<=(1/2:ℝ)^(m/2):=by
  rw [Q00];exact Wk (by positivity) Hw
 have Hy:cfQ o (r+1)*Q*2^((s-r-1-m)/2)<=cfQ o s:=by
  have Hz:Rt o s=Rt o (r+1) ++ Rt (RJ^[r+1] o) (s-(r+1)):=by
   have:=JY o (r+1) (s-(r+1))
   rwa [show r+1+(s-(r+1))=s by omega] at this
  have HA:Rt (RJ^[r+1] o) (s-(r+1)) =
   Rt (RJ^[r+1] o) m ++ Rt (RJ^[m] (RJ^[r+1] o)) (s-(r+1)-m):=by
   have:=JY (RJ^[r+1] o) m (s-(r+1)-m)
   rwa [show m+(s-(r+1)-m)=s-(r+1) by omega] at this
  have HB:Ri (Rt (RJ^[m] (RJ^[r+1] o)) (s-(r+1)-m)) :=
   Uj (Xt H5 m) (XZ H5 H6 m) _
  have HC:(Rt (RJ^[m] (RJ^[r+1] o)) (s-(r+1)-m)).length=s-r-1-m:=by
   rw [Jc];omega
  calc
   cfQ o (r+1)*Q*2^((s-r-1-m)/2)
    <= cfQ o (r+1)*Q*(RE (Rt (RJ^[m] (RJ^[r+1] o)) (s-(r+1)-m))).d:=by
     apply Yt;have h:=Xd HB;rwa [HC] at h
   _ <= (RE (Rt o (r+1) ++ Rt (RJ^[r+1] o) m)).d *
    (RE (Rt (RJ^[m] (RJ^[r+1] o)) (s-(r+1)-m))).d :=
    Yu _ Vr
   _ <= (RE ((Rt o (r+1) ++ Rt (RJ^[r+1] o) m) ++
    Rt (RJ^[m] (RJ^[r+1] o)) (s-(r+1)-m))).d:=Vr
   _ = cfQ o s:=by unfold cfQ;rw [List.append_assoc,<- HA,<- Hz]
 have HD:(cfQ o (r+1):ℝ)*(Q:ℝ)/(cfQ o s:ℝ)<=(1/2:ℝ)^((s-r-1-m)/2):=by
  rw [Q00,Wh Ha (by positivity),Fi];exact_mod_cast Hy
 have HE:(cfQ o (r+1):ℝ)/(cfQ o s:ℝ)<=(1/2:ℝ)^((s-r-1-m)/2):=by
  have h1:(cfQ o (r+1):ℝ)<=(cfQ o (r+1):ℝ)*(Q:ℝ):=by
   have:(1:ℝ)<=(Q:ℝ):=by exact_mod_cast H7
   nlinarith [Y5 (α:=ℝ) (cfQ o (r+1))]
  exact (Q2 h1 Ha.le).trans HD
 have HF:(1/2:ℝ)^(m/2)<=2*(1/2:ℝ)^((s-r)/4):=by
  have H3:(s-r)/4<=m/2+1:=by omega
  have:=FS (by norm_num:(0:ℝ)<=1/2) (by norm_num) H3
  rw [Fw] at this;linarith
 have HG:(1/2:ℝ)^((s-r-1-m)/2)<=2*(1/2:ℝ)^((s-r)/4):=by
  have H3:(s-r)/4<=(s-r-1-m)/2+1:=by omega
  have:=FS (by norm_num:(0:ℝ)<=1/2) (by norm_num) H3
  rw [Fw] at this;linarith
 have HH:(cfQ o r:ℝ)<=(cfQ o (r+1):ℝ):=by
  exact_mod_cast (by rw [<- R3];exact JB hα h01 (r+1):cfQ o r<=cfQ o (r+1))
 have HI:((n/cfQ o s:ℕ):ℝ)<=(n:ℝ)/(cfQ o s:ℝ):=by
  rw [Wd Ha];exact_mod_cast Nat.div_mul_le_self n (cfQ o s)
 have HJ:(((range n).filter (fun j=>j+1 < n∧RW o n (j+1) s≠RW o n j s)).card+1:ℝ) <=
  3*((n:ℝ)/(cfQ o s:ℝ)):=by
  have h1:(((range n).filter (fun j=>j+1 < n∧RW o n (j+1) s≠RW o n j s)).card+1:ℝ) <=
   3*((n/cfQ o s:ℕ):ℝ):=by exact_mod_cast Hh
  linarith
 have HK:C₁/(cfQ o s:ℝ)<=112*((Ry o r:ℝ)+1)*(1/2:ℝ)^((s-r)/4):=by
  dsimp only [C₁];rw [FL]
  have h1:48*((Ry o r:ℝ)+1)*(cfQ o (r+1):ℝ)/(cfQ o s:ℝ) <=
   96*((Ry o r:ℝ)+1)*(1/2:ℝ)^((s-r)/4):=by
   rw [FO]
   calc
    _ <= 48*((Ry o r:ℝ)+1)*(2*(1/2:ℝ)^((s-r)/4)) :=
     Q0 (HE.trans HG) (by positivity)
    _ = 96*((Ry o r:ℝ)+1)*(1/2:ℝ)^((s-r)/4):=by ring
  have h2:8*(Q:ℝ)*(cfQ o r:ℝ)/(cfQ o s:ℝ) <=
   16*((Ry o r:ℝ)+1)*(1/2:ℝ)^((s-r)/4):=by
   have HL:(1:ℝ)<=(Ry o r:ℝ)+1:=by linarith [Y5 (α:=ℝ) (Ry o r)]
   calc
    8*(Q:ℝ)*(cfQ o r:ℝ)/(cfQ o s:ℝ)
     = 8*((cfQ o r:ℝ)*(Q:ℝ)/(cfQ o s:ℝ)):=by ring
    _ <= 8*((cfQ o (r+1):ℝ)*(Q:ℝ)/(cfQ o s:ℝ)):=by
     apply Q0 _ (by norm_num);exact Q2 (Q1 HH (Y5 Q)) Ha.le
    _ <= 8*(2*(1/2:ℝ)^((s-r)/4)):=Q0 (HD.trans HG) (by norm_num)
    _ <= 16*((Ry o r:ℝ)+1)*(1/2:ℝ)^((s-r)/4):=by
     nlinarith [Wp (by norm_num:(0:ℝ)<=1/2) ((s-r)/4)]
  linarith
 have HM:C₂<=96*((Ry o r:ℝ)+1)*(1/2:ℝ)^((s-r)/4):=by
  dsimp only [C₂]
  have HL:(1:ℝ)<=(Ry o r:ℝ)+1:=by linarith [Y5 (α:=ℝ) (Ry o r)]
  calc
   48/(Q:ℝ)=48*(1/(Q:ℝ)):=by ring
   _ <= 48*(2*(1/2:ℝ)^((s-r)/4)):=Q0 (Hx.trans HF) (by norm_num)
   _ <= 96*((Ry o r:ℝ)+1)*(1/2:ℝ)^((s-r)/4):=by
    nlinarith [Wp (by norm_num:(0:ℝ)<=1/2) ((s-r)/4)]
 calc
  |(n:ℝ)⁻¹*∑ j∈range n,RW o n j r*RW o n j s|
   = (n:ℝ)⁻¹*|∑ j∈range n,RW o n j r*RW o n j s| := by
    rw [W0,KU (Wo.mpr H0)]
  _ <= (n:ℝ)⁻¹*(2*((Ry o s:ℝ)+1) *
   ((((range n).filter (fun j=>j+1 < n∧RW o n (j+1) s≠RW o n j s)).card+1:ℕ)*C₁ +
    C₂*(n:ℝ))):=Q0 Hg (Wn.mpr H0.le)
  _ <= (n:ℝ)⁻¹*(2*((Ry o s:ℝ)+1) *
   ((3*((n:ℝ)/(cfQ o s:ℝ)))*C₁+C₂*(n:ℝ))):=by
   apply Q0 _ (Wn.mpr H0.le);apply Q0 _ (by positivity)
   have HN:((((range n).filter (fun j=>j+1 < n∧RW o n (j+1) s≠RW o n j s)).card+1:ℕ):ℝ) <=
    3*((n:ℝ)/(cfQ o s:ℝ)):=by push_cast;exact HJ
   exact W8 (Q1 HN (by positivity)) Fk
  _ = 2*((Ry o s:ℝ)+1)*(3*(C₁/(cfQ o s:ℝ))+C₂):=by
   field_simp [H0.ne',Ha.ne']
  _ <= 2*((Ry o s:ℝ)+1) *
   (3*(112*((Ry o r:ℝ)+1)*(1/2:ℝ)^((s-r)/4)) +
    96*((Ry o r:ℝ)+1)*(1/2:ℝ)^((s-r)/4)) :=
   Q0 (W8 (Q0 HK (by norm_num)) HM) (by positivity)
  _ = 864*((Ry o r:ℝ)+1)*((Ry o s:ℝ)+1)*(1/2:ℝ)^((s-r)/4):=by ring
  _ <= 3200*((Ry o r:ℝ)+1)*((Ry o s:ℝ)+1)*(1/2:ℝ)^((s-r)/4):=by
   have H4:0<=((Ry o r:ℝ)+1)*((Ry o s:ℝ)+1)*(1/2:ℝ)^((s-r)/4):=by positivity
   nlinarith
def RX (n:ℕ):ℕ:=⌈4*log (n:ℝ)⌉₊+2
lemma Uw {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1)
 {n r:ℕ} (hn:2<=n) (hr:RX n<=r):n<=cfQ o r:=by
 have h1:=Jw hα h01 r
 have H0:⌈4*log (n:ℝ)⌉₊/2+1<=r/2:=by unfold RX at hr;omega
 have H1:0<=log (n:ℝ):=YP (by exact_mod_cast (show 1<=n by omega))
 have H2:2*log (n:ℝ)<=((r/2:ℕ):ℝ):=by
  have hc:4*log (n:ℝ)<=(⌈4*log (n:ℝ)⌉₊:ℝ):=Yk _
  have H3:(⌈4*log (n:ℝ)⌉₊:ℝ)<=2*((r/2:ℕ):ℝ):=by
   exact_mod_cast (by omega:⌈4*log (n:ℝ)⌉₊<=2*(r/2))
  linarith
 have H4:(n:ℝ)<=(2:ℝ)^(r/2):=by
  have H5:(1/2:ℝ)<=log 2:=by
   have h:=Z1 (by norm_num:(0:ℝ)<1/2);rw [YW one_ne_zero (by norm_num),YV,zero_sub] at h;linarith
  calc
   (n:ℝ)=exp (log (n:ℝ)):=(Z8 (by positivity)).symm
   _ <= exp (((r/2:ℕ):ℝ)*log 2):=Z9.mpr (by nlinarith)
   _ = (2:ℝ)^(r/2):=by rw [Z7,Z8 (by norm_num)]
 have H6:n<=2^(r/2):=by exact_mod_cast H4
 exact H6.trans h1
lemma XE {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1)
 {n j:ℕ} (hn:2<=n) (hj:j < n) :
 RS (n-1-j) o-RS j o =
  ∑ r∈range (RX n),(-1:ℝ)^r*RW o n j r:=by
 let R:=max n (RX n)
 have h1:=XQ hα h01.1 h01.2 R (n-1-j) (by omega);have h2:=XQ hα h01.1 h01.2 R j (by omega);rw [h1,h2,<- Qh]
 have H0:∀ r∈range R,
  (-1:ℝ)^r*Rp (Rk^[r] (o,n-1-j)) -
   (-1:ℝ)^r*Rp (Rk^[r] (o,j)) =
  (-1:ℝ)^r*RW o n j r:=fun r _=>by unfold RW;ring
 rw [Qf rfl H0];symm;apply Y2 (range_mono (WD n (RX n)));intro r _ hnot
 have hr:RX n<=r:=by simpa [QT] using hnot
 rw [Xk hα h01 hj (Uw hα h01 hn hr),Fu]
def JL (o:ℝ) (n:ℕ) (q:ℝ) (j:ℕ):ℝ :=
 ∑ r∈range (RX n),
  if (Ry o r:ℝ)<=q*log (n:ℝ) then (-1:ℝ)^r*RW o n j r else 0
lemma Jh (n j r:ℕ):Measurable (fun o=>RW o n j r):=by
 have H0:∀ k m,Measurable (fun o:ℝ=>(Rk^[k] (o,m)).1) ∧
  Measurable (fun o:ℝ=>(Rk^[k] (o,m)).2):=by
  intro k
  induction k with
  | zero=>intro m;exact ⟨K1,ZZ⟩
  | succ k ih =>
   intro m
   have H1:Measurable (fun o:ℝ=>(Rk^[k+1] (o,m)).1):=by
    have:(fun o:ℝ=>(Rk^[k+1] (o,m)).1)=RJ^[k+1]:=by
     ext o;exact Ul o m (k+1)
    rw [this];exact Xr (k+1)
   have H2:Measurable (fun o:ℝ=>(Rk^[k+1] (o,m)).2):=by
    have H3:(fun o:ℝ=>(Rk^[k+1] (o,m)).2) =
     fun o=>⌊(Rk^[k] (o,m)).1*((Rk^[k] (o,m)).2:ℝ)⌋₊:=by
     ext o;rw [Fc];rfl
    rw [H3]
    have H4:Measurable (fun o:ℝ=>(Rk^[k] (o,m)).1*((Rk^[k] (o,m)).2:ℝ)) :=
     (ih m).1.mul ((ZM (f:=((↑):ℕ->ℝ))).comp (ih m).2)
    have H5:Measurable (fun x:ℝ=>⌊x⌋₊):=by
     have:(fun x:ℝ=>⌊x⌋₊)=fun x=>(⌊x⌋:ℤ).toNat:=by
      ext x;by_cases h:0<=x
      . rw [<- YB h,Int.toNat_natCast]
      . push Not at h;rw [Yf h.le]
        have:⌊x⌋<0:=Int.floor_lt.mpr (by simpa using h);omega
     rw [this]
     have H6:Measurable (fun x:ℝ=>(⌊x⌋:ℤ)):=by
      refine measurable_to_countable' fun z=>?_
      have:(fun x:ℝ=>(⌊x⌋:ℤ)) ⁻¹' {z}=Ico (z:ℝ) ((z:ℝ)+1):=by ext x;simp
      rw [this];exact ZV
     exact (ZM (f:=Int.toNat)).comp H6
    exact H5.comp H4
   exact ⟨H1,H2⟩
 have H7 (m:ℕ):Measurable (fun o:ℝ=>Rp (Rk^[r] (o,m))):=by
  unfold Rp;have h1:=(H0 r m).1
  have h2:Measurable (fun o:ℝ=>((Rk^[r] (o,m)).2:ℝ)) :=
   (ZM (f:=((↑):ℕ->ℝ))).comp (H0 r m).2
  have H8:Measurable (fun x:ℝ=>Int.fract x):=by
   have:(fun x:ℝ=>Int.fract x)=fun x=>x-((⌊x⌋:ℤ):ℝ):=by ext x;rfl
   rw [this]
   have H6:Measurable (fun x:ℝ=>(⌊x⌋:ℤ)):=by
    refine measurable_to_countable' fun z=>?_
    have:(fun x:ℝ=>(⌊x⌋:ℤ)) ⁻¹' {z}=Ico (z:ℝ) ((z:ℝ)+1):=by ext x;simp
    rw [this];exact ZV
   exact K1.sub ((ZM (f:=((↑):ℤ->ℝ))).comp H6)
  have hx:=H8.comp (h1.mul h2);exact ((hx.mul (hx.sub ZZ)).div (ZZ.mul h1)).add (hx.div ZZ)
 exact (H7 (n-1-j)).sub (H7 j)
lemma Xs {q:ℝ} (hη0:0 < q) (hη1:q<=1/4)
 {n:ℕ} (hn:16<=n) (hlog_ge:4/q<=log (n:ℝ))
 (hoff_le:(log (log (n:ℝ))+4)^2/log (n:ℝ)<=q/10000000) :
 (∀ j,Measurable (fun o=>JL o n q j)) ∧
 Integrable (fun o=>(n:ℝ)⁻¹*∑ j∈range n,(JL o n q j)^2) μG ∧
 ∫ o,((n:ℝ)⁻¹*∑ j∈range n,(JL o n q j)^2) ∂μG <=
  240*q*(log (n:ℝ))^2:=by
 have H0:0 < log (n:ℝ):=Fl (by positivity) hlog_ge
 have H1:1<=q*log (n:ℝ):=by
  have:=Q0 hlog_ge hη0.le
  rw [WA _ hη0.ne'] at this;linarith
 have H2:1<=n:=by omega
 have H3:(0:ℝ)<(n:ℝ):=by exact_mod_cast H2
 let L:ℝ:=q*log (n:ℝ)
 let R:ℕ:=RX n
 let u (a:ℕ):ℝ:=if (a:ℝ)<=L then (a:ℝ)+1 else 0
 have H4 (a:ℕ):0<=u a:=by dsimp only [u];split_ifs <;> positivity
 have H5:Integrable (fun o=>u (Ry o 0)) μG:=by
  refine ZS ((ZM (f:=u)).comp (Ue 0)).aestronglyMeasurable (L+1) ?_
  filter_upwards with o;dsimp only [u];split_ifs with h
  . rw [YF,KT (by positivity)];linarith
  . rw [YF,W5];linarith
 have H6:∫ o,u (Ry o 0) ∂μG<=4*(log (log (n:ℝ))+4):=by
  have H7:∀ o,u (Ry o 0) <=
   2*(if (1:ℝ)<(Ry o 0:ℝ)∧(Ry o 0:ℝ)<=L then (Ry o 0:ℝ) else 0)+2:=by
   intro o;dsimp only [u]
   by_cases HD:(Ry o 0:ℝ)<=L
   . rw [if_pos HD]
     by_cases hgt:(1:ℝ)<(Ry o 0:ℝ)
     . rw [if_pos ⟨hgt,HD⟩];linarith
     . push Not at hgt;rw [if_neg (fun h=>FX.mpr hgt h.1)];linarith
   . rw [if_neg HD];split_ifs <;> linarith [Y5 (α:=ℝ) (Ry o 0)]
  have H8:Integrable (fun o=>if (1:ℝ)<(Ry o 0:ℝ)∧(Ry o 0:ℝ)<=L then (Ry o 0:ℝ) else 0) μG:=by
   refine ZS ((ZM (f:=fun a:ℕ=>if (1:ℝ)<(a:ℝ)∧(a:ℝ)<=L then (a:ℝ) else 0)).comp (Ue 0)).aestronglyMeasurable L ?_
   filter_upwards with o;split_ifs with h
   . rw [YF,KT (Y5 _)];exact h.2
   . rw [YF,W5];linarith
  have H9:=VK Fk H1;rw [div_one] at H9
  have Ha:log L<=log (log (n:ℝ)) :=
   YX (by positivity) (by dsimp only [L];nlinarith)
  calc
   ∫ o,u (Ry o 0) ∂μG
    <= ∫ o,(2*(if (1:ℝ)<(Ry o 0:ℝ)∧(Ry o 0:ℝ)<=L then (Ry o 0:ℝ) else 0)+2) ∂μG :=
     Kq H5 ((H8.const_mul 2).add (Ki 2)) H7
   _ = 2*(∫ o,(if (1:ℝ)<(Ry o 0:ℝ)∧(Ry o 0:ℝ)<=L then (Ry o 0:ℝ) else 0) ∂μG)+2:=by
    rw [Ko (H8.const_mul 2) (Ki 2),Kj,Kk,
     KS,Wx]
   _ <= 2*(2*log L+2)+2:=by linarith
   _ <= 4*(log (log (n:ℝ))+4):=by linarith
 have Hb:Integrable (fun o=>(u (Ry o 0))^2) μG:=by
  refine ZS (((ZM (f:=u)).comp (Ue 0)).pow_const 2).aestronglyMeasurable ((L+1)^2) ?_
  filter_upwards with o;rw [YF,KT (Wq _)]
  have h1:u (Ry o 0)<=L+1:=by dsimp only [u];split_ifs with h <;> linarith
  nlinarith [H4 (Ry o 0)]
 have Hc:∫ o,(u (Ry o 0))^2 ∂μG<=8*L+2:=by
  have Hd:∀ o,(u (Ry o 0))^2 <=
   4*(if (Ry o 0:ℝ)<=L then ((Ry o 0:ℝ))^2 else 0)+2:=by
   intro o;dsimp only [u];split_ifs with h
   . by_cases ha:Ry o 0=0
     . simp [ha]
     . have h1:(1:ℝ)<=(Ry o 0:ℝ):=by exact_mod_cast Yn ha
       nlinarith
   . norm_num
  have He:Integrable (fun o=>if (Ry o 0:ℝ)<=L then ((Ry o 0:ℝ))^2 else 0) μG:=by
   refine ZS ((ZM (f:=fun a:ℕ=>if (a:ℝ)<=L then (a:ℝ)^2 else 0)).comp (Ue 0)).aestronglyMeasurable (L^2) ?_
   filter_upwards with o;split_ifs with h
   . rw [YF,KT (Wq _)];nlinarith [Y5 (α:=ℝ) (Ry o 0)]
   . rw [YF,W5];positivity
  calc
   ∫ o,(u (Ry o 0))^2 ∂μG
    <= ∫ o,(4*(if (Ry o 0:ℝ)<=L then ((Ry o 0:ℝ))^2 else 0)+2) ∂μG :=
     Kq Hb ((He.const_mul 4).add (Ki 2)) Hd
   _ = 4*(∫ o,(if (Ry o 0:ℝ)<=L then ((Ry o 0:ℝ))^2 else 0) ∂μG)+2:=by
    rw [Ko (He.const_mul 4) (Ki 2),Kj,Kk,
     KS,Wx]
   _ <= 4*(2*L)+2:=by linarith [Ve (by linarith:0<=L)]
   _ = 8*L+2:=by ring
 let L0 (r:ℕ) (o:ℝ) (j:ℕ):ℝ :=
  if (Ry o r:ℝ)<=L then (-1:ℝ)^r*RW o n j r else 0
 have Hf (r j:ℕ):Measurable (fun o=>L0 r o j):=by
  dsimp only [L0]
  exact ZN (ZY ((ZM (f:=((↑):ℕ->ℝ))).comp (Ue r)) ZZ)
   (ZZ.mul (Jh n j r)) ZZ
 have Hg (r j:ℕ) (o:ℝ) (hirr:Irrational o) (hα:o∈Ioo (0:ℝ) 1) :
  |L0 r o j| <= 2*u (Ry o r):=by
  dsimp only [L0,u];split_ifs with h
  . rw [W0,W2,W3,W4,Fy,Fi];exact R6 hirr hα n j r
  . rw [W5];norm_num
 have Hh (r s:ℕ):Integrable (fun o=>(n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j) μG:=by
  have hm:Measurable (fun o=>(n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j) :=
   ZZ.mul (Qz _ fun j _=>(Hf r j).mul (Hf s j))
  refine ZS hm.aestronglyMeasurable (4*(L+1)^2) ?_
  filter_upwards [J7,JS] with o hirr hα
  rw [YF,W0,KU (Wo.mpr H3)]
  calc
   (n:ℝ)⁻¹*|∑ j∈range n,L0 r o j*L0 s o j|
    <= (n:ℝ)⁻¹*∑ j∈range n,|L0 r o j*L0 s o j| :=
     Q0 (Q9 _ _) (Wn.mpr H3.le)
   _ <= (n:ℝ)⁻¹*∑ _j∈range n,(4*(L+1)^2):=by
    apply Q0 _ (Wn.mpr H3.le);apply Qa;intro j _;rw [W0];have h1:|L0 r o j| <= 2*(L+1):=(Hg r j o hirr hα).trans (by dsimp only [u];split_ifs with h <;> linarith)
    have h2:|L0 s o j| <= 2*(L+1):=(Hg s j o hirr hα).trans (by dsimp only [u];split_ifs with h <;> linarith)
    calc
     _ <= (2*(L+1))*(2*(L+1)):=W9 h1 h2 (KZ _) (by positivity)
     _ = 4*(L+1)^2:=by ring
   _ = 4*(L+1)^2:=by
    rw [Qb,Qc,Ww,<- Fp,WB H3.ne',Fi]
 have Hi (r:ℕ) :
  ∫ o,((n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 r o j) ∂μG<=32*L+8:=by
  have Hj:Integrable (fun o=>4*(u (Ry o r))^2) μG:=by
   have h1:Integrable (fun o=>(u (Ry o r))^2) μG:=by
    simpa [Function.comp_def,Ry] using (Vb r).integrable_comp_of_integrable Hb
   exact h1.const_mul 4
  calc
   _ <= ∫ o,(4*(u (Ry o r))^2) ∂μG:=by
    apply Kr (Hh r r) Hj
    filter_upwards [J7,JS] with o hirr hα
    calc
     (n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 r o j
      <= (n:ℝ)⁻¹*∑ _j∈range n,(4*(u (Ry o r))^2):=by
       apply Q0 _ (Wn.mpr H3.le);apply Qa;intro j _;have h1:=Hg r j o hirr hα;have Hk:=sq_le_sq' (by linarith [KZ (L0 r o j)]) h1;rw [sq_abs] at Hk;nlinarith
     _ = 4*(u (Ry o r))^2:=by
      rw [Qb,Qc,Ww,<- Fp,WB H3.ne',Fi]
   _ = 4*∫ o,(u (Ry o 0))^2 ∂μG:=by
    rw [Kj];congr 1;simpa [Ry] using XS Hb.aestronglyMeasurable r
   _ <= 32*L+8:=by linarith
 have Hl (r s:ℕ) (hrs:r < s) :
  ∫ o,((n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j) ∂μG <=
   460800*(log (log (n:ℝ))+4)^2*(1/2:ℝ)^((s-r)/4):=by
  have Hm:Integrable (fun o=>u (Ry o r)*u (Ry o s)) μG:=by
   refine ZS (((ZM (f:=u)).comp (Ue r)).mul
    ((ZM (f:=u)).comp (Ue s))).aestronglyMeasurable ((L+1)^2) ?_
   filter_upwards with o
   have h1:u (Ry o r)<=L+1:=by dsimp only [u];split_ifs with h <;> linarith
   have h2:u (Ry o s)<=L+1:=by dsimp only [u];split_ifs with h <;> linarith
   rw [YF,KT (Wa (H4 _) (H4 _))];nlinarith [H4 (Ry o r),H4 (Ry o s)]
  have Hn:∀ᵐ o ∂μG,
   (n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j <=
    (3200*(1/2:ℝ)^((s-r)/4))*(u (Ry o r)*u (Ry o s)):=by
   filter_upwards [J7,JS] with o hirr hα
   by_cases hcond:(Ry o r:ℝ)<=L∧(Ry o s:ℝ)<=L
   . have Ho:(n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j =
      (-1:ℝ)^(r+s)*((n:ℝ)⁻¹*∑ j∈range n,RW o n j r*RW o n j s):=by
      have h1 (j:ℕ):L0 r o j*L0 s o j=(-1:ℝ)^(r+s)*(RW o n j r*RW o n j s):=by
       dsimp only [L0];rw [if_pos hcond.1,if_pos hcond.2,pow_add];ring
      simp_rw [h1,<- Qw];ring
     rw [Ho];have Hp:=U8 hirr hα H2 hrs
     have Hq:|(-1:ℝ)^(r+s)*((n:ℝ)⁻¹*∑ j∈range n,RW o n j r*RW o n j s)| =
      |(n:ℝ)⁻¹*∑ j∈range n,RW o n j r*RW o n j s| := by
      rw [W0,W2,W3,W4,Fy,Fi]
     have Hr:u (Ry o r)=(Ry o r:ℝ)+1:=by dsimp only [u];rw [if_pos hcond.1]
     have Hs:u (Ry o s)=(Ry o s:ℝ)+1:=by dsimp only [u];rw [if_pos hcond.2]
     rw [Hr,Hs]
     calc
      _ <= |(-1:ℝ)^(r+s)*((n:ℝ)⁻¹*∑ j∈range n,RW o n j r*RW o n j s)| := FW _
      _ = |(n:ℝ)⁻¹*∑ j∈range n,RW o n j r*RW o n j s| := Hq
      _ <= 3200*((Ry o r:ℝ)+1)*((Ry o s:ℝ)+1)*(1/2:ℝ)^((s-r)/4):=Hp
      _ = (3200*(1/2:ℝ)^((s-r)/4))*(((Ry o r:ℝ)+1)*((Ry o s:ℝ)+1)):=by ring
   . have Ht:∑ j∈range n,L0 r o j*L0 s o j=0:=by
      apply QG;intro j _;dsimp only [L0]
      by_cases hr:(Ry o r:ℝ)<=L
      . have hs:¬((Ry o s:ℝ)<=L):=fun hs=>hcond ⟨hr,hs⟩
        rw [if_neg hs,Fu]
      . rw [if_neg hr,Fv]
     rw [Ht,Fu];exact Wa (by positivity) (Wa (H4 _) (H4 _))
  have Hu:=Xp hrs H5 H5
  have Hv:∫ o,|u (Ry o 0)| ∂μG=∫ o,u (Ry o 0) ∂μG :=
   Kl (Ky _ fun o=>KT (H4 _))
  rw [Hv] at Hu;have Hw:0<=∫ o,u (Ry o 0) ∂μG:=Ks fun _=>H4 _
  have Hx:∫ o,u (Ry o r)*u (Ry o s) ∂μG <=
   9*(4*(log (log (n:ℝ))+4))^2:=by
   have h1:=(FW _).trans Hu;have Hy:(5/6:ℝ)^(s-r-1)<=1:=FR (by norm_num) (by norm_num)
   have Hz:(∫ o,u (Ry o 0) ∂μG)^2<=(4*(log (log (n:ℝ))+4))^2:=by
    nlinarith [H6]
   nlinarith [Wq (∫ o,u (Ry o 0) ∂μG)]
  calc
   _ <= ∫ o,(3200*(1/2:ℝ)^((s-r)/4))*(u (Ry o r)*u (Ry o s)) ∂μG :=
    Kr (Hh r s) (Hm.const_mul _) Hn
   _ = (3200*(1/2:ℝ)^((s-r)/4))*∫ o,u (Ry o r)*u (Ry o s) ∂μG:=Kj _ _
   _ <= (3200*(1/2:ℝ)^((s-r)/4))*(9*(4*(log (log (n:ℝ))+4))^2) :=
    Q0 Hx (by positivity)
   _ = 460800*(log (log (n:ℝ))+4)^2*(1/2:ℝ)^((s-r)/4):=by ring
 have HA:(R:ℝ)<=5*log (n:ℝ):=by
  dsimp only [R,RX];have h1:(⌈4*log (n:ℝ)⌉₊:ℝ)<4*log (n:ℝ)+1:=Yj (by positivity)
  have h4:4<=log (n:ℝ):=by
   have:4<=4/q:=by rw [Wd hη0];linarith
   linarith
  push_cast;linarith
 have HB:∀ N:ℕ,∑ d∈range N,(1/2:ℝ)^(d/4)<=8:=by
  intro N
  have HC:∀ k:ℕ,∑ d∈range (4*k),(1/2:ℝ)^(d/4) =
   4*∑ m∈range k,(1/2:ℝ)^m:=by
   intro k;induction k with
   | zero=>simp
   | succ k ih =>
    rw [show 4*(k+1)=4*k+4 by omega,QC,ih]
    conv_rhs=>rw [QB,FN]
    congr 1;simp only [QB,Qt,Y0,Ft]
    have h0:(4*k+0)/4=k:=by omega
    have h1:(4*k+1)/4=k:=by omega
    have h2:(4*k+2)/4=k:=by omega
    have h3:(4*k+3)/4=k:=by omega
    rw [h0,h1,h2,h3];ring
  have HD:N<=4*(N+1):=by omega
  have HE:HasSum (fun m:ℕ=>(1/2:ℝ)^m) 2:=by
   have:=hasSum_geometric_of_lt_one (by norm_num:(0:ℝ)<=1/2) (by norm_num:(1/2:ℝ)<1)
   norm_num at this;exact this
  calc
   ∑ d∈range N,(1/2:ℝ)^(d/4)
    <= ∑ d∈range (4*(N+1)),(1/2:ℝ)^(d/4) :=
     Qo (range_mono HD) (fun _ _ _=>by positivity)
   _ = 4*∑ m∈range (N+1),(1/2:ℝ)^m:=HC (N+1)
   _ <= 4*2:=Q0
    ((HE.summable.sum_le_tsum _ (fun _ _=>by positivity)).trans_eq HE.tsum_eq) (by norm_num)
   _ = 8:=by norm_num
 have hL2_μG:∫ o,((n:ℝ)⁻¹*∑ j∈range n,(JL o n q j)^2) ∂μG <=
  240*q*(log (n:ℝ))^2:=by
  have HF (o:ℝ):(n:ℝ)⁻¹*∑ j∈range n,(JL o n q j)^2 =
   ∑ r∈range R,∑ s∈range R,
    ((n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j):=by
   have h1 (j:ℕ):(JL o n q j)^2 =
    ∑ r∈range R,∑ s∈range R,L0 r o j*L0 s o j:=by
    unfold JL;dsimp only [R,L0,L];rw [sq,Qx];apply Qf rfl;intro r _;rw [Qw]
   simp_rw [h1];rw [Qn];simp_rw [Qn (s:=range n),Qw]
  simp_rw [HF];rw [Ke _ (fun r _=>Kf _ (fun s _=>Hh r s))]
  have HG:∑ r∈range R,∫ o,∑ s∈range R,
   ((n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j) ∂μG =
   ∑ r∈range R,∑ s∈range R,
    ∫ o,((n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j) ∂μG :=
   Qf rfl fun r _=>Ke _ fun s _=>Hh r s
  rw [HG]
  have HH (r:ℕ) (hr:r∈range R) :
   ∑ s∈range R,∫ o,((n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j) ∂μG <=
    (32*L+8)+2*8*(460800*(log (log (n:ℝ))+4)^2):=by
   have H7:∑ s∈range R,∫ o,((n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j) ∂μG =
    (∫ o,((n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 r o j) ∂μG) +
    (∑ s∈(range R).filter (fun s=>r < s),
     ∫ o,((n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j) ∂μG) +
    (∑ s∈(range R).filter (fun s=>s < r),
     ∫ o,((n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j) ∂μG):=by
    rw [<- Qp (range R) (fun s=>s=r)]
    have h1:(range R).filter (fun s=>s=r)={r}:=by
     ext s;simp only [QS,Qu];exact ⟨fun h=>h.2,fun h=>⟨h ▸ hr,h⟩⟩
    have h2:(range R).filter (fun s=>¬(s=r)) =
     (range R).filter (fun s=>r < s)∪(range R).filter (fun s=>s < r):=by
     ext s;simp only [QS,QQ];constructor
     . intro ⟨hs,hne⟩;rcases lt_or_gt_of_ne hne with h | h
       . right;exact ⟨hs,h⟩
       . left;exact ⟨hs,h⟩
     . rintro (⟨hs,h⟩ | ⟨hs,h⟩) <;> exact ⟨hs,by omega⟩
    have HI:Disjoint ((range R).filter (fun s=>r < s))
     ((range R).filter (fun s=>s < r)):=by
     rw [QV];intro s h1 h2
     have:=(QS.mp h1).2;have:=(QS.mp h2).2;omega
    rw [h1,Y1,h2,Qm HI,add_assoc]
   rw [H7]
   have HJ:∑ s∈(range R).filter (fun s=>r < s),
    ∫ o,((n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j) ∂μG <=
    8*(460800*(log (log (n:ℝ))+4)^2):=by
    calc
     _ <= ∑ s∈(range R).filter (fun s=>r < s),
      (460800*(log (log (n:ℝ))+4)^2)*(1/2:ℝ)^((s-r)/4) :=
      Qa fun s hs=>Hl r s (QS.mp hs).2
     _ = (460800*(log (log (n:ℝ))+4)^2) *
      ∑ s∈(range R).filter (fun s=>r < s),(1/2:ℝ)^((s-r)/4):=by
      rw [<- Qw]
     _ <= (460800*(log (log (n:ℝ))+4)^2)*8:=by
      apply Q0 _ (by positivity)
      have HK:Set.InjOn (fun s=>s-r) (((Finset.range R).filter (fun s=>r < s)):Set ℕ):=by
       intro a ha b hb hab;dsimp only at hab
       have:=(QS.mp ha).2;have:=(QS.mp hb).2;omega
      rw [<- Ql (f:=fun d=>(1/2:ℝ)^(d/4)) (g:=fun s=>s-r) HK]
      have HL:((range R).filter (fun s=>r < s)).image (fun s=>s-r)⊆range R:=by
       intro d hd;obtain ⟨s,hs,rfl⟩:=QU.mp hd
       have:=QT.mp (QS.mp hs).1
       exact QT.mpr (by omega)
      exact (Qo HL (fun _ _ _=>by positivity)).trans (HB R)
     _ = 8*(460800*(log (log (n:ℝ))+4)^2):=by ring
   have HM:∑ s∈(range R).filter (fun s=>s < r),
    ∫ o,((n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j) ∂μG <=
    8*(460800*(log (log (n:ℝ))+4)^2):=by
    have HN (s:ℕ):(∫ o,((n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j) ∂μG) =
     ∫ o,((n:ℝ)⁻¹*∑ j∈range n,L0 s o j*L0 r o j) ∂μG:=by
     congr 1;ext o;congr 1;apply Qf rfl;intro j _;ring
    simp_rw [HN]
    calc
     _ <= ∑ s∈(range R).filter (fun s=>s < r),
      (460800*(log (log (n:ℝ))+4)^2)*(1/2:ℝ)^((r-s)/4) :=
      Qa fun s hs=>Hl s r (QS.mp hs).2
     _ = (460800*(log (log (n:ℝ))+4)^2) *
      ∑ s∈(range R).filter (fun s=>s < r),(1/2:ℝ)^((r-s)/4):=by
      rw [<- Qw]
     _ <= (460800*(log (log (n:ℝ))+4)^2)*8:=by
      apply Q0 _ (by positivity)
      have HK:Set.InjOn (fun s=>r-s) (((Finset.range R).filter (fun s=>s < r)):Set ℕ):=by
       intro a ha b hb hab;dsimp only at hab
       have:=(QS.mp ha).2;have:=(QS.mp hb).2;omega
      rw [<- Ql (f:=fun d=>(1/2:ℝ)^(d/4)) (g:=fun s=>r-s) HK]
      have HL:((range R).filter (fun s=>s < r)).image (fun s=>r-s)⊆range R:=by
       intro d hd;obtain ⟨s,hs,rfl⟩:=QU.mp hd
       have:=QT.mp hr
       exact QT.mpr (by omega)
      exact (Qo HL (fun _ _ _=>by positivity)).trans (HB R)
     _ = 8*(460800*(log (log (n:ℝ))+4)^2):=by ring
   linarith [Hi r]
  calc
   _ <= ∑ _r∈range R,((32*L+8)+2*8*(460800*(log (log (n:ℝ))+4)^2)) :=
    Qa HH
   _ = (R:ℝ)*((32*L+8)+7372800*(log (log (n:ℝ))+4)^2):=by
    rw [Qb,Qc,Ww];ring
   _ <= (5*log (n:ℝ))*(48*L):=by
    have HO:8<=8*L:=by linarith
    have HP:7372800*(log (log (n:ℝ))+4)^2<=8*L:=by
     have h1:=(Wc H0).mp hoff_le;dsimp only [L];linarith
    have HQ:0<=(32*L+8)+7372800*(log (log (n:ℝ))+4)^2:=by positivity
    exact W9 HA (by linarith) HQ (by positivity)
   _ = 240*q*(log (n:ℝ))^2:=by dsimp only [L];ring
 have HR:Integrable (fun o=>(n:ℝ)⁻¹*∑ j∈range n,(JL o n q j)^2) μG:=by
  have HF:(fun o=>(n:ℝ)⁻¹*∑ j∈range n,(JL o n q j)^2) =
   fun o=>∑ r∈range R,∑ s∈range R,
    ((n:ℝ)⁻¹*∑ j∈range n,L0 r o j*L0 s o j):=by
   ext o
   have h1 (j:ℕ):(JL o n q j)^2 =
    ∑ r∈range R,∑ s∈range R,L0 r o j*L0 s o j:=by
    unfold JL;dsimp only [R,L0,L];rw [sq,Qx];apply Qf rfl;intro r _;rw [Qw]
   simp_rw [h1];rw [Qn];simp_rw [Qn (s:=range n),Qw]
  rw [HF];exact Kf _ fun r _=>Kf _ fun s _=>Hh r s
 have HS (j:ℕ):Measurable (fun o=>JL o n q j):=by
  have:(fun o=>JL o n q j)=fun o=>∑ r∈range R,L0 r o j:=by
   ext o;rfl
  rw [this];exact Qz _ fun r _=>Hf r j
 exact ⟨HS,HR,hL2_μG⟩
theorem V9 {q:ℝ} (hη0:0 < q) (hη1:q<=1/4) :
 ∀ᶠ n:ℕ in atTop,
  ∫ o in Ico (0:ℝ) 1,
   (n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)| <=
   40*sqrt q:=by
 have H0:Tendsto (fun n:ℕ=>(log (log (n:ℝ))+4)^2/log (n:ℝ)) atTop (𝓝 0):=by
  have H1:Tendsto (fun n:ℕ=>log (n:ℝ)) atTop atTop :=
   YN.comp KB
  have H2:Tendsto (fun x:ℝ=>(log x+4)^2/x) atTop (𝓝 0):=by
   have H3:∀ᶠ x:ℝ in atTop,‖(log x+4)^2/x‖<=64/sqrt x:=by
    filter_upwards [Ku (16:ℝ)] with x hx
    have H4:0 < x:=by linarith
    have H5:4<=sqrt x:=by
     rw [show (4:ℝ)=sqrt 16 by norm_num];exact Real.sqrt_le_sqrt hx
    have H6:log x<=4*sqrt (sqrt x):=by
     have ht:0 < sqrt (sqrt x):=Zc.mpr (Zc.mpr H4);have h1:=Z1 ht
     have h4:(sqrt (sqrt x))^4=x:=by
      rw [show (4:ℕ)=2*2 by rfl,FQ,Ze (Zd x),Ze H4.le]
     have h2:log x=4*log (sqrt (sqrt x)):=by
      conv_lhs=>rw [<- h4]
      rw [YR];ring
     linarith
    have H7:(log x+4)^2<=64*sqrt x:=by
     have H8:0<=log x:=YP (by linarith);have H9:sqrt (sqrt x)^2=sqrt x:=Ze (Zd x)
     have h1:1<=sqrt (sqrt x):=by
      rw [Zg (by norm_num) (Zd x)];linarith
     have Ha:log x+4<=8*sqrt (sqrt x):=by linarith
     nlinarith
    rw [YF,KT (Wb (Wq _) H4.le),
     Wh H4 (Zc.mpr H4)]
    have Hb:sqrt x*sqrt x=x:=Zf H4.le;nlinarith
   have Hc:Tendsto (fun x:ℝ=>64/sqrt x) atTop (𝓝 0):=by
    have Hd:Tendsto sqrt atTop atTop:=by
     rw [KC];intro M;refine ⟨max 0 M^2,fun x hx=>?_⟩;exact (WD 0 M).trans (Zh hx)
    simpa [Wy] using (KA.comp Hd).const_mul 64
   exact KD.mpr
    (Q8 Kz Hc
     (Fh fun _=>FH _) H3)
  exact H2.comp H1
 have He:∀ᶠ n:ℕ in atTop,4/q<=log (n:ℝ) :=
  (YN.comp KB).eventually (Ku _)
 have Hf:∀ᶠ n:ℕ in atTop,
  (log (log (n:ℝ))+4)^2/log (n:ℝ)<=q/10000000 :=
  H0.eventually (KL (by positivity))
 filter_upwards [Ku 16,He,Hf] with n hn hlog_ge hoff_le
 have Hg:0 < log (n:ℝ):=Fl (by positivity) hlog_ge
 have Hh:(0:ℝ)<(n:ℝ):=by exact_mod_cast (show 1<=n by omega)
 obtain ⟨hsm_m,hsq_int,hL2_μG⟩:=Xs hη0 hη1 hn hlog_ge hoff_le
 let A:ℝ:=16*sqrt q
 have Hi:0 < A:=by positivity
 have Hj (o:ℝ):(n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)| <=
  A/2+((n:ℝ)⁻¹*∑ j∈range n,(JL o n q j)^2)/(2*A*(log (n:ℝ))^2):=by
  have Hk (j:ℕ):|JL o n q j/log (n:ℝ)| <=
   A/2+(JL o n q j)^2/(2*A*(log (n:ℝ))^2):=by
   have H5:0<=(|JL o n q j/log (n:ℝ)| - A)^2:=Wq _
   have Hl:|JL o n q j/log (n:ℝ)| ^ 2=(JL o n q j)^2/(log (n:ℝ))^2:=by
    rw [sq_abs,div_pow]
   have h1:2*A*|JL o n q j/log (n:ℝ)| <=
    A^2+(JL o n q j)^2/(log (n:ℝ))^2:=by nlinarith
   have h2:|JL o n q j/log (n:ℝ)| <=
    (A^2+(JL o n q j)^2/(log (n:ℝ))^2)/(2*A) :=
    (We (by positivity:0<2*A)).mpr h1
   refine h2.trans_eq ?_;field_simp [Hi.ne',Hg.ne']
  calc
   (n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)|
    <= (n:ℝ)⁻¹*∑ j∈range n,
     (A/2+(JL o n q j)^2/(2*A*(log (n:ℝ))^2)) :=
     Q0 (Qa fun j _=>Hk j) (Wn.mpr Hh.le)
   _ = A/2+((n:ℝ)⁻¹*∑ j∈range n,(JL o n q j)^2)/(2*A*(log (n:ℝ))^2):=by
    rw [Qi,Qb,Qc,Ww,<- sum_div];field_simp [Hh.ne',Hi.ne',Hg.ne']
 have Hm:Integrable (fun o=>A/2+((n:ℝ)⁻¹*∑ j∈range n,(JL o n q j)^2) /
  (2*A*(log (n:ℝ))^2)) μG :=
  ((Ki (A/2)).add (hsq_int.div_const (2*A*(log (n:ℝ))^2))).congr
   (Fh fun _=>rfl)
 have Hn:Integrable (fun o=>(n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)|) μG:=by
  have hm:Measurable (fun o=>(n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)|) :=
   ZZ.mul (Qz _ fun j _=>((hsm_m j).div_const _).abs)
  refine ZT Hm hm.aestronglyMeasurable ?_
  filter_upwards with o
  rw [YF,KT (Wa (Wn.mpr Hh.le) (Qk fun _ _=>KZ _))];exact Hj o
 have hL1_μG:∫ o,((n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)|) ∂μG <=
  20*sqrt q:=by
  calc
   _ <= ∫ o,(A/2+((n:ℝ)⁻¹*∑ j∈range n,(JL o n q j)^2) /
    (2*A*(log (n:ℝ))^2)) ∂μG :=
    Kq Hn Hm Hj
   _ = A/2+(∫ o,((n:ℝ)⁻¹*∑ j∈range n,(JL o n q j)^2) ∂μG) /
    (2*A*(log (n:ℝ))^2):=by
    rw [Ko (Ki (A/2)) (hsq_int.div_const (2*A*(log (n:ℝ))^2)),
     Kk,KS,Wx,integral_div]
   _ <= A/2+(240*q*(log (n:ℝ))^2)/(2*A*(log (n:ℝ))^2) :=
    W8 Fk (Q2 hL2_μG (by positivity))
   _ = 8*sqrt q+240*q/(32*sqrt q):=by
    dsimp only [A];field_simp [Hg.ne',(Zc.mpr hη0).ne'];ring
   _ = 15.5*sqrt q:=by
    have H5:sqrt q*sqrt q=q:=Zf hη0.le;field_simp [(Zc.mpr hη0).ne'];nlinarith
   _ <= 20*sqrt q:=by linarith [Zd q]
 rw [Vm]
 have Ho:log 2<=1:=by linarith [Z1 (by norm_num:(0:ℝ)<2)]
 have Hp:Integrable (fun o=>(log 2*(1+o)) *
  ((n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)|)) μG:=by
  refine ZT (Hn.const_mul 2)
   ((show Measurable (fun o:ℝ=>log 2*(1+o)) by fun_prop).aestronglyMeasurable.mul
    Hn.aestronglyMeasurable) ?_
  filter_upwards [JS] with o hα
  have H8:0 < log 2:=YO (by norm_num)
  have Hq:0<=(n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)| :=
   Wa (Wn.mpr Hh.le) (Qk fun _ _=>KZ _)
  rw [YF,W0,KT (by nlinarith [hα.1]),KT Hq];exact Q1 (by nlinarith [hα.2]) Hq
 calc
  ∫ o,(log 2*(1+o)) *
   ((n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)|) ∂μG
   <= ∫ o,2*((n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)|) ∂μG:=by
    apply Kr Hp (Hn.const_mul 2)
    filter_upwards [JS] with o hα
    have Hq:0<=(n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)| :=
     Wa (Wn.mpr Hh.le) (Qk fun _ _=>KZ _)
    have H8:0 < log 2:=YO (by norm_num);exact Q1 (by nlinarith [hα.2]) Hq
  _ = 2*∫ o,((n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)|) ∂μG :=
   Kj _ _
  _ <= 2*(20*sqrt q):=by linarith
  _ = 40*sqrt q:=by ring
def RO (u:ℝ):ℝ:=u*(u-1)
def RY (x:ℝ):ℝ:=RO (Int.fract x)
lemma JW (x:ℝ) (z:ℤ):RY (x+(z:ℝ))=RY x:=by
 simp [RY,YA]
lemma R5 (x:ℝ):RY (x+1)=RY x:=by
 simpa using JW x 1
lemma R9 (x:ℝ):-1/4<=RY x∧RY x<=0:=by
 unfold RY RO;have h0:0<=Int.fract x:=Yx x;have h1:Int.fract x<1:=Yy x;constructor <;> nlinarith [Wq (Int.fract x-1/2)]
lemma Ru (x y:ℝ):|RY x-RY y| <= |x-y| := by
 wlog hxy:x<=y generalizing x y
 . rw [KX,KX x y];exact this y x (le_of_not_ge hxy)
 rw [KX x y,KT (Ws.mpr hxy)];have H0:⌊x⌋<=⌊y⌋:=Int.floor_mono hxy;rcases FY H0 with heq | hlt
 . have H1:Int.fract y-Int.fract x=y-x:=by
    simp only [Int.fract,heq];ring
   unfold RY RO
   have H2:Int.fract x*(Int.fract x-1)-Int.fract y*(Int.fract y-1) =
    -(Int.fract y-Int.fract x)*(Int.fract x+Int.fract y-1):=by ring
   rw [H2,H1,W0,W3,KT (Ws.mpr hxy)]
   have H3:|Int.fract x+Int.fract y-1| <= 1:=by
    rw [W6];constructor <;> linarith [Yx x,Yy x,Yx y,Yy y]
   exact (Q0 H3 (Ws.mpr hxy)).trans_eq (Fj _)
 . have H4:(⌊x⌋:ℝ)+1<=(⌊y⌋:ℝ):=by exact_mod_cast Int.add_one_le_iff.mpr hlt
   have hx:=R9 x;have hy:=R9 y
   have H5:-RY x<=1-Int.fract x:=by
    unfold RY RO;nlinarith [Yx x,Yy x]
   have H6:-RY y<=Int.fract y:=by
    unfold RY RO;nlinarith [Yx y,Yy y]
   have H7:(1-Int.fract x)+Int.fract y<=y-x:=by
    simp only [Int.fract];linarith
   rw [W6];constructor <;> linarith
lemma Jn:Continuous RY:=by
 rw [KH];intro x o hε;exact ⟨o,hε,fun y hy=>lt_of_le_of_lt (Ru y x) hy⟩
lemma Ud (a b:ℝ):|cos a-cos b| <= |a-b| := by
 rw [Real.cos_sub_cos,W0,W0,W3,KU (by norm_num:(0:ℝ)<2)];have h1:|sin ((a+b)/2)| <= 1:=abs_sin_le_one _;have h2:|sin ((a-b)/2)| <= |(a-b)/2| := YK
 have h3:|(a-b)/2| = |a-b| / 2:=by rw [W1,KU (by norm_num:(0:ℝ)<2)]
 rw [h3] at h2
 calc
  2*|sin ((a+b)/2)| * |sin ((a-b)/2)|
   <= 2*1*(|a-b| / 2):=by
    have H0:2*|sin ((a+b)/2)| <= 2*1:=by linarith
    exact W9 H0 h2 (KZ _) (by norm_num)
  _ = |a-b| := by ring
lemma Vz (x:ℝ):1-cos x<=x^2/2:=by
 have h1:1-cos x=2*(sin (x/2))^2:=by
  have:=Real.cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at this;nlinarith [Z4 (x/2)]
 have h2:(sin (x/2))^2<=(x/2)^2:=by
  have ha:|sin (x/2)| <= |x/2| := YK
  have H0:=sq_le_sq' (by linarith [KZ (x/2),neg_abs_le (sin (x/2))])
   (Fn (FW _) ha)
  rwa [sq_abs] at H0
 rw [h1];linarith
lemma Vo {x:ℝ} (hx0:0<=x) (hx2:x<=2) :
 x^2/8<=1-cos x:=by
 have h1:1-cos x=2*(sin (x/2))^2:=by
  have:=Real.cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at this;nlinarith [Z4 (x/2)]
 have H0 (y:ℝ) (hy0:0<=y) (hy1:y<=1):y/2<=sin y:=by
  have H1:MonotoneOn (fun t:ℝ=>sin t-t/2) (Icc 0 1):=by
   apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
   . exact (YM.sub (K4.div_const 2)).continuousOn
   . exact (Real.differentiable_sin.sub (differentiable_id.div_const 2)).differentiableOn
   . intro t ht
     rw [interior_Icc] at ht
     have hd:HasDerivAt (fun s:ℝ=>sin s-s/2) (cos t-1/2) t:=by
      simpa [FA] using (Z5 t).fun_sub ((hasDerivAt_id t).div_const 2)
     rw [hd.deriv];have hc:=Vz t;nlinarith [ht.1,ht.2]
  have H2:=H1 ⟨Fk,Wt⟩ ⟨hy0,hy1⟩ hy0;simp only [Real.sin_zero,zero_div,FU] at H2;linarith
 have hs:=H0 (x/2) (by linarith) (by linarith);rw [h1];nlinarith
lemma Vl (f:ℝ->ℝ) (a b c:ℝ) :
 ∫ u in Ioo a b,f (u+c)=∫ v in Ioo (a+c) (b+c),f v:=by
 have H0:(fun u:ℝ=>u+c) '' Ioo a b=Ioo (a+c) (b+c):=by
  ext v;simp only [ZJ,ZI];constructor
  . rintro ⟨u,⟨h1,h2⟩,rfl⟩;exact ⟨by linarith,by linarith⟩
  . rintro ⟨h1,h2⟩;exact ⟨v-c,⟨by linarith,by linarith⟩,by ring⟩
 have H1:∀ u∈Ioo a b,HasDerivWithinAt (fun t:ℝ=>t+c) 1 (Ioo a b) u :=
  fun u _=>((hasDerivAt_id u).add_const c).hasDerivWithinAt
 have H2:Set.InjOn (fun u:ℝ=>u+c) (Ioo a b):=fun _ _ _ _ h=>by linarith
 rw [<- H0,Q7 ZU H1 H2]
 simp
lemma Vw (f:ℝ->ℝ) (a b c:ℝ) :
 ∫ u in Ioo a b,f (c-u)=∫ v in Ioo (c-b) (c-a),f v:=by
 have H0:(fun u:ℝ=>c-u) '' Ioo a b=Ioo (c-b) (c-a):=by
  ext v;simp only [ZJ,ZI];constructor
  . rintro ⟨u,⟨h1,h2⟩,rfl⟩;exact ⟨by linarith,by linarith⟩
  . rintro ⟨h1,h2⟩;exact ⟨c-v,⟨by linarith,by linarith⟩,by ring⟩
 have H1:∀ u∈Ioo a b,HasDerivWithinAt (fun t:ℝ=>c-t) (-1) (Ioo a b) u :=
  fun u _=>by simpa using ((hasDerivAt_const u c).fun_sub (hasDerivAt_id u)).hasDerivWithinAt
 have H2:Set.InjOn (fun u:ℝ=>c-u) (Ioo a b):=fun _ _ _ _ h=>by linarith
 rw [<- H0,Q7 ZU H1 H2]
 simp
lemma UR {f:ℝ->ℝ} (hf:∀ x,f (x+1)=f x) (z:ℤ) (x:ℝ) :
 f (x+(z:ℝ))=f x:=by
 induction z using Int.induction_on generalizing x with
 | zero=>simp
 | succ k ih =>
  push_cast;rw [show x+((k:ℝ)+1)=(x+(k:ℝ))+1 by ring,hf];simpa [YD] using ih x
 | pred k ih =>
  push_cast;have h1:=hf (x-(k:ℝ)-1);rw [show x-(k:ℝ)-1+1=x-(k:ℝ) by ring] at h1;rw [show x+(-(k:ℝ)-1)=x-(k:ℝ)-1 by ring,<- h1];simpa [sub_eq_add_neg,YD] using ih x
lemma Vv {f:ℝ->ℝ} (hf:∀ x,f (x+1)=f x)
 (hint:IntegrableOn f (Ioo (0:ℝ) 1) volume) (c:ℝ) :
 ∫ u in Ioo c (c+1),f u=∫ u in Ioo (0:ℝ) 1,f u:=by
 let r:ℝ:=Int.fract c
 have H0:0<=r:=Yx c;have H1:r<1:=Yy c
 have H2:∫ u in Ioo c (c+1),f u=∫ u in Ioo r (r+1),f u:=by
  have h1:=Vl f r (r+1) (⌊c⌋:ℝ)
  have H3:r+(⌊c⌋:ℝ)=c:=by dsimp [r];rw [Fq,Yz]
  have H4:r+1+(⌊c⌋:ℝ)=c+1:=by linarith
  rw [H3,H4] at h1;rw [<- h1];apply K9 ZU;intro u _;exact UR hf ⌊c⌋ u
 rw [H2];have H5:IntegrableOn f (Ioo r 1) volume:=hint.mono_set (Ioo_subset_Ioo_left H0);have H6:IntegrableOn f (Ioo 0 r) volume:=hint.mono_set (Ioo_subset_Ioo_right H1.le)
 have H7:IntegrableOn f (Ioo 1 (r+1)) volume:=by
  have H8:IntegrableOn (fun u=>f (u+1)) (Ioo 0 r) volume:=by
   refine H6.congr_fun (fun u _=>(hf u).symm) ZU
  have H9:(fun u:ℝ=>u+1) '' Ioo 0 r=Ioo 1 (r+1):=by
   ext v;simp only [ZJ,ZI];constructor
   . rintro ⟨u,⟨h1,h2⟩,rfl⟩;exact ⟨by linarith,by linarith⟩
   . rintro ⟨h1,h2⟩;exact ⟨v-1,⟨by linarith,by linarith⟩,by ring⟩
  rw [<- H9];have Ha:MeasurePreserving (fun u:ℝ=>u+1) volume volume:=measurePreserving_add_right volume 1;exact (Ha.integrableOn_image (MeasurableEquiv.addRight (1:ℝ)).measurableEmbedding).mpr H8
 have Hb:∫ u in Ioo r (r+1),f u =
  (∫ u in Ioo r 1,f u)+(∫ u in Ioo 1 (r+1),f u):=by
  rw [<- Q5,<- Q5,
   <- Q5,<- ZD H1.le (by linarith),
   Kb (ZE Fk) ZW
    (H5.congr_set_ae Kt.symm) (H7.congr_set_ae Kt.symm)]
 have Hc:∫ u in Ioo 1 (r+1),f u=∫ u in Ioo 0 r,f u:=by
  have h1:=Vl f 0 r 1;rw [Ft] at h1;rw [<- h1];apply K9 ZU;intro u _;exact hf u
 have Hd:∫ u in Ioo 0 1,f u=(∫ u in Ioo 0 r,f u)+(∫ u in Ioo r 1,f u):=by
  rw [<- Q5,<- Q5,
   <- Q5,<- ZD H0 H1.le,
   Kb (ZE Fk) ZW
    (H6.congr_set_ae Kt.symm) (H5.congr_set_ae Kt.symm)]
 rw [Hb,Hc,Hd,Fq]
lemma Xe {f:ℝ->ℝ} (hf:∀ x,f (x+1)=f x)
 (hint:IntegrableOn f (Ioo (0:ℝ) 1) volume) (c:ℝ) :
 ∫ u in Ioo (0:ℝ) 1,f (u+c)=∫ u in Ioo (0:ℝ) 1,f u:=by
 rw [Vl,Ft,Fq (1:ℝ) c];exact Vv hf hint c
lemma VA {f:ℝ->ℝ} (hf:∀ x,f (x+1)=f x)
 (hint:IntegrableOn f (Ioo (0:ℝ) 1) volume) (c:ℝ) :
 ∫ u in Ioo (0:ℝ) 1,f (c-u)=∫ u in Ioo (0:ℝ) 1,f u:=by
 rw [Vw,Fr];simpa [sub_add_cancel] using Vv hf hint (c-1)
lemma Vh {f:ℝ->ℝ} (hf:∀ x,f (x+1)=f x)
 (hcont:Continuous f) (hbnd:∀ x,|f x| <= 1) {a b:ℝ} (hab:a<=b) :
 |(∫ u in Ioo a b,f u)-(b-a)*∫ u in Ioo (0:ℝ) 1,f u| <= 2:=by
 have H0 (u v:ℝ):IntegrableOn f (Ioo u v) volume :=
  hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
 have H1 (k:ℕ):∫ u in Ioo a (a+(k:ℝ)),f u=(k:ℝ)*∫ u in Ioo (0:ℝ) 1,f u:=by
  induction k with
  | zero=>simp
  | succ k ih =>
   have hk:(0:ℝ)<=(k:ℝ):=Y5 k
   rw [<- Q5,
    show a+((k+1:ℕ):ℝ)=(a+(k:ℝ))+1 by push_cast;ring,
    <- ZD (by linarith:a<=a+(k:ℝ)) (by linarith:a+(k:ℝ)<=(a+(k:ℝ))+1),
    Kb (ZE Fk) ZW
     ((H0 a (a+k)).congr_set_ae Kt.symm)
     ((H0 (a+k) (a+k+1)).congr_set_ae Kt.symm),
    Q5,Q5,
    ih,Vv hf (H0 0 1) (a+k)]
   push_cast;ring
 let N:ℕ:=⌊b-a⌋₊
 have H2:(N:ℝ)<=b-a:=Ya (Ws.mpr hab);have H3:b-a<(N:ℝ)+1:=Yb (b-a)
 let q:ℝ:=b-a-(N:ℝ)
 have hδ0:0<=q:=by linarith
 have hδ1:q<1:=by linarith
 have H4:∫ u in Ioo a b,f u =
  (∫ u in Ioo a (a+(N:ℝ)),f u)+(∫ u in Ioo (a+(N:ℝ)) b,f u):=by
  rw [<- Q5,<- Q5,
   <- Q5,
   <- ZD (by linarith [Y5 (α:=ℝ) N]:a<=a+(N:ℝ)) (by linarith:a+(N:ℝ)<=b),
   Kb (ZE Fk) ZW
    ((H0 a (a+N)).congr_set_ae Kt.symm)
    ((H0 (a+N) b).congr_set_ae Kt.symm)]
 have H5:|∫ u in Ioo (0:ℝ) 1,f u| <= 1:=by
  calc
   _ <= ∫ u in Ioo (0:ℝ) 1,|f u| := Q4
   _ <= ∫ _u in Ioo (0:ℝ) 1,(1:ℝ) :=
    K6 (H0 0 1).abs (Kh vIoo)
     ZU (fun u _=>hbnd u)
   _ = 1:=by
    rw [K5,Wv];change (volume (Ioo (0:ℝ) 1)).toReal*1=1;rw [YG,Fr,Zt Wt,Fi]
 have H6:|∫ u in Ioo (a+(N:ℝ)) b,f u| <= q:=by
  calc
   _ <= ∫ u in Ioo (a+(N:ℝ)) b,|f u| := Q4
   _ <= ∫ _u in Ioo (a+(N:ℝ)) b,(1:ℝ) :=
    K6 (H0 (a+N) b).abs
     (Kh vIoo)
     ZU (fun u _=>hbnd u)
   _ = q:=by
    rw [K5,Wv];change (volume (Ioo (a+(N:ℝ)) b)).toReal*1=q;rw [YG,show b-(a+(N:ℝ))=q by dsimp [q];ring,Zt hδ0,Fj]
 rw [H4,H1 N,show (N:ℝ)*(∫ u in Ioo (0:ℝ) 1,f u)+(∫ u in Ioo (a+(N:ℝ)) b,f u) -
  (b-a)*∫ u in Ioo (0:ℝ) 1,f u =
  (∫ u in Ioo (a+(N:ℝ)) b,f u)-q*∫ u in Ioo (0:ℝ) 1,f u by dsimp [q];ring]
 calc
  _ <= |∫ u in Ioo (a+(N:ℝ)) b,f u| + |q*∫ u in Ioo (0:ℝ) 1,f u| := W7 _ _
  _ <= q+q*1:=by
   rw [W0,KT hδ0];exact W8 H6 (Q0 H5 hδ0)
  _ <= 2:=by linarith
def Ψ (lam φ:ℝ):ℝ :=
 ∫ u in Ioo (0:ℝ) 1,cos (lam*(RY (φ-u)-RY u))
def RV (lam:ℝ):ℝ :=
 ∫ φ in Ioo (0:ℝ) 1,Ψ lam φ
lemma Rg (lam φ:ℝ):Ψ lam (φ+1)=Ψ lam φ:=by
 unfold Ψ;congr 1;ext u;rw [show φ+1-u=(φ-u)+1 by ring,R5]
lemma JV (lam φ:ℝ):|Ψ lam φ| <= 1:=by
 have H0:IntegrableOn (fun u=>cos (lam*(RY (φ-u)-RY u))) (Ioo (0:ℝ) 1) volume :=
  (YL.comp (K3.mul ((Jn.comp (K3.sub K4)).sub Jn))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
 calc
  |Ψ lam φ| <= ∫ u in Ioo (0:ℝ) 1,|cos (lam*(RY (φ-u)-RY u))| := Q4
  _ <= ∫ _u in Ioo (0:ℝ) 1,(1:ℝ) :=
   K6 H0.abs (Kh vIoo)
    ZU (fun _ _=>YJ _)
  _ = 1:=by
   rw [K5,Wv];change (volume (Ioo (0:ℝ) 1)).toReal*1=1;rw [YG,Fr,Zt Wt,Fi]
lemma Rm (lam φ₁ φ₂:ℝ):|Ψ lam φ₁-Ψ lam φ₂| <= |lam| * |φ₁-φ₂| := by
 have H0 (φ:ℝ):IntegrableOn (fun u=>cos (lam*(RY (φ-u)-RY u))) (Ioo (0:ℝ) 1) volume :=
  (YL.comp (K3.mul ((Jn.comp (K3.sub K4)).sub Jn))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
 unfold Ψ;rw [<- Kn (H0 φ₁) (H0 φ₂)]
 calc
  _ <= ∫ u in Ioo (0:ℝ) 1,|cos (lam*(RY (φ₁-u)-RY u))-cos (lam*(RY (φ₂-u)-RY u))| :=
   Q4
  _ <= ∫ _u in Ioo (0:ℝ) 1,(|lam| * |φ₁-φ₂|):=by
   apply K6 ((H0 φ₁).sub (H0 φ₂)).abs
    (Kh vIoo) ZU
   intro u _
   refine (Ud _ _).trans ?_
   rw [show lam*(RY (φ₁-u)-RY u)-lam*(RY (φ₂-u)-RY u) =
    lam*(RY (φ₁-u)-RY (φ₂-u)) by ring,W0]
   exact Q0 ((Ru (φ₁-u) (φ₂-u)).trans_eq (by ring_nf)) (KZ _)
  _ = |lam| * |φ₁-φ₂| := by
   rw [K5,Wv];change (volume (Ioo (0:ℝ) 1)).toReal*_ = _;rw [YG,Fr,Zt Wt,Fi]
lemma J3 (lam:ℝ):Continuous (Ψ lam):=by
 rw [KH];intro φ o hε
 refine ⟨o/(|lam| + 1),by positivity,fun φ' hφ'=>?_⟩
 calc
  |Ψ lam φ'-Ψ lam φ| <= |lam| * |φ'-φ| := Rm lam φ' φ
  _ <= (|lam| + 1)*|φ'-φ| := by nlinarith [KZ (φ'-φ)]
  _ < (|lam| + 1)*(o/(|lam| + 1)):=FF hφ' (by positivity)
  _ = o:=WA _ (by positivity)
lemma Rn (lam₁ lam₂ φ:ℝ):|Ψ lam₁ φ-Ψ lam₂ φ| <= |lam₁-lam₂| / 4:=by
 have H0 (lam:ℝ):IntegrableOn (fun u=>cos (lam*(RY (φ-u)-RY u))) (Ioo (0:ℝ) 1) volume :=
  (YL.comp (K3.mul ((Jn.comp (K3.sub K4)).sub Jn))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
 unfold Ψ;rw [<- Kn (H0 lam₁) (H0 lam₂)]
 calc
  _ <= ∫ u in Ioo (0:ℝ) 1,|cos (lam₁*(RY (φ-u)-RY u))-cos (lam₂*(RY (φ-u)-RY u))| :=
   Q4
  _ <= ∫ _u in Ioo (0:ℝ) 1,(|lam₁-lam₂| / 4):=by
   apply K6 ((H0 lam₁).sub (H0 lam₂)).abs
    (Kh vIoo) ZU
   intro u _
   refine (Ud _ _).trans ?_
   rw [<- sub_mul,W0]
   have hg:|RY (φ-u)-RY u| <= 1/4:=by
    rw [W6];constructor <;> linarith [R9 (φ-u),R9 u]
   calc
    |lam₁-lam₂| * |RY (φ-u)-RY u| <= |lam₁-lam₂| * (1/4) :=
     Q0 hg (KZ _)
    _ = |lam₁-lam₂| / 4:=by ring
  _ = |lam₁-lam₂| / 4:=by
   rw [K5,Wv];change (volume (Ioo (0:ℝ) 1)).toReal*_ = _;rw [YG,Fr,Zt Wt,Fi]
lemma Xn (lam φ:ℝ) :
 ∫ u in Ioo (0:ℝ) 1,sin (lam*(RY (φ-u)-RY u))=0:=by
 let f (u:ℝ):ℝ:=sin (lam*(RY (φ-u)-RY u))
 have H0:∀ u,f (u+1)=f u:=fun u=>by
  dsimp only [f];rw [show φ-(u+1)=(φ-u)+((-1:ℤ):ℝ) by push_cast;ring,JW,R5]
 have H1:IntegrableOn f (Ioo (0:ℝ) 1) volume :=
  (YM.comp (K3.mul ((Jn.comp (K3.sub K4)).sub Jn))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
 have H2:=VA H0 H1 φ
 have H3:∀ u,f (φ-u)=-f u:=fun u=>by
  dsimp only [f]
  rw [show φ-(φ-u)=u by ring,show lam*(RY u-RY (φ-u))=-(lam*(RY (φ-u)-RY u)) by ring,
   Real.sin_neg]
 simp_rw [H3,integral_neg] at H2;linarith
lemma Uc (A lam φ:ℝ) :
 ∫ u in Ioo (0:ℝ) 1,cos (A+lam*(RY (φ-u)-RY u))=cos A*Ψ lam φ:=by
 have hc:IntegrableOn (fun u=>cos A*cos (lam*(RY (φ-u)-RY u))) (Ioo (0:ℝ) 1) volume :=
  (K3.mul (YL.comp (K3.mul ((Jn.comp (K3.sub K4)).sub Jn)))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
 have hs:IntegrableOn (fun u=>sin A*sin (lam*(RY (φ-u)-RY u))) (Ioo (0:ℝ) 1) volume :=
  (K3.mul (YM.comp (K3.mul ((Jn.comp (K3.sub K4)).sub Jn)))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
 have H0:(fun u=>cos (A+lam*(RY (φ-u)-RY u))) =
  fun u=>cos A*cos (lam*(RY (φ-u)-RY u)) -
   sin A*sin (lam*(RY (φ-u)-RY u)):=funext fun u=>Real.cos_add _ _
 rw [H0,Kn hc hs,Kj,Kj,Xn,Fu,Fr];rfl
lemma UH (lam:ℝ) :
 RV lam=(∫ u in Ioo (0:ℝ) 1,cos (lam*RY u))^2 +
  (∫ u in Ioo (0:ℝ) 1,sin (lam*RY u))^2:=by
 let F (p:ℝ × ℝ):ℝ:=cos (lam*(RY (p.1-p.2)-RY p.2))
 have H0:Integrable F ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) 1))):=by
  have hm:Continuous F:=YL.comp (K3.mul
   ((Jn.comp (continuous_fst.sub continuous_snd)).sub (Jn.comp continuous_snd)))
  refine ZS hm.aestronglyMeasurable 1 (Ky _ fun p=>by
   rw [YF];exact YJ _)
 have H1:RV lam=∫ u in Ioo (0:ℝ) 1,∫ φ in Ioo (0:ℝ) 1,
  cos (lam*(RY (φ-u)-RY u)):=by
  unfold RV Ψ;exact integral_integral_swap H0
 rw [H1]
 have H2 (u:ℝ):∫ φ in Ioo (0:ℝ) 1,cos (lam*(RY (φ-u)-RY u)) =
  (∫ v in Ioo (0:ℝ) 1,cos (lam*RY v))*cos (lam*RY u) +
  (∫ v in Ioo (0:ℝ) 1,sin (lam*RY v))*sin (lam*RY u):=by
  have hc:IntegrableOn (fun φ=>cos (lam*RY (φ-u))*cos (lam*RY u)) (Ioo (0:ℝ) 1) volume :=
   ((YL.comp (K3.mul (Jn.comp (K4.sub K3)))).mul K3).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hs:IntegrableOn (fun φ=>sin (lam*RY (φ-u))*sin (lam*RY u)) (Ioo (0:ℝ) 1) volume :=
   ((YM.comp (K3.mul (Jn.comp (K4.sub K3)))).mul K3).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have H3:(fun φ=>cos (lam*(RY (φ-u)-RY u))) =
   fun φ=>cos (lam*RY (φ-u))*cos (lam*RY u) +
    sin (lam*RY (φ-u))*sin (lam*RY u) :=
   funext fun φ=>by rw [FJ,Real.cos_sub]
  rw [H3,Ko hc hs,integral_mul_const,integral_mul_const]
  have H4:=Xe (f:=fun v=>cos (lam*RY v))
   (fun v=>by rw [R5])
   ((YL.comp (K3.mul Jn)).integrableOn_Icc.mono_set Ioo_subset_Icc_self) (-u)
  have H5:=Xe (f:=fun v=>sin (lam*RY v))
   (fun v=>by rw [R5])
   ((YM.comp (K3.mul Jn)).integrableOn_Icc.mono_set Ioo_subset_Icc_self) (-u)
  simp_rw [sub_eq_add_neg];rw [H4,H5]
 simp_rw [H2]
 have H6:IntegrableOn (fun u=>cos (lam*RY u)) (Ioo (0:ℝ) 1) volume :=
  (YL.comp (K3.mul Jn)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
 have H7:IntegrableOn (fun u=>sin (lam*RY u)) (Ioo (0:ℝ) 1) volume :=
  (YM.comp (K3.mul Jn)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
 rw [Ko (H6.const_mul _) (H7.const_mul _),Kj,Kj];ring
lemma R4 (lam:ℝ):0<=RV lam∧RV lam<=1:=by
 constructor
 . rw [UH];positivity
 . unfold RV
   calc
    ∫ φ in Ioo (0:ℝ) 1,Ψ lam φ
     <= ∫ _φ in Ioo (0:ℝ) 1,(1:ℝ) :=
      K6 ((J3 lam).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
       (Kh vIoo)
       ZU (fun φ _=>(FW _).trans (JV lam φ))
    _ = 1:=by
     rw [K5,Wv];change (volume (Ioo (0:ℝ) 1)).toReal*1=1;rw [YG,Fr,Zt Wt,Fi]
lemma Rx (lam:ℝ):RV (-lam)=RV lam:=by
 rw [UH,UH];simp only [FT,Real.cos_neg,Real.sin_neg,integral_neg,neg_sq]
lemma Rv (lam₁ lam₂:ℝ):|RV lam₁-RV lam₂| <= |lam₁-lam₂| / 4:=by
 have H0 (lam:ℝ):IntegrableOn (Ψ lam) (Ioo (0:ℝ) 1) volume :=
  (J3 lam).integrableOn_Icc.mono_set Ioo_subset_Icc_self
 unfold RV;rw [<- Kn (H0 lam₁) (H0 lam₂)]
 calc
  _ <= ∫ φ in Ioo (0:ℝ) 1,|Ψ lam₁ φ-Ψ lam₂ φ| := Q4
  _ <= ∫ _φ in Ioo (0:ℝ) 1,(|lam₁-lam₂| / 4) :=
   K6 ((H0 lam₁).sub (H0 lam₂)).abs
    (Kh vIoo)
    ZU (fun φ _=>Rn lam₁ lam₂ φ)
  _ = |lam₁-lam₂| / 4:=by
   rw [K5,Wv];change (volume (Ioo (0:ℝ) 1)).toReal*_ = _;rw [YG,Fr,Zt Wt,Fi]
lemma Jo:Continuous RV:=by
 rw [KH];intro x o hε
 refine ⟨4*o,by positivity,fun y hy=>?_⟩
 have:=Rv y x;rw [Zi] at hy ⊢;linarith
lemma U9 (lam:ℝ):1-RV lam<=lam^2/2:=by
 have H0:IntegrableOn (fun _ : ℝ=>(1:ℝ)) (Ioo (0:ℝ) 1) volume :=
  Kh vIoo
 have h1:∀ φ,1-Ψ lam φ<=lam^2/2:=by
  intro φ
  have H1:(1:ℝ)=∫ _u in Ioo (0:ℝ) 1,(1:ℝ):=by
   rw [K5,Wv];change 1=(volume (Ioo (0:ℝ) 1)).toReal*1;rw [YG,Fr,Zt Wt,Fi]
  have H2:IntegrableOn (fun u=>cos (lam*(RY (φ-u)-RY u))) (Ioo (0:ℝ) 1) volume :=
   (YL.comp (K3.mul ((Jn.comp (K3.sub K4)).sub Jn))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  unfold Ψ;conv_lhs=>arg 1;rw [H1]
  rw [<- Kn H0 H2]
  calc
   _ <= ∫ _u in Ioo (0:ℝ) 1,(lam^2/2):=by
    apply K6 (H0.sub H2)
     (Kh vIoo) ZU
    intro u _;dsimp only [Pi.sub_apply];have H3:=Vz (lam*(RY (φ-u)-RY u))
    have hg:|RY (φ-u)-RY u| <= 1:=by
     rw [W6];constructor <;> linarith [R9 (φ-u),R9 u]
    have H4:(RY (φ-u)-RY u)^2<=1:=by nlinarith [W6.mp hg]
    nlinarith [Wq lam]
   _ = lam^2/2:=by
    rw [K5,Wv];change (volume (Ioo (0:ℝ) 1)).toReal*_ = _;rw [YG,Fr,Zt Wt,Fi]
 have H1:(1:ℝ)=∫ _φ in Ioo (0:ℝ) 1,(1:ℝ):=by
  rw [K5,Wv];change 1=(volume (Ioo (0:ℝ) 1)).toReal*1;rw [YG,Fr,Zt Wt,Fi]
 have H5:IntegrableOn (Ψ lam) (Ioo (0:ℝ) 1) volume :=
  (J3 lam).integrableOn_Icc.mono_set Ioo_subset_Icc_self
 unfold RV;conv_lhs=>arg 1;rw [H1]
 rw [<- Kn H0 H5]
 calc
  _ <= ∫ _φ in Ioo (0:ℝ) 1,(lam^2/2) :=
   K6 (H0.sub H5)
    (Kh vIoo) ZU (fun φ _=>h1 φ)
  _ = lam^2/2:=by
   rw [K5,Wv];change (volume (Ioo (0:ℝ) 1)).toReal*_ = _;rw [YG,Fr,Zt Wt,Fi]
lemma VH :
 IntegrableOn (fun u:ℝ=>(1-RV u)/u^2) (Ioi (0:ℝ)) volume:=by
 have hm:Measurable (fun u:ℝ=>(1-RV u)/u^2) :=
  (ZZ.sub Jo.measurable).div (K1.pow_const 2)
 have h1:IntegrableOn (fun u:ℝ=>(1-RV u)/u^2) (Ioc (0:ℝ) 1) volume:=by
  refine ZR (by rw [YI];exact Zs) hm.aestronglyMeasurable (1/2) ?_
  filter_upwards [Kx ZW] with u hu
  have H0:0 < u:=hu.1
  rw [YF,KT (Wb (by linarith [(R4 u).2]) (Wq u)),
   Wc (Wr H0)]
  linarith [U9 u]
 have h2:IntegrableOn (fun u:ℝ=>(1-RV u)/u^2) (Ioi (1:ℝ)) volume:=by
  have H1:IntegrableOn (fun u:ℝ=>u^((-2:ℝ))) (Ioi (1:ℝ)) volume :=
   integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  refine ZT H1 hm.aestronglyMeasurable ?_
  filter_upwards [Kx measurableSet_Ioi] with u hu
  have H0:0 < u:=by linarith [show (1:ℝ) < u from hu]
  rw [YF,KT (Wb (by linarith [(R4 u).2]) (Wq u)),
   Real.rpow_neg H0.le,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,<- FA]
  exact Q2 (by linarith [(R4 u).1]) (Wq u)
 have H2:Ioi (0:ℝ)=Ioc (0:ℝ) 1∪Ioi (1:ℝ):=(Set.Ioc_union_Ioi_eq_Ioi Wt).symm;rw [H2];exact h1.union h2
lemma U6:0 < ∫ u in Ioi (0:ℝ),(1-RV u)/u^2:=by
 have H0 (u:ℝ) (hu:u∈Ioo (1:ℝ) 2):1/131072<=1-RV u:=by
  have hF (v w:ℝ):0<=1-cos (u*(RY v-RY w)):=by linarith [cos_le_one (u*(RY v-RY w))]
  have H1:1-RV u=∫ w in Ioo (0:ℝ) 1,∫ v in Ioo (0:ℝ) 1,
   (1-cos (u*(RY v-RY w))):=by
   have H2 (s:Set ℝ) (hs:(volume s).toReal=1) :
    (1:ℝ)=∫ _x in s,(1:ℝ):=by rw [K5,Wv];change 1=(volume s).toReal*1;rw [hs,Fi]
   have H3:(volume (Ioo (0:ℝ) 1)).toReal=1:=by rw [YG,Fr,Zt Wt]
   have H4:RV u=∫ w in Ioo (0:ℝ) 1,∫ v in Ioo (0:ℝ) 1,cos (u*(RY v-RY w)):=by
    let G (p:ℝ × ℝ):ℝ:=cos (u*(RY (p.1-p.2)-RY p.2))
    have hG:Integrable G ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) 1))) :=
     ZS (YL.comp (K3.mul
      ((Jn.comp (continuous_fst.sub continuous_snd)).sub (Jn.comp continuous_snd)))).aestronglyMeasurable
      1 (Ky _ fun p=>by rw [YF];exact YJ _)
    change ∫ φ in Ioo (0:ℝ) 1,∫ w in Ioo (0:ℝ) 1,G (φ,w)=_;rw [integral_integral_swap hG];apply K9 ZU;intro w _
    have H5:=Xe (f:=fun v=>cos (u*(RY v-RY w)))
     (fun v=>by rw [R5])
     ((YL.comp (K3.mul (Jn.sub K3))).integrableOn_Icc.mono_set Ioo_subset_Icc_self) (-w)
    simpa [G,sub_eq_add_neg] using H5
   rw [H4]
   have H6:IntegrableOn (fun w=>∫ v in Ioo (0:ℝ) 1,cos (u*(RY v-RY w))) (Ioo (0:ℝ) 1) volume:=by
    refine ZR vIooLt ?_ 1 ?_
    . have hG:Integrable (fun p:ℝ × ℝ=>cos (u*(RY p.2-RY p.1)))
       ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) 1))) :=
       ZS (YL.comp (K3.mul
        ((Jn.comp continuous_snd).sub (Jn.comp continuous_fst)))).aestronglyMeasurable
        1 (Ky _ fun _=>by rw [YF];exact YJ _)
      exact hG.integral_prod_left.aestronglyMeasurable
    . filter_upwards with w
      rw [YF]
      have H7:IntegrableOn (fun v=>cos (u*(RY v-RY w))) (Ioo (0:ℝ) 1) volume :=
       (YL.comp (K3.mul (Jn.sub K3))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      calc
       _ <= ∫ v in Ioo (0:ℝ) 1,|cos (u*(RY v-RY w))| := Q4
       _ <= ∫ _v in Ioo (0:ℝ) 1,(1:ℝ) :=
        K6 H7.abs (Kh vIoo)
         ZU (fun _ _=>YJ _)
       _ = 1:=by rw [K5,Wv];change (volume (Ioo (0:ℝ) 1)).toReal*1=1;rw [H3,Fi]
   have H8:IntegrableOn (fun _ : ℝ=>(1:ℝ)) (Ioo (0:ℝ) 1) volume :=
    Kh vIoo
   conv_lhs=>arg 1;rw [H2 (Ioo 0 1) H3]
   rw [<- Kn H8 H6];apply K9 ZU;intro w _;dsimp only [Pi.sub_apply]
   conv_lhs=>arg 1;rw [H2 (Ioo 0 1) H3]
   have H7:IntegrableOn (fun v=>cos (u*(RY v-RY w))) (Ioo (0:ℝ) 1) volume :=
    (YL.comp (K3.mul (Jn.sub K3))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
   rw [<- Kn H8 H7]
  rw [H1]
  have H9 (w:ℝ) (hw:w∈Ioo (3/8:ℝ) (5/8)) :
   1/32768<=∫ v in Ioo (0:ℝ) 1,(1-cos (u*(RY v-RY w))):=by
   have Ha:IntegrableOn (fun v=>1-cos (u*(RY v-RY w))) (Ioo (0:ℝ) 1) volume :=
    (K3.sub (YL.comp (K3.mul (Jn.sub K3)))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
   have Hb:Ioo (0:ℝ) (1/4)⊆Ioo (0:ℝ) 1:=Ioo_subset_Ioo_right (by norm_num)
   calc
    (1/32768:ℝ)=∫ _v in Ioo (0:ℝ) (1/4),(1/8192:ℝ):=by
     rw [K5,Wv];change _ = (volume (Ioo (0:ℝ) (1/4))).toReal*(1/8192);rw [YG,Fr,Zt (by norm_num)];norm_num
    _ <= ∫ v in Ioo (0:ℝ) (1/4),(1-cos (u*(RY v-RY w))):=by
     apply K6 (Kh vIoo)
      (Ha.mono_set Hb) ZU
     intro v hv
     have Hc:RY v=v*(v-1):=by
      unfold RY RO;rw [YC.mpr ⟨hv.1.le,by linarith [hv.2]⟩]
     have Hd:RY w=w*(w-1):=by
      unfold RY RO;rw [YC.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩]
     have He:1/32<=RY v-RY w:=by
      rw [Hc,Hd]
      have Hf:-3/16<=v*(v-1):=by nlinarith [hv.1,hv.2]
      have Hg:w*(w-1)<=-15/64:=by nlinarith [hw.1,hw.2]
      linarith
     have Hh:RY v-RY w<=1/4:=by linarith [R9 v,R9 w]
     have Hi:1/32<=u*(RY v-RY w):=by nlinarith [hu.1]
     have Hj:u*(RY v-RY w)<=2:=by nlinarith [hu.2]
     calc
      (1/8192:ℝ)=(1/32:ℝ)^2/8:=by norm_num
      _ <= (u*(RY v-RY w))^2/8:=by nlinarith
      _ <= 1-cos (u*(RY v-RY w)):=Vo (by linarith) Hj
    _ <= ∫ v in Ioo (0:ℝ) 1,(1-cos (u*(RY v-RY w))) :=
     K7 Ha (Ky _ fun v=>hF v w) (Fh Hb)
  have Hk:IntegrableOn (fun w=>∫ v in Ioo (0:ℝ) 1,(1-cos (u*(RY v-RY w)))) (Ioo (0:ℝ) 1) volume:=by
   have hG:Integrable (fun p:ℝ × ℝ=>1-cos (u*(RY p.2-RY p.1)))
    ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (0:ℝ) 1))) :=
    ZS (K3.sub (YL.comp (K3.mul
     ((Jn.comp continuous_snd).sub (Jn.comp continuous_fst))))).aestronglyMeasurable
     2 (Ky _ fun p=>by
      rw [YF,W6]
      constructor <;> linarith [cos_le_one (u*(RY p.2-RY p.1)),neg_one_le_cos (u*(RY p.2-RY p.1))])
   exact hG.integral_prod_left
  have Hl:Ioo (3/8:ℝ) (5/8)⊆Ioo (0:ℝ) 1:=Ioo_subset_Ioo (by norm_num) (by norm_num)
  calc
   (1/131072:ℝ)=∫ _w in Ioo (3/8:ℝ) (5/8),(1/32768:ℝ):=by
    rw [K5,Wv];change _ = (volume (Ioo (3/8:ℝ) (5/8))).toReal*_;rw [YG,Zt (by norm_num)];norm_num
   _ <= ∫ w in Ioo (3/8:ℝ) (5/8),∫ v in Ioo (0:ℝ) 1,(1-cos (u*(RY v-RY w))) :=
    K6 (Kh vIoo)
     (Hk.mono_set Hl) ZU H9
   _ <= ∫ w in Ioo (0:ℝ) 1,∫ v in Ioo (0:ℝ) 1,(1-cos (u*(RY v-RY w))) :=
    K7 Hk
     (Ky _ fun w=>setIntegral_nonneg ZU fun v _=>hF v w)
     (Fh Hl)
 have Hb:Ioo (1:ℝ) 2⊆Ioi (0:ℝ):=fun u hu=>by show (0:ℝ) < u;linarith [hu.1]
 have Hm:(1/524288:ℝ)<=∫ u in Ioi (0:ℝ),(1-RV u)/u^2:=by
  calc
   (1/524288:ℝ)=∫ _u in Ioo (1:ℝ) 2,(1/524288:ℝ):=by
    rw [K5,Wv];change _ = (volume (Ioo (1:ℝ) 2)).toReal*_;rw [YG,Zt (by norm_num)];norm_num
   _ <= ∫ u in Ioo (1:ℝ) 2,(1-RV u)/u^2:=by
    apply K6 (Kh vIoo)
     (VH.mono_set Hb) ZU
    intro u hu;have h1:=H0 u hu
    have Hn:u^2<=4:=by nlinarith [hu.1,hu.2]
    rw [Wd (by nlinarith [hu.1]:0 < u^2)];linarith
   _ <= ∫ u in Ioi (0:ℝ),(1-RV u)/u^2 :=
    K7 VH
     (Ky _ fun u=>Wb (by linarith [(R4 u).2]) (Wq u))
     (Fh Hb)
 linarith
def kestenGamma:ℝ≥0 :=
 ⟨(∫ u in Ioi (0:ℝ),(1-RV u)/u^2)/(2*Rl*log 2),
  Wb U6.le (by have:=JO;have:=YO (by norm_num:(1:ℝ)<2);positivity)⟩
lemma kestenGamma_pos:(0:ℝ≥0) < kestenGamma:=by
 change (0:ℝ)<(kestenGamma:ℝ);dsimp only [kestenGamma];have h1:=U6;have h2:0 < Rl:=Fl (by norm_num) JO;have h3:0 < log 2:=YO (by norm_num);exact FD h1 (FC (FC (by norm_num) h2) h3)
def RK (o:ℝ) (r:ℕ):ℝ :=
 ((cfQ o (r+1):ℝ)+(cfQ o r:ℝ)*RJ^[r+1] o)⁻¹
lemma Rh {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ) :
 0 < RK o r:=by
 unfold RK
 have hq:(1:ℝ)<=(cfQ o (r+1):ℝ):=by exact_mod_cast RA hα h01 (r+1)
 have hm:=(XZ hα h01 (r+1)).1
 have H0:0<(cfQ o (r+1):ℝ)+(cfQ o r:ℝ)*RJ^[r+1] o:=by
  nlinarith [Y5 (α:=ℝ) (cfQ o r)]
 exact Wo.mpr H0
lemma JH {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) (r:ℕ) :
 RK o r=RJ^[r] o/((cfQ o r:ℝ)+(RF o r:ℝ)*RJ^[r] o):=by
 have hm:=XZ hα h01 r;have H0:=XZ hα h01 (r+1);have H1:=Ur hα h01 r
 have hq:(cfQ o (r+1):ℝ)=(RF o r:ℝ)+(cfQ o r:ℝ)*(Ry o r:ℝ):=by
  exact_mod_cast Rs o r
 have H2:(cfQ o (r+1):ℝ)+(cfQ o r:ℝ)*RJ^[r+1] o =
  ((cfQ o r:ℝ)+(RF o r:ℝ)*RJ^[r] o)/RJ^[r] o:=by
  rw [hq,eq_div_iff hm.1.ne']
  have H3:((Ry o r:ℝ)+RJ^[r+1] o)*RJ^[r] o=1:=by
   rw [H1,WB hm.1.ne']
  linear_combination (cfQ o r:ℝ)*H3
 unfold RK;rw [H2,inv_div]
lemma V4 {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1)
 (j r:ℕ) :
 |(RN o j r:ℝ)*RJ^[r] o-(j:ℝ)*RK o r| <= 5*RJ^[r] o:=by
 have hm:=XZ hα h01 r;have hq:1<=cfQ o r:=RA hα h01 r;have H0:RF o r<=cfQ o r:=JB hα h01 r
 have H1:0<(cfQ o r:ℝ)+(RF o r:ℝ)*RJ^[r] o:=by
  have H2:(1:ℝ)<=(cfQ o r:ℝ):=by exact_mod_cast hq
  nlinarith [hm.1,Y5 (α:=ℝ) (RF o r)]
 rw [JH hα h01 r]
 set M:=RN o j r
 have H3:(M:ℝ)*RJ^[r] o-(j:ℝ)*(RJ^[r] o/((cfQ o r:ℝ)+(RF o r:ℝ)*RJ^[r] o)) =
  RJ^[r] o*(((M:ℝ)*((cfQ o r:ℝ)+(RF o r:ℝ)*RJ^[r] o)-(j:ℝ)) /
   ((cfQ o r:ℝ)+(RF o r:ℝ)*RJ^[r] o)):=by
  rw [FK,mul_div_cancel_right₀ _ H1.ne',FJ];ring
 rw [H3,W0,KU hm.1,Fo (RJ^[r] o)];apply Q1 _ hm.1.le;rw [W1,KU H1,Wc H1]
 by_cases hM0:M=0
 . have H4:j < R8 o r 1:=by
    by_contra hge;push Not at hge
    have:=(JK hα h01 r j Fk).mpr hge;omega
   have H5:R8 o r 1<=4*cfQ o r:=Uq hα h01 r
   have H6:(j:ℝ)<=4*(cfQ o r:ℝ):=by exact_mod_cast (show j<=4*cfQ o r by omega)
   rw [hM0];simp only [Y8,Fv,zero_sub,W3];rw [KT (Y5 j)];have H7:0<=(RF o r:ℝ)*RJ^[r] o:=Wa (Y5 _) hm.1.le;linarith
 . have H8:1<=M:=Yn hM0
   have H9:R8 o r M<=j:=(JK hα h01 r j H8).mp Fk
   have H4:j < R8 o r (M+1):=by
    by_contra hge;push Not at hge
    have:=(JK hα h01 r j (by omega)).mpr hge;omega
   have Ha:=(X6 hα h01 r H8).2;have hC:=Uz hα h01 r;have Hb:(M:ℝ)*RJ^[r] o<=(⌈(M:ℝ)*RJ^[r] o⌉₊:ℝ):=Yk _
   have Hc:(⌈(M:ℝ)*RJ^[r] o⌉₊:ℝ)<(M:ℝ)*RJ^[r] o+1 :=
    Yj (Wa (Y5 M) hm.1.le)
   have Hd:(M:ℝ)*((cfQ o r:ℝ)+(RF o r:ℝ)*RJ^[r] o)<=(R8 o r M:ℝ):=by
    unfold R8;push_cast;nlinarith [Y5 (α:=ℝ) (RF o r),Y5 (α:=ℝ) (RL o r)]
   have He:(R8 o r M:ℝ)<=(M:ℝ)*((cfQ o r:ℝ)+(RF o r:ℝ)*RJ^[r] o)+3*(cfQ o r:ℝ):=by
    unfold R8;push_cast
    have Hf:(RF o r:ℝ)<=(cfQ o r:ℝ):=by exact_mod_cast H0
    have Hg:(RL o r:ℝ)<=2*(cfQ o r:ℝ):=by exact_mod_cast hC
    nlinarith [Y5 (α:=ℝ) (RF o r)]
   have Hh:(j:ℝ)<=(R8 o r M:ℝ)+2*(cfQ o r:ℝ):=by
    have:j<=R8 o r M+2*cfQ o r:=by omega
    exact_mod_cast this
   have Hi:(R8 o r M:ℝ)<=(j:ℝ):=by exact_mod_cast H9
   rw [W6];constructor <;> nlinarith [hm.1,Y5 (α:=ℝ) (RF o r)]
theorem UY {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1)
 {n j:ℕ} (hj:j < n) (r:ℕ) :
 |RW o n j r-((Ry o r:ℝ)/2) *
  (RY (((n-1:ℕ):ℝ)*RK o r-(j:ℝ)*RK o r)-RY ((j:ℝ)*RK o r))| <= 6:=by
 have hm:=XZ hα h01 r;have H0:=XZ hα h01 (r+1);have H1:=Ur hα h01 r
 have h1:RW o n j r =
  (RY ((RN o (n-1-j) r:ℝ)*RJ^[r] o)-RY ((RN o j r:ℝ)*RJ^[r] o))/(2*RJ^[r] o) +
  (Int.fract (RJ^[r] o*(RN o (n-1-j) r:ℝ))-Int.fract (RJ^[r] o*(RN o j r:ℝ)))/2:=by
  unfold RW Rp RY RO RN;rw [Ul,Ul];simp_rw [Fo _ (RJ^[r] o)];ring
 have H2:(2*RJ^[r] o)⁻¹=(Ry o r:ℝ)/2+RJ^[r+1] o/2:=by
  rw [mul_inv,<- H1];ring
 have H3:((n-1-j:ℕ):ℝ)*RK o r =
  ((n-1:ℕ):ℝ)*RK o r-(j:ℝ)*RK o r:=by
  rw [Y6 (by omega:j<=n-1)];ring
 have H4:|RY ((RN o (n-1-j) r:ℝ)*RJ^[r] o) -
  RY (((n-1:ℕ):ℝ)*RK o r-(j:ℝ)*RK o r)| <= 5*RJ^[r] o:=by
  rw [<- H3];exact (Ru _ _).trans (V4 hα h01 (n-1-j) r)
 have H5:|RY ((RN o j r:ℝ)*RJ^[r] o)-RY ((j:ℝ)*RK o r)| <= 5*RJ^[r] o :=
  (Ru _ _).trans (V4 hα h01 j r)
 have H6:(Ry o r:ℝ)*RJ^[r] o<=1:=by
  have:((Ry o r:ℝ)+RJ^[r+1] o)*RJ^[r] o=1:=by rw [H1,WB hm.1.ne']
  nlinarith [hm.1,H0.1]
 have H7:RW o n j r-((Ry o r:ℝ)/2) *
  (RY (((n-1:ℕ):ℝ)*RK o r-(j:ℝ)*RK o r)-RY ((j:ℝ)*RK o r)) =
  ((Ry o r:ℝ)/2) *
   ((RY ((RN o (n-1-j) r:ℝ)*RJ^[r] o)-RY (((n-1:ℕ):ℝ)*RK o r-(j:ℝ)*RK o r)) -
    (RY ((RN o j r:ℝ)*RJ^[r] o)-RY ((j:ℝ)*RK o r))) +
  (RJ^[r+1] o/2) *
   (RY ((RN o (n-1-j) r:ℝ)*RJ^[r] o)-RY ((RN o j r:ℝ)*RJ^[r] o)) +
  (Int.fract (RJ^[r] o*(RN o (n-1-j) r:ℝ))-Int.fract (RJ^[r] o*(RN o j r:ℝ)))/2:=by
  rw [h1,Wy,H2];ring
 rw [H7]
 have H8:|((Ry o r:ℝ)/2) *
  ((RY ((RN o (n-1-j) r:ℝ)*RJ^[r] o)-RY (((n-1:ℕ):ℝ)*RK o r-(j:ℝ)*RK o r)) -
   (RY ((RN o j r:ℝ)*RJ^[r] o)-RY ((j:ℝ)*RK o r)))| <= 5:=by
  rw [W0,KT (by positivity)]
  calc
   ((Ry o r:ℝ)/2)*_ <= ((Ry o r:ℝ)/2)*(5*RJ^[r] o+5*RJ^[r] o) :=
    Q0 ((W7 _ _).trans (W8 H4 H5)) (by positivity)
   _ = 5*((Ry o r:ℝ)*RJ^[r] o):=by ring
   _ <= 5:=by linarith
 have H9:|(RJ^[r+1] o/2) *
  (RY ((RN o (n-1-j) r:ℝ)*RJ^[r] o)-RY ((RN o j r:ℝ)*RJ^[r] o))| <= 1/2:=by
  rw [W0,KU (by linarith [H0.1])]
  have hg:|RY ((RN o (n-1-j) r:ℝ)*RJ^[r] o)-RY ((RN o j r:ℝ)*RJ^[r] o)| <= 1:=by
   rw [W6];constructor <;> linarith [R9 ((RN o (n-1-j) r:ℝ)*RJ^[r] o),
    R9 ((RN o j r:ℝ)*RJ^[r] o)]
  calc
   (RJ^[r+1] o/2)*|RY ((RN o (n-1-j) r:ℝ)*RJ^[r] o)-RY ((RN o j r:ℝ)*RJ^[r] o)|
    <= (RJ^[r+1] o/2)*1:=Q0 hg (by linarith [H0.1])
   _ <= 1/2:=by linarith [H0.2]
 have Ha:|(Int.fract (RJ^[r] o*(RN o (n-1-j) r:ℝ)) -
  Int.fract (RJ^[r] o*(RN o j r:ℝ)))/2| <= 1/2:=by
  rw [W1,KU (by norm_num:(0:ℝ)<2)]
  have:|Int.fract (RJ^[r] o*(RN o (n-1-j) r:ℝ)) -
   Int.fract (RJ^[r] o*(RN o j r:ℝ))| <= 1:=by
   rw [W6];constructor <;> linarith [Yx (RJ^[r] o*(RN o (n-1-j) r:ℝ)),
    Yy (RJ^[r] o*(RN o (n-1-j) r:ℝ)),
    Yx (RJ^[r] o*(RN o j r:ℝ)),
    Yy (RJ^[r] o*(RN o j r:ℝ))]
  linarith
 linarith [KV
  (((Ry o r:ℝ)/2)*((RY ((RN o (n-1-j) r:ℝ)*RJ^[r] o) -
   RY (((n-1:ℕ):ℝ)*RK o r-(j:ℝ)*RK o r)) -
   (RY ((RN o j r:ℝ)*RJ^[r] o)-RY ((j:ℝ)*RK o r))) +
   (RJ^[r+1] o/2)*(RY ((RN o (n-1-j) r:ℝ)*RJ^[r] o) -
    RY ((RN o j r:ℝ)*RJ^[r] o)))
  ((Int.fract (RJ^[r] o*(RN o (n-1-j) r:ℝ)) -
   Int.fract (RJ^[r] o*(RN o j r:ℝ)))/2),
  KV
  (((Ry o r:ℝ)/2)*((RY ((RN o (n-1-j) r:ℝ)*RJ^[r] o) -
   RY (((n-1:ℕ):ℝ)*RK o r-(j:ℝ)*RK o r)) -
   (RY ((RN o j r:ℝ)*RJ^[r] o)-RY ((j:ℝ)*RK o r))))
  ((RJ^[r+1] o/2)*(RY ((RN o (n-1-j) r:ℝ)*RJ^[r] o) -
   RY ((RN o j r:ℝ)*RJ^[r] o)))]
lemma Xx {n:ℕ} (hn:1<=n) (A:ℕ->ℝ) {δ_slow lam φ o:ℝ}
 (hδ:0<=δ_slow) (hA:∀ j,|A (j+1)-A j| <= δ_slow)
 (hθ0:0 < o) (hθ1:o<=1/4) :
 |(n:ℝ)⁻¹*(∑ j∈range n,cos (A j+lam*(RY (φ-(j:ℝ)*o)-RY ((j:ℝ)*o)))) -
  Ψ lam φ*((n:ℝ)⁻¹*∑ j∈range n,cos (A j))| <=
  2*δ_slow/o+(3*|lam| + 4)*o+2/((n:ℝ)*o):=by
 have H0:(0:ℝ)<(n:ℝ):=by exact_mod_cast hn
 let P:ℕ:=⌊o⁻¹⌋₊
 have H1:4<=P:=Yc (by rw [le_inv_comm₀ (by norm_num) hθ0];linarith)
 have H2:(0:ℝ)<(P:ℝ):=by exact_mod_cast (show 0 < P by omega)
 have H3:(P:ℝ)<=o⁻¹:=Ya (Wn.mpr hθ0.le)
 have H4:o⁻¹-1<(P:ℝ):=by linarith [Yb o⁻¹]
 have hPθ_le:(P:ℝ)*o<=1:=by
  have:=Q1 H3 hθ0.le
  rwa [WB hθ0.ne'] at this
 have hPθ_gt:1-o<(P:ℝ)*o:=by
  have:=FG H4 hθ0
  rw [sub_mul,WB hθ0.ne',Fi] at this;exact this
 have H5 (j₀ m:ℕ):|A (j₀+m)-A j₀| <= (m:ℝ)*δ_slow:=by
  induction m with
  | zero=>simp
  | succ m ih =>
   rw [show j₀+(m+1)=(j₀+m)+1 by omega]
   calc
    |A ((j₀+m)+1)-A j₀|
     = |(A ((j₀+m)+1)-A (j₀+m))+(A (j₀+m)-A j₀)| := by ring_nf
    _ <= |A ((j₀+m)+1)-A (j₀+m)| + |A (j₀+m)-A j₀| := KV _ _
    _ <= δ_slow+(m:ℝ)*δ_slow:=W8 (hA (j₀+m)) ih
    _ = ((m+1:ℕ):ℝ)*δ_slow:=by push_cast;ring
 have H6 (j₀:ℕ) :
  |(∑ m∈range P,cos (A (j₀+m)+lam*(RY (φ-((j₀+m:ℕ):ℝ)*o)-RY (((j₀+m:ℕ):ℝ)*o)))) -
   Ψ lam φ*(∑ m∈range P,cos (A (j₀+m)))| <=
   (P:ℝ)*(2*δ_slow/o+(3*|lam| + 4)*o):=by
  let F (u:ℝ):ℝ:=cos (A j₀+lam*(RY (φ-((j₀:ℝ)*o+u))-RY ((j₀:ℝ)*o+u)))
  have H7:∀ u,F (u+1)=F u:=fun u=>by
   dsimp only [F]
   rw [show φ-((j₀:ℝ)*o+(u+1))=(φ-((j₀:ℝ)*o+u))+((-1:ℤ):ℝ) by push_cast;ring,
    show (j₀:ℝ)*o+(u+1)=((j₀:ℝ)*o+u)+1 by ring,JW,R5]
  have H8:Continuous F:=YL.comp (K3.mul
   ((Jn.comp (K3.sub (K3.add K4))).sub
    (Jn.comp (K3.add K4))) |> Continuous.add K3)
  have H9 (u v:ℝ):|F u-F v| <= 2*|lam| * |u-v| := by
   refine (Ud _ _).trans ?_
   rw [show (A j₀+lam*(RY (φ-((j₀:ℝ)*o+u))-RY ((j₀:ℝ)*o+u))) -
    (A j₀+lam*(RY (φ-((j₀:ℝ)*o+v))-RY ((j₀:ℝ)*o+v))) =
    lam*((RY (φ-((j₀:ℝ)*o+u))-RY (φ-((j₀:ℝ)*o+v))) -
     (RY ((j₀:ℝ)*o+u)-RY ((j₀:ℝ)*o+v))) by ring,W0]
   have h1:|RY (φ-((j₀:ℝ)*o+u))-RY (φ-((j₀:ℝ)*o+v))| <= |u-v| := by
    refine (Ru _ _).trans_eq ?_;rw [show φ-((j₀:ℝ)*o+u)-(φ-((j₀:ℝ)*o+v))=-(u-v) by ring,W3]
   have h2:|RY ((j₀:ℝ)*o+u)-RY ((j₀:ℝ)*o+v)| <= |u-v| := by
    refine (Ru _ _).trans_eq ?_;congr 1;ring
   calc
    |lam| * _ <= |lam| * (|u-v| + |u-v|):=Q0 ((W7 _ _).trans (W8 h1 h2)) (KZ _)
    _ = 2*|lam| * |u-v| := by ring
  have Ha:∫ u in Ioo (0:ℝ) 1,F u=cos (A j₀)*Ψ lam φ:=by
   have h0:IntegrableOn (fun v=>cos (A j₀+lam*(RY (φ-v)-RY v))) (Ioo (0:ℝ) 1) volume :=
    (YL.comp (K3.add (K3.mul
     ((Jn.comp (K3.sub K4)).sub Jn)))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
   have Hb:∀ v,cos (A j₀+lam*(RY (φ-(v+1))-RY (v+1))) =
    cos (A j₀+lam*(RY (φ-v)-RY v)):=fun v=>by
    rw [show φ-(v+1)=(φ-v)+((-1:ℤ):ℝ) by push_cast;ring,JW,R5]
   have Hc:=Xe Hb h0 ((j₀:ℝ)*o)
   have Hd:F=fun u=>cos (A j₀+lam*(RY (φ-(u+(j₀:ℝ)*o))-RY (u+(j₀:ℝ)*o))):=by
    ext u;dsimp only [F];simp [Fq]
   rw [Hd,Hc,Uc]
  have He:|o*(∑ m∈range P,F ((m:ℝ)*o))-∫ u in Ioo (0:ℝ) 1,F u| <=
   (2*|lam| + 1)*o:=by
   have Hf:∫ u in Ioo (0:ℝ) ((P:ℝ)*o),F u =
    ∑ m∈range P,∫ u in Ioo ((m:ℝ)*o) (((m:ℝ)+1)*o),F u:=by
    have Hg:∀ k:ℕ,∫ u in Ioo (0:ℝ) ((k:ℝ)*o),F u =
     ∑ m∈range k,∫ u in Ioo ((m:ℝ)*o) (((m:ℝ)+1)*o),F u:=by
     intro k;induction k with
     | zero=>simp
     | succ k ih =>
      rw [QB,<- ih,<- Q5,
       <- Q5,<- Q5,
       show ((k+1:ℕ):ℝ)*o=((k:ℝ)+1)*o by push_cast;ring,
       <- ZD (by positivity:(0:ℝ)<=(k:ℝ)*o) (by nlinarith:(k:ℝ)*o<=((k:ℝ)+1)*o),
       Kb (ZE Fk) ZW
        ((H8.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_set_ae Kt.symm)
        ((H8.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_set_ae Kt.symm)]
    exact Hg P
   have Hh:|(∫ u in Ioo (0:ℝ) 1,F u)-∫ u in Ioo (0:ℝ) ((P:ℝ)*o),F u| <= o:=by
    have Hi:∫ u in Ioo (0:ℝ) 1,F u =
     (∫ u in Ioo (0:ℝ) ((P:ℝ)*o),F u)+(∫ u in Ioo ((P:ℝ)*o) 1,F u):=by
     rw [<- Q5,<- Q5,
      <- Q5,
      <- ZD (by positivity) hPθ_le,
      Kb (ZE Fk) ZW
       ((H8.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_set_ae Kt.symm)
       ((H8.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_set_ae Kt.symm)]
    rw [Hi,add_sub_cancel_left]
    calc
     |∫ u in Ioo ((P:ℝ)*o) 1,F u|
      <= ∫ u in Ioo ((P:ℝ)*o) 1,|F u| := Q4
     _ <= ∫ _u in Ioo ((P:ℝ)*o) 1,(1:ℝ) :=
      K6 (H8.integrableOn_Icc.mono_set Ioo_subset_Icc_self).abs
       (Kh vIoo)
       ZU (fun _ _=>YJ _)
     _ = 1-(P:ℝ)*o:=by
      rw [K5,Wv];change (volume (Ioo ((P:ℝ)*o) 1)).toReal*1=_;rw [YG,Zt (by linarith),Fj]
     _ <= o:=by linarith
   have Hj:|o*(∑ m∈range P,F ((m:ℝ)*o))-∫ u in Ioo (0:ℝ) ((P:ℝ)*o),F u| <=
    2*|lam| * o:=by
    rw [Hf,Qw,<- Qh]
    calc
     _ <= ∑ m∈range P,|o*F ((m:ℝ)*o)-∫ u in Ioo ((m:ℝ)*o) (((m:ℝ)+1)*o),F u| :=
      Q9 _ _
     _ <= ∑ _m∈range P,(2*|lam| * o^2):=by
      apply Qa;intro m _
      have Hk:o*F ((m:ℝ)*o)=∫ _u in Ioo ((m:ℝ)*o) (((m:ℝ)+1)*o),F ((m:ℝ)*o):=by
       rw [K5,Wv];change o*_ = (volume (Ioo ((m:ℝ)*o) (((m:ℝ)+1)*o))).toReal*_;rw [YG,show ((m:ℝ)+1)*o-(m:ℝ)*o=o by ring,Zt hθ0.le]
      have Hl:IntegrableOn (fun _ : ℝ=>F ((m:ℝ)*o)) (Ioo ((m:ℝ)*o) (((m:ℝ)+1)*o)) volume :=
       Kh vIoo
      rw [Hk,<- Kn Hl (H8.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
      calc
       _ <= ∫ u in Ioo ((m:ℝ)*o) (((m:ℝ)+1)*o),|F ((m:ℝ)*o)-F u| := Q4
       _ <= ∫ _u in Ioo ((m:ℝ)*o) (((m:ℝ)+1)*o),(2*|lam| * o):=by
        apply K6
         (Hl.sub (H8.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).abs
         (Kh vIoo) ZU
        intro u hu
        have Hm:|(m:ℝ)*o-u| <= o:=by rw [W6];constructor <;> linarith [hu.1,hu.2]
        exact (H9 _ _).trans (Q0 Hm (by positivity))
       _ = 2*|lam| * o^2:=by
        rw [K5,Wv];change (volume (Ioo ((m:ℝ)*o) (((m:ℝ)+1)*o))).toReal*_ = _;rw [YG,show ((m:ℝ)+1)*o-(m:ℝ)*o=o by ring,Zt hθ0.le];ring
     _ = (P:ℝ)*o*(2*|lam| * o):=by rw [Qb,Qc,Ww];ring
     _ <= 1*(2*|lam| * o):=Q1 hPθ_le (by positivity)
     _ = 2*|lam| * o:=Fi _
   calc
    |o*(∑ m∈range P,F ((m:ℝ)*o))-∫ u in Ioo (0:ℝ) 1,F u|
     = |(o*(∑ m∈range P,F ((m:ℝ)*o))-∫ u in Ioo (0:ℝ) ((P:ℝ)*o),F u) -
      ((∫ u in Ioo (0:ℝ) 1,F u)-∫ u in Ioo (0:ℝ) ((P:ℝ)*o),F u)| := by ring_nf
    _ <= _ := (W7 _ _).trans (W8 Hj Hh)
    _ = (2*|lam| + 1)*o:=by ring
  have Hn:|(∑ m∈range P,F ((m:ℝ)*o))-(P:ℝ)*(cos (A j₀)*Ψ lam φ)| <=
   (P:ℝ)*((3*|lam| + 4)*o):=by
   have Ho:(∑ m∈range P,F ((m:ℝ)*o))-(P:ℝ)*(cos (A j₀)*Ψ lam φ) =
    o⁻¹*(o*(∑ m∈range P,F ((m:ℝ)*o))-∫ u in Ioo (0:ℝ) 1,F u) +
    (o⁻¹-(P:ℝ))*(cos (A j₀)*Ψ lam φ):=by
    rw [Ha];field_simp [hθ0.ne'];ring
   rw [Ho]
   have h1:|o⁻¹*(o*(∑ m∈range P,F ((m:ℝ)*o))-∫ u in Ioo (0:ℝ) 1,F u)| <=
    2*|lam| + 1:=by
    rw [W0,KU (Wo.mpr hθ0)]
    calc
     o⁻¹*_ <= o⁻¹*((2*|lam| + 1)*o):=Q0 He (Wn.mpr hθ0.le)
     _ = 2*|lam| + 1:=by field_simp [hθ0.ne']
   have h2:|(o⁻¹-(P:ℝ))*(cos (A j₀)*Ψ lam φ)| <= 1:=by
    rw [W0,W0,KT (by linarith)];have Hp:|cos (A j₀)| <= 1:=YJ _;have Hq:|Ψ lam φ| <= 1:=JV lam φ
    have h3:|cos (A j₀)| * |Ψ lam φ| <= 1:=by nlinarith [KZ (cos (A j₀)),KZ (Ψ lam φ)]
    nlinarith [H4]
   have Hr:(2*|lam| + 1)+1<=(P:ℝ)*((3*|lam| + 4)*o):=by
    have hPθ_34:3/4<=(P:ℝ)*o:=by linarith
    have Hs:(P:ℝ)*((3*|lam| + 4)*o)=((P:ℝ)*o)*(3*|lam| + 4):=by ring
    rw [Hs];nlinarith [KZ lam]
   exact ((KV _ _).trans (W8 h1 h2)).trans Hr
  have Ht:|(∑ m∈range P,cos (A (j₀+m)+lam*(RY (φ-((j₀+m:ℕ):ℝ)*o)-RY (((j₀+m:ℕ):ℝ)*o)))) -
   ∑ m∈range P,F ((m:ℝ)*o)| <= (P:ℝ)*(δ_slow/o):=by
   rw [<- Qh]
   calc
    _ <= ∑ m∈range P,|cos (A (j₀+m)+lam*(RY (φ-((j₀+m:ℕ):ℝ)*o)-RY (((j₀+m:ℕ):ℝ)*o)))-F ((m:ℝ)*o)| :=
     Q9 _ _
    _ <= ∑ _m∈range P,(δ_slow/o):=by
     apply Qa;intro m hm
     have Hu:(m:ℝ)<=(P:ℝ):=by exact_mod_cast (QT.mp hm).le
     have Hv:F ((m:ℝ)*o)=cos (A j₀+lam*(RY (φ-((j₀+m:ℕ):ℝ)*o)-RY (((j₀+m:ℕ):ℝ)*o))):=by
      dsimp only [F];push_cast;ring_nf
     rw [Hv]
     refine (Ud _ _).trans ?_
     rw [add_sub_add_right_eq_sub]
     exact (H5 j₀ m).trans (by calc (m:ℝ)*δ_slow<=(P:ℝ)*δ_slow:=Q1 Hu hδ
      _ <= o⁻¹*δ_slow:=Q1 H3 hδ
      _ = δ_slow/o:=by rw [div_eq_inv_mul])
    _ = (P:ℝ)*(δ_slow/o):=by rw [Qb,Qc,Ww]
  have Hw:|Ψ lam φ*(∑ m∈range P,cos (A (j₀+m))) -
   (P:ℝ)*(cos (A j₀)*Ψ lam φ)| <= (P:ℝ)*(δ_slow/o):=by
   rw [show Ψ lam φ*(∑ m∈range P,cos (A (j₀+m)))-(P:ℝ)*(cos (A j₀)*Ψ lam φ) =
    Ψ lam φ*(∑ m∈range P,(cos (A (j₀+m))-cos (A j₀))) by
    rw [Qh,Qb,Qc,Ww];ring,W0]
   have h1:|∑ m∈range P,(cos (A (j₀+m))-cos (A j₀))| <= (P:ℝ)*(δ_slow/o):=by
    calc
     _ <= ∑ m∈range P,|cos (A (j₀+m))-cos (A j₀)| := Q9 _ _
     _ <= ∑ _m∈range P,(δ_slow/o):=by
      apply Qa;intro m hm
      have Hu:(m:ℝ)<=(P:ℝ):=by exact_mod_cast (QT.mp hm).le
      exact (Ud _ _).trans ((H5 j₀ m).trans
       (by
        calc
         (m:ℝ)*δ_slow<=(P:ℝ)*δ_slow:=Q1 Hu hδ
         _ <= o⁻¹*δ_slow:=Q1 H3 hδ
         _ = δ_slow/o:=by rw [div_eq_inv_mul]))
     _ = (P:ℝ)*(δ_slow/o):=by rw [Qb,Qc,Ww]
   exact (W9 (JV lam φ) h1 (KZ _) Wt).trans_eq (Fi _)
  have Hx:=KW
   (∑ m∈range P,cos (A (j₀+m)+lam*(RY (φ-((j₀+m:ℕ):ℝ)*o)-RY (((j₀+m:ℕ):ℝ)*o))))
   ((P:ℝ)*(cos (A j₀)*Ψ lam φ))
   (Ψ lam φ*(∑ m∈range P,cos (A (j₀+m))))
  have Hy:=KW
   (∑ m∈range P,cos (A (j₀+m)+lam*(RY (φ-((j₀+m:ℕ):ℝ)*o)-RY (((j₀+m:ℕ):ℝ)*o))))
   (∑ m∈range P,F ((m:ℝ)*o))
   ((P:ℝ)*(cos (A j₀)*Ψ lam φ))
  rw [KX ((P:ℝ)*(cos (A j₀)*Ψ lam φ))] at Hx
  have Hz:(P:ℝ)*(δ_slow/o)+(P:ℝ)*((3*|lam| + 4)*o)+(P:ℝ)*(δ_slow/o) =
   (P:ℝ)*(2*δ_slow/o+(3*|lam| + 4)*o):=by ring
  linarith
 let q:=n/P
 let r:=n % P
 have HA:n=q*P+r:=(Nat.div_add_mod' n P).symm;have HB:r < P:=Yr n (by omega)
 have HC (k:ℕ) :
  |(∑ j∈range (k*P),cos (A j+lam*(RY (φ-(j:ℝ)*o)-RY ((j:ℝ)*o)))) -
   Ψ lam φ*(∑ j∈range (k*P),cos (A j))| <=
   ((k*P:ℕ):ℝ)*(2*δ_slow/o+(3*|lam| + 4)*o):=by
  induction k with
  | zero=>simp
  | succ k ih =>
   rw [Nat.succ_mul,QC,QC,FN]
   have Ho:(∑ j∈range (k*P),cos (A j+lam*(RY (φ-(j:ℝ)*o)-RY ((j:ℝ)*o)))) +
    (∑ m∈range P,cos (A (k*P+m)+lam*(RY (φ-((k*P+m:ℕ):ℝ)*o)-RY (((k*P+m:ℕ):ℝ)*o)))) -
    (Ψ lam φ*(∑ j∈range (k*P),cos (A j))+Ψ lam φ*(∑ m∈range P,cos (A (k*P+m)))) =
    ((∑ j∈range (k*P),cos (A j+lam*(RY (φ-(j:ℝ)*o)-RY ((j:ℝ)*o)))) -
     Ψ lam φ*(∑ j∈range (k*P),cos (A j))) +
    ((∑ m∈range P,cos (A (k*P+m)+lam*(RY (φ-((k*P+m:ℕ):ℝ)*o)-RY (((k*P+m:ℕ):ℝ)*o)))) -
     Ψ lam φ*(∑ m∈range P,cos (A (k*P+m)))):=by ring
   rw [Ho]
   refine ((KV _ _).trans (W8 ih (H6 (k*P)))).trans_eq ?_
   push_cast;ring
 have HD:|(∑ m∈range r,cos (A (q*P+m)+lam*(RY (φ-((q*P+m:ℕ):ℝ)*o)-RY (((q*P+m:ℕ):ℝ)*o)))) -
  Ψ lam φ*(∑ m∈range r,cos (A (q*P+m)))| <= 2*o⁻¹:=by
  have HE:(r:ℝ)<=o⁻¹:=Fn (by exact_mod_cast HB.le) H3
  have h1:|∑ m∈range r,cos (A (q*P+m)+lam*(RY (φ-((q*P+m:ℕ):ℝ)*o)-RY (((q*P+m:ℕ):ℝ)*o)))| <= (r:ℝ) :=
   (Q9 _ _).trans ((Qa fun _ _=>YJ _).trans_eq (by simp))
  have h2:|Ψ lam φ*∑ m∈range r,cos (A (q*P+m))| <= (r:ℝ):=by
   rw [W0]
   have HF:|∑ m∈range r,cos (A (q*P+m))| <= (r:ℝ) :=
    (Q9 _ _).trans ((Qa fun _ _=>YJ _).trans_eq (by simp))
   exact (W9 (JV lam φ) HF (KZ _) Wt).trans_eq (Fi _)
  exact ((W7 _ _).trans (W8 h1 h2)).trans (by linarith)
 have Hr:|(∑ j∈range n,cos (A j+lam*(RY (φ-(j:ℝ)*o)-RY ((j:ℝ)*o)))) -
  Ψ lam φ*(∑ j∈range n,cos (A j))| <=
  (n:ℝ)*(2*δ_slow/o+(3*|lam| + 4)*o)+2*o⁻¹:=by
  conv_lhs=>rw [HA]
  rw [QC,QC,FN]
  have Ho:(∑ j∈range (q*P),cos (A j+lam*(RY (φ-(j:ℝ)*o)-RY ((j:ℝ)*o)))) +
   (∑ m∈range r,cos (A (q*P+m)+lam*(RY (φ-((q*P+m:ℕ):ℝ)*o)-RY (((q*P+m:ℕ):ℝ)*o)))) -
   (Ψ lam φ*(∑ j∈range (q*P),cos (A j))+Ψ lam φ*(∑ m∈range r,cos (A (q*P+m)))) =
   ((∑ j∈range (q*P),cos (A j+lam*(RY (φ-(j:ℝ)*o)-RY ((j:ℝ)*o)))) -
    Ψ lam φ*(∑ j∈range (q*P),cos (A j))) +
   ((∑ m∈range r,cos (A (q*P+m)+lam*(RY (φ-((q*P+m:ℕ):ℝ)*o)-RY (((q*P+m:ℕ):ℝ)*o)))) -
    Ψ lam φ*(∑ m∈range r,cos (A (q*P+m)))):=by ring
  rw [Ho]
  have HG:((q*P:ℕ):ℝ)<=(n:ℝ):=by exact_mod_cast (by omega:q*P<=n)
  calc
   _ <= ((q*P:ℕ):ℝ)*(2*δ_slow/o+(3*|lam| + 4)*o)+2*o⁻¹ :=
    (KV _ _).trans (W8 (HC q) HD)
   _ <= (n:ℝ)*(2*δ_slow/o+(3*|lam| + 4)*o)+2*o⁻¹ :=
    W8 (Q1 HG (by positivity)) Fk
 rw [show (n:ℝ)⁻¹*(∑ j∈range n,cos (A j+lam*(RY (φ-(j:ℝ)*o)-RY ((j:ℝ)*o)))) -
  Ψ lam φ*((n:ℝ)⁻¹*∑ j∈range n,cos (A j)) =
  (n:ℝ)⁻¹*((∑ j∈range n,cos (A j+lam*(RY (φ-(j:ℝ)*o)-RY ((j:ℝ)*o)))) -
   Ψ lam φ*(∑ j∈range n,cos (A j))) by ring,
  W0,KU (Wo.mpr H0)]
 calc
  _ <= (n:ℝ)⁻¹*((n:ℝ)*(2*δ_slow/o+(3*|lam| + 4)*o)+2*o⁻¹) :=
   Q0 Hr (Wn.mpr H0.le)
  _ = 2*δ_slow/o+(3*|lam| + 4)*o+2/((n:ℝ)*o):=by field_simp [H0.ne',hθ0.ne']
theorem UT {n:ℕ} (hn:1<=n) (L:List ℕ)
 (lam φ o:ℕ->ℝ) {B_lam θ_max θ_min ρ:ℝ}
 (hB:0<=B_lam) (hlam:∀ r∈L,|lam r| <= B_lam)
 (hθ_pos:∀ r∈L,0 < o r) (hθ_hi:∀ r∈L,o r<=θ_max)
 (hθ_lo:∀ r∈L,θ_min<=o r) (hθ_le:θ_max<=1/4) (hθ_min0:0 < θ_min)
 (hρ0:0<=ρ) (hρ1:ρ<=1)
 (hsep:L.IsChain (fun r s=>o s<=ρ*o r)) :
 |(n:ℝ)⁻¹*(∑ j∈range n,
  cos ((L.map (fun r=>lam r*(RY (φ r-(j:ℝ)*o r)-RY ((j:ℝ)*o r)))).sum)) -
  (L.map (fun r=>Ψ (lam r) (φ r))).prod| <=
  (L.length:ℝ)*(4*(L.length:ℝ)*B_lam*ρ+(3*B_lam+4)*θ_max+2/((n:ℝ)*θ_min)):=by
 have H0:(0:ℝ)<(n:ℝ):=by exact_mod_cast hn
 induction L with
 | nil =>
  simp only [F2,List.sum_nil,Real.cos_zero,Qb,Qc,Ww,
   Fj,WB H0.ne',List.prod_nil,FU,W5,List.length_nil,Y8,Fv,le_refl]
 | cons r L' ih =>
  have hθr_pos:0 < o r:=hθ_pos r (by simp);have hθr_hi:o r<=θ_max:=hθ_hi r (by simp);have hθr_lo:θ_min<=o r:=hθ_lo r (by simp);have H1:|lam r| <= B_lam:=hlam r (by simp)
  have H2:L'.IsChain (fun a b=>o b<=ρ*o a):=by
   cases L' with
   | nil=>exact List.IsChain.nil
   | cons s t=>exact (WJ.mp hsep).2
  have htail_θ:∀ s∈L',o s<=ρ*o r:=by
   have H3:∀ (a:ℕ) (t:List ℕ),(a :: t).IsChain (fun u v=>o v<=ρ*o u) ->
    (∀ u∈a :: t,0 < o u)->∀ s∈t,o s<=ρ*o a:=by
    intro a t;induction t generalizing a with
    | nil=>intro _ _ s hs;simp at hs
    | cons b t' iht =>
     intro hch hpos s hs;have h1:=(WJ.mp hch).1;have h2:=(WJ.mp hch).2;rcases F4.mp hs with rfl | ht'
     . exact h1
     . have H4:=iht b h2 (fun u hu=>hpos u (by simp [hu])) s ht'
       calc
        o s<=ρ*o b:=H4
        _ <= ρ*(ρ*o a):=Q0 h1 hρ0
        _ <= 1*(ρ*o a):=Q1 hρ1 (Wa hρ0 (hpos a (by simp)).le)
        _ = ρ*o a:=Fi _
   exact H3 r L' hsep hθ_pos
  let A (j:ℕ):ℝ:=(L'.map (fun s=>lam s*(RY (φ s-(j:ℝ)*o s)-RY ((j:ℝ)*o s)))).sum
  have H5 (j:ℕ):|A (j+1)-A j| <= 2*(L'.length:ℝ)*B_lam*ρ*o r:=by
   have H3:∀ (t:List ℕ),(∀ s∈t,|lam s| <= B_lam)->(∀ s∈t,0 < o s)->(∀ s∈t,o s<=ρ*o r) ->
    |(t.map (fun s=>lam s*(RY (φ s-((j+1:ℕ):ℝ)*o s)-RY (((j+1:ℕ):ℝ)*o s)))).sum -
     (t.map (fun s=>lam s*(RY (φ s-(j:ℝ)*o s)-RY ((j:ℝ)*o s)))).sum| <=
    2*(t.length:ℝ)*B_lam*ρ*o r:=by
    intro t;induction t with
    | nil=>intro _ _ _;simp
    | cons s t' iht =>
     intro hl hpos ht;simp only [F1,F9,WY]
     have H6:|lam s*(RY (φ s-((j+1:ℕ):ℝ)*o s)-RY (((j+1:ℕ):ℝ)*o s)) -
      lam s*(RY (φ s-(j:ℝ)*o s)-RY ((j:ℝ)*o s))| <= 2*B_lam*ρ*o r:=by
      rw [<- FJ,W0];have hθs0:0 < o s:=hpos s (by simp)
      have h1:|RY (φ s-((j+1:ℕ):ℝ)*o s)-RY (φ s-(j:ℝ)*o s)| <= o s:=by
       refine (Ru _ _).trans_eq ?_
       rw [show φ s-((j+1:ℕ):ℝ)*o s-(φ s-(j:ℝ)*o s)=-o s by push_cast;ring,
        W3,KU hθs0]
      have h2:|RY (((j+1:ℕ):ℝ)*o s)-RY ((j:ℝ)*o s)| <= o s:=by
       refine (Ru _ _).trans_eq ?_
       rw [show ((j+1:ℕ):ℝ)*o s-(j:ℝ)*o s=o s by push_cast;ring,KU hθs0]
      have h3:|(RY (φ s-((j+1:ℕ):ℝ)*o s)-RY (((j+1:ℕ):ℝ)*o s)) -
       (RY (φ s-(j:ℝ)*o s)-RY ((j:ℝ)*o s))| <= 2*o s:=by
       rw [show (RY (φ s-((j+1:ℕ):ℝ)*o s)-RY (((j+1:ℕ):ℝ)*o s)) -
        (RY (φ s-(j:ℝ)*o s)-RY ((j:ℝ)*o s)) =
        (RY (φ s-((j+1:ℕ):ℝ)*o s)-RY (φ s-(j:ℝ)*o s)) -
        (RY (((j+1:ℕ):ℝ)*o s)-RY ((j:ℝ)*o s)) by ring]
       linarith [W7 (RY (φ s-((j+1:ℕ):ℝ)*o s)-RY (φ s-(j:ℝ)*o s))
        (RY (((j+1:ℕ):ℝ)*o s)-RY ((j:ℝ)*o s))]
      calc
       |lam s| * _ <= B_lam*(2*o s):=W9 (hl s (by simp)) h3 (KZ _) hB
       _ <= B_lam*(2*(ρ*o r)):=Q0 (by linarith [ht s (by simp)]) hB
       _ = 2*B_lam*ρ*o r:=by ring
     have H7:=iht (fun u hu=>hl u (by simp [hu])) (fun u hu=>hpos u (by simp [hu])) (fun u hu=>ht u (by simp [hu]))
     rw [show (lam s*(RY (φ s-((j+1:ℕ):ℝ)*o s)-RY (((j+1:ℕ):ℝ)*o s)) +
      (t'.map (fun s=>lam s*(RY (φ s-((j+1:ℕ):ℝ)*o s)-RY (((j+1:ℕ):ℝ)*o s)))).sum) -
      (lam s*(RY (φ s-(j:ℝ)*o s)-RY ((j:ℝ)*o s)) +
       (t'.map (fun s=>lam s*(RY (φ s-(j:ℝ)*o s)-RY ((j:ℝ)*o s)))).sum) =
      (lam s*(RY (φ s-((j+1:ℕ):ℝ)*o s)-RY (((j+1:ℕ):ℝ)*o s)) -
       lam s*(RY (φ s-(j:ℝ)*o s)-RY ((j:ℝ)*o s))) +
      ((t'.map (fun s=>lam s*(RY (φ s-((j+1:ℕ):ℝ)*o s)-RY (((j+1:ℕ):ℝ)*o s)))).sum -
       (t'.map (fun s=>lam s*(RY (φ s-(j:ℝ)*o s)-RY ((j:ℝ)*o s)))).sum) by ring]
     refine ((KV _ _).trans (W8 H6 H7)).trans_eq ?_
     push_cast;ring
   exact H3 L' (fun s hs=>hlam s (by simp [hs])) (fun s hs=>hθ_pos s (by simp [hs])) htail_θ
  have H8:=Xx hn A (δ_slow:=2*(L'.length:ℝ)*B_lam*ρ*o r)
   (lam:=lam r) (φ:=φ r) (by positivity) H5 hθr_pos (hθr_hi.trans hθ_le)
  have H9:2*(2*(L'.length:ℝ)*B_lam*ρ*o r)/o r+(3*|lam r| + 4)*o r+2/((n:ℝ)*o r) <=
   4*((r :: L').length:ℝ)*B_lam*ρ+(3*B_lam+4)*θ_max+2/((n:ℝ)*θ_min):=by
   have h1:2*(2*(L'.length:ℝ)*B_lam*ρ*o r)/o r=4*(L'.length:ℝ)*B_lam*ρ:=by
    field_simp [hθr_pos.ne'];ring
   have Ha:(L'.length:ℝ)<=((r :: L').length:ℝ):=by simp
   have Hb:4*(L'.length:ℝ)*B_lam*ρ<=4*((r :: L').length:ℝ)*B_lam*ρ:=by
    have:0<=B_lam*ρ:=Wa hB hρ0
    nlinarith
   have h2:(3*|lam r| + 4)*o r<=(3*B_lam+4)*θ_max :=
    W9 (by linarith) hθr_hi hθr_pos.le (by linarith)
   have h3:2/((n:ℝ)*o r)<=2/((n:ℝ)*θ_min) :=
    Q3 (by norm_num) (FC H0 hθ_min0) (Q0 hθr_lo H0.le)
   linarith
  have Hc:=ih (fun s hs=>hlam s (by simp [hs])) (fun s hs=>hθ_pos s (by simp [hs]))
   (fun s hs=>hθ_hi s (by simp [hs])) (fun s hs=>hθ_lo s (by simp [hs])) H2
  have Hd:(L'.length:ℝ)*(4*(L'.length:ℝ)*B_lam*ρ+(3*B_lam+4)*θ_max+2/((n:ℝ)*θ_min)) <=
   (L'.length:ℝ)*(4*((r :: L').length:ℝ)*B_lam*ρ+(3*B_lam+4)*θ_max+2/((n:ℝ)*θ_min)):=by
   apply Q0 _ (Y5 _)
   have:(L'.length:ℝ)<=((r :: L').length:ℝ):=by simp
   have:0<=B_lam*ρ:=Wa hB hρ0
   nlinarith
  have He (j:ℕ) :
   cos (((r :: L').map (fun s=>lam s*(RY (φ s-(j:ℝ)*o s)-RY ((j:ℝ)*o s)))).sum) =
   cos (A j+lam r*(RY (φ r-(j:ℝ)*o r)-RY ((j:ℝ)*o r))):=by
   simp only [A,F1,F9,Fq]
  simp_rw [He,F1,F7]
  have Hf:(n:ℝ)⁻¹*(∑ j∈range n,cos (A j+lam r*(RY (φ r-(j:ℝ)*o r)-RY ((j:ℝ)*o r)))) -
   Ψ (lam r) (φ r)*(L'.map (fun s=>Ψ (lam s) (φ s))).prod =
   ((n:ℝ)⁻¹*(∑ j∈range n,cos (A j+lam r*(RY (φ r-(j:ℝ)*o r)-RY ((j:ℝ)*o r)))) -
    Ψ (lam r) (φ r)*((n:ℝ)⁻¹*∑ j∈range n,cos (A j))) +
   Ψ (lam r) (φ r)*(((n:ℝ)⁻¹*∑ j∈range n,cos (A j)) -
    (L'.map (fun s=>Ψ (lam s) (φ s))).prod):=by ring
  rw [Hf]
  have Hg:|Ψ (lam r) (φ r)*(((n:ℝ)⁻¹*∑ j∈range n,cos (A j)) -
   (L'.map (fun s=>Ψ (lam s) (φ s))).prod)| <=
   (L'.length:ℝ)*(4*((r :: L').length:ℝ)*B_lam*ρ+(3*B_lam+4)*θ_max+2/((n:ℝ)*θ_min)):=by
   rw [W0];exact (W9 (JV _ _) (Hc.trans Hd) (KZ _) Wt).trans_eq (Fi _)
  refine ((KV _ _).trans (W8 (H8.trans H9) Hg)).trans_eq ?_
  simp only [WY];push_cast;ring
def RB (w:List ℕ) (r:ℕ) (u:ℝ):ℝ :=
 (((RE (w.drop (r+1))).c:ℝ)*u+((RE (w.drop (r+1))).d:ℝ)) /
  (((RE w).c:ℝ)*u+((RE w).d:ℝ))
lemma UW {w:List ℕ} (hw:Ri w) {r:ℕ} (hr:r+1<=w.length)
 {y:ℝ} (hy:y∈Ioo (0:ℝ) 1) :
 RK ((RE w).mobius y) r=RB w r y:=by
 let x:=(RE w).mobius y
 have H0:=V7 hw hy;have H1:w=w.take (r+1) ++ w.drop (r+1):=(WT (r+1) w).symm;have H2:Ri (w.take (r+1)):=fun a ha=>hw a (WF ha);have H3:Ri (w.drop (r+1)):=fun a ha=>hw a (WG ha)
 have H4:Rt x (r+1)=w.take (r+1):=by
  have h1:Rt x (r+1)=(Rt x w.length).take (r+1):=by
   apply WO
   . simp [Jc,hr]
   . intro i hi1 hi2;simp [Rt]
  rw [h1,H0.2]
 have H5:Rt x r=w.take r:=by
  have h1:Rt x r=(Rt x w.length).take r:=by
   apply WO
   . simp [Jc,show r<=w.length by omega]
   . intro i hi1 hi2;simp [Rt]
  rw [h1,H0.2]
 have H6:RJ^[r+1] x=(RE (w.drop (r+1))).mobius y:=by
  have hM:RE w=(RE (w.take (r+1))).mul (RE (w.drop (r+1))):=by
   conv_lhs=>rw [H1,Jt]
  have H7:((RE (w.drop (r+1))).c:ℝ)*y+((RE (w.drop (r+1))).d:ℝ)≠0:=by
   have hq:=UX H3
   have:(1:ℝ)<=((RE (w.drop (r+1))).d:ℝ):=by exact_mod_cast hq
   have:=hy.1;positivity
  have H8:x=(RE (w.take (r+1))).mobius ((RE (w.drop (r+1))).mobius y):=by
   dsimp only [x];rw [hM,Mat2N.mobius_mul _ _ _ H7]
  have H9:(RE (w.drop (r+1))).mobius y∈Ioo (0:ℝ) 1:=by
   cases hdrop:w.drop (r+1) with
   | nil=>simp [RE,Mat2N.one,Mat2N.mobius,hy]
   | cons a t =>
    have Ha:Ri (a :: t):=hdrop ▸ H3;exact Xq Ha hy
  have Hb:=(V7 H2 H9).1;have Hc:(w.take (r+1)).length=r+1:=WE hr;rw [Hc] at Hb;rw [H8,Hb]
 have Hd:cfQ x (r+1)=(RE (w.take (r+1))).d:=by unfold cfQ;rw [H4]
 have He:cfQ x r=(RE (w.take (r+1))).c:=by
  rw [<- R3 x r];unfold RF;rw [H4]
 have hM:RE w=(RE (w.take (r+1))).mul (RE (w.drop (r+1))):=by
  conv_lhs=>rw [H1,Jt]
 have H7:((RE (w.drop (r+1))).c:ℝ)*y+((RE (w.drop (r+1))).d:ℝ)≠0:=by
  have:(1:ℝ)<=((RE (w.drop (r+1))).d:ℝ):=by exact_mod_cast UX H3
  have:=hy.1;positivity
 unfold RK RB;rw [Hd,He,H6]
 have Hf:((RE (w.take (r+1))).d:ℝ)+((RE (w.take (r+1))).c:ℝ) *
  (RE (w.drop (r+1))).mobius y =
  (((RE w).c:ℝ)*y+((RE w).d:ℝ)) /
  (((RE (w.drop (r+1))).c:ℝ)*y+((RE (w.drop (r+1))).d:ℝ)):=by
  rw [eq_div_iff H7,FM,Fp,hM];dsimp only [Mat2N.mobius,Mat2N.mul];rw [div_mul_cancel₀ _ H7];push_cast;ring
 rw [Hf,inv_div]
lemma Us {w:List ℕ} (hw:Ri w) {r:ℕ} (hr:r+1<=w.length)
 {u:ℝ} (hu:0<=u) :
 HasDerivAt (RB w r)
  ((-1:ℝ)^(w.length-r)*((RE (w.take r)).d:ℝ) /
   (((RE w).c:ℝ)*u+((RE w).d:ℝ))^2) u:=by
 have H0:w=w.take (r+1) ++ w.drop (r+1):=(WT (r+1) w).symm
 have hM:RE w=(RE (w.take (r+1))).mul (RE (w.drop (r+1))):=by
  conv_lhs=>rw [H0,Jt]
 have H1:((RE w).c:ℝ)*u+((RE w).d:ℝ)≠0:=by
  have:(1:ℝ)<=((RE w).d:ℝ):=by exact_mod_cast UX hw
  positivity
 have H2:HasDerivAt (fun t:ℝ=>((RE (w.drop (r+1))).c:ℝ)*t+((RE (w.drop (r+1))).d:ℝ))
  ((RE (w.drop (r+1))).c:ℝ) u:=by
  simpa using ((hasDerivAt_id u).const_mul ((RE (w.drop (r+1))).c:ℝ)).add_const ((RE (w.drop (r+1))).d:ℝ)
 have H3:HasDerivAt (fun t:ℝ=>((RE w).c:ℝ)*t+((RE w).d:ℝ))
  ((RE w).c:ℝ) u:=by
  simpa using ((hasDerivAt_id u).const_mul ((RE w).c:ℝ)).add_const ((RE w).d:ℝ)
 have H4:=H2.div H3 H1
 have H5:(RE (w.take (r+1))).c=(RE (w.take r)).d:=by
  rw [WU (by omega:r < w.length),X0]
 have H6:((RE (w.drop (r+1))).a:ℝ)*((RE (w.drop (r+1))).d:ℝ) -
  ((RE (w.drop (r+1))).b:ℝ)*((RE (w.drop (r+1))).c:ℝ) =
  (-1:ℝ)^(w.length-(r+1)):=by
  have h1:=Rb (w.drop (r+1));rw [WH] at h1;exact_mod_cast h1
 have H7:(((RE (w.drop (r+1))).c:ℝ)*(((RE w).c:ℝ)*u+((RE w).d:ℝ)) -
  (((RE (w.drop (r+1))).c:ℝ)*u+((RE (w.drop (r+1))).d:ℝ))*((RE w).c:ℝ)) /
  (((RE w).c:ℝ)*u+((RE w).d:ℝ))^2 =
  (-1:ℝ)^(w.length-r)*((RE (w.take r)).d:ℝ) /
   (((RE w).c:ℝ)*u+((RE w).d:ℝ))^2:=by
  congr 1;rw [hM];dsimp only [Mat2N.mul];rw [H5];push_cast
  have H8:(-1:ℝ)^(w.length-r)=-((-1:ℝ)^(w.length-(r+1))):=by
   rw [show w.length-r=(w.length-(r+1))+1 by omega,Fw];ring
  rw [H8];linear_combination -((RE (w.take r)).d:ℝ)*H6
 exact H7 ▸ H4
theorem VD {w:List ℕ} (hw:Ri w) {r n:ℕ}
 (hr:r+1<=w.length) (hn:2<=n)
 {F:ℝ->ℝ} (hF_per:∀ x,F (x+1)=F x) (hF_cont:Continuous F) (hF_bnd:∀ x,|F x| <= 1) :
 |(∫ x in RI w,F (((n-1:ℕ):ℝ)*RK x r)) -
  (volume (RI w)).toReal*(∫ u in Ioo (0:ℝ) 1,F u)| <=
  (4*((RE w).d:ℝ)^2/(((n-1:ℕ):ℝ)*((RE (w.take r)).d:ℝ))) *
   (volume (RI w)).toReal:=by
 let M:=RE w
 let L0:ℝ:=((RE (w.take r)).d:ℝ)
 have H0:0 < L0:=by
  have H1:Ri (w.take r):=fun a ha=>hw a (WF ha)
  have:(1:ℝ)<=L0:=by dsimp only [L0];exact_mod_cast UX H1
  linarith
 have H2:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast (show 0 < n-1 by omega)
 have H3:(1:ℝ)<=(M.d:ℝ):=by exact_mod_cast UX hw
 have H4:∀ u∈Ioo (0:ℝ) 1,
  HasDerivWithinAt M.mobius ((-1:ℝ)^w.length/((M.c:ℝ)*u+(M.d:ℝ))^2) (Ioo 0 1) u:=by
  intro u hu
  have H5:(M.c:ℝ)*u+(M.d:ℝ)≠0:=by have:=hu.1;positivity
  have H6:HasDerivAt (fun t:ℝ=>(M.a:ℝ)*t+(M.b:ℝ)) (M.a:ℝ) u:=by
   simpa using ((hasDerivAt_id u).const_mul (M.a:ℝ)).add_const (M.b:ℝ)
  have H7:HasDerivAt (fun t:ℝ=>(M.c:ℝ)*t+(M.d:ℝ)) (M.c:ℝ) u:=by
   simpa using ((hasDerivAt_id u).const_mul (M.c:ℝ)).add_const (M.d:ℝ)
  have hq:=H6.div H7 H5
  have H8:(M.a:ℝ)*(M.d:ℝ)-(M.b:ℝ)*(M.c:ℝ)=(-1:ℝ)^w.length:=by
   exact_mod_cast Rb w
  have H9:((M.a:ℝ)*((M.c:ℝ)*u+(M.d:ℝ)) -
   ((M.a:ℝ)*u+(M.b:ℝ))*(M.c:ℝ))/((M.c:ℝ)*u+(M.d:ℝ))^2 =
   (-1:ℝ)^w.length/((M.c:ℝ)*u+(M.d:ℝ))^2:=by
   congr 1;linear_combination H8
  exact (H9 ▸ hq).hasDerivWithinAt
 have Ha:Set.InjOn M.mobius (Ioo (0:ℝ) 1):=by
  intro u hu v hv heq;have Hb:=Uk hw hu.1.le hv.1.le;rw [heq,FU] at Hb
  have Hc:(M.c:ℝ)*u+(M.d:ℝ)≠0:=by have:=hu.1;positivity
  have Hd:(M.c:ℝ)*v+(M.d:ℝ)≠0:=by have:=hv.1;positivity
  have He:(-1:ℝ)^w.length≠0:=by positivity
  have Hf:(-1:ℝ)^w.length*(u-v)=0:=by
   have:=(div_eq_zero_iff.mp Hb.symm).resolve_right (mul_ne_zero Hc Hd)
   exact this
  have:=(mul_eq_zero.mp Hf).resolve_left He
  linarith
 have Hg:∫ x in RI w,F (((n-1:ℕ):ℝ)*RK x r) =
  ∫ u in Ioo (0:ℝ) 1,(((M.c:ℝ)*u+(M.d:ℝ))^2)⁻¹*F (((n-1:ℕ):ℝ)*RB w r u):=by
  change ∫ x in M.mobius '' Ioo (0:ℝ) 1,_ = _;rw [Q7 ZU H4 Ha];apply K9 ZU;intro u hu;dsimp only
  rw [Wv,W1,W2,W3,W4,Fy,
   KU (by have:=hu.1;positivity:0<((M.c:ℝ)*u+(M.d:ℝ))^2),
   FA,UW hw hr hu]
 let φMap (u:ℝ):ℝ:=((n-1:ℕ):ℝ)*RB w r u
 let L1:ℝ:=(-1:ℝ)^(w.length-r)
 have hφ_deriv:∀ u∈Ioo (0:ℝ) 1,
  HasDerivWithinAt φMap (L1*(((n-1:ℕ):ℝ)*L0)/((M.c:ℝ)*u+(M.d:ℝ))^2) (Ioo 0 1) u:=by
  intro u hu;have hd:=(Us hw hr hu.1.le).const_mul ((n-1:ℕ):ℝ)
  have H9:((n-1:ℕ):ℝ)*((-1:ℝ)^(w.length-r)*L0/((M.c:ℝ)*u+(M.d:ℝ))^2) =
   L1*(((n-1:ℕ):ℝ)*L0)/((M.c:ℝ)*u+(M.d:ℝ))^2:=by dsimp [L1];ring
  exact (H9 ▸ hd).hasDerivWithinAt
 have hφ_sub (u v:ℝ) (hu:0<=u) (hv:0<=v) :
  φMap u-φMap v=L1*(((n-1:ℕ):ℝ)*L0)*(u-v) /
   (((M.c:ℝ)*u+(M.d:ℝ))*((M.c:ℝ)*v+(M.d:ℝ))):=by
  have Hc:(M.c:ℝ)*u+(M.d:ℝ)≠0:=by positivity
  have Hd:(M.c:ℝ)*v+(M.d:ℝ)≠0:=by positivity
  have Hh:w=w.take (r+1) ++ w.drop (r+1):=(WT (r+1) w).symm
  have hM:RE w=(RE (w.take (r+1))).mul (RE (w.drop (r+1))):=by
   conv_lhs=>rw [Hh,Jt]
  have Hi:(RE (w.take (r+1))).c=(RE (w.take r)).d:=by
   rw [WU (by omega:r < w.length),X0]
  have Hj:((RE (w.drop (r+1))).a:ℝ)*((RE (w.drop (r+1))).d:ℝ) -
   ((RE (w.drop (r+1))).b:ℝ)*((RE (w.drop (r+1))).c:ℝ) =
   (-1:ℝ)^(w.length-(r+1)):=by
   have h1:=Rb (w.drop (r+1));rw [WH] at h1;exact_mod_cast h1
  have He:L1=-((-1:ℝ)^(w.length-(r+1))):=by
   dsimp [L1];rw [show w.length-r=(w.length-(r+1))+1 by omega,Fw];ring
  dsimp only [φMap,RB,M];rw [<- FJ,div_sub_div _ _ Hc Hd,mul_div_assoc'];congr 1;dsimp only [M];rw [hM];dsimp only [Mat2N.mul];rw [Hi];push_cast;rw [He];dsimp only [L0];linear_combination -((n-1:ℕ):ℝ)*(u-v)*((RE (w.take r)).d:ℝ)*Hj
 have hφ_inj:Set.InjOn φMap (Ioo (0:ℝ) 1):=by
  intro u hu v hv heq;have Hb:=hφ_sub u v hu.1.le hv.1.le;rw [heq,FU] at Hb
  have Hc:(M.c:ℝ)*u+(M.d:ℝ)≠0:=by have:=hu.1;positivity
  have Hd:(M.c:ℝ)*v+(M.d:ℝ)≠0:=by have:=hv.1;positivity
  have Hf:=(div_eq_zero_iff.mp Hb.symm).resolve_right (mul_ne_zero Hc Hd);have Hk:L1*(((n-1:ℕ):ℝ)*L0)≠0:=mul_ne_zero (by dsimp [L1];positivity) (FC H2 H0).ne'
  have:=(mul_eq_zero.mp Hf).resolve_left Hk
  linarith
 have hφ_img:φMap '' Ioo (0:ℝ) 1=Ioo (min (φMap 0) (φMap 1)) (max (φMap 0) (φMap 1)):=by
  have Hl:ContinuousOn φMap (Icc (0:ℝ) 1):=by
   apply ContinuousOn.mul continuousOn_const;apply ContinuousOn.div (by fun_prop) (by fun_prop);intro u hu;have:=hu.1;positivity
  rcases (neg_one_pow_eq_or ℝ (w.length-r)) with hs1 | hs1
  . have Hm:StrictMonoOn φMap (Icc (0:ℝ) 1):=by
     intro u hu v hv huv;have Hb:=hφ_sub v u hv.1 hu.1;rw [show L1=1 from hs1,Fi] at Hb
     have Hn:0<(((n-1:ℕ):ℝ)*L0)*(v-u) /
      (((M.c:ℝ)*v+(M.d:ℝ))*((M.c:ℝ)*u+(M.d:ℝ))):=by
      have:0 < v-u:=sub_pos.mpr huv
      have:=hv.1;have:=hu.1;positivity
     linarith
    have Ho:φMap 0 < φMap 1:=Hm ⟨Fk,Wt⟩ ⟨Wt,Fk⟩ Wu;rw [min_eq_left Ho.le,max_eq_right Ho.le];ext y;constructor
    . rintro ⟨u,hu,rfl⟩
      exact ⟨Hm ⟨Fk,Wt⟩ ⟨hu.1.le,hu.2.le⟩ hu.1,Hm ⟨hu.1.le,hu.2.le⟩ ⟨Wt,Fk⟩ hu.2⟩
    . intro hy
      obtain ⟨u,hu,rfl⟩:=intermediate_value_Ioo Wt Hl hy;exact ⟨u,hu,rfl⟩
  . have Hp:StrictAntiOn φMap (Icc (0:ℝ) 1):=by
     intro u hu v hv huv;have Hb:=hφ_sub v u hv.1 hu.1;rw [show L1=-1 from hs1] at Hb
     have Hn:0<(((n-1:ℕ):ℝ)*L0)*(v-u) /
      (((M.c:ℝ)*v+(M.d:ℝ))*((M.c:ℝ)*u+(M.d:ℝ))):=by
      have:0 < v-u:=sub_pos.mpr huv
      have:=hv.1;have:=hu.1;positivity
     have Hq:φMap v-φMap u=-((((n-1:ℕ):ℝ)*L0)*(v-u) /
      (((M.c:ℝ)*v+(M.d:ℝ))*((M.c:ℝ)*u+(M.d:ℝ)))):=by
      rw [Hb];ring
     linarith
    have Ho:φMap 1 < φMap 0:=Hp ⟨Fk,Wt⟩ ⟨Wt,Fk⟩ Wu;rw [min_eq_right Ho.le,max_eq_left Ho.le];ext y;constructor
    . rintro ⟨u,hu,rfl⟩
      exact ⟨Hp ⟨hu.1.le,hu.2.le⟩ ⟨Wt,Fk⟩ hu.2,Hp ⟨Fk,Wt⟩ ⟨hu.1.le,hu.2.le⟩ hu.1⟩
    . intro hy
      obtain ⟨u,hu,rfl⟩:=intermediate_value_Ioo' Wt Hl hy;exact ⟨u,hu,rfl⟩
 have Hr:∫ φ in Ioo (min (φMap 0) (φMap 1)) (max (φMap 0) (φMap 1)),F φ =
  (((n-1:ℕ):ℝ)*L0)*∫ x in RI w,F (((n-1:ℕ):ℝ)*RK x r):=by
  rw [Hg,<- hφ_img,
   Q7 ZU hφ_deriv hφ_inj,
   <- Kj]
  apply K9 ZU;intro u hu;dsimp only
  rw [Wv,W1,W0,KU (FC H2 H0),
   KU (by have:=hu.1;positivity:0<((M.c:ℝ)*u+(M.d:ℝ))^2)]
  have Hs:|L1| = 1:=by dsimp [L1];rw [W2,W3,W4,Fy]
  rw [Hs,Fi,Wy];dsimp only [φMap];ring
 have Ht:max (φMap 0) (φMap 1)-min (φMap 0) (φMap 1) =
  (((n-1:ℕ):ℝ)*L0)*(volume (RI w)).toReal:=by
  rw [show max (φMap 0) (φMap 1)-min (φMap 0) (φMap 1)=|φMap 1-φMap 0| by
   rcases FZ (φMap 0) (φMap 1) with h | h
   . rw [max_eq_right h,min_eq_left h,KT (Ws.mpr h)]
   . rw [max_eq_left h,min_eq_right h,KX,KT (Ws.mpr h)],
   hφ_sub 1 0 Wt Fk,XP hw]
  have Hu:0<((M.c:ℝ)*1+(M.d:ℝ))*((M.c:ℝ)*0+(M.d:ℝ)):=by positivity
  rw [W1,W0,W0,Fr,W4,Fj,
   show |L1| = 1 by dsimp [L1];rw [W2,W3,W4,Fy],
   Fi,KU (FC H2 H0),KU Hu]
  dsimp only [M];ring
 have Hv:=Vh hF_per hF_cont hF_bnd (min_le_max (a:=φMap 0) (b:=φMap 1))
 rw [Hr,Ht,show (((n-1:ℕ):ℝ)*L0)*(∫ x in RI w,F (((n-1:ℕ):ℝ)*RK x r)) -
  (((n-1:ℕ):ℝ)*L0)*(volume (RI w)).toReal*(∫ u in Ioo (0:ℝ) 1,F u) =
  (((n-1:ℕ):ℝ)*L0)*((∫ x in RI w,F (((n-1:ℕ):ℝ)*RK x r)) -
   (volume (RI w)).toReal*(∫ u in Ioo (0:ℝ) 1,F u)) by ring,
  W0,KU (FC H2 H0)] at Hv
 have Hw:|(∫ x in RI w,F (((n-1:ℕ):ℝ)*RK x r)) -
  (volume (RI w)).toReal*(∫ u in Ioo (0:ℝ) 1,F u)| <=
  2/(((n-1:ℕ):ℝ)*L0) :=
  (We (FC H2 H0)).mpr Hv
 refine Hw.trans ?_
 have Hx:1/(2*(M.d:ℝ)^2)<=(volume (RI w)).toReal:=by
  rw [XP hw]
  have Hy:(M.c:ℝ)<=(M.d:ℝ):=by exact_mod_cast Xz hw
  apply Wk (by positivity);nlinarith
 calc
  2/(((n-1:ℕ):ℝ)*L0)
   = (4*(M.d:ℝ)^2/(((n-1:ℕ):ℝ)*L0))*(1/(2*(M.d:ℝ)^2)):=by
    field_simp [H2.ne',H0.ne'];ring
  _ <= (4*(M.d:ℝ)^2/(((n-1:ℕ):ℝ)*L0))*(volume (RI w)).toReal :=
   Q0 Hx (by positivity)
lemma U5 {w v:List ℕ} (hw:Ri w) (hv:Ri v)
 {r:ℕ} (hr:r+1<=w.length) {y:ℝ} (hy:y∈Ioo (0:ℝ) 1) :
 |RK ((RE (w ++ v)).mobius y) r -
  RB w r ((RE v).mobius (1/2))| <=
  ((RE (w.take r)).d:ℝ)/(((RE w).d:ℝ)^2*(2:ℝ)^(v.length/2)):=by
 have H0:Ri (w ++ v):=US hw hv
 have H1:((RE v).c:ℝ)*y+((RE v).d:ℝ)≠0:=by
  have:(1:ℝ)<=((RE v).d:ℝ):=by exact_mod_cast UX hv
  have:=hy.1;positivity
 have H2:(RE (w ++ v)).mobius y=(RE w).mobius ((RE v).mobius y):=by
  rw [Jt,Mat2N.mobius_mul _ _ _ H1]
 have H3:(RE v).mobius y∈Ioo (0:ℝ) 1:=by
  cases v with
  | nil=>simp [RE,Mat2N.one,Mat2N.mobius,hy]
  | cons a t=>exact Xq hv hy
 have H4:(RE v).mobius (1/2)∈Ioo (0:ℝ) 1:=by
  cases v with
  | nil=>simp [RE,Mat2N.one,Mat2N.mobius];norm_num
  | cons a t=>exact Xq hv ⟨by norm_num,by norm_num⟩
 rw [H2,UW hw hr H3]
 let u₁:=(RE v).mobius y
 let u₂:=(RE v).mobius (1/2)
 have H5:|u₁-u₂| <= 1/(2:ℝ)^(v.length/2):=by
  dsimp only [u₁,u₂];rw [Uk hv hy.1.le (by norm_num)]
  have H6:(2:ℝ)^(v.length/2)<=((RE v).d:ℝ):=by exact_mod_cast Xd hv
  have H7:(2:ℝ)^(v.length/2)<=((RE v).c:ℝ)*y+((RE v).d:ℝ):=by
   have:=hy.1;nlinarith [Y5 (α:=ℝ) (RE v).c]
  have H8:(1:ℝ)<=((RE v).c:ℝ)*(1/2)+((RE v).d:ℝ):=by
   have:(1:ℝ)<=((RE v).d:ℝ):=by exact_mod_cast UX hv
   nlinarith [Y5 (α:=ℝ) (RE v).c]
  have H9:(2:ℝ)^(v.length/2) <=
   (((RE v).c:ℝ)*y+((RE v).d:ℝ)) *
   (((RE v).c:ℝ)*(1/2)+((RE v).d:ℝ)):=by
   nlinarith [show (0:ℝ)<(2:ℝ)^(v.length/2) by positivity]
  have Ha:0<(((RE v).c:ℝ)*y+((RE v).d:ℝ)) *
   (((RE v).c:ℝ)*(1/2)+((RE v).d:ℝ)):=Fl (by positivity) H9
  rw [W1,W0,W2,W3,W4,Fy,Fi,KU Ha];exact Wj Wt (by rw [W6];constructor <;> linarith [hy.1,hy.2]) (by positivity) H9
 have Hb:|RB w r u₁-RB w r u₂| <=
  (((RE (w.take r)).d:ℝ)/((RE w).d:ℝ)^2)*|u₁-u₂| := by
  have h1:∀ u∈Icc (0:ℝ) 1,
   ‖(-1:ℝ)^(w.length-r)*((RE (w.take r)).d:ℝ) /
    (((RE w).c:ℝ)*u+((RE w).d:ℝ))^2‖ <=
   ((RE (w.take r)).d:ℝ)/((RE w).d:ℝ)^2:=by
   intro u hu
   have Hc:(1:ℝ)<=((RE w).d:ℝ):=by exact_mod_cast UX hw
   have H9:((RE w).d:ℝ)^2<=(((RE w).c:ℝ)*u+((RE w).d:ℝ))^2:=by
    have Hd:0<=((RE w).c:ℝ)*u:=Wa (Y5 _) hu.1;nlinarith
   rw [YF,W1,W0,W2,W3,W4,Fy,Fi,
    KT (Y5 _),KU (Fl (by positivity) H9)]
   exact Q3 (Y5 _) (by positivity) H9
  have He:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (fun u hu=>(Us hw hr hu.1).hasDerivWithinAt) h1 (convex_Icc 0 1)
   ⟨H4.1.le,H4.2.le⟩ ⟨H3.1.le,H3.2.le⟩
  simpa [YF,u₁,u₂] using He
 calc
  |RB w r u₁-RB w r u₂|
   <= (((RE (w.take r)).d:ℝ)/((RE w).d:ℝ)^2)*(1/(2:ℝ)^(v.length/2)) :=
    Hb.trans (Q0 H5 (by positivity))
  _ = ((RE (w.take r)).d:ℝ)/(((RE w).d:ℝ)^2*(2:ℝ)^(v.length/2)):=by ring
lemma UG:0 < Rl:=Fl (by norm_num) JO
def RC (a:ℕ->ℝ) (N k:ℕ):ℝ :=
 ∑ S∈(range N).powersetCard k,∏ i∈S,a i
lemma R1 (a:ℕ->ℝ) (N:ℕ):RC a N 0=1:=by simp [RC]
lemma UE (a:ℕ->ℝ) (k:ℕ):RC a 0 (k+1)=0:=by
 rw [RC,Qt,powersetCard_eq_empty.mpr (by simp),Y0]
lemma UF (a:ℕ->ℝ) (N k:ℕ) :
 RC a (N+1) (k+1)=RC a N (k+1)+a N*RC a N k:=by
 unfold RC;rw [range_add_one,powersetCard_succ_insert (by simp:N∉range N),sum_union]
 . congr 1
   rw [sum_image,mul_sum]
   . apply sum_congr rfl;intro S hS
     have hN:N∉S:=fun h=>by have:=mem_range.mp ((Y4.mp hS).1 h);omega
     rw [prod_insert hN]
   . intro S₁ h₁ S₂ h₂ heq
     have H0:N∉S₁:=fun h=>by have:=mem_range.mp ((Y4.mp h₁).1 h);omega
     have H1:N∉S₂:=fun h=>by have:=mem_range.mp ((Y4.mp h₂).1 h);omega
     ext x;by_cases hx:x=N
     . subst hx;simp [H0,H1]
     . have:=Finset.ext_iff.mp heq x;simpa [hx] using this
 . rw [QV];intro S h1 h2
   obtain ⟨T,_,rfl⟩:=QU.mp h2
   have:=(Y4.mp h1).1 (mem_insert_self N T);simp at this
lemma UL {a:ℕ->ℝ} (ha0:∀ i,0<=a i) (ha1:∀ i,a i<=1) (N M:ℕ) :
 (∑ k∈range (2*M),(-1:ℝ)^k*RC a N k)<=∏ i∈range N,(1-a i) ∧
 ∏ i∈range N,(1-a i)<=∑ k∈range (2*M+1),(-1:ℝ)^k*RC a N k:=by
 induction N generalizing M with
 | zero =>
  have H0:∑ k∈range (2*M),(-1:ℝ)^k*RC a 0 k<=1:=by
   cases M with
   | zero=>simp
   | succ M =>
    rw [show 2*(M+1)=(2*M+1)+1 by omega,sum_range_succ'];simp only [R1,Fx,Fj,UE,Fu,sum_const_zero,Ft,le_refl]
  have H1:(1:ℝ)<=∑ k∈range (2*M+1),(-1:ℝ)^k*RC a 0 k:=by
   rw [sum_range_succ'];simp only [R1,Fx,Fj,UE,Fu,sum_const_zero,Ft,le_refl]
  simpa using ⟨H0,H1⟩
 | succ N ih =>
  rw [prod_range_succ]
  have H2 (K:ℕ) :
   ∑ k∈range (K+1),(-1:ℝ)^k*RC a (N+1) k =
   (∑ k∈range (K+1),(-1:ℝ)^k*RC a N k) -
   a N*∑ k∈range K,(-1:ℝ)^k*RC a N k:=by
   rw [sum_range_succ',sum_range_succ',R1,R1];simp_rw [UF,FN];rw [sum_add_distrib]
   have H3:∑ x∈range K,(-1:ℝ)^(x+1)*(a N*RC a N x) =
    -(a N*∑ x∈range K,(-1:ℝ)^x*RC a N x):=by
    rw [Qw,<- Qj];apply Qf rfl;intro x _;rw [pow_succ'];ring
   rw [H3];ring
  have H4:(∏ i∈range N,(1-a i))*(1-a N) =
   (∏ i∈range N,(1-a i))-a N*(∏ i∈range N,(1-a i)):=by ring
  constructor
  . cases M with
    | zero =>
     simp only [Fu,Qt,sum_empty];exact Wa (prod_nonneg fun i _=>by linarith [ha1 i]) (by linarith [ha1 N])
    | succ M =>
     rw [show 2*(M+1)=(2*M+1)+1 by omega,H2 (2*M+1),H4];exact sub_le_sub (ih (M+1)).1 (Q0 (ih M).2 (ha0 N))
  . rw [H2 (2*M),H4]
    exact sub_le_sub (ih M).2 (Q0 (ih M).1 (ha0 N))
lemma X2 {L₁ L₂:List ℕ} (hp:L₁.Perm L₂)
 (h1:L₁.Pairwise (·<=·)) (h2:L₂.Pairwise (·<=·)):L₁=L₂:=by
 induction L₁ generalizing L₂ with
 | nil=>exact hp.nil_eq
 | cons a t ih =>
  cases L₂ with
  | nil=>exact absurd hp.symm.nil_eq.symm (F0 _ _)
  | cons b s =>
   have H0:a∈b :: s:=hp.subset (by simp);have H1:b∈a :: t:=hp.symm.subset (by simp)
   have H2:a<=b:=by
    rcases F4.mp H1 with rfl | hbt
    . exact Fk
    . exact (WN.mp h1).1 b hbt
   have H3:b<=a:=by
    rcases F4.mp H0 with rfl | has
    . exact Fk
    . exact (WN.mp h2).1 a has
   have H4:a=b:=le_antisymm H2 H3;subst H4;exact congrArg (a :: ·) (ih ((List.perm_cons a).mp hp) (WN.mp h1).2 (WN.mp h2).2)
lemma Xw {L:List ℕ} (hs:L.Pairwise (·<=·)) (hnd:L.Nodup) :
 L.toFinset.sort (·<=·)=L:=by
 have H0:(L.toFinset.sort (·<=·)).Perm L:=by
  rw [List.perm_ext_iff_of_nodup (L.toFinset.sort_nodup (·<=·)) hnd];intro x;simp
 exact X2 H0 (L.toFinset.pairwise_sort (·<=·)) hs
lemma Xu (N k g:ℕ) (hN:k*g<=N) :
 ((range N).powersetCard k |>.filter (fun S=>(S.sort (·<=·)).IsChain (fun i j=>i+g+1<=j))).card =
  (N-(k-1)*g).choose k:=by
 cases k with
 | zero =>
  have h1:(range N).powersetCard 0={∅}:=by ext S;simp [powersetCard_zero]
  rw [h1,filter_singleton];simp
 | succ k =>
  let L0:=((range N).powersetCard (k+1)).filter (fun S=>(S.sort (·<=·)).IsChain (fun i j=>i+g+1<=j))
  let L1:=(range (N-k*g)).powersetCard (k+1)
  have H0:L1.card=(N-k*g).choose (k+1):=by simp [L1,QZ]
  rw [show k+1-1=k by omega,<- H0]
  let φ (T:Finset ℕ):Finset ℕ:=(Finset.univ:Finset (Fin (k+1))).image
   (fun i=>(T.sort (·<=·))[i.1]?.getD 0+i.1*g)
  have H1 (S:Finset ℕ):(S.sort (·<=·)).IsChain (· < ·):=by
   have h1:=S.pairwise_sort (·<=·);have H2:=S.sort_nodup (·<=·);rw [WI];intro i hi
   have H3:(S.sort (·<=·))[i]<=(S.sort (·<=·))[i+1] :=
    WM.mp h1 i (i+1) (by omega) hi (by omega)
   have H4:(S.sort (·<=·))[i]≠(S.sort (·<=·))[i+1]:=fun heq=>by
    have:=(List.Nodup.getElem_inj_iff H2).mp heq;omega
   omega
  have H5 (T:Finset ℕ) (hT:T∈L1) (i j:Fin (k+1)) (hij:i < j) :
   (T.sort (·<=·))[i.1]?.getD 0+i.1*g+g+1 <=
   (T.sort (·<=·))[j.1]?.getD 0+j.1*g:=by
   have H6:(T.sort (·<=·)).length=k+1:=by rw [QL];exact (Y4.mp hT).2
   have h1:(T.sort (·<=·))[i.1]?.getD 0=(T.sort (·<=·))[i.1]'(by omega):=by
    simp only [show i.1<(T.sort (·<=·)).length by omega,Fg,Ff]
   have h2:(T.sort (·<=·))[j.1]?.getD 0=(T.sort (·<=·))[j.1]'(by omega):=by
    simp only [show j.1<(T.sort (·<=·)).length by omega,Fg,Ff]
   rw [h1,h2];have H7:(T.sort (·<=·)).Pairwise (· < ·):=(WK.mp (H1 T))
   have H8:(T.sort (·<=·))[i.1]'(by omega)<(T.sort (·<=·))[j.1]'(by omega) :=
    WM.mp H7 i.1 j.1 (by omega) (by omega) hij
   have H9:(i.1+1)*g<=j.1*g:=Yu g (by omega);rw [FM,Fi] at H9;omega
  have hφ_sort (T:Finset ℕ) (hT:T∈L1) :
   (φ T).sort (·<=·)=List.ofFn (fun i:Fin (k+1)=>(T.sort (·<=·))[i.1]?.getD 0+i.1*g):=by
   let L:=List.ofFn (fun i:Fin (k+1)=>(T.sort (·<=·))[i.1]?.getD 0+i.1*g)
   have Ha:L.Pairwise (· < ·):=by
    rw [WM];intro i j hi hj hij;simp only [L,WX] at hi hj;simp only [L,WP]
    have:=H5 T hT ⟨i,hi⟩ ⟨j,hj⟩ hij;dsimp only at this;omega
   have Hb:L.Nodup:=Ha.imp (fun h=>ne_of_lt h)
   have Hc:L.toFinset=φ T:=by
    ext x;simp only [L,φ,List.mem_toFinset,F5,QU,Finset.mem_univ,true_and]
   rw [<- Hc];exact Xw (Ha.imp (fun h=>le_of_lt h)) Hb
  have hφ_mem (T:Finset ℕ) (hT:T∈L1):φ T∈L0:=by
   have H6:(T.sort (·<=·)).length=k+1:=by rw [QL];exact (Y4.mp hT).2
   refine mem_filter.mpr ⟨Y4.mpr ⟨?_,?_⟩,?_⟩
   . intro x hx;obtain ⟨i,_,rfl⟩:=QU.mp hx
     have hi:i.1<(T.sort (·<=·)).length:=by omega
     have Hd:(T.sort (·<=·))[i.1]'hi∈T:=(QM (·<=·)).mp (WQ hi);have H8:(T.sort (·<=·))[i.1]'hi < N-k*g:=mem_range.mp ((Y4.mp hT).1 Hd)
     have He:(T.sort (·<=·))[i.1]?.getD 0=(T.sort (·<=·))[i.1]'hi:=by simp only [hi,Fg,Ff]
     rw [He];have H9:i.1*g<=k*g:=Yu g (by omega);exact mem_range.mpr (by omega)
   . rw [<- QL (·<=·),hφ_sort T hT,WX]
   . rw [hφ_sort T hT,WI];intro i hi
     simp only [WX] at hi;simp only [WP]
     exact H5 T hT ⟨i,by omega⟩ ⟨i+1,hi⟩ (by simp)
  have hφ_inj:Set.InjOn φ (L1:Set (Finset ℕ)):=by
   intro T₁ h1 T₂ h2 heq;have hs:(φ T₁).sort (·<=·)=(φ T₂).sort (·<=·):=congrArg (fun S:Finset ℕ=>S.sort (·<=·)) heq;rw [hφ_sort T₁ h1,hφ_sort T₂ h2] at hs
   have Hf:(T₁.sort (·<=·)).length=k+1:=by rw [QL];exact (Y4.mp h1).2
   have Hg:(T₂.sort (·<=·)).length=k+1:=by rw [QL];exact (Y4.mp h2).2
   have Hh:T₁.sort (·<=·)=T₂.sort (·<=·):=by
    apply WO (by omega);intro i hi1 hi2;have He:=congrArg (fun l:List ℕ=>l[i]?.getD 0) hs
    have Hi:(List.ofFn (fun i:Fin (k+1)=>(T₁.sort (·<=·))[i.1]?.getD 0+i.1*g))[i]?.getD 0 =
     (T₁.sort (·<=·))[i]'hi1+i*g:=by
     simp only [WX,show i < k+1 by omega,Fg,Ff,WP,hi1]
    have Hj:(List.ofFn (fun i:Fin (k+1)=>(T₂.sort (·<=·))[i.1]?.getD 0+i.1*g))[i]?.getD 0 =
     (T₂.sort (·<=·))[i]'hi2+i*g:=by
     simp only [WX,show i < k+1 by omega,Fg,Ff,WP,hi2]
    rw [Hi,Hj] at He;omega
   ext x;rw [<- QM (·<=·),<- QM (·<=·),Hh]
  have hφ_surj:∀ S∈L0,∃ T∈L1,φ T=S:=by
   intro S hS;have Hk:=Y4.mp (mem_filter.mp hS).1;have Hl:=(mem_filter.mp hS).2
   have H6:(S.sort (·<=·)).length=k+1:=by rw [QL];exact Hk.2
   have Hm:∀ i:ℕ,(hi:i+1 < k+1) ->
    (S.sort (·<=·))[i]'(by omega)+g+1<=(S.sort (·<=·))[i+1]'(by omega) :=
    fun i hi=>(WI.mp Hl) i (by omega)
   have Hn:∀ i:ℕ,(hi:i < k+1)->i*g<=(S.sort (·<=·))[i]'(by omega):=by
    intro i;induction i with
    | zero=>intro _;simp
    | succ i ih =>
     intro hi;have h1:=ih (by omega);have h2:=Hm i hi;rw [FM,Fi];omega
   let L:=List.ofFn (fun i:Fin (k+1)=>(S.sort (·<=·))[i.1]'(by omega)-i.1*g)
   have Ha:L.Pairwise (· < ·):=by
    have Ho:L.IsChain (· < ·):=by
     rw [WI];intro i hi;simp only [L,WX] at hi;simp only [L,WP];have h1:=Hm i hi;have h2:=Hn i (by omega);rw [FM,Fi];omega
    exact WK.mp Ho
   let T:Finset ℕ:=L.toFinset
   have Hp:T.sort (·<=·)=L :=
    Xw (Ha.imp fun h=>le_of_lt h) (Ha.imp fun h=>ne_of_lt h)
   have Hq:T∈L1:=by
    refine Y4.mpr ⟨?_,?_⟩
    . intro x hx;rw [List.mem_toFinset] at hx
      obtain ⟨i,rfl⟩:=F5.mp hx
      have Hr:(S.sort (·<=·))[i.1]'(by omega)+(k-i.1)*g<=(S.sort (·<=·))[k]'(by omega):=by
       have Hs:∀ d:ℕ,i.1+d < k+1 ->
        (S.sort (·<=·))[i.1]?.getD 0+d*g<=(S.sort (·<=·))[i.1+d]?.getD 0:=by
        intro d;induction d with
        | zero=>intro _;simp
        | succ d ihd =>
         intro hd;have h1:=ihd (by omega);have h2:=Hm (i.1+d) (by omega)
         have Ht:(S.sort (·<=·))[i.1+d]?.getD 0=(S.sort (·<=·))[i.1+d]'(by omega):=by
          simp only [show i.1+d<(S.sort (·<=·)).length by omega,Fg,Ff]
         have Hu:(S.sort (·<=·))[i.1+(d+1)]?.getD 0=(S.sort (·<=·))[i.1+d+1]'(by omega):=by
          rw [show i.1+(d+1)=i.1+d+1 by omega];simp only [show i.1+d+1<(S.sort (·<=·)).length by omega,Fg,Ff]
         rw [Ht] at h1;rw [Hu,FM,Fi];omega
       have Hv:=Hs (k-i.1) (by omega)
       have Hw:(S.sort (·<=·))[i.1]?.getD 0=(S.sort (·<=·))[i.1]'(by omega):=by
        simp only [show i.1<(S.sort (·<=·)).length by omega,Fg,Ff]
       have Hx:(S.sort (·<=·))[i.1+(k-i.1)]?.getD 0=(S.sort (·<=·))[k]'(by omega):=by
        rw [show i.1+(k-i.1)=k by omega];simp only [show k<(S.sort (·<=·)).length by omega,Fg,Ff]
       rw [Hw,Hx] at Hv;exact Hv
      have Hy:(S.sort (·<=·))[k]'(by omega) < N :=
       mem_range.mp (Hk.1 ((QM (·<=·)).mp (WQ (by omega))))
      have Hz:=Hn i.1 i.2
      have HA:i.1*g+(k-i.1)*g=k*g:=by rw [<- FM,Nat.add_sub_of_le (by omega)]
      exact mem_range.mpr (by omega)
    . rw [<- QL (·<=·),Hp,WX]
   refine ⟨T,Hq,?_⟩
   have hs:(φ T).sort (·<=·)=S.sort (·<=·):=by
    rw [hφ_sort T Hq];apply WO (by simp [H6]);intro i hi1 hi2;simp only [WX] at hi1;simp only [WP,Hp,L,WX,hi1,Fg,Ff];exact Nat.sub_add_cancel (Hn i hi1)
   ext x;rw [<- QM (·<=·),<- QM (·<=·),hs]
  have HB:L1.image φ=L0:=by
   ext S;simp only [QU];exact ⟨fun ⟨T,hT,h⟩=>h ▸ hφ_mem T hT,hφ_surj S⟩
  change L0.card=L1.card;rw [<- HB,QK hφ_inj]
lemma Xo (M N:ℕ->ℕ) (k:ℕ)
 (hN:Tendsto N atTop atTop) (hMN:Tendsto (fun n=>(M n:ℝ)/(N n:ℝ)) atTop (𝓝 1)) :
 Tendsto (fun n=>((M n).choose k:ℝ)/(N n:ℝ)^k) atTop (𝓝 (1/(k.factorial:ℝ))):=by
 have H0:∀ᶠ n in atTop,
  ((M n).choose k:ℝ)/(N n:ℝ)^k =
   (1/(k.factorial:ℝ))*∏ i∈range k,((M n:ℝ)/(N n:ℝ)-(i:ℝ)/(N n:ℝ)):=by
  have H1:Tendsto M atTop atTop:=by
   rw [KC];intro B;have h1:∀ᶠ n in atTop,(1/2:ℝ)<=(M n:ℝ)/(N n:ℝ):=hMN.eventually (le_mem_nhds (by norm_num));have h2:∀ᶠ n in atTop,2*B+1<=N n:=hN.eventually (Ku _);obtain ⟨n₀,hn₀⟩:=Kw.mp (h1.and h2);refine ⟨n₀,fun n hn=>?_⟩;have ⟨hr,hNn⟩:=hn₀ n hn
   have H2:(0:ℝ)<(N n:ℝ):=by exact_mod_cast (show 0 < N n by omega)
   have H3:=(Wd H2).mp hr
   have hB:(B:ℝ)<=(M n:ℝ):=by
    have:((2*B+1:ℕ):ℝ)<=(N n:ℝ):=by exact_mod_cast hNn
    push_cast at this;linarith
   exact_mod_cast hB
  filter_upwards [hN.eventually (Ku 1),H1.eventually (Ku k)] with n hn hMn
  have H2:(0:ℝ)<(N n:ℝ):=by exact_mod_cast hn
  have H4:((M n).choose k:ℝ)*(k.factorial:ℝ)=((M n).descFactorial k:ℝ):=by
   exact_mod_cast (by rw [Fo];exact (Nat.descFactorial_eq_factorial_mul_choose (M n) k).symm)
  have H5:((M n).descFactorial k:ℝ)=∏ i∈range k,((M n:ℝ)-(i:ℝ)):=by
   clear H4 hMn
   induction k with
   | zero=>simp
   | succ k ih =>
    rw [Nat.descFactorial_succ,prod_range_succ,Nat.cast_mul,ih,Fo]
    by_cases hk:k<=M n
    . rw [Y6 hk]
    . push Not at hk
      have h0:(M n).descFactorial k=0:=Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have H6:(∏ i∈range k,((M n:ℝ)-(i:ℝ)))=0:=by rw [<- ih,h0,Y8]
      rw [H6,Fv,Fv]
  have H7:(∏ i∈range k,((M n:ℝ)-(i:ℝ)))/(N n:ℝ)^k =
   ∏ i∈range k,((M n:ℝ)/(N n:ℝ)-(i:ℝ)/(N n:ℝ)):=by
   rw [show (N n:ℝ)^k=∏ _i∈range k,(N n:ℝ) by simp,<- prod_div_distrib];apply Qg rfl;intro i _;rw [FK]
  have H8:(k.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  calc
   ((M n).choose k:ℝ)/(N n:ℝ)^k
    = (((M n).choose k:ℝ)*(k.factorial:ℝ))/((k.factorial:ℝ)*(N n:ℝ)^k):=by
     field_simp [H8,H2.ne']
   _ = (1/(k.factorial:ℝ))*((∏ i∈range k,((M n:ℝ)-(i:ℝ)))/(N n:ℝ)^k):=by
    rw [H4,H5];ring
   _ = (1/(k.factorial:ℝ))*∏ i∈range k,((M n:ℝ)/(N n:ℝ)-(i:ℝ)/(N n:ℝ)):=by rw [H7]
 have H9:Tendsto (fun n=>∏ i∈range k,((M n:ℝ)/(N n:ℝ)-(i:ℝ)/(N n:ℝ))) atTop (𝓝 1):=by
  have h1:(1:ℝ)=∏ _i∈range k,(1:ℝ):=by simp
  rw [h1]
  refine tendsto_finsetProd (range k) fun i _=>?_
  have hi:Tendsto (fun n=>(i:ℝ)/(N n:ℝ)) atTop (𝓝 0):=by
   simpa [Wy] using (KA.comp (KB.comp hN)).const_mul (i:ℝ)
  simpa using hMN.sub hi
 have h1:=H9.const_mul (1/(k.factorial:ℝ));rw [Fj] at h1;exact h1.congr' (H0.mono fun _ h=>h.symm)
lemma VP {N g:ℕ->ℕ} {w:ℕ->ℕ->ℝ} {c:ℝ}
 (hw0:∀ n a,0<=w n a) (hw1:∀ n a,w n a<=1)
 (hN:Tendsto N atTop atTop) (hg:Tendsto g atTop atTop)
 (hgN:Tendsto (fun n=>(g n:ℝ)/(N n:ℝ)) atTop (𝓝 0))
 (hmean:Tendsto (fun n=>(N n:ℝ)*∫ o,w n (Ry o 0) ∂μG) atTop (𝓝 c))
 (k:ℕ) :
 Tendsto (fun n=>∫ o,RC (fun i=>w n (Ry o i)) (N n) k ∂μG) atTop
  (𝓝 (c^k/(k.factorial:ℝ))):=by
 have H0 (n:ℕ) (S:Finset ℕ):Integrable (fun o=>∏ i∈S,w n (Ry o i)) μG:=by
  have hm:Measurable (fun o=>∏ i∈S,w n (Ry o i)) :=
   QA S fun i _=>(ZM (f:=w n)).comp (Ue i)
  refine ZS hm.aestronglyMeasurable 1 (Ky _ fun o=>?_);rw [YF,KT (prod_nonneg fun i _=>hw0 n _)];exact Qd (fun i _=>hw0 n _) (fun i _=>hw1 n _)
 have H1 (n:ℕ) (S:Finset ℕ) (o:ℝ) :
  ∏ i∈S,w n (Ry o i)=((S.sort (·<=·)).map (fun i=>w n (Ry o i))).prod:=by
  have H2:=S.sort_nodup (·<=·)
  have h1:S=(S.sort (·<=·)).toFinset:=by ext x;simp
  conv_lhs=>rw [h1]
  rw [List.prod_toFinset _ H2]
 have H3 (S:Finset ℕ):(S.sort (·<=·)).IsChain (fun i j=>i+0+1<=j):=by
  rw [WI];intro i hi;have H4:=WM.mp (S.pairwise_sort (·<=·)) i (i+1) (by omega) hi (by omega)
  have H5:(S.sort (·<=·))[i]≠(S.sort (·<=·))[i+1]:=fun h=>by
   have:=(List.Nodup.getElem_inj_iff (S.sort_nodup (·<=·))).mp h;omega
  omega
 let M (n:ℕ):ℕ:=N n-(k-1)*g n
 have H6:Tendsto (fun n=>(M n:ℝ)/(N n:ℝ)) atTop (𝓝 1):=by
  have H7:∀ᶠ n in atTop,(k-1)*g n<=N n:=by
   have h1:∀ᶠ n in atTop,(g n:ℝ)/(N n:ℝ)<1/((k:ℝ)+1) :=
    hgN.eventually (KK (by positivity))
   filter_upwards [h1,hN.eventually (Ku 1)] with n Hl hNn
   have H8:(0:ℝ)<(N n:ℝ):=by exact_mod_cast hNn
   have h2:=(Wg H8).mp Hl
   have h3:(((k-1)*g n:ℕ):ℝ)<=(N n:ℝ):=by
    push_cast
    have H9:((k-1:ℕ):ℝ)<=(k:ℝ)+1:=by exact_mod_cast (show k-1<=k+1 by omega)
    have:((k-1:ℕ):ℝ)*(g n:ℝ)<=((k:ℝ)+1)*(g n:ℝ):=Q1 H9 (Y5 _)
    have Ha:((k:ℝ)+1)*(g n:ℝ)<(N n:ℝ):=by
     rw [Wz] at h2;exact (lt_div_iff₀' (by positivity:(0:ℝ)<(k:ℝ)+1)).mp h2
    linarith
   exact_mod_cast h3
  have Hb:Tendsto (fun n=>1-((k-1:ℕ):ℝ)*((g n:ℝ)/(N n:ℝ))) atTop (𝓝 1):=by
   simpa using Kz.sub (hgN.const_mul ((k-1:ℕ):ℝ))
  refine Hb.congr' ?_
  filter_upwards [H7,hN.eventually (Ku 1)] with n H4 hNn
  have H8:(0:ℝ)<(N n:ℝ):=by exact_mod_cast hNn
  dsimp only [M];rw [Y6 H4,Nat.cast_mul,FK,FI H8.ne',FO]
 have Hc:=Xo M N k hN H6
 have Hd:=Xo N N k hN (Kz.congr' (by
  filter_upwards [hN.eventually (Ku 1)] with n hn
  exact (FI (by exact_mod_cast (show N n≠0 by omega))).symm))
 have He:Tendsto (fun n =>
  ((1+8*(5/6:ℝ)^g n)^k-1)*(((M n).choose k:ℝ)/(N n:ℝ)^k) *
   ((N n:ℝ)*∫ o,w n (Ry o 0) ∂μG)^k +
  (9:ℝ)^k*(((N n).choose k:ℝ)/(N n:ℝ)^k-((M n).choose k:ℝ)/(N n:ℝ)^k) *
   ((N n:ℝ)*∫ o,w n (Ry o 0) ∂μG)^k) atTop (𝓝 0):=by
  have Hf:Tendsto (fun n=>(1+8*(5/6:ℝ)^g n)^k-1) atTop (𝓝 0):=by
   have h1:Tendsto (fun n=>(5/6:ℝ)^g n) atTop (𝓝 0) :=
    (KE (by norm_num) (by norm_num)).comp hg
   have h2:=(((h1.const_mul 8).const_add 1).pow k).sub (Kz (x:=(1:ℝ)));simpa using h2
  have Hg:Tendsto (fun n=>((N n).choose k:ℝ)/(N n:ℝ)^k-((M n).choose k:ℝ)/(N n:ℝ)^k) atTop (𝓝 0):=by
   simpa using Hd.sub Hc
  have Hh:=(Hf.mul Hc).mul (hmean.pow k);have Hi:=((Hg.const_mul ((9:ℝ)^k)).mul (hmean.pow k));simpa using Hh.add Hi
 have Hj:Tendsto (fun n=>(((M n).choose k:ℝ)/(N n:ℝ)^k) *
  ((N n:ℝ)*∫ o,w n (Ry o 0) ∂μG)^k) atTop (𝓝 (c^k/(k.factorial:ℝ))):=by
  simpa [Wy,Fo] using Hc.mul (hmean.pow k)
 rw [KG];intro q hε;have h1:=(KG.mp Hj) (q/2) (by positivity);have h2:=(KG.mp He) (q/2) (by positivity)
 have Hk:∀ᶠ n in atTop,k*g n<=N n:=by
  have Hl:=hgN.eventually (KK (by positivity:(0:ℝ)<1/((k:ℝ)+1)))
  filter_upwards [Hl,hN.eventually (Ku 1)] with n Hl hNn
  have H8:(0:ℝ)<(N n:ℝ):=by exact_mod_cast hNn
  have h3:((k*g n:ℕ):ℝ)<=(N n:ℝ):=by
   push_cast
   have Ha:((k:ℝ)+1)*(g n:ℝ)<(N n:ℝ):=by
    have h2:=(Wg H8).mp Hl;rw [Wz] at h2;exact (lt_div_iff₀' (by positivity:(0:ℝ)<(k:ℝ)+1)).mp h2
   nlinarith [Y5 (α:=ℝ) (g n)]
  exact_mod_cast h3
 obtain ⟨n₀,hn₀⟩:=Kw.mp ((hN.eventually (Ku 1)).and Hk);obtain ⟨n₁,hn₁⟩:=h1;obtain ⟨n₂,hn₂⟩:=h2;refine ⟨max n₀ (max n₁ n₂),fun n hn=>?_⟩;have ⟨hNn,H7⟩:=hn₀ n ((WC _ _).trans hn)
 have H8:(0:ℝ)<(N n:ℝ):=by exact_mod_cast hNn
 have Hm:|(((M n).choose k:ℝ)/(N n:ℝ)^k)*((N n:ℝ)*∫ o,w n (Ry o 0) ∂μG)^k -
  c^k/(k.factorial:ℝ)| < q/2:=hn₁ n ((Fn (WC _ _) (WD _ _)).trans hn)
 have Hn:|((1+8*(5/6:ℝ)^g n)^k-1)*(((M n).choose k:ℝ)/(N n:ℝ)^k) *
  ((N n:ℝ)*∫ o,w n (Ry o 0) ∂μG)^k +
  (9:ℝ)^k*(((N n).choose k:ℝ)/(N n:ℝ)^k-((M n).choose k:ℝ)/(N n:ℝ)^k) *
  ((N n:ℝ)*∫ o,w n (Ry o 0) ∂μG)^k-0| < q/2 :=
  hn₂ n ((Fn (WD _ _) (WD _ _)).trans hn)
 rw [Fr] at Hn
 let μn:ℝ:=∫ o,w n (Ry o 0) ∂μG
 have hμn0:0<=μn:=Ks fun _=>hw0 n _
 classical
 let L0:=((range (N n)).powersetCard k).filter (fun S=>(S.sort (·<=·)).IsChain (fun i j=>i+g n+1<=j))
 let L1:=((range (N n)).powersetCard k).filter (fun S=>¬(S.sort (·<=·)).IsChain (fun i j=>i+g n+1<=j))
 have Ho:L0.card=(M n).choose k:=Xu (N n) k (g n) H7
 have hU:L0∪L1=(range (N n)).powersetCard k:=by
  ext S;simp only [L0,L1,QQ,QS];tauto
 have hD:Disjoint L0 L1:=Finset.disjoint_filter.mpr fun _ _ h1 h2=>h2 h1
 have Hp:L1.card=(N n).choose k-(M n).choose k:=by
  have Hq:L0.card+L1.card=((range (N n)).powersetCard k).card:=by
   rw [<- card_union_of_disjoint hD,hU]
  rw [QZ,Qc,Ho] at Hq;omega
 have Hr:(M n).choose k<=(N n).choose k:=Nat.choose_le_choose k (Yv _ _)
 have Hs:∫ o,RC (fun i=>w n (Ry o i)) (N n) k ∂μG =
  (∑ S∈L0,∫ o,∏ i∈S,w n (Ry o i) ∂μG) +
  (∑ S∈L1,∫ o,∏ i∈S,w n (Ry o i) ∂μG):=by
  unfold RC;rw [Ke _ fun S _=>H0 n S,<- hU,Qm hD]
 have Ht:|(∑ S∈L0,∫ o,∏ i∈S,w n (Ry o i) ∂μG)-(L0.card:ℝ)*μn^k| <=
  ((1+8*(5/6:ℝ)^g n)^k-1)*(L0.card:ℝ)*μn^k:=by
  have Hu:(L0.card:ℝ)*μn^k=∑ _S∈L0,μn^k:=by simp
  rw [Hu,<- Qh]
  calc
   _ <= ∑ S∈L0,|(∫ o,∏ i∈S,w n (Ry o i) ∂μG)-μn^k| := Q9 _ _
   _ <= ∑ _S∈L0,(((1+8*(5/6:ℝ)^g n)^k-1)*μn^k):=by
    apply Qa;intro S hS;have Hv:=(mem_filter.mp hS).2
    have Hw:(S.sort (·<=·)).length=k:=by rw [QL];exact (Y4.mp (mem_filter.mp hS).1).2
    simp_rw [H1 n S];have hm:=Xv (S.sort (·<=·)) (w n) (hw0 n) (hw1 n) Hv;rwa [Hw] at hm
   _ = ((1+8*(5/6:ℝ)^g n)^k-1)*(L0.card:ℝ)*μn^k:=by
    rw [Qb,Ww];ring
 have Hx:|∑ S∈L1,∫ o,∏ i∈S,w n (Ry o i) ∂μG| <=
  (9:ℝ)^k*(L1.card:ℝ)*μn^k:=by
  calc
   _ <= ∑ S∈L1,|∫ o,∏ i∈S,w n (Ry o i) ∂μG| := Q9 _ _
   _ <= ∑ _S∈L1,((9:ℝ)^k*μn^k):=by
    apply Qa;intro S hS
    have Hw:(S.sort (·<=·)).length=k:=by rw [QL];exact (Y4.mp (mem_filter.mp hS).1).2
    have Hy:0<=∫ o,∏ i∈S,w n (Ry o i) ∂μG :=
     Ks fun o=>prod_nonneg fun i _=>hw0 n _
    rw [KT Hy];simp_rw [H1 n S];have hm:=Xv (g:=0) (S.sort (·<=·)) (w n) (hw0 n) (hw1 n) (H3 S);rw [Hw,Fx,Fj,show (1:ℝ)+8=9 by norm_num] at hm;linarith [(FW _).trans hm]
   _ = (9:ℝ)^k*(L1.card:ℝ)*μn^k:=by rw [Qb,Ww];ring
 have Hz:(L0.card:ℝ)*μn^k=(((M n).choose k:ℝ)/(N n:ℝ)^k)*((N n:ℝ)*μn)^k:=by
  rw [Ho,FP];field_simp [H8.ne']
 have HA:(L1.card:ℝ)*μn^k =
  (((N n).choose k:ℝ)/(N n:ℝ)^k-((M n).choose k:ℝ)/(N n:ℝ)^k)*((N n:ℝ)*μn)^k:=by
  rw [Hp,Y6 Hr,<- FK,FP];field_simp [H8.ne']
 have Hq:|(∫ o,RC (fun i=>w n (Ry o i)) (N n) k ∂μG) -
  (((M n).choose k:ℝ)/(N n:ℝ)^k)*((N n:ℝ)*μn)^k| <=
  ((1+8*(5/6:ℝ)^g n)^k-1)*(((M n).choose k:ℝ)/(N n:ℝ)^k)*((N n:ℝ)*μn)^k +
  (9:ℝ)^k*(((N n).choose k:ℝ)/(N n:ℝ)^k-((M n).choose k:ℝ)/(N n:ℝ)^k)*((N n:ℝ)*μn)^k:=by
  rw [Hs,<- Hz,show (∑ S∈L0,∫ o,∏ i∈S,w n (Ry o i) ∂μG) +
   (∑ S∈L1,∫ o,∏ i∈S,w n (Ry o i) ∂μG)-(L0.card:ℝ)*μn^k =
   ((∑ S∈L0,∫ o,∏ i∈S,w n (Ry o i) ∂μG)-(L0.card:ℝ)*μn^k) +
   (∑ S∈L1,∫ o,∏ i∈S,w n (Ry o i) ∂μG) by ring]
  refine (KV _ _).trans ((W8 Ht Hx).trans_eq ?_);rw [Fp ((1+8*(5/6:ℝ)^g n)^k-1),Hz,Fp ((9:ℝ)^k),HA];ring
 rw [Zi]
 have HB:=KW (∫ o,RC (fun i=>w n (Ry o i)) (N n) k ∂μG)
  ((((M n).choose k:ℝ)/(N n:ℝ)^k)*((N n:ℝ)*μn)^k) (c^k/(k.factorial:ℝ))
 have HC:=(FW _).trans Hn.le;linarith
theorem VQ {N g:ℕ->ℕ} {w:ℕ->ℕ->ℝ} {c:ℝ}
 (hw0:∀ n a,0<=w n a) (hw1:∀ n a,w n a<=1)
 (hN:Tendsto N atTop atTop) (hg:Tendsto g atTop atTop)
 (hgN:Tendsto (fun n=>(g n:ℝ)/(N n:ℝ)) atTop (𝓝 0))
 (hmean:Tendsto (fun n=>(N n:ℝ)*∫ o,w n (Ry o 0) ∂μG) atTop (𝓝 c)) :
 Tendsto (fun n=>∫ o,(∏ i∈range (N n),(1-w n (Ry o i))) ∂μG) atTop (𝓝 (exp (-c))):=by
 have H0 (K:ℕ) :
  Tendsto (fun n=>∫ o,(∑ k∈range K,(-1:ℝ)^k*RC (fun i=>w n (Ry o i)) (N n) k) ∂μG)
   atTop (𝓝 (∑ k∈range K,(-c)^k/(k.factorial:ℝ))):=by
  have H1 (n:ℕ) :
   ∫ o,(∑ k∈range K,(-1:ℝ)^k*RC (fun i=>w n (Ry o i)) (N n) k) ∂μG =
   ∑ k∈range K,(-1:ℝ)^k*∫ o,RC (fun i=>w n (Ry o i)) (N n) k ∂μG:=by
   have H2 (k:ℕ):Integrable (fun o=>RC (fun i=>w n (Ry o i)) (N n) k) μG :=
    Kf _ fun S _=>ZS
     (QA S fun i _=>(ZM (f:=w n)).comp (Ue i)).aestronglyMeasurable
     1 (Ky _ fun o=>by rw [YF,KT (prod_nonneg fun i _=>hw0 n _)];exact Qd (fun i _=>hw0 n _) (fun i _=>hw1 n _))
   rw [Ke _ fun k _=>(H2 k).const_mul _];exact Qf rfl fun k _=>Kj _ _
  simp_rw [H1]
  refine tendsto_finsetSum (range K) fun k _=>?_
  have h1:=(VP hw0 hw1 hN hg hgN hmean k).const_mul ((-1:ℝ)^k);simpa [show (-1:ℝ)^k*(c^k/(k.factorial:ℝ))=(-c)^k/(k.factorial:ℝ) by rw [neg_eq_neg_one_mul,FP];ring] using h1
 have H3:Tendsto (fun K:ℕ=>∑ k∈range K,(-c)^k/(k.factorial:ℝ)) atTop (𝓝 (exp (-c))):=by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div];exact (Real.summable_pow_div_factorial (-c)).hasSum.tendsto_sum_nat
 rw [KG];intro q hε
 obtain ⟨M,hM⟩:∃ M:ℕ,
  |∑ k∈range (2*M),(-c)^k/(k.factorial:ℝ)-exp (-c)| < q/2 ∧
  |∑ k∈range (2*M+1),(-c)^k/(k.factorial:ℝ)-exp (-c)| < q/2:=by
  obtain ⟨K₀,hK₀⟩:=(KG.mp H3) (q/2) (by positivity);exact ⟨K₀,hK₀ (2*K₀) (by omega),hK₀ (2*K₀+1) (by omega)⟩
 obtain ⟨n₁,hn₁⟩:=(KG.mp (H0 (2*M))) (q/2) (by positivity);obtain ⟨n₂,hn₂⟩:=(KG.mp (H0 (2*M+1))) (q/2) (by positivity);refine ⟨max n₁ n₂,fun n hn=>?_⟩;have h1:=hn₁ n ((WC _ _).trans hn);have h2:=hn₂ n ((WD _ _).trans hn);rw [Zi] at h1 h2 ⊢
 have H4:Integrable (fun o=>∏ i∈range (N n),(1-w n (Ry o i))) μG :=
  ZS (QA _ fun i _=>ZZ.sub ((ZM (f:=w n)).comp (Ue i))).aestronglyMeasurable
   1 (Ky _ fun o=>by
    rw [YF,KT (prod_nonneg fun i _=>by linarith [hw1 n (Ry o i)])]
    exact Qd (fun i _=>by linarith [hw1 n (Ry o i)]) (fun i _=>by linarith [hw0 n (Ry o i)]))
 have H5 (K:ℕ):Integrable (fun o=>∑ k∈range K,(-1:ℝ)^k*RC (fun i=>w n (Ry o i)) (N n) k) μG :=
  Kf _ fun k _=>(Kf _ fun S _=>ZS
   (QA S fun i _=>(ZM (f:=w n)).comp (Ue i)).aestronglyMeasurable
   1 (Ky _ fun o=>by
    simp only [Function.comp_apply,YF];rw [KT (prod_nonneg fun i _=>hw0 n _)]
    exact Qd (fun i _=>hw0 n _) (fun i _=>hw1 n _))).const_mul _
 have H6:∫ o,(∑ k∈range (2*M),(-1:ℝ)^k*RC (fun i=>w n (Ry o i)) (N n) k) ∂μG <=
  ∫ o,(∏ i∈range (N n),(1-w n (Ry o i))) ∂μG :=
  Kq (H5 (2*M)) H4 fun o=>(UL (fun i=>hw0 n _) (fun i=>hw1 n _) (N n) M).1
 have H7:∫ o,(∏ i∈range (N n),(1-w n (Ry o i))) ∂μG <=
  ∫ o,(∑ k∈range (2*M+1),(-1:ℝ)^k*RC (fun i=>w n (Ry o i)) (N n) k) ∂μG :=
  Kq H4 (H5 (2*M+1)) fun o=>(UL (fun i=>hw0 n _) (fun i=>hw1 n _) (N n) M).2
 rw [abs_lt];constructor <;> linarith [(abs_lt.mp h1).1,(abs_lt.mp h2).2,(abs_lt.mp hM.1).1,(abs_lt.mp hM.2).2]
def Rd (t o:ℝ) (n a:ℕ):ℝ :=
 if o*log (n:ℝ)<(a:ℝ)∧(a:ℝ)<=o⁻¹^2*log (n:ℝ) then
  1-RV (|t| * (a:ℝ)/(2*log (n:ℝ)))
 else 0
lemma Ug (t o:ℝ) (n a:ℕ):0<=Rd t o n a∧Rd t o n a<=1:=by
 unfold Rd;split_ifs
 . have h:=R4 (|t| * (a:ℝ)/(2*log (n:ℝ)))
   exact ⟨by linarith [h.2],by linarith [h.1]⟩
 . exact ⟨Fk,Wt⟩
lemma X8 {t q:ℝ} (ht:t≠0) (hη0:0 < q) (hη1:q<=1/16) :
 Tendsto (fun n:ℕ =>
  log (n:ℝ)*∫ o,Rd t q n (Ry o 0) ∂μG)
  atTop
  (𝓝 ((|t| / (2*log 2))*∫ u in Ioo (|t| * q/2) (|t| * q⁻¹^2/2),(1-RV u)/u^2)):=by
 have H0:0 < |t| := abs_pos.mpr ht;have H1:0 < log 2:=YO (by norm_num)
 let A:ℝ:=|t| * q/2
 let B:ℝ:=|t| * q⁻¹^2/2
 have H2:0 < A:=by positivity
 have H3:A < B:=by
  dsimp only [A,B]
  have:q < q⁻¹^2:=by
   have h1:1 < q⁻¹:=(one_lt_inv₀ hη0).mpr (by linarith);nlinarith
  nlinarith
 let F (u:ℝ):ℝ:=(1-RV u)/u^2
 let LF:ℝ:=1/A^2+8/A^3
 have H4 (u v:ℝ) (hu:A<=u) (hv:A<=v):|F u-F v| <= LF*|u-v| := by
  have H5:0 < u:=Fl H2 hu;have H6:0 < v:=Fl H2 hv
  have H7:F u-F v=(RV v-RV u)/u^2+(1-RV v)*((v-u)*(v+u)/(u^2*v^2)):=by
   dsimp only [F];field_simp [H5.ne',H6.ne'];ring
  rw [H7]
  have h1:|(RV v-RV u)/u^2| <= (1/A^2)*|u-v| := by
   rw [W1,KU (Wr H5),KX]
   calc
    |RV u-RV v| / u^2<=(|u-v| / 4)/u^2:=Q2 (Rv u v) (Wq u)
    _ <= |u-v| / A^2:=by
     have H8:A^2<=u^2:=by nlinarith
     calc
      (|u-v| / 4)/u^2<=|u-v| / u^2:=Q2 (by linarith [KZ (u-v)]) (Wq u)
      _ <= |u-v| / A^2:=Q3 (KZ _) (Wr H2) H8
    _ = (1/A^2)*|u-v| := by ring
  have h2:|(1-RV v)*((v-u)*(v+u)/(u^2*v^2))| <= (8/A^3)*|u-v| := by
   rw [W0,KT (by linarith [(R4 v).2]),W1,W0,
    KU (FC (Wr H5) (Wr H6)),KU (by linarith:0 < v+u),
    KX v u]
   have H9:(v+u)/(u^2*v^2)<=2/A^3:=by
    rw [show (v+u)/(u^2*v^2)=1/(u^2*v)+1/(u*v^2) by field_simp [H5.ne',H6.ne']]
    have H8:A^2<=u^2:=by nlinarith
    have Ha:A^2<=v^2:=by nlinarith
    have Hb:A^3<=u^2*v:=calc A^3=A^2*A:=by ring
     _ <= u^2*v:=W9 H8 hv H2.le (Wq u)
    have Hc:A^3<=u*v^2:=calc A^3=A*A^2:=by ring
     _ <= u*v^2:=W9 hu Ha (Wq A) H5.le
    have ha:=Wk (FE H2 3) Hb;have hb:=Wk (FE H2 3) Hc
    have Hd:1/A^3+1/A^3=2/A^3:=by ring
    linarith
   have He:1-RV v<=1:=by linarith [(R4 v).1]
   calc
    (1-RV v)*(|u-v| * (v+u)/(u^2*v^2))
     <= 1*(|u-v| * (2/A^3)):=by
      rw [FO];exact W9 He (Q0 H9 (KZ _)) (by positivity) Wt
    _ <= (8/A^3)*|u-v| := by
     rw [Fi,Fo];exact Q1 (Q2 (by norm_num) (Wp H2.le 3)) (KZ _)
  calc
   _ <= (1/A^2)*|u-v| + (8/A^3)*|u-v| := (KV _ _).trans (W8 h1 h2)
   _ = LF*|u-v| := by dsimp [LF];ring
 have Hf (u:ℝ) (hu:A<=u):|F u| <= 1/A^2:=by
  have H5:0 < u:=Fl H2 hu;rw [KT (Wb (by linarith [(R4 u).2]) (Wq u))]
  exact (Q2 (by linarith [(R4 u).1]) (Wq u)).trans
   (Wk (Wr H2) (by nlinarith))
 let L0:ℝ:=(|t| / (2*log 2))*((2*(B-A))*LF*(|t| / 2)+4*(|t| / 2)/A^2)+6/(log 2*q^2)
 have Hg:∀ᶠ n:ℕ in atTop,
  |log (n:ℝ)*(∫ o,Rd t q n (Ry o 0) ∂μG) -
   (|t| / (2*log 2))*∫ u in Ioo A B,F u| <= L0/log (n:ℝ):=by
  have Hh:∀ᶠ n:ℕ in atTop,max (4/q) (2*|t| / (B-A))<=log (n:ℝ) :=
   (YN.comp KB).eventually (Ku _)
  filter_upwards [Ku 16,Hh] with n hn hlog_ge
  have Hi:0 < log (n:ℝ):=Fl (by positivity) ((WC _ _).trans hlog_ge);have hlog_η:4/q<=log (n:ℝ):=(WC _ _).trans hlog_ge
  let a0:ℕ:=⌊q*log (n:ℝ)⌋₊+1
  let a1:ℕ:=⌊q⁻¹^2*log (n:ℝ)⌋₊
  have Hj:1<=a0:=by omega
  have Hk:q*log (n:ℝ)<(a0:ℝ):=by dsimp [a0];push_cast;exact Yb _
  have Hl:a0<=a1+1:=by
   have:q*log (n:ℝ)<=q⁻¹^2*log (n:ℝ):=by
    have h1:q<=q⁻¹^2:=by have:1 < q⁻¹:=(one_lt_inv₀ hη0).mpr (by linarith);nlinarith
    nlinarith
   have:=Yd this;dsimp [a0,a1];omega
  have Hm:Integrable (fun o=>Rd t q n (Ry o 0)) μG :=
   ZS ((ZM (f:=Rd t q n)).comp (Ue 0)).aestronglyMeasurable
    1 (Ky _ fun o=>by rw [YF,KT (Ug t q n _).1];exact (Ug t q n _).2)
  have Hn:∫ o,Rd t q n (Ry o 0) ∂μG =
   ∑ a∈Finset.Ico a0 (a1+1),(1-RV (|t| * (a:ℝ)/(2*log (n:ℝ))))*(μG (RI [a])).toReal:=by
   rw [Vc Hm]
   have Ho:∀ k:ℕ,k∉Finset.Ico (a0-1) a1 ->
    Rd t q n (k+1)*(μG (RI [k+1])).toReal=0:=by
    intro k hk;simp only [QP,not_and,FX] at hk;unfold Rd;rw [if_neg,Fv];intro ⟨Hp,Hq⟩
    by_cases h1:a0-1<=k
    . have h2:a1<=k:=hk h1
      have h3:((a1+1:ℕ):ℝ)<=((k+1:ℕ):ℝ):=by exact_mod_cast (show a1+1<=k+1 by omega)
      have h4:q⁻¹^2*log (n:ℝ)<((k+1:ℕ):ℝ) :=
       Fl (by dsimp [a1];push_cast;exact Yb _) h3
      linarith
    . push Not at h1
      have h3:((k+1:ℕ):ℝ)<=(⌊q*log (n:ℝ)⌋₊:ℝ):=by
       exact_mod_cast (show k+1<=⌊q*log (n:ℝ)⌋₊ by dsimp [a0] at h1;omega)
      have h4:((k+1:ℕ):ℝ)<=q*log (n:ℝ):=h3.trans (Ya (by positivity));linarith
   rw [tsum_eq_sum Ho]
   refine Y3 (fun k _=>k+1) ?_ ?_ ?_ ?_
   . intro k hk;simp only [QP] at hk ⊢;omega
   . intro k₁ _ k₂ _ HJ;omega
   . intro a ha;simp only [QP] at ha
     exact ⟨a-1,QP.mpr ⟨by omega,by omega⟩,by omega⟩
   . intro k hk;simp only [QP] at hk
     unfold Rd
     have Hp:q*log (n:ℝ)<((k+1:ℕ):ℝ):=by
      have:(a0:ℝ)<=((k+1:ℕ):ℝ):=by exact_mod_cast (show a0<=k+1 by omega)
      exact Fl Hk this
     have Hq:((k+1:ℕ):ℝ)<=q⁻¹^2*log (n:ℝ):=by
      have:((k+1:ℕ):ℝ)<=(a1:ℝ):=by exact_mod_cast (show k+1<=a1 by omega)
      exact this.trans (Ya (by positivity))
     rw [if_pos ⟨Hp,Hq⟩]
  rw [Hn]
  let h:ℝ:=|t| / (2*log (n:ℝ))
  have Hr:0 < h:=by positivity
  have Hs:|log (n:ℝ)*(∑ a∈Finset.Ico a0 (a1+1),
   (1-RV (|t| * (a:ℝ)/(2*log (n:ℝ))))*(μG (RI [a])).toReal) -
   (|t| / (2*log 2))*(∑ a∈Finset.Ico a0 (a1+1),h*F ((a:ℝ)*h))| <=
   6/(log 2*q^2)/log (n:ℝ):=by
   have H7:(|t| / (2*log 2))*(∑ a∈Finset.Ico a0 (a1+1),h*F ((a:ℝ)*h)) =
    log (n:ℝ)*(∑ a∈Finset.Ico a0 (a1+1),
     (1-RV (|t| * (a:ℝ)/(2*log (n:ℝ))))*(1/(log 2*(a:ℝ)^2))):=by
    rw [Qw,Qw];apply Qf rfl;intro a ha
    have Ht:(0:ℝ)<(a:ℝ):=by exact_mod_cast (show 0 < a by have:=(QP.mp ha).1;omega)
    dsimp only [F,h];rw [show (a:ℝ)*(|t| / (2*log (n:ℝ)))=|t| * (a:ℝ)/(2*log (n:ℝ)) by ring];field_simp [H1.ne',Hi.ne',H0.ne',Ht.ne']
   rw [H7,<- FJ,<- Qh,W0,KU Hi]
   have Hu:|∑ a∈Finset.Ico a0 (a1+1),
    ((1-RV (|t| * (a:ℝ)/(2*log (n:ℝ))))*(μG (RI [a])).toReal -
     (1-RV (|t| * (a:ℝ)/(2*log (n:ℝ))))*(1/(log 2*(a:ℝ)^2)))| <=
    6/(log 2*(q*log (n:ℝ))^2):=by
    calc
     _ <= ∑ a∈Finset.Ico a0 (a1+1),
      |(1-RV (|t| * (a:ℝ)/(2*log (n:ℝ)))) *
       ((μG (RI [a])).toReal-1/(log 2*(a:ℝ)^2))| := by
      refine (Q9 _ _).trans_eq ?_
      apply Qf rfl;intro a _;congr 1;ring
     _ <= ∑ a∈Finset.Ico a0 (a1+1),(3/(log 2*(a:ℝ)^3)):=by
      apply Qa;intro a ha
      have Hv:1<=a:=by have:=(QP.mp ha).1;omega
      have hψ:=R4 (|t| * (a:ℝ)/(2*log (n:ℝ)));rw [W0,KT (by linarith [hψ.2])];have h1:=VC Hv
      have h2:1-RV (|t| * (a:ℝ)/(2*log (n:ℝ)))<=1:=by linarith [hψ.1]
      exact (W9 h2 h1 (KZ _) Wt).trans_eq (Fi _)
     _ <= (3/log 2)*∑ a∈Finset.Ico a0 (a1+1),(1/((a:ℝ)-1)^2-1/(a:ℝ)^2):=by
      rw [Qw];apply Qa;intro a ha
      have Hw:(2:ℝ)<=(a:ℝ):=by
       have h4:4<=q*log (n:ℝ):=by
        have:=Q0 hlog_η hη0.le;rwa [WA _ hη0.ne'] at this
       have:(a0:ℝ)<=(a:ℝ):=by exact_mod_cast (QP.mp ha).1
       linarith
      have Hx:1/(a:ℝ)^3<=1/((a:ℝ)-1)^2-1/(a:ℝ)^2:=by
       have Hy:0<(a:ℝ):=by linarith
       have Hz:0<(a:ℝ)-1:=by linarith
       rw [show 1/((a:ℝ)-1)^2-1/(a:ℝ)^2=(2*(a:ℝ)-1)/((a:ℝ)^2*((a:ℝ)-1)^2) by
        field_simp [Hy.ne',Hz.ne'];ring,
        Wh (FE Hy 3) (by positivity)]
       nlinarith [Wq (a:ℝ)]
      calc
       3/(log 2*(a:ℝ)^3)=(3/log 2)*(1/(a:ℝ)^3):=by ring
       _ <= (3/log 2)*(1/((a:ℝ)-1)^2-1/(a:ℝ)^2) :=
        Q0 Hx (by positivity)
     _ <= (3/log 2)*(1/((a0:ℝ)-1)^2):=by
      apply Q0 _ (by positivity)
      have HA:∀ k:ℕ,a0<=k ->
       ∑ a∈Finset.Ico a0 k,(1/((a:ℝ)-1)^2-1/(a:ℝ)^2)<=1/((a0:ℝ)-1)^2:=by
       intro k hk;induction k,hk using Yw with
       | base=>simp;positivity
       | succ k hk ih =>
        have Hx:∑ a∈Finset.Ico a0 (k+1),(1/((a:ℝ)-1)^2-1/(a:ℝ)^2) =
         1/((a0:ℝ)-1)^2-1/(k:ℝ)^2:=by
         clear ih
         induction k,hk using Yw with
         | base =>
          rw [QE Fk,Finset.Ico_self,Y0,Ft]
         | succ m hm ihm =>
          rw [QE (by omega:a0<=m+1),ihm];push_cast;ring
        rw [Hx];linarith [show (0:ℝ)<=1/(k:ℝ)^2 by positivity]
      exact HA (a1+1) Hl
     _ <= 6/(log 2*(q*log (n:ℝ))^2):=by
      have h4:4<=q*log (n:ℝ):=by
       have:=Q0 hlog_η hη0.le;rwa [WA _ hη0.ne'] at this
      have HB:(3/4:ℝ)*(q*log (n:ℝ))<=(a0:ℝ)-1:=by
       dsimp only [a0];push_cast;linarith [Yb (q*log (n:ℝ))]
      have HC:0<(a0:ℝ)-1:=by linarith
      have h1:1/((a0:ℝ)-1)^2<=2/(q*log (n:ℝ))^2:=by
       rw [Wh (Wr HC) (by positivity)];nlinarith
      calc
       (3/log 2)*(1/((a0:ℝ)-1)^2)
        <= (3/log 2)*(2/(q*log (n:ℝ))^2):=Q0 h1 (by positivity)
       _ = 6/(log 2*(q*log (n:ℝ))^2):=by ring
   calc
    log (n:ℝ)*|∑ a∈Finset.Ico a0 (a1+1),
     ((1-RV (|t| * (a:ℝ)/(2*log (n:ℝ))))*(μG (RI [a])).toReal -
      (1-RV (|t| * (a:ℝ)/(2*log (n:ℝ))))*(1/(log 2*(a:ℝ)^2)))|
     <= log (n:ℝ)*(6/(log 2*(q*log (n:ℝ))^2)) :=
      Q0 Hu Hi.le
    _ = 6/(log 2*q^2)/log (n:ℝ):=by field_simp [H1.ne',Hi.ne',hη0.ne']
  have HD:|(∑ a∈Finset.Ico a0 (a1+1),h*F ((a:ℝ)*h))-∫ u in Ioo A B,F u| <=
   ((2*(B-A))*LF*(|t| / 2)+4*(|t| / 2)/A^2)/log (n:ℝ):=by
   have HE:A<=(a0:ℝ)*h:=by
    dsimp only [A,h]
    have:=Q1 Hk.le (by positivity:0<=|t| / (2*log (n:ℝ)))
    refine Fn ?_ this;field_simp [Hi.ne'];exact Fk
   have HF:(a0:ℝ)*h<=A+h:=by
    dsimp only [A,h,a0];push_cast;have HG:=Ya (by positivity:0<=q*log (n:ℝ))
    have:=Q1 (show (⌊q*log (n:ℝ)⌋₊:ℝ)+1<=q*log (n:ℝ)+1 by linarith)
     (by positivity:0<=|t| / (2*log (n:ℝ)))
    refine this.trans_eq ?_;field_simp [Hi.ne']
   have HH:(a1:ℝ)*h<=B:=by
    dsimp only [B,h,a1]
    have:=Q1 (Ya (by positivity:0<=q⁻¹^2*log (n:ℝ)))
     (by positivity:0<=|t| / (2*log (n:ℝ)))
    refine this.trans_eq ?_;field_simp [Hi.ne']
   have HI:B-h<(a1:ℝ)*h:=by
    dsimp only [B,h,a1]
    have:=FG (Yb (q⁻¹^2*log (n:ℝ)))
     (by positivity:0 < |t| / (2*log (n:ℝ)))
    have HJ:q⁻¹^2*log (n:ℝ)*(|t| / (2*log (n:ℝ)))=|t| * q⁻¹^2/2:=by
     field_simp [Hi.ne']
    rw [FM,Fi,HJ] at this;linarith
   have HK:h<=(B-A)/2:=by
    have HL:2*|t| / (B-A)<=log (n:ℝ):=(WD _ _).trans hlog_ge;dsimp only [h];rw [Wh (by positivity) (by norm_num)]
    have:=(Wc (sub_pos.mpr H3)).mp HL;linarith
   have HM (u v:ℝ) (hu:A<=u):IntegrableOn F (Ioo u v) volume:=by
    have HN:ContinuousOn F (Icc u v):=by
     apply ContinuousOn.div (continuousOn_const.sub Jo.continuousOn) (by fun_prop);intro x hx;exact pow_ne_zero 2 (Fl H2 (hu.trans hx.1)).ne'
    exact HN.integrableOn_Icc.mono_set Ioo_subset_Icc_self
   have HO:∫ u in Ioo ((a0:ℝ)*h) (((a1+1:ℕ):ℝ)*h),F u =
    ∑ a∈Finset.Ico a0 (a1+1),∫ u in Ioo ((a:ℝ)*h) (((a:ℝ)+1)*h),F u:=by
    have HA:∀ k:ℕ,a0<=k ->
     ∫ u in Ioo ((a0:ℝ)*h) ((k:ℝ)*h),F u =
      ∑ a∈Finset.Ico a0 k,∫ u in Ioo ((a:ℝ)*h) (((a:ℝ)+1)*h),F u:=by
     intro k hk;induction k,hk using Yw with
     | base=>simp
     | succ k hk ih =>
      have HP:(a0:ℝ)<=(k:ℝ):=by exact_mod_cast hk
      have HQ:(k:ℝ)*h<=((k:ℝ)+1)*h:=by linarith
      rw [QE hk,<- ih,
       show ((k+1:ℕ):ℝ)*h=((k:ℝ)+1)*h by push_cast;ring,
       <- Q5,<- Q5,
       <- Q5,
       <- ZD (Q1 HP Hr.le) HQ,
       Kb (ZE Fk) ZW
        ((HM _ _ HE).congr_set_ae Kt.symm)
        ((HM _ _ (HE.trans (Q1 HP Hr.le))).congr_set_ae Kt.symm)]
    exact HA (a1+1) Hl
   have HR:|(∑ a∈Finset.Ico a0 (a1+1),h*F ((a:ℝ)*h)) -
    ∫ u in Ioo ((a0:ℝ)*h) (((a1+1:ℕ):ℝ)*h),F u| <= (2*(B-A))*LF*h:=by
    rw [HO,<- Qh]
    calc
     _ <= ∑ a∈Finset.Ico a0 (a1+1),|h*F ((a:ℝ)*h)-∫ u in Ioo ((a:ℝ)*h) (((a:ℝ)+1)*h),F u| :=
      Q9 _ _
     _ <= ∑ _a∈Finset.Ico a0 (a1+1),(LF*h^2):=by
      apply Qa;intro a ha;have HS:A<=(a:ℝ)*h:=HE.trans (Q1 (by exact_mod_cast (QP.mp ha).1) Hr.le)
      have HT:h*F ((a:ℝ)*h)=∫ _u in Ioo ((a:ℝ)*h) (((a:ℝ)+1)*h),F ((a:ℝ)*h):=by
       rw [K5,Wv];change h*_ = (volume (Ioo ((a:ℝ)*h) (((a:ℝ)+1)*h))).toReal*_;rw [YG,show ((a:ℝ)+1)*h-(a:ℝ)*h=h by ring,Zt Hr.le]
      have HU:IntegrableOn (fun _ : ℝ=>F ((a:ℝ)*h)) (Ioo ((a:ℝ)*h) (((a:ℝ)+1)*h)) volume :=
       Kh vIoo
      rw [HT,<- Kn HU (HM _ _ HS)]
      calc
       _ <= ∫ u in Ioo ((a:ℝ)*h) (((a:ℝ)+1)*h),|F ((a:ℝ)*h)-F u| := Q4
       _ <= ∫ _u in Ioo ((a:ℝ)*h) (((a:ℝ)+1)*h),(LF*h):=by
        apply K6 (HU.sub (HM _ _ HS)).abs
         (Kh vIoo) ZU
        intro u hu;dsimp only [Pi.sub_apply]
        have HV:|(a:ℝ)*h-u| <= h:=by rw [W6];constructor <;> linarith [hu.1,hu.2]
        exact (H4 _ _ HS (HS.trans hu.1.le)).trans (Q0 HV (by positivity))
       _ = LF*h^2:=by
        rw [K5,Wv];change (volume (Ioo ((a:ℝ)*h) (((a:ℝ)+1)*h))).toReal*_ = _;rw [YG,show ((a:ℝ)+1)*h-(a:ℝ)*h=h by ring,Zt Hr.le];ring
     _ = (((a1+1-a0:ℕ):ℝ)*h)*(LF*h):=by
      rw [Qb,Yg,Ww];ring
     _ <= (2*(B-A))*LF*h:=by
      have HW:((a1+1-a0:ℕ):ℝ)*h<=2*(B-A):=by
       rw [Y6 Hl];push_cast
       have HX:((a1:ℝ)+1-(a0:ℝ))*h=(a1:ℝ)*h+h-(a0:ℝ)*h:=by ring
       rw [HX];linarith [HE,HH,HK,H3]
      exact (Q1 HW (by positivity)).trans_eq (by ring)
   have HY:|(∫ u in Ioo ((a0:ℝ)*h) (((a1+1:ℕ):ℝ)*h),F u)-∫ u in Ioo A B,F u| <=
    4*h/A^2:=by
    have HZ:B<=((a1+1:ℕ):ℝ)*h:=by push_cast;linarith
    have H00:(a0:ℝ)*h<=B:=by linarith [HF,HK]
    have H01:∫ u in Ioo ((a0:ℝ)*h) (((a1+1:ℕ):ℝ)*h),F u =
     (∫ u in Ioo ((a0:ℝ)*h) B,F u)+(∫ u in Ioo B (((a1+1:ℕ):ℝ)*h),F u):=by
     rw [<- Q5,<- Q5,
      <- Q5,<- ZD H00 HZ,
      Kb (ZE Fk) ZW
       ((HM _ _ HE).congr_set_ae Kt.symm)
       ((HM _ _ H3.le).congr_set_ae Kt.symm)]
    have H02:∫ u in Ioo A B,F u =
     (∫ u in Ioo A ((a0:ℝ)*h),F u)+(∫ u in Ioo ((a0:ℝ)*h) B,F u):=by
     rw [<- Q5,<- Q5,
      <- Q5,<- ZD HE H00,
      Kb (ZE Fk) ZW
       ((HM _ _ Fk).congr_set_ae Kt.symm)
       ((HM _ _ HE).congr_set_ae Kt.symm)]
    rw [H01,H02,show ((∫ u in Ioo ((a0:ℝ)*h) B,F u)+∫ u in Ioo B (((a1+1:ℕ):ℝ)*h),F u) -
     ((∫ u in Ioo A ((a0:ℝ)*h),F u)+∫ u in Ioo ((a0:ℝ)*h) B,F u) =
     (∫ u in Ioo B (((a1+1:ℕ):ℝ)*h),F u)-∫ u in Ioo A ((a0:ℝ)*h),F u by ring]
    have h1:|∫ u in Ioo B (((a1+1:ℕ):ℝ)*h),F u| <= 2*h/A^2:=by
     calc
      _ <= ∫ u in Ioo B (((a1+1:ℕ):ℝ)*h),|F u| := Q4
      _ <= ∫ _u in Ioo B (((a1+1:ℕ):ℝ)*h),(1/A^2) :=
       K6 (HM _ _ H3.le).abs (Kh vIoo)
        ZU (fun u hu=>Hf u (H3.le.trans hu.1.le))
      _ = (((a1+1:ℕ):ℝ)*h-B)*(1/A^2):=by
       rw [K5,Wv];change (volume _).toReal*_ = _;rw [YG,Zt (by linarith)]
      _ <= (2*h)*(1/A^2):=by
       apply Q1 _ (by positivity);push_cast;linarith [HH]
      _ = 2*h/A^2:=by ring
    have h2:|∫ u in Ioo A ((a0:ℝ)*h),F u| <= 2*h/A^2:=by
     calc
      _ <= ∫ u in Ioo A ((a0:ℝ)*h),|F u| := Q4
      _ <= ∫ _u in Ioo A ((a0:ℝ)*h),(1/A^2) :=
       K6 (HM _ _ Fk).abs (Kh vIoo)
        ZU (fun u hu=>Hf u hu.1.le)
      _ = ((a0:ℝ)*h-A)*(1/A^2):=by
       rw [K5,Wv];change (volume _).toReal*_ = _;rw [YG,Zt (by linarith)]
      _ <= (2*h)*(1/A^2):=Q1 (by linarith [HF]) (by positivity)
      _ = 2*h/A^2:=by ring
    exact ((W7 _ _).trans (W8 h1 h2)).trans_eq (by ring)
   have H03:=KW (∑ a∈Finset.Ico a0 (a1+1),h*F ((a:ℝ)*h))
    (∫ u in Ioo ((a0:ℝ)*h) (((a1+1:ℕ):ℝ)*h),F u) (∫ u in Ioo A B,F u)
   calc
    _ <= (2*(B-A))*LF*h+4*h/A^2:=H03.trans (W8 HR HY)
    _ = ((2*(B-A))*LF*(|t| / 2)+4*(|t| / 2)/A^2)/log (n:ℝ):=by dsimp [h];ring
  have H04:=KW
   (log (n:ℝ)*∑ a∈Finset.Ico a0 (a1+1),(1-RV (|t| * (a:ℝ)/(2*log (n:ℝ))))*(μG (RI [a])).toReal)
   ((|t| / (2*log 2))*∑ a∈Finset.Ico a0 (a1+1),h*F ((a:ℝ)*h))
   ((|t| / (2*log 2))*∫ u in Ioo A B,F u)
  have H05:|(|t| / (2*log 2))*(∑ a∈Finset.Ico a0 (a1+1),h*F ((a:ℝ)*h)) -
   (|t| / (2*log 2))*∫ u in Ioo A B,F u| <=
   (|t| / (2*log 2))*(((2*(B-A))*LF*(|t| / 2)+4*(|t| / 2)/A^2)/log (n:ℝ)):=by
   rw [<- FJ,W0,KU (by positivity)];exact Q0 HD (by positivity)
  exact (H04.trans (W8 Hs H05)).trans_eq (by dsimp [L0];ring)
 have H06:Tendsto (fun n:ℕ=>L0/log (n:ℝ)) atTop (𝓝 0):=by
  simpa [Wy] using (KA.comp (YN.comp KB)).const_mul L0
 exact tendsto_iff_norm_sub_tendsto_zero.mpr (Q8 Kz H06
  (Fh fun _=>FH _) Hg)
def K0 (o:ℝ) (n:ℕ):ℕ:=⌊o^2/Rl*log (n:ℝ)⌋₊
def Km (o:ℝ) (n:ℕ):ℕ:=⌊(1-o^2)/Rl*log (n:ℝ)⌋₊
def Kp (o:ℝ) (n:ℕ):ℕ:=⌊(1+o^2)/Rl*log (n:ℝ)⌋₊
def RT (n:ℕ):ℕ:=⌊sqrt (log (n:ℝ))⌋₊
def RQ (n:ℕ):ℕ:=⌊80*log (log (n:ℝ))⌋₊+1
def RP (n:ℕ):ℝ:=(log (n:ℝ))^20
def Jg:ℕ->ℕ->Finset (List ℕ)
 | 0,_=>{[]}
 | L+1,B=>{[]}∪(Finset.Icc 1 B).biUnion fun a=>(Jg L B).image (a :: ·)
lemma U1 {L B:ℕ} {w:List ℕ} (hw:Ri w)
 (hlen:w.length<=L) (hbd:∀ a∈w,a<=B):w∈Jg L B:=by
 induction L generalizing w with
 | zero =>
  have:w=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst this;simp [Jg]
 | succ L ih =>
  cases w with
  | nil=>simp [Jg]
  | cons a w' =>
   simp only [Jg,QQ,Qu,Finset.mem_biUnion,QO,
    QU]
   right;refine ⟨a,⟨hw a (by simp),hbd a (by simp)⟩,w',?_,rfl⟩;exact ih (fun b hb=>hw b (by simp [hb])) (by simp at hlen;omega) (fun b hb=>hbd b (by simp [hb]))
def R2 (n:ℕ) (o:ℝ) (r:ℕ) (w:List ℕ):Prop :=
 Ri w ∧
 r+2<=w.length∧w.length<=Kp o n ∧
 o*log (n:ℝ)<(w[r]?.getD 0:ℝ) ∧
 (∀ k < w.length,(w[k]?.getD 0:ℝ)<=o⁻¹^2*log (n:ℝ)) ∧
 (∀ j < r,K0 o n<=j->o*log (n:ℝ)<(w[j]?.getD 0:ℝ)->j+RT n<=r) ∧
 (n:ℝ)*((RE (w.take r)).d:ℝ)/RP n<=((RE w).d:ℝ)^2 ∧
 (∀ k,r+1<=k->k < w.length ->
  ((RE (w.take k)).d:ℝ)^2<(n:ℝ)*((RE (w.take r)).d:ℝ)/RP n)
def Js (n:ℕ) (o:ℝ) (r:ℕ):Finset (List ℕ) :=
 open Classical in
 (Jg (Kp o n) ⌊o⁻¹^2*log (n:ℝ)⌋₊).filter (R2 n o r)
lemma Ut {n:ℕ} {o:ℝ} (_hη0:0 < o) (_hn:2<=n) {r:ℕ} {w:List ℕ} :
 w∈Js n o r↔R2 n o r w:=by
 classical
 unfold Js;rw [QS];refine ⟨fun h=>h.2,fun h=>⟨?_,h⟩⟩;refine U1 h.1 h.2.2.1 (fun a ha=>?_);obtain ⟨k,hk,rfl⟩:=List.mem_iff_getElem.mp ha;have h1:=h.2.2.2.2.1 k hk;simp only [hk,Fg,Ff] at h1;exact Yc h1
lemma X3 {n:ℕ} {o:ℝ} {r:ℕ} {w₁ w₂:List ℕ}
 (h1:R2 n o r w₁) (h2:R2 n o r w₂) (hne:w₁≠w₂) :
 Disjoint (RI w₁) (RI w₂):=by
 wlog hlen:w₁.length<=w₂.length generalizing w₁ w₂
 . exact (this h2 h1 hne.symm (by omega)).symm
 rw [ZF];intro x hx1 hx2;obtain ⟨y₁,hy₁,rfl⟩:=hx1;obtain ⟨y₂,hy₂,hxy⟩:=hx2;have H0:=(V7 h1.1 hy₁).2;have H1:=(V7 h2.1 hy₂).2;rw [<- hxy] at H0
 have H2:w₂.take w₁.length=w₁:=by
  rw [<- H1,<- H0];apply WO
  . simp [Jc,hlen]
  . intro i hi1 hi2;simp [Rt]
 rcases FY hlen with heq | hlt
 . apply hne;rw [<- H2,heq,WV]
 . have H3:=h2.2.2.2.2.2.2.2 w₁.length (by have:=h1.2.1;omega) hlt
   have H4:w₂.take r=w₁.take r:=by
    rw [<- H2,WW,min_eq_left (by have:=h1.2.1;omega)]
   rw [H2,H4] at H3;linarith [h1.2.2.2.2.2.2.1]
lemma Xh {n:ℕ} {q:ℝ} (hη0:0 < q) (hη1:q<=1/16)
 (hlog:1<=log (n:ℝ)) {r:ℕ} {w:List ℕ} (hw:R2 n q r w) :
 ((RE w).d:ℝ)^2<=4*q⁻¹^4*(n:ℝ)*((RE (w.take r)).d:ℝ)/(log (n:ℝ))^18:=by
 let m:=w.length
 have H0:r+2<=m:=hw.2.1;have H1:=hw.2.2.2.2.2.2.2 (m-1) (by omega) (by omega)
 have H2:w=w.take (m-1) ++ [w[m-1]'(by omega)]:=by
  have:=WU (l:=w) (i:=m-1) (by omega)
  rw [show m-1+1=w.length by omega,WV] at this;exact this
 have H3:(RE w).d<=(RE (w.take (m-1))).d*(w[m-1]'(by omega)+1):=by
  conv_lhs=>rw [H2,X0]
  have H4:=Xz (w:=w.take (m-1)) (fun a ha=>hw.1 a (WF ha));dsimp only;nlinarith
 have H5:((w[m-1]'(by omega):ℕ):ℝ)<=q⁻¹^2*log (n:ℝ):=by
  have:=hw.2.2.2.2.1 (m-1) (by omega)
  simpa [show m-1 < w.length by omega] using this
 have hηinv:(1:ℝ)<=q⁻¹^2*log (n:ℝ):=by
  have:1<=q⁻¹:=(Wl hη0).mpr (by linarith)
  nlinarith
 have H6:((RE w).d:ℝ)<=((RE (w.take (m-1))).d:ℝ)*(2*q⁻¹^2*log (n:ℝ)):=by
  have h1:((RE w).d:ℝ)<=((RE (w.take (m-1))).d:ℝ)*(((w[m-1]'(by omega):ℕ):ℝ)+1):=by
   exact_mod_cast H3
  nlinarith [Y5 (α:=ℝ) (RE (w.take (m-1))).d]
 have H7:0 < log (n:ℝ):=by linarith
 calc
  ((RE w).d:ℝ)^2
   <= (((RE (w.take (m-1))).d:ℝ)*(2*q⁻¹^2*log (n:ℝ)))^2:=by
    nlinarith [Y5 (α:=ℝ) (RE w).d]
  _ = ((RE (w.take (m-1))).d:ℝ)^2*(4*q⁻¹^4*(log (n:ℝ))^2):=by ring
  _ <= ((n:ℝ)*((RE (w.take r)).d:ℝ)/RP n)*(4*q⁻¹^4*(log (n:ℝ))^2) :=
   Q1 H1.le (by positivity)
  _ = 4*q⁻¹^4*(n:ℝ)*((RE (w.take r)).d:ℝ)/(log (n:ℝ))^18:=by
   unfold RP;field_simp [H7.ne']
def RU (t q:ℝ) (n r:ℕ) (o:ℝ):ℝ :=
 1-Rd t q n (Ry o r)
def RM (t:ℝ) (n r:ℕ) (w:List ℕ) (o:ℝ):ℝ :=
 Ψ (((-1:ℝ)^r*t)*((w[r]?.getD 0:ℝ)/(2*log (n:ℝ))))
  (((n-1:ℕ):ℝ)*RB w r ((RE (Rt (RJ^[w.length] o) (RQ n))).mobius (1/2)))
def RR (t q:ℝ) (n r:ℕ) (o:ℝ):ℝ :=
 RU t q n r o+∑ w∈Js n q r,(RI w).indicator (fun x=>RM t n r w x-RU t q n r x) o
lemma Jd (t q:ℝ) (n r:ℕ) (o:ℝ):|RU t q n r o| <= 1:=by
 unfold RU;rw [W6];constructor <;> linarith [Ug t q n (Ry o r)]
lemma Ja {t q:ℝ} (hη0:0 < q) {n:ℕ} (hn:2<=n) (r:ℕ) (o:ℝ) :
 |RR t q n r o| <= 1:=by
 unfold RR
 by_cases hex:∃ w∈Js n q r,o∈RI w
 . obtain ⟨w₀,hw₀,hα₀⟩:=hex
   have H0:∑ w∈Js n q r,(RI w).indicator (fun x=>RM t n r w x-RU t q n r x) o =
    RM t n r w₀ o-RU t q n r o:=by
    rw [QF w₀]
    . exact Zy hα₀ _
    . intro w hw hne
      have H1:=X3 ((Ut hη0 hn).mp hw) ((Ut hη0 hn).mp hw₀) hne;exact Zz (ZF.mp H1 |> fun h=>fun hmem=>h hmem hα₀) _
    . intro h;exact absurd hw₀ h
   rw [H0,FV];exact JV _ _
 . push Not at hex
   have H0:∑ w∈Js n q r,(RI w).indicator (fun x=>RM t n r w x-RU t q n r x) o=0 :=
    QG fun w hw=>Zz (hex w hw) _
   rw [H0,Fs];exact Jd t q n r o
lemma Jm (t o:ℝ) (n r:ℕ):Measurable (RU t o n r) :=
 ZZ.sub ((ZM (f:=Rd t o n)).comp (Ue r))
lemma Ux (t:ℝ) (n r:ℕ) (w:List ℕ):Measurable (RM t n r w):=by
 have H0:Measurable (fun o:ℝ=>(fun i:Fin (RQ n)=>Ry (RJ^[w.length] o) i.1)) :=
  K2 _ fun i=>(Ue i.1).comp (Xr w.length)
 let g:(Fin (RQ n)->ℕ)->ℝ:=fun v =>
  Ψ (((-1:ℝ)^r*t)*((w[r]?.getD 0:ℝ)/(2*log (n:ℝ))))
   (((n-1:ℕ):ℝ)*RB w r ((RE (List.ofFn v)).mobius (1/2)))
 have H1:RM t n r w=g∘(fun o:ℝ=>(fun i:Fin (RQ n)=>Ry (RJ^[w.length] o) i.1)):=by
  ext o;dsimp only [RM,g,Function.comp_apply]
  have H2:Rt (RJ^[w.length] o) (RQ n)=List.ofFn (fun i:Fin (RQ n)=>Ry (RJ^[w.length] o) i.1):=by
   apply WO
   . simp [Jc]
   . intro i h1 h2;simp [Rt]
  rw [H2]
 rw [H1];exact (ZM (f:=g)).comp H0
lemma J8 {t o:ℝ} (hη0:0 < o) {n:ℕ} (hn:2<=n) (r:ℕ):Measurable (RR t o n r):=by
 unfold RR;refine (Jm t o n r).add (Qz _ fun w hw=>?_)
 exact ((Ux t n r w).sub (Jm t o n r)).indicator
  (XK ((Ut hη0 hn).mp hw).1)
lemma V3 {w:List ℕ} (hw:Ri w) {k:ℕ} (hk:w.length<=k)
 {L:ℝ} (hL:1<=L) :
 (volume (RI w∩{o:ℝ | L<(Ry o k:ℝ)})).toReal <=
  (18/L)*(volume (RI w)).toReal:=by
 let S:Set ℝ:={u:ℝ | L<(Ry u (k-w.length):ℝ)}
 have H0:MeasurableSet S :=
  ZX ZZ ((ZM (f:=((↑):ℕ->ℝ))).comp (Ue _))
 have hμS:(μG S).toReal<=2/L:=J0 hL (k-w.length)
 have H1:=XC (h:=S.indicator (fun _=>(1:ℝ))) hw 0
  ((Kg H0).mpr (Kh (KM _ _)))
 simp only [Nat.add_zero,Fx,Fj] at H1
 have H2:∀ x∈RI w,S.indicator (fun _=>(1:ℝ)) (RJ^[w.length] x) =
  ({o:ℝ | L<(Ry o k:ℝ)}).indicator (fun _=>(1:ℝ)) x:=by
  intro x _
  have H3:Ry (RJ^[w.length] x) (k-w.length)=Ry x k:=by
   simp [Ry,<- Fb,show k-w.length+w.length=k by omega]
  by_cases h:L<(Ry x k:ℝ)
  . rw [Zy (show RJ^[w.length] x∈S by simpa [S,H3] using h),
     Zy (show x∈{o:ℝ | L<(Ry o k:ℝ)} from h)]
  . rw [Zz (show RJ^[w.length] x∉S by simpa [S,H3] using h),
     Zz (show x∉{o:ℝ | L<(Ry o k:ℝ)} from h)]
 have H4:MeasurableSet {o:ℝ | L<(Ry o k:ℝ)} :=
  ZX ZZ ((ZM (f:=((↑):ℕ->ℝ))).comp (Ue k))
 have H5:∫ x in RI w,S.indicator (fun _=>(1:ℝ)) (RJ^[w.length] x) =
  (volume (RI w∩{o:ℝ | L<(Ry o k:ℝ)})).toReal:=by
  rw [K9 (XK hw) H2,
   Ka H4,ZC,K5,Wv,Fj];rfl
 have H6:∫ u,S.indicator (fun _=>(1:ℝ)) u ∂μG=(μG S).toReal:=by
  rw [Kd H0,K5,Wv,Fj];rfl
 have H7:∫ u,|S.indicator (fun _=>(1:ℝ)) u| ∂μG=(μG S).toReal:=by
  have:(fun u=>|S.indicator (fun _=>(1:ℝ)) u|)=S.indicator (fun _=>(1:ℝ)):=by
   ext u;by_cases hu:u∈S <;> simp [hu]
  rw [this,H6]
 rw [H5,H6,H7] at H1;have h1:=(FW _).trans H1;have H8:0<=(volume (RI w)).toReal:=Zv
 have h9:(volume (RI w∩{o:ℝ | L<(Ry o k:ℝ)})).toReal <=
  9*(volume (RI w)).toReal*(μG S).toReal:=by linarith
 calc
  _ <= 9*(volume (RI w)).toReal*(2/L) :=
   h9.trans (Q0 hμS (by positivity))
  _ = (18/L)*(volume (RI w)).toReal:=by ring
lemma XG (f g:ℕ->ℝ) (a b:ℕ) :
 (∏ r∈Finset.Icc a b,f r)-(∏ r∈Finset.Icc a b,g r) =
  ∑ r∈Finset.Icc a b,(∏ j∈Finset.Ico a r,f j)*(f r-g r)*(∏ j∈Finset.Ioc r b,g j):=by
 by_cases hab:b < a
 . simp [Finset.Icc_eq_empty_of_lt hab]
 . push Not at hab
   induction b,hab using Yw with
   | base=>simp
   | succ b hab ih =>
    have H0:Finset.Icc a (b+1)=insert (b+1) (Finset.Icc a b):=by
     ext x;simp only [QO,QR];omega
    have H1:b+1∉Finset.Icc a b:=by simp
    rw [H0,QX H1,QX H1,QW H1]
    have H2:Finset.Ioc (b+1) (b+1)=∅:=by simp
    have H3:Finset.Ico a (b+1)=Finset.Icc a b:=by ext x;simp only [QP,QO];omega
    rw [H2,Finset.prod_empty,Fj,H3]
    have H4:∑ r∈Finset.Icc a b,(∏ j∈Finset.Ico a r,f j)*(f r-g r)*(∏ j∈Finset.Ioc r (b+1),g j) =
     g (b+1)*∑ r∈Finset.Icc a b,(∏ j∈Finset.Ico a r,f j)*(f r-g r)*(∏ j∈Finset.Ioc r b,g j):=by
     rw [Qw];apply Qf rfl;intro r hr;have H5:r<=b:=(QO.mp hr).2
     have H6:Finset.Ioc r (b+1)=insert (b+1) (Finset.Ioc r b):=by
      ext x;simp only [Finset.mem_Ioc,QR];omega
     rw [H6,QX (by simp)];ring
    rw [H4,<- ih];ring
lemma VN {o:ℝ} (hη0:0 < o) (hη1:o<=1/16) :
 ∀ᶠ n:ℕ in atTop,
  (2*o⁻¹^2*log (n:ℝ))^(2*RQ n)*(4*o⁻¹^4*(log (n:ℝ))^2) <
   (2:ℝ)^(RT n/2):=by
 have H0:(1/2:ℝ)<=log 2:=by
  have h:=Z1 (by norm_num:(0:ℝ)<1/2);rw [YW one_ne_zero (by norm_num),YV,zero_sub] at h;linarith
 have H1:0<=log (2*o⁻¹^2):=YP (by
  have:1<=o⁻¹:=(Wl hη0).mpr (by linarith);nlinarith)
 have H2:Tendsto (fun x:ℝ=>(164*log x+8)*(log (2*o⁻¹^2*x)+4)/sqrt x) atTop (𝓝 0):=by
  let K:ℝ:=20000*(log (2*o⁻¹^2)+12)
  have H3:∀ᶠ x:ℝ in atTop,
   ‖(164*log x+8)*(log (2*o⁻¹^2*x)+4)/sqrt x‖ <=
    K/sqrt (sqrt (sqrt x)):=by
   filter_upwards [Ku (16:ℝ)] with x hx
   have H4:0 < x:=by linarith
   have H5:0 < sqrt (sqrt (sqrt x)):=Zc.mpr (Zc.mpr (Zc.mpr H4))
   have H6:1<=sqrt (sqrt (sqrt x)):=by
    rw [Zg (by norm_num) (Zd _),Zg (by norm_num) (Zd _),
     Zg (by norm_num) H4.le];linarith
   have H7:log x<=8*sqrt (sqrt (sqrt x)):=by
    have h8:(sqrt (sqrt (sqrt x)))^8=x:=by
     rw [show (8:ℕ)=2*2*2 by rfl,FQ,FQ,Ze (Zd _),
      Ze (Zd _),Ze H4.le]
    have h1:log x=8*log (sqrt (sqrt (sqrt x))):=by
     conv_lhs=>rw [<- h8]
     rw [YR];ring
    linarith [Z1 H5]
   have H8:log (2*o⁻¹^2*x)=log (2*o⁻¹^2)+log x :=
    YS (by positivity) H4.ne'
   have H9:0<=log x:=YP (by linarith)
   have Ha:0<=164*log x+8:=by linarith
   have Hb:0<=log (2*o⁻¹^2*x)+4:=by rw [H8];linarith
   have h1:164*log x+8<=1400*sqrt (sqrt (sqrt x)):=by linarith
   have h2:log (2*o⁻¹^2*x)+4<=(log (2*o⁻¹^2)+12)*sqrt (sqrt (sqrt x)):=by
    rw [H8];nlinarith
   have Hc:sqrt (sqrt (sqrt x))^2=sqrt (sqrt x):=Ze (Zd _);have h4:sqrt (sqrt x)^2=sqrt x:=Ze (Zd x)
   have Hd:1<=sqrt (sqrt x):=by nlinarith
   have He:sqrt (sqrt (sqrt x))<=sqrt (sqrt x) :=
    Real.sqrt_le_iff.mpr ⟨Zd _,by nlinarith⟩
   have Hf:sqrt (sqrt (sqrt x))^3<=sqrt x:=by
    have:sqrt (sqrt (sqrt x))^3=sqrt (sqrt x)*sqrt (sqrt (sqrt x)):=by
     rw [Fw,Hc]
    rw [this];nlinarith [Zd (sqrt x)]
   have Hg:(164*log x+8)*(log (2*o⁻¹^2*x)+4) <=
    (1400*(log (2*o⁻¹^2)+12))*sqrt (sqrt (sqrt x))^2:=by
    have:=W9 h1 h2 Hb (by positivity)
    refine this.trans_eq ?_;ring
   have Hh:(164*log x+8)*(log (2*o⁻¹^2*x)+4)*sqrt (sqrt (sqrt x)) <=
    K*sqrt x:=by
    have Hi:=Q1 Hg H5.le
    have Hj:(1400*(log (2*o⁻¹^2)+12))*sqrt (sqrt (sqrt x))^2 *
     sqrt (sqrt (sqrt x)) =
     (1400*(log (2*o⁻¹^2)+12))*sqrt (sqrt (sqrt x))^3:=by ring
    rw [Hj] at Hi
    have Hk:1400*(log (2*o⁻¹^2)+12)<=K:=by dsimp [K];linarith
    exact Hi.trans (W9 Hk Hf (Wp H5.le 3) (by dsimp [K];positivity))
   rw [YF,KT (Wb (Wa Ha Hb) (Zd x)),
    Wh (Zc.mpr H4) H5];exact Hh
  have Hl:Tendsto sqrt atTop atTop:=by
   rw [KC];intro M;refine ⟨max 0 M^2,fun x hx=>(WD 0 M).trans (Zh hx)⟩
  have Hm:Tendsto (fun x:ℝ=>K/sqrt (sqrt (sqrt x))) atTop (𝓝 0):=by
   simpa [Wy] using (KA.comp (Hl.comp (Hl.comp Hl))).const_mul K
  exact KD.mpr (Q8 Kz Hm
   (Fh fun _=>FH _) H3)
 have Hn:Tendsto (fun n:ℕ=>log (n:ℝ)) atTop atTop :=
  YN.comp KB
 have Ho:∀ᶠ n:ℕ in atTop,
  (164*log (log (n:ℝ))+8)*(log (2*o⁻¹^2*log (n:ℝ))+4)/sqrt (log (n:ℝ))<1/8 :=
  (H2.comp Hn).eventually (KK (by norm_num))
 have Hp:∀ᶠ n:ℕ in atTop,64<=log (n:ℝ):=Hn.eventually (Ku 64)
 filter_upwards [Ho,Hp] with n hsmall hlog64
 have H9:0 < log (n:ℝ):=by linarith
 have Hq:8<=sqrt (log (n:ℝ)):=by
  rw [show (8:ℝ)=sqrt 64 by norm_num];exact Real.sqrt_le_sqrt hlog64
 have Hr:1<=2*o⁻¹^2*log (n:ℝ):=by
  have:1<=o⁻¹:=(Wl hη0).mpr (by linarith);nlinarith
 have Hs:((2*RQ n+2:ℕ):ℝ)<=164*log (log (n:ℝ))+8:=by
  unfold RQ;push_cast;have Ht:0<=log (log (n:ℝ)):=YP (by linarith:(1:ℝ)<=log (n:ℝ))
  have:=Ya (by positivity:0<=80*log (log (n:ℝ)))
  linarith
 have Hu:(2*o⁻¹^2*log (n:ℝ))^(2*RQ n)*(4*o⁻¹^4*(log (n:ℝ))^2) =
  (2*o⁻¹^2*log (n:ℝ))^(2*RQ n+2):=by rw [pow_add];ring
 rw [Hu]
 have Hv:log ((2*o⁻¹^2*log (n:ℝ))^(2*RQ n+2)) < sqrt (log (n:ℝ))/8:=by
  rw [YR];have Hw:0<=log (2*o⁻¹^2*log (n:ℝ)):=YP Hr;have h1:=(Wg (Zc.mpr H9)).mp hsmall
  calc
   ((2*RQ n+2:ℕ):ℝ)*log (2*o⁻¹^2*log (n:ℝ))
    <= (164*log (log (n:ℝ))+8)*(log (2*o⁻¹^2*log (n:ℝ))+4) :=
     W9 Hs (by linarith) Hw (by linarith [YP (by linarith:(1:ℝ)<=log (n:ℝ))])
   _ < (1/8)*sqrt (log (n:ℝ)):=h1
   _ = sqrt (log (n:ℝ))/8:=by ring
 have Hx:sqrt (log (n:ℝ))/8<=log ((2:ℝ)^(RT n/2)):=by
  rw [YR]
  have Hy:sqrt (log (n:ℝ))/4<=((RT n/2:ℕ):ℝ):=by
   have h1:sqrt (log (n:ℝ))-1<(RT n:ℝ):=by
    unfold RT;linarith [Yb (sqrt (log (n:ℝ)))]
   have h2:(RT n:ℝ)-1<=2*((RT n/2:ℕ):ℝ):=by
    have:RT n<=2*(RT n/2)+1:=by omega
    have:(RT n:ℝ)<=2*((RT n/2:ℕ):ℝ)+1:=by exact_mod_cast this
    linarith
   linarith
  nlinarith
 have Hz:=Fl Hv Hx;exact (YZ (by positivity) (by positivity)).mp Hz
lemma Vj {t q:ℝ} (hη0:0 < q) (hη1:q<=1/16)
 {n:ℕ} (hn:16<=n) (hlog1:1<=log (n:ℝ))
 (hdom:(2*q⁻¹^2*log (n:ℝ))^(2*RQ n)*(4*q⁻¹^4*(log (n:ℝ))^2)<(2:ℝ)^(RT n/2))
 {r:ℕ} (w:List ℕ) (hw:w∈Js n q r)
 {j:ℕ} (hj0:K0 q n<=j) (hjr:j < r) :
 ∃ c:ℝ,∀ x∈RI w,RR t q n j x=c:=by
 have H0:=(Ut hη0 (by omega)).mp hw
 have H1:j < w.length:=by have:=H0.2.1;omega
 have H2:∀ x∈RI w,Ry x j=w[j]'H1:=by
  intro x hx;obtain ⟨y,hy,rfl⟩:=hx;have hp:=(V7 H0.1 hy).2
  have h1:(Rt ((RE w).mobius y) w.length)[j]'(by rw [Jc];exact H1) =
   Ry ((RE w).mobius y) j:=by simp [Rt]
  have h2:(Rt ((RE w).mobius y) w.length)[j]'(by rw [Jc];exact H1)=w[j]'H1:=by
   simp [hp]
  rw [<- h1,h2]
 by_cases hsmall:(w[j]?.getD 0:ℝ)<=q*log (n:ℝ)
 . refine ⟨RU t q n j ((RE w).mobius (1/2)),fun x hx=>?_⟩
   unfold RR
   have H3:∑ u∈Js n q j,(RI u).indicator (fun z=>RM t n j u z-RU t q n j z) x=0:=by
    apply QG;intro u hu;have H4:=(Ut hη0 (by omega)).mp hu;apply Zz;intro hxu;obtain ⟨y',hy',rfl⟩:=hxu;have H5:=(V7 H4.1 hy').2
    have H6:j < u.length:=by have:=H4.2.1;omega
    have H7:Ry ((RE u).mobius y') j=u[j]'H6:=by
     have h1:(Rt ((RE u).mobius y') u.length)[j]'(by rw [Jc];exact H6) =
      Ry ((RE u).mobius y') j:=by simp [Rt]
     have h2:(Rt ((RE u).mobius y') u.length)[j]'(by rw [Jc];exact H6)=u[j]'H6:=by
      simp [H5]
     rw [<- h1,h2]
    have H8:=H2 _ hx;have H9:=H4.2.2.2.1;simp only [H6,Fg,Ff] at H9;simp only [H1,Fg,Ff] at hsmall;rw [H7] at H8;rw [H8] at H9;linarith
   rw [H3,Fs];unfold RU;rw [H2 x hx,H2 _ ⟨1/2,⟨by norm_num,by norm_num⟩,rfl⟩]
 . push Not at hsmall
   have Ha:j+RT n<=r:=H0.2.2.2.2.2.1 j hjr hj0 hsmall
   by_cases hex:∃ u∈Js n q j,(RI u∩RI w).Nonempty
   . obtain ⟨u,hu,⟨x₀,hx₀u,hx₀w⟩⟩:=hex
     have H4:=(Ut hη0 (by omega)).mp hu
     have Hb:u.length+RQ n<=w.length:=by
      by_contra hlt;push Not at hlt
      obtain ⟨y₁,hy₁,rfl⟩:=hx₀u;obtain ⟨y₂,hy₂,hxy⟩:=hx₀w;have Hc:=(V7 H4.1 hy₁).2;have Hd:=(V7 H0.1 hy₂).2;rw [<- hxy] at Hc
      have He:w.take (min w.length u.length)=u.take (min w.length u.length):=by
       rw [<- Hd,<- Hc];apply WO
       . simp [Jc]
       . intro i hi1 hi2;simp [Rt]
      have Hf:u.take j=w.take j:=by
       have:j<=min w.length u.length:=by have:=H4.2.1;omega
       have h1:w.take j=(w.take (min w.length u.length)).take j:=by rw [WW,min_eq_left this]
       have h2:u.take j=(u.take (min w.length u.length)).take j:=by rw [WW,min_eq_left this]
       rw [h1,h2,He]
      have Hg:((RE w).d:ℝ)<=(2*q⁻¹^2*log (n:ℝ))^RQ n*((RE u).d:ℝ):=by
       have hη1':(1:ℝ)<=2*q⁻¹^2*log (n:ℝ):=by
        have:1<=q⁻¹:=(Wl hη0).mpr (by linarith);nlinarith
       by_cases hwu:w.length<=u.length
       . have Hh:u.take w.length=w:=by
          have:=He;rw [min_eq_left hwu,WV] at this;exact this.symm
         have Hi:(RE w).d<=(RE u).d:=by
          have Hj:u=w ++ u.drop w.length:=by
           conv_lhs=>rw [<- WT w.length u]
           rw [Hh]
          conv_rhs=>rw [Hj]
          have h1:=Vr (w₁:=w) (w₂:=u.drop w.length);have h2:=UX (w:=u.drop w.length) (fun a ha=>H4.1 a (WG ha));nlinarith
         have Hk:((RE w).d:ℝ)<=((RE u).d:ℝ):=by exact_mod_cast Hi
         have Hl:(1:ℝ)<=(2*q⁻¹^2*log (n:ℝ))^RQ n:=Wm hη1';nlinarith [Y5 (α:=ℝ) (RE u).d]
       . push Not at hwu
         have Hh:w.take u.length=u:=by
          have:=He;rw [min_eq_right hwu.le,WV] at this;exact this
         have Hm:∀ k:ℕ,u.length<=k->k<=w.length ->
          ((RE (w.take k)).d:ℝ)<=(2*q⁻¹^2*log (n:ℝ))^(k-u.length)*((RE u).d:ℝ):=by
          intro k hlo hhi;induction k,hlo using Yw with
          | base=>simp [Hh]
          | succ k hlo ihk =>
           have Hn:w.take (k+1)=w.take k ++ [w[k]'(by omega)] :=
            WU (by omega)
           have Ho:(RE (w.take (k+1))).d<=(RE (w.take k)).d*(w[k]'(by omega)+1):=by
            rw [Hn,X0];have Hp:=Xz (w:=w.take k) (fun a ha=>H0.1 a (WF ha));dsimp only;nlinarith
           have Hq:((w[k]'(by omega):ℕ):ℝ)+1<=2*q⁻¹^2*log (n:ℝ):=by
            have h1:=H0.2.2.2.2.1 k (by omega);simp only [show k < w.length by omega,Fg,Ff] at h1
            have:1<=q⁻¹:=(Wl hη0).mpr (by linarith);nlinarith
           have Hk:((RE (w.take (k+1))).d:ℝ)<=((RE (w.take k)).d:ℝ)*(2*q⁻¹^2*log (n:ℝ)) :=
            (by exact_mod_cast Ho:((RE (w.take (k+1))).d:ℝ)<=((RE (w.take k)).d:ℝ)*(((w[k]'(by omega):ℕ):ℝ)+1)).trans
             (Q0 Hq (Y5 _))
           calc
            _ <= ((2*q⁻¹^2*log (n:ℝ))^(k-u.length)*((RE u).d:ℝ))*(2*q⁻¹^2*log (n:ℝ)) :=
             Hk.trans (Q1 (ihk (by omega)) (by positivity))
            _ = (2*q⁻¹^2*log (n:ℝ))^(k+1-u.length)*((RE u).d:ℝ):=by
             rw [show k+1-u.length=(k-u.length)+1 by omega,Fw];ring
         have Hr:=Hm w.length hwu.le Fk;rw [WV] at Hr
         have Hs:(2*q⁻¹^2*log (n:ℝ))^(w.length-u.length)<=(2*q⁻¹^2*log (n:ℝ))^RQ n :=
          pow_le_pow_right₀ hη1' (by omega)
         exact Hr.trans (Q1 Hs (Y5 _))
      have Ht:(2:ℝ)^(RT n/2)*((RE (w.take j)).d:ℝ)<=((RE (w.take r)).d:ℝ):=by
       have Hj:w.take r=w.take j ++ (w.take r).drop j:=(WT j (w.take r)).symm |> fun h=>by
        rwa [WW,min_eq_left hjr.le] at h
       have Hu:((w.take r).drop j).length=r-j:=by
        rw [WH,WE (by have:=H0.2.1;omega)]
       have Hv:Ri ((w.take r).drop j):=fun a ha=>H0.1 a (WF (WG ha))
       have h2:2^(RT n/2)<=(RE ((w.take r).drop j)).d :=
        (Yi (by norm_num) (by omega:RT n/2<=((w.take r).drop j).length/2)).trans (Xd Hv)
       have Hw:(RE (w.take j)).d*2^(RT n/2)<=(RE (w.take r)).d:=by
        conv_rhs=>rw [Hj]
        exact (Yt _ h2).trans Vr
       have:((RE (w.take j)).d:ℝ)*(2:ℝ)^(RT n/2)<=((RE (w.take r)).d:ℝ):=by exact_mod_cast Hw
       linarith
      have Hx:=Xh hη0 hη1 hlog1 H4;rw [Hf] at Hx;have Hy:=H0.2.2.2.2.2.2.1
      have Hz:0 < log (n:ℝ):=by linarith
      have HA:(0:ℝ)<((RE (w.take j)).d:ℝ):=by
       exact_mod_cast UX (fun a ha=>H0.1 a (WF ha))
      have HB:(0:ℝ)<(n:ℝ):=by exact_mod_cast (show 0 < n by omega)
      have HC:((RE w).d:ℝ)^2 <=
       ((2*q⁻¹^2*log (n:ℝ))^(2*RQ n)*(4*q⁻¹^4*(log (n:ℝ))^2)) *
        ((n:ℝ)*((RE (w.take j)).d:ℝ)/RP n):=by
       have HD:((RE w).d:ℝ)^2 <=
        (2*q⁻¹^2*log (n:ℝ))^(2*RQ n)*((RE u).d:ℝ)^2:=by
        calc
         ((RE w).d:ℝ)^2
          <= ((2*q⁻¹^2*log (n:ℝ))^RQ n*((RE u).d:ℝ))^2:=by
           nlinarith [Y5 (α:=ℝ) (RE w).d]
         _ = (2*q⁻¹^2*log (n:ℝ))^(2*RQ n)*((RE u).d:ℝ)^2:=by
          rw [FP,<- FQ,Fo (RQ n) 2]
       refine HD.trans ((Q0 Hx (by positivity)).trans_eq ?_);unfold RP;field_simp [Hz.ne']
      have HE:(2:ℝ)^(RT n/2)*((n:ℝ)*((RE (w.take j)).d:ℝ)/RP n) <=
       ((RE w).d:ℝ)^2:=by
       refine Fn ?_ Hy
       rw [show (2:ℝ)^(RT n/2)*((n:ℝ)*((RE (w.take j)).d:ℝ)/RP n) =
        (n:ℝ)*((2:ℝ)^(RT n/2)*((RE (w.take j)).d:ℝ))/RP n by ring]
       exact Q2 (Q0 Ht HB.le) (by unfold RP;positivity)
      have HF:0<(n:ℝ)*((RE (w.take j)).d:ℝ)/RP n:=by unfold RP;positivity
      have HG:=FG hdom HF;linarith
     have HH:w.take u.length=u:=by
      obtain ⟨y₁,hy₁,rfl⟩:=hx₀u;obtain ⟨y₂,hy₂,hxy⟩:=hx₀w;have Hc:=(V7 H4.1 hy₁).2;have Hd:=(V7 H0.1 hy₂).2;rw [<- hxy] at Hc;rw [<- Hd,<- Hc];apply WO
      . simp [Jc,show u.length<=w.length by omega]
      . intro i hi1 hi2;simp [Rt]
     let L0:List ℕ:=(w.drop u.length).take (RQ n)
     refine ⟨Ψ (((-1:ℝ)^j*t)*((u[j]?.getD 0:ℝ)/(2*log (n:ℝ))))
      (((n-1:ℕ):ℝ)*RB u j ((RE L0).mobius (1/2))),fun x hx=>?_⟩
     obtain ⟨y,hy,rfl⟩:=hx;have HI:=(V7 H0.1 hy).2
     have HJ:(RE w).mobius y∈RI u:=by
      have HK:w=u ++ w.drop u.length:=by
       conv_lhs=>rw [<- WT u.length w]
       rw [HH]
      have Hv:Ri (w.drop u.length):=fun a ha=>H0.1 a (WG ha)
      have HL:((RE (w.drop u.length)).c:ℝ)*y+((RE (w.drop u.length)).d:ℝ)≠0:=by
       have:(1:ℝ)<=((RE (w.drop u.length)).d:ℝ):=by exact_mod_cast UX Hv
       have:=hy.1;positivity
      refine ⟨(RE (w.drop u.length)).mobius y,?_,?_⟩
      . cases hd:w.drop u.length with
        | nil=>simp [RE,Mat2N.one,Mat2N.mobius,hy]
        | cons a t'=>exact Xq (hd ▸ Hv) hy
      . conv_rhs=>rw [HK,Jt,Mat2N.mobius_mul _ _ _ HL]
     unfold RR
     have HM:∑ u'∈Js n q j,
      (RI u').indicator (fun z=>RM t n j u' z-RU t q n j z) ((RE w).mobius y) =
      RM t n j u ((RE w).mobius y)-RU t q n j ((RE w).mobius y):=by
      rw [QF u]
      . exact Zy HJ _
      . intro u' hu' hne
        have HN:=X3 ((Ut hη0 (by omega)).mp hu') H4 hne;exact Zz (fun hm=>ZF.mp HN hm HJ) _
      . intro h;exact absurd hu h
     rw [HM,FV];unfold RM
     have HO:Rt (RJ^[u.length] ((RE w).mobius y)) (RQ n)=L0:=by
      apply WO
      . simp [L0,Jc,WH,show RQ n<=w.length-u.length by omega]
      . intro i hi1 hi2
        have HP:i < RQ n:=by simp [Jc] at hi1;exact hi1
        have h1:(Rt (RJ^[u.length] ((RE w).mobius y)) (RQ n))[i]'hi1 =
         Ry ((RE w).mobius y) (u.length+i):=by
         simp [Rt,Ry,<- Fb,Fq]
        have h2:(Rt ((RE w).mobius y) w.length)[u.length+i]'(by rw [Jc];omega) =
         Ry ((RE w).mobius y) (u.length+i):=by simp [Rt]
        have h3:(Rt ((RE w).mobius y) w.length)[u.length+i]'(by rw [Jc];omega) =
         w[u.length+i]'(by omega):=by simp [HI]
        rw [h1,<- h2,h3];simp [L0]
     rw [HO]
   ·
    push Not at hex;refine ⟨RU t q n j ((RE w).mobius (1/2)),fun x hx=>?_⟩;unfold RR
    have H3:∑ u∈Js n q j,
     (RI u).indicator (fun z=>RM t n j u z-RU t q n j z) x=0:=by
     apply QG;intro u hu;apply Zz;intro hxu;exact Set.not_nonempty_empty ((hex u hu) ▸ (⟨x,hxu,hx⟩:(RI u∩RI w).Nonempty))
    rw [H3,Fs];unfold RU;rw [H2 x hx,H2 _ ⟨1/2,⟨by norm_num,by norm_num⟩,rfl⟩]
lemma Xc {t q:ℝ} (hη0:0 < q) (hη1:q<=1/16)
 {n:ℕ} (hn:16<=n) (hlog_ge:4/q<=log (n:ℝ))
 (hdom:(2*q⁻¹^2*log (n:ℝ))^(2*RQ n)*(4*q⁻¹^4*(log (n:ℝ))^2)<(2:ℝ)^(RT n/2))
 {r:ℕ} (_hr0:K0 q n<=r) (_hrm:r<=Km q n)
 {w:List ℕ} (hw:w∈Js n q r) :
 |∫ o in Ico (0:ℝ) 1,
  (RI w).indicator (fun x =>
   (∏ j∈Finset.Ico (K0 q n) r,RR t q n j x) *
   (RM t n r w x-RU t q n r x) *
   (∏ j∈Finset.Ioc r (Km q n),RU t q n j x)) o| <=
  (36*((2*RQ n+1:ℕ):ℝ)/(q*log (n:ℝ)) +
   16*(5/6:ℝ)^(RQ n+1) +
   (|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2) +
   32*q⁻¹^4/(log (n:ℝ))^18)*(volume (RI w)).toReal:=by
 have H0:=(Ut hη0 (by omega)).mp hw
 have H1:1<=log (n:ℝ):=by
  have:1<=4/q:=by rw [Wd hη0];linarith
  linarith
 have H2:0 < log (n:ℝ):=by linarith
 have H3:1<=q*log (n:ℝ):=by
  have:=Q0 hlog_ge hη0.le;rw [WA _ hη0.ne'] at this;linarith
 have H4:0<=(volume (RI w)).toReal:=Zv;have H5:RI w⊆Ico (0:ℝ) 1:=(UJ H0.1).trans Ioo_subset_Ico_self;have H6:MeasurableSet (RI w):=XK H0.1
 let m:=w.length
 have H7:∃ C₁:ℝ,|C₁| <= 1∧∀ x∈RI w,∏ j∈Finset.Ico (K0 q n) r,RR t q n j x=C₁:=by
  let x₀:=(RE w).mobius (1/2)
  have H8:x₀∈RI w:=⟨1/2,⟨by norm_num,by norm_num⟩,rfl⟩
  refine ⟨∏ j∈Finset.Ico (K0 q n) r,RR t q n j x₀,?_,fun x hx=>?_⟩
  . rw [Qy]
    exact Qd (fun _ _=>KZ _) (fun j _=>Ja hη0 (by omega) j x₀)
  . apply Qg rfl;intro j hj
    obtain ⟨c,hc⟩:=Vj hη0 hη1 hn H1 hdom w hw (QP.mp hj).1 (QP.mp hj).2;rw [hc x hx,hc x₀ H8]
 obtain ⟨C₁,hC1_le,hC1_eq⟩:=H7
 let L0:=(Finset.Ioc r (Km q n)).filter (fun j=>j < m)
 let L1:=(Finset.Ioc r (Km q n)).filter (fun j=>m<=j∧j<=m+2*RQ n)
 let L2:=(Finset.Ioc r (Km q n)).filter (fun j=>m+2*RQ n < j)
 have H9 (x:ℝ):∏ j∈Finset.Ioc r (Km q n),RU t q n j x =
  (∏ j∈L0,RU t q n j x)*(∏ j∈L1,RU t q n j x)*(∏ j∈L2,RU t q n j x):=by
  have Ha:Disjoint L0 L1:=by
   rw [QV];intro j h1 h2
   have:=(QS.mp h1).2;have:=(QS.mp h2).2;omega
  have Hb:Disjoint (L0∪L1) L2:=by
   rw [QV];intro j h1 h2
   have:=(QS.mp h2).2
   rcases QQ.mp h1 with h | h
   . have:=(QS.mp h).2;omega
   . have:=(QS.mp h).2;omega
  have Hc:Finset.Ioc r (Km q n)=(L0∪L1)∪L2:=by
   ext j;simp only [L0,L1,L2,QQ,QS];constructor
   . intro hj;by_cases h1:j < m
     . left;left;exact ⟨hj,h1⟩
     . by_cases h2:j<=m+2*RQ n
       . left;right;exact ⟨hj,by omega,h2⟩
       . right;exact ⟨hj,by omega⟩
   . rintro ((⟨hj,_⟩ | ⟨hj,_⟩) | ⟨hj,_⟩) <;> exact hj
  rw [Hc,prod_union Hb,prod_union Ha]
 have Hd:∃ C₂:ℝ,|C₂| <= 1∧∀ x∈RI w,∏ j∈L0,RU t q n j x=C₂:=by
  let x₀:=(RE w).mobius (1/2)
  have H8:x₀∈RI w:=⟨1/2,⟨by norm_num,by norm_num⟩,rfl⟩
  refine ⟨∏ j∈L0,RU t q n j x₀,?_,fun x hx=>?_⟩
  . rw [Qy]
    exact Qd (fun _ _=>KZ _) (fun j _=>Jd t q n j x₀)
  . apply Qg rfl;intro j hj
    have He:j < w.length:=(QS.mp hj).2
    have Hf (z:ℝ) (hz:z∈RI w):Ry z j=w[j]'He:=by
     obtain ⟨y,hy,rfl⟩:=hz;have hp:=(V7 H0.1 hy).2
     have h1:(Rt ((RE w).mobius y) w.length)[j]'(by rw [Jc];exact He) =
      Ry ((RE w).mobius y) j:=by simp [Rt]
     have h2:(Rt ((RE w).mobius y) w.length)[j]'(by rw [Jc];exact He)=w[j]'He:=by simp [hp]
     rw [<- h1,h2]
    unfold RU;rw [Hf x hx,Hf x₀ H8]
 obtain ⟨C₂,hC2_le,hC2_eq⟩:=Hd
 let G (x:ℝ):ℝ:=(RI w).indicator (fun z=>RM t n r w z-RU t q n r z) x
 let L3 (u:ℝ):ℝ:=∏ j∈L2,RU t q n (j-(m+2*RQ n+1)) u
 have Hg (x:ℝ):∏ j∈L2,RU t q n j x=L3 (RJ^[m+2*RQ n+1] x):=by
  dsimp only [L3];apply Qg rfl;intro j hj;have Hh:=(QS.mp hj).2;unfold RU;congr 2;unfold Ry;rw [<- Fb,show j-(m+2*RQ n+1)+(m+2*RQ n+1)=j by omega]
 have Hi:Measurable G:=((Ux t n r w).sub (Jm t q n r)).indicator H6
 have Hj (x:ℝ):|G x| <= 2:=by
  dsimp only [G];by_cases hx:x∈RI w
  . rw [Zy hx];unfold RM
    exact (W7 _ _).trans (by linarith [JV (((-1:ℝ)^r*t)*((w[r]?.getD 0:ℝ)/(2*log (n:ℝ)))) (((n-1:ℕ):ℝ)*RB w r ((RE (Rt (RJ^[w.length] x) (RQ n))).mobius (1/2))),Jd t q n r x])
  . rw [Zz hx,W5];norm_num
 have Hk:Measurable L3:=QA _ fun j _=>Jm t q n _
 have Hl (u:ℝ):|L3 u| <= 1:=by
  dsimp only [L3];rw [Qy];exact Qd (fun _ _=>KZ _) (fun j _=>Jd t q n _ u)
 have Hm:Integrable L3 μG:=ZS Hk.aestronglyMeasurable 1 (Ky _ fun u=>by rw [YF];exact Hl u)
 have Hn:IntegrableOn G (Ico (0:ℝ) 1) volume :=
  ZR vIcoLt Hi.aestronglyMeasurable 2 (Ky _ fun x=>by rw [YF];exact Hj x)
 have Ho:∫ x in Ico (0:ℝ) 1,|G x| <= 2*(volume (RI w)).toReal:=by
  have Hp:∀ x,|G x| <= (RI w).indicator (fun _=>(2:ℝ)) x:=by
   intro x;dsimp only [G];by_cases hx:x∈RI w
   . rw [Zy hx,Zy hx];unfold RM
     exact (W7 _ _).trans (by linarith [JV (((-1:ℝ)^r*t)*((w[r]?.getD 0:ℝ)/(2*log (n:ℝ)))) (((n-1:ℕ):ℝ)*RB w r ((RE (Rt (RJ^[w.length] x) (RQ n))).mobius (1/2))),Jd t q n r x])
   . rw [Zz hx,Zz hx,W5]
  calc
   _ <= ∫ x in Ico (0:ℝ) 1,(RI w).indicator (fun _=>(2:ℝ)) x :=
    K6 Hn.abs ((Kh vIco).indicator H6)
     ZV (fun x _=>Hp x)
   _ = ∫ _x in RI w,(2:ℝ):=by rw [Ka H6,ZB.mpr H5]
   _ = 2*(volume (RI w)).toReal:=by rw [K5,Wv,Fo];rfl
 have Hq:|(∫ o in Ico (0:ℝ) 1,
  (RI w).indicator (fun x =>
   (∏ j∈Finset.Ico (K0 q n) r,RR t q n j x)*(RM t n r w x-RU t q n r x) *
   (∏ j∈Finset.Ioc r (Km q n),RU t q n j x)) o) -
  (C₁*C₂)*(∫ o in Ico (0:ℝ) 1,G o*L3 (RJ^[m+2*RQ n+1] o))| <=
  (36*((2*RQ n+1:ℕ):ℝ)/(q*log (n:ℝ)))*(volume (RI w)).toReal:=by
  have Hr:IntegrableOn (fun o=>(RI w).indicator (fun x =>
   (∏ j∈Finset.Ico (K0 q n) r,RR t q n j x)*(RM t n r w x-RU t q n r x) *
   (∏ j∈Finset.Ioc r (Km q n),RU t q n j x)) o) (Ico (0:ℝ) 1) volume:=by
   have hm:Measurable (fun o=>(RI w).indicator (fun x =>
    (∏ j∈Finset.Ico (K0 q n) r,RR t q n j x)*(RM t n r w x-RU t q n r x) *
    (∏ j∈Finset.Ioc r (Km q n),RU t q n j x)) o) :=
    (((QA _ fun j _=>J8 hη0 (by omega) j).mul
     ((Ux t n r w).sub (Jm t q n r))).mul
     (QA _ fun j _=>Jm t q n j)).indicator H6
   refine ZR vIcoLt hm.aestronglyMeasurable 2 (Ky _ fun o=>?_);rw [YF];by_cases hα:o∈RI w
   . rw [Zy hα,W0,W0,Qy,Qy]
     have h1:∏ j∈Finset.Ico (K0 q n) r,|RR t q n j o| <= 1:=Qd (fun _ _=>KZ _) (fun j _=>Ja hη0 (by omega) j o)
     have h2:|RM t n r w o-RU t q n r o| <= 2:=by
      unfold RM;exact (W7 _ _).trans (by linarith [JV (((-1:ℝ)^r*t)*((w[r]?.getD 0:ℝ)/(2*log (n:ℝ)))) (((n-1:ℕ):ℝ)*RB w r ((RE (Rt (RJ^[w.length] o) (RQ n))).mobius (1/2))),Jd t q n r o])
     have h3:∏ j∈Finset.Ioc r (Km q n),|RU t q n j o| <= 1:=Qd (fun _ _=>KZ _) (fun j _=>Jd t q n j o)
     have Hs:(∏ j∈Finset.Ico (K0 q n) r,|RR t q n j o|)*|RM t n r w o-RU t q n r o| <= 2 :=
      (W9 h1 h2 (KZ _) Wt).trans_eq (Fi _)
     exact (W9 Hs h3 (Qe fun _ _=>KZ _) (by norm_num)).trans_eq (Fj _)
   . rw [Zz hα,W5];norm_num
  have Ht:IntegrableOn (fun o=>(C₁*C₂)*(G o*L3 (RJ^[m+2*RQ n+1] o))) (Ico (0:ℝ) 1) volume:=by
   have hm:Measurable (fun o=>(C₁*C₂)*(G o*L3 (RJ^[m+2*RQ n+1] o))) :=
    ZZ.mul (Hi.mul (Hk.comp (Xr _)))
   refine ZR vIcoLt hm.aestronglyMeasurable 2 (Ky _ fun o=>?_);rw [YF,W0,W0,W0];have hc:|C₁| * |C₂| <= 1:=(W9 hC1_le hC2_le (KZ _) Wt).trans_eq (Fi _)
   have Hu:|G o| * |L3 (RJ^[m+2*RQ n+1] o)| <= 2 :=
    (W9 (Hj o) (Hl _) (KZ _) (by norm_num)).trans_eq (Fj _)
   exact (W9 hc Hu (Wa (KZ _) (KZ _)) Wt).trans_eq (Fi _)
  rw [<- Kj,<- Kn Hr Ht]
  let L4 (k:ℕ):Set ℝ:=RI w∩{o:ℝ | q*log (n:ℝ)<(Ry o k:ℝ)}
  have Hv (k:ℕ):MeasurableSet (L4 k) :=
   H6.inter (ZX ZZ ((ZM (f:=((↑):ℕ->ℝ))).comp (Ue k)))
  have Hw (o:ℝ) :
   |(RI w).indicator (fun x =>
    (∏ j∈Finset.Ico (K0 q n) r,RR t q n j x)*(RM t n r w x-RU t q n r x) *
    (∏ j∈Finset.Ioc r (Km q n),RU t q n j x)) o -
    (C₁*C₂)*(G o*L3 (RJ^[m+2*RQ n+1] o))| <=
   ∑ k∈L1,(L4 k).indicator (fun _=>(2:ℝ)) o:=by
   by_cases hα:o∈RI w
   . rw [Zy hα,hC1_eq o hα,H9 o,hC2_eq o hα,Hg o]
     have hGα:G o=RM t n r w o-RU t q n r o:=Zy hα _;rw [hGα]
     by_cases hgap:∃ k∈L1,o∈L4 k
     . obtain ⟨k₀,hk₀,hαk₀⟩:=hgap
       have Hx:C₁*(RM t n r w o-RU t q n r o)*(C₂*(∏ j∈L1,RU t q n j o)*L3 (RJ^[m+2*RQ n+1] o)) -
        C₁*C₂*((RM t n r w o-RU t q n r o)*L3 (RJ^[m+2*RQ n+1] o)) =
        C₁*C₂*(RM t n r w o-RU t q n r o)*L3 (RJ^[m+2*RQ n+1] o) *
         ((∏ j∈L1,RU t q n j o)-1):=by ring
       rw [Hx,W0,W0,W0,W0]
       have Hy:0<=∏ j∈L1,RU t q n j o∧∏ j∈L1,RU t q n j o<=1:=by
        refine ⟨Qe fun j _=>by unfold RU;linarith [(Ug t q n (Ry o j)).2],
         Qd (fun j _=>by unfold RU;linarith [(Ug t q n (Ry o j)).2])
          (fun j _=>by unfold RU;linarith [(Ug t q n (Ry o j)).1])⟩
       have Hz:|(∏ j∈L1,RU t q n j o)-1| <= 1:=by rw [W6];constructor <;> linarith
       have HA:|RM t n r w o-RU t q n r o| <= 2:=by rw [<- hGα];exact Hj o
       have Hs:|C₁| * |C₂| <= 1:=(W9 hC1_le hC2_le (KZ _) Wt).trans_eq (Fi _)
       have HB:|C₁| * |C₂| * |RM t n r w o-RU t q n r o| <= 2 :=
        (W9 Hs HA (KZ _) Wt).trans_eq (Fi _)
       have HC:|C₁| * |C₂| * |RM t n r w o-RU t q n r o| * |L3 (RJ^[m+2*RQ n+1] o)| <= 2 :=
        (W9 HB (Hl _) (KZ _) (by norm_num)).trans_eq (Fj _)
       have HD:|C₁| * |C₂| * |RM t n r w o-RU t q n r o| * |L3 (RJ^[m+2*RQ n+1] o)| *
        |(∏ j∈L1,RU t q n j o)-1| <= 2 :=
        (W9 HC Hz (KZ _) (by norm_num)).trans_eq (Fj _)
       have HE:2<=∑ k∈L1,(L4 k).indicator (fun _=>(2:ℝ)) o:=by
        have HF:=single_le_sum (f:=fun k=>(L4 k).indicator (fun _=>(2:ℝ)) o)
         (fun k _=>ZA (fun _ _=>by norm_num) o) hk₀
        rwa [Zy hαk₀] at HF
       exact HD.trans HE
     . push Not at hgap
       have HG:∏ j∈L1,RU t q n j o=1:=by
        apply prod_eq_one;intro k hk;have HH:=hgap k hk
        have HF:(Ry o k:ℝ)<=q*log (n:ℝ):=by
         by_contra Hh;push Not at Hh;exact HH ⟨hα,Hh⟩
        unfold RU Rd;rw [if_neg (fun h=>FX.mpr HF h.1),Fr]
       rw [HG,Fj,show C₁*(RM t n r w o-RU t q n r o)*(C₂*L3 (RJ^[m+2*RQ n+1] o)) -
        C₁*C₂*((RM t n r w o-RU t q n r o)*L3 (RJ^[m+2*RQ n+1] o))=0 by ring,W5]
       exact Qk fun k _=>ZA (fun _ _=>by norm_num) o
   . rw [Zz hα,show G o=0 from Zz hα _,Fv,Fu,FU,W5]
     exact Qk fun k _=>ZA (fun _ _=>by norm_num) o
  have HI:IntegrableOn (fun o=>∑ k∈L1,(L4 k).indicator (fun _=>(2:ℝ)) o) (Ico (0:ℝ) 1) volume :=
   Kf _ fun k _=>(Kh vIco).indicator (Hv k)
  calc
   _ <= ∫ o in Ico (0:ℝ) 1,
    |(RI w).indicator (fun x =>
     (∏ j∈Finset.Ico (K0 q n) r,RR t q n j x)*(RM t n r w x-RU t q n r x) *
     (∏ j∈Finset.Ioc r (Km q n),RU t q n j x)) o -
     (C₁*C₂)*(G o*L3 (RJ^[m+2*RQ n+1] o))| := Q4
   _ <= ∫ o in Ico (0:ℝ) 1,∑ k∈L1,(L4 k).indicator (fun _=>(2:ℝ)) o :=
    K6 (Hr.sub Ht).abs HI ZV fun o _=>Hw o
   _ = ∑ k∈L1,∫ o in Ico (0:ℝ) 1,(L4 k).indicator (fun _=>(2:ℝ)) o :=
    Ke _ fun k _=>(Kh vIco).indicator (Hv k)
   _ <= ∑ _k∈L1,(2*((18/(q*log (n:ℝ)))*(volume (RI w)).toReal)):=by
    apply Qa;intro k hk;have HJ:w.length<=k:=(QS.mp hk).2.1
    rw [Ka (Hv k),ZB.mpr (ZH.trans H5),
     K5,Wv,Fo]
    change 2*(volume (L4 k)).toReal<=_;exact Q0 (V3 H0.1 HJ H3) (by norm_num)
   _ <= (36*((2*RQ n+1:ℕ):ℝ)/(q*log (n:ℝ)))*(volume (RI w)).toReal:=by
    rw [Qb,Ww]
    have HK:L1.card<=2*RQ n+1:=by
     have HL:L1⊆Finset.Icc m (m+2*RQ n):=fun j hj=>by
      have:=(QS.mp hj).2;exact QO.mpr this
     exact (QI HL).trans (by rw [Yh];omega)
    have HM:(L1.card:ℝ)<=((2*RQ n+1:ℕ):ℝ):=by exact_mod_cast HK
    have HN:0<=(36/(q*log (n:ℝ)))*(volume (RI w)).toReal:=by positivity
    calc
     (L1.card:ℝ)*(2*(18/(q*log (n:ℝ))*(volume (RI w)).toReal))
      = (L1.card:ℝ)*((36/(q*log (n:ℝ)))*(volume (RI w)).toReal):=by ring
     _ <= ((2*RQ n+1:ℕ):ℝ)*((36/(q*log (n:ℝ)))*(volume (RI w)).toReal) :=
      Q1 HM HN
     _ = (36*((2*RQ n+1:ℕ):ℝ)/(q*log (n:ℝ)))*(volume (RI w)).toReal:=by ring
 have HO:∃ Φ:List ℕ->ℝ,∀ u,Ri u->u.length=m+RQ n->∀ x∈RI u,G x=Φ u:=by
  refine ⟨fun u=>if u.take m=w then
   Ψ (((-1:ℝ)^r*t)*((w[r]?.getD 0:ℝ)/(2*log (n:ℝ))))
    (((n-1:ℕ):ℝ)*RB w r ((RE (u.drop m)).mobius (1/2))) -
   (1-Rd t q n (w[r]?.getD 0))
   else 0,fun u hu hulen x hx=>?_⟩
  obtain ⟨y,hy,rfl⟩:=hx;have HP:=(V7 hu hy).2;dsimp only
  by_cases hpref:u.take m=w
  . rw [if_pos hpref]
    have HQ:(RE u).mobius y∈RI w:=by
     have HR:u=w ++ u.drop m:=by
      conv_lhs=>rw [<- WT m u]
      rw [hpref]
     have HS:Ri (u.drop m):=fun a ha=>hu a (WG ha)
     have HT:((RE (u.drop m)).c:ℝ)*y+((RE (u.drop m)).d:ℝ)≠0:=by
      have:(1:ℝ)<=((RE (u.drop m)).d:ℝ):=by exact_mod_cast UX HS
      have:=hy.1;positivity
     refine ⟨(RE (u.drop m)).mobius y,?_,?_⟩
     . cases hd:u.drop m with
       | nil=>simp [RE,Mat2N.one,Mat2N.mobius,hy]
       | cons a t'=>exact Xq (hd ▸ HS) hy
     . conv_rhs=>rw [HR,Jt,Mat2N.mobius_mul _ _ _ HT]
    dsimp only [G];rw [Zy HQ];congr 1
    . unfold RM
      have HU:Rt (RJ^[m] ((RE u).mobius y)) (RQ n)=u.drop m:=by
       apply WO
       . simp [Jc,WH,hulen]
       . intro i hi1 hi2
         have h1:(Rt (RJ^[m] ((RE u).mobius y)) (RQ n))[i]'hi1 =
          Ry ((RE u).mobius y) (m+i):=by
          simp [Rt,Ry,<- Fb,Fq]
         have h2:(Rt ((RE u).mobius y) u.length)[m+i]'(by rw [Jc];simp [Jc] at hi1;omega) =
          Ry ((RE u).mobius y) (m+i):=by simp [Rt]
         have h3:(Rt ((RE u).mobius y) u.length)[m+i]'(by rw [Jc];simp [Jc] at hi1;omega) =
          u[m+i]'(by simp [Jc] at hi1;omega):=by simp [HP]
         rw [h1,<- h2,h3];simp
      rw [HU]
    . unfold RU;congr 2
      have HV:r < w.length:=by have:=H0.2.1;omega
      have HW:r < u.length:=by omega
      have h1:(Rt ((RE u).mobius y) u.length)[r]'(by rw [Jc];exact HW) =
       Ry ((RE u).mobius y) r:=by simp [Rt]
      have h2:(Rt ((RE u).mobius y) u.length)[r]'(by rw [Jc];exact HW)=u[r]'HW:=by simp [HP]
      have h3:u[r]'HW=w[r]'HV:=by
       have:(u.take m)[r]'(by simp [WE (show m<=u.length by omega)];exact HV)=u[r]'HW:=by simp
       rw [<- this];simp [hpref]
      rw [<- h1,h2,h3];simp [HV]
  . rw [if_neg hpref]
    have HH:(RE u).mobius y∉RI w:=by
     intro HQ;obtain ⟨y',hy',hxy⟩:=HQ;have HX:=(V7 H0.1 hy').2;rw [hxy] at HX;apply hpref;rw [<- HP,<- HX];apply WO
     . simp [m,Jc,show m<=u.length by omega]
     . intro i hi1 hi2;simp [Rt]
    dsimp only [G];exact Zz HH _
 obtain ⟨ΦG,hΦG⟩:=HO;have HY:=VO (m+RQ n) (RQ n+1) hΦG Hn Hm
 have HZ:m+RQ n+(RQ n+1)=m+2*RQ n+1:=by omega
 rw [HZ] at HY
 have H00:|∫ u,L3 u ∂μG| <= 1 :=
  Q4.trans ((Kq Hm.abs (Ki 1) Hl).trans_eq (by rw [Kk,KS,Wx]))
 have H01:∫ u,|L3 u| ∂μG<=1 :=
  (Kq Hm.abs (Ki 1) Hl).trans_eq (by rw [Kk,KS,Wx])
 have H02:|∫ o in Ico (0:ℝ) 1,G o*L3 (RJ^[m+2*RQ n+1] o)| <=
  |∫ o in Ico (0:ℝ) 1,G o| + 16*(5/6:ℝ)^(RQ n+1)*(volume (RI w)).toReal:=by
  have h1:=(KY _ _).trans HY;rw [W0] at h1
  have h2:|∫ x in Ico (0:ℝ) 1,G x| * |∫ u,L3 u ∂μG| <= |∫ x in Ico (0:ℝ) 1,G x| :=
   (Q0 H00 (KZ _)).trans_eq (Fj _)
  have h3:8*(5/6:ℝ)^(RQ n+1)*(∫ x in Ico (0:ℝ) 1,|G x|)*(∫ u,|L3 u| ∂μG) <=
   16*(5/6:ℝ)^(RQ n+1)*(volume (RI w)).toReal:=by
   have H03:(∫ x in Ico (0:ℝ) 1,|G x|)*(∫ u,|L3 u| ∂μG)<=2*(volume (RI w)).toReal :=
    (W9 Ho H01 (Ks fun _=>KZ _) (by positivity)).trans_eq (Fj _)
   have:=Q0 H03 (by positivity:0<=8*(5/6:ℝ)^(RQ n+1))
   linarith
  linarith
 have H04:∫ o in Ico (0:ℝ) 1,G o=∫ x in RI w,(RM t n r w x-RU t q n r x):=by
  dsimp only [G];rw [Ka H6,ZB.mpr H5]
 let L5:ℝ:=((-1:ℝ)^r*t)*((w[r]?.getD 0:ℝ)/(2*log (n:ℝ)))
 have H05:|L5| <= |t| * q⁻¹^2:=by
  dsimp only [L5]
  rw [W0,W0,W2,W3,W4,Fy,Fi,W1,
   KT (Y5 (w[r]?.getD 0):(0:ℝ)<=(w[r]?.getD 0:ℝ)),
   KU (by positivity:0<2*log (n:ℝ))]
  have H06:(w[r]?.getD 0:ℝ)<=q⁻¹^2*log (n:ℝ):=H0.2.2.2.2.1 r (by have:=H0.2.1;omega)
  have H07:(w[r]?.getD 0:ℝ)/(2*log (n:ℝ))<=q⁻¹^2:=by
   rw [Wc (by positivity)];nlinarith [show (0:ℝ)<=q⁻¹^2*log (n:ℝ) by positivity]
  exact Q0 H07 (KZ t)
 have H08:∀ x∈RI w,RU t q n r x=RV L5:=by
  intro x hx;obtain ⟨y,hy,rfl⟩:=hx;have HX:=(V7 H0.1 hy).2
  have HV:r < w.length:=by have:=H0.2.1;omega
  have Hf:Ry ((RE w).mobius y) r=w[r]'HV:=by
   have h1:(Rt ((RE w).mobius y) w.length)[r]'(by rw [Jc];exact HV) =
    Ry ((RE w).mobius y) r:=by simp [Rt]
   have h2:(Rt ((RE w).mobius y) w.length)[r]'(by rw [Jc];exact HV)=w[r]'HV:=by simp [HX]
   rw [<- h1,h2]
  have H09:q*log (n:ℝ)<(w[r]'HV:ℝ):=by
   have:=H0.2.2.2.1;simpa [HV] using this
  have H0a:(w[r]'HV:ℝ)<=q⁻¹^2*log (n:ℝ):=by
   have:=H0.2.2.2.2.1 r HV;simpa [HV] using this
  unfold RU Rd;rw [Hf,if_pos ⟨H09,H0a⟩,sub_sub_cancel]
  have H0b:|t| * ((w[r]'HV:ℝ))/(2*log (n:ℝ))=|L5| := by
   dsimp only [L5];simp only [HV,Fg,Ff]
   rw [W0,W0,W2,W3,W4,Fy,Fi,W1,
    KT (Y5 (w[r]'HV):(0:ℝ)<=((w[r]'HV:ℕ):ℝ)),
    KU (by positivity:0<2*log (n:ℝ))];ring
  rw [H0b];rcases le_or_gt 0 L5 with h | h
  . rw [KT h]
  . rw [abs_of_neg h,Rx]
 have H0c:|∫ o in Ico (0:ℝ) 1,G o| <=
  ((|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2) +
   32*q⁻¹^4/(log (n:ℝ))^18)*(volume (RI w)).toReal:=by
  rw [H04];have H0d:volume (RI w) < ⊤:=(KO H5).trans_lt vIcoLt
  have H0e:IntegrableOn (RM t n r w) (RI w) volume :=
   ZR H0d (Ux t n r w).aestronglyMeasurable 1 (Ky _ fun _=>by rw [YF];exact JV _ _)
  have H0f:IntegrableOn (fun x=>Ψ L5 (((n-1:ℕ):ℝ)*RK x r)) (RI w) volume:=by
   have H0g:Measurable (fun x=>RK x r):=by
    unfold RK cfQ
    have H0h (k:ℕ):Measurable (fun x:ℝ=>((RE (Rt x k)).d:ℝ)):=by
     have H0i:Measurable (fun x:ℝ=>(fun i:Fin k=>Ry x i.1)) :=
      K2 _ fun i=>Ue i.1
     let g:(Fin k->ℕ)->ℝ:=fun v=>((RE (List.ofFn v)).d:ℝ)
     have H0j:(fun x:ℝ=>((RE (Rt x k)).d:ℝ))=g∘(fun x:ℝ=>(fun i:Fin k=>Ry x i.1)):=by
      ext x;dsimp only [g,Function.comp_apply]
      have H0k:Rt x k=List.ofFn (fun i:Fin k=>Ry x i.1):=by
       apply WO <;> simp [Rt]
      rw [H0k]
     rw [H0j];exact (ZM (f:=g)).comp H0i
    exact ((H0h (r+1)).add ((H0h r).mul (Xr (r+1)))).inv
   exact ZR H0d ((J3 L5).measurable.comp (ZZ.mul H0g)).aestronglyMeasurable 1
    (Ky _ fun _=>by rw [YF];exact JV _ _)
  have H0l:IntegrableOn (RU t q n r) (RI w) volume :=
   ZR H0d (Jm t q n r).aestronglyMeasurable 1 (Ky _ fun _=>by rw [YF];exact Jd _ _ _ _ _)
  have H0m:∫ x in RI w,(RM t n r w x-RU t q n r x) =
   (∫ x in RI w,(RM t n r w x-Ψ L5 (((n-1:ℕ):ℝ)*RK x r))) +
   ((∫ x in RI w,Ψ L5 (((n-1:ℕ):ℝ)*RK x r))-(volume (RI w)).toReal*RV L5):=by
   have H0n:∫ x in RI w,RU t q n r x=(volume (RI w)).toReal*RV L5:=by
    rw [K9 H6 H08,K5,Wv];rfl
   rw [Kn H0e H0l,Kn H0e H0f,H0n];ring
  rw [H0m]
  have H0o:|∫ x in RI w,(RM t n r w x-Ψ L5 (((n-1:ℕ):ℝ)*RK x r))| <=
   ((|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2))*(volume (RI w)).toReal:=by
   have H0p:∀ᵐ x ∂(volume.restrict (RI w)),Irrational x:=by
    have H0q:(volume:Measure ℝ) {x:ℝ | ¬ Irrational x}=0 :=
     KP (fun x hx=>by simpa [Irrational] using hx) (Set.Countable.measure_zero (ZG _) _)
    rw [ae_iff,KR H6];exact KP ZH H0q
   calc
    _ <= ∫ x in RI w,|RM t n r w x-Ψ L5 (((n-1:ℕ):ℝ)*RK x r)| := Q4
    _ <= ∫ _x in RI w,((|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2)):=by
     apply K8 (H0e.sub H0f).abs (Kh H0d.ne)
     filter_upwards [Kx H6,H0p] with x hx hirr
     obtain ⟨y,hy,rfl⟩:=hx;have hT:=(V7 H0.1 hy).1
     have H0r:Irrational y:=by rw [<- hT];exact Xt hirr w.length
     let v:=Rt y (RQ n)
     have hv:Ri v:=Uj H0r hy (RQ n);have H0s:v.length=RQ n:=Jc y (RQ n);have H0t:(RE v).mobius (RJ^[RQ n] y)=y:=UI H0r hy (RQ n);have H0u:RJ^[RQ n] y∈Ioo (0:ℝ) 1:=XZ H0r hy (RQ n)
     have H0v:((RE v).c:ℝ)*RJ^[RQ n] y+((RE v).d:ℝ)≠0:=by
      have:(1:ℝ)<=((RE v).d:ℝ):=by exact_mod_cast UX hv
      have:=H0u.1;positivity
     have H0w:(RE w).mobius y=(RE (w ++ v)).mobius (RJ^[RQ n] y):=by
      rw [Jt,Mat2N.mobius_mul _ _ _ H0v,H0t]
     have H0x:=U5 H0.1 hv (r:=r) (by have:=H0.2.1;omega) H0u;rw [<- H0w,H0s] at H0x;dsimp only [Pi.sub_apply];unfold RM;rw [hT]
     refine (Rm L5 _ _).trans ?_
     have H0y:|((n-1:ℕ):ℝ)*RB w r ((RE v).mobius (1/2)) -
      ((n-1:ℕ):ℝ)*RK ((RE w).mobius y) r| =
      ((n-1:ℕ):ℝ)*|RK ((RE w).mobius y) r-RB w r ((RE v).mobius (1/2))| := by
      rw [<- FJ,W0,KT (Y5 _),KX]
     rw [H0y];have H0z:=H0.2.2.2.2.2.2.1
     have H0A:0<((RE w).d:ℝ)^2:=by
      have:(1:ℝ)<=((RE w).d:ℝ):=by exact_mod_cast UX H0.1
      positivity
     have H0B:((n-1:ℕ):ℝ)*(((RE (w.take r)).d:ℝ)/(((RE w).d:ℝ)^2*(2:ℝ)^(RQ n/2))) <=
      (log (n:ℝ))^20/(2:ℝ)^(RQ n/2):=by
      have H0C:((n-1:ℕ):ℝ)<=(n:ℝ):=by exact_mod_cast Yv n 1
      have H0D:(n:ℝ)*((RE (w.take r)).d:ℝ)/((RE w).d:ℝ)^2<=(log (n:ℝ))^20:=by
       rw [Wc H0A]
       have:=(Wc (by unfold RP;positivity:0 < RP n)).mp H0z
       unfold RP at this;linarith
      calc
       _ = (((n-1:ℕ):ℝ)*((RE (w.take r)).d:ℝ)/((RE w).d:ℝ)^2)/(2:ℝ)^(RQ n/2):=by ring
       _ <= ((n:ℝ)*((RE (w.take r)).d:ℝ)/((RE w).d:ℝ)^2)/(2:ℝ)^(RQ n/2):=by
        apply Q2 _ (by positivity);exact Q2 (Q1 H0C (Y5 _)) H0A.le
       _ <= (log (n:ℝ))^20/(2:ℝ)^(RQ n/2):=Q2 H0D (by positivity)
     calc
      |L5| * (((n-1:ℕ):ℝ)*|RK ((RE w).mobius y) r-RB w r ((RE v).mobius (1/2))|)
       <= (|t| * q⁻¹^2)*(((n-1:ℕ):ℝ)*(((RE (w.take r)).d:ℝ)/(((RE w).d:ℝ)^2*(2:ℝ)^(RQ n/2)))) :=
        W9 H05 (Q0 H0x (Y5 _)) (by positivity) (by positivity)
      _ <= (|t| * q⁻¹^2)*((log (n:ℝ))^20/(2:ℝ)^(RQ n/2)) :=
       Q0 H0B (by positivity)
      _ = (|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2):=by ring
    _ = ((|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2))*(volume (RI w)).toReal:=by
     rw [K5,Wv,Fo];rfl
  have H0E:|(∫ x in RI w,Ψ L5 (((n-1:ℕ):ℝ)*RK x r))-(volume (RI w)).toReal*RV L5| <=
   (32*q⁻¹^4/(log (n:ℝ))^18)*(volume (RI w)).toReal:=by
   have H0F:=VD H0.1 (r:=r) (by have:=H0.2.1;omega) (by omega:2<=n)
    (Rg L5) (J3 L5) (JV L5)
   rw [show (∫ u in Ioo (0:ℝ) 1,Ψ L5 u)=RV L5 from rfl] at H0F;refine H0F.trans (Q1 ?_ H4);have H0G:=Xh hη0 hη1 H1 H0
   have H0H:(0:ℝ)<((RE (w.take r)).d:ℝ):=by
    exact_mod_cast UX (fun a ha=>H0.1 a (WF ha))
   have H0I:(n:ℝ)/2<=((n-1:ℕ):ℝ):=by
    rw [Y6 (by omega:1<=n)];push_cast
    have:(16:ℝ)<=(n:ℝ):=by exact_mod_cast hn
    linarith
   have H0J:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast (show 0 < n-1 by omega)
   calc
    4*((RE w).d:ℝ)^2/(((n-1:ℕ):ℝ)*((RE (w.take r)).d:ℝ))
     <= 4*(4*q⁻¹^4*(n:ℝ)*((RE (w.take r)).d:ℝ)/(log (n:ℝ))^18) /
      (((n:ℝ)/2)*((RE (w.take r)).d:ℝ)):=by
      have H0K:4*((RE w).d:ℝ)^2<=4*(4*q⁻¹^4*(n:ℝ)*((RE (w.take r)).d:ℝ)/(log (n:ℝ))^18) :=
       Q0 H0G (by norm_num)
      have HT:((n:ℝ)/2)*((RE (w.take r)).d:ℝ)<=((n-1:ℕ):ℝ)*((RE (w.take r)).d:ℝ) :=
       Q1 H0I H0H.le
      exact Wj (by positivity) H0K (by positivity) HT
    _ = 32*q⁻¹^4/(log (n:ℝ))^18:=by
     have H0L:(0:ℝ)<(n:ℝ):=by exact_mod_cast (show 0 < n by omega)
     field_simp [H0L.ne',H0H.ne',H2.ne'];ring
  exact ((KV _ _).trans (W8 H0o H0E)).trans_eq (by ring)
 have H0M:|C₁*C₂| <= 1:=by rw [W0];exact (W9 hC1_le hC2_le (KZ _) Wt).trans_eq (Fi _)
 have H0N:|(C₁*C₂)*∫ o in Ico (0:ℝ) 1,G o*L3 (RJ^[m+2*RQ n+1] o)| <=
  (16*(5/6:ℝ)^(RQ n+1) +
   (|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2) +
   32*q⁻¹^4/(log (n:ℝ))^18)*(volume (RI w)).toReal:=by
  rw [W0];have h1:=(W9 H0M H02 (KZ _) Wt).trans_eq (Fi _);linarith
 have H0O:=KY
  (∫ o in Ico (0:ℝ) 1,(RI w).indicator (fun x =>
   (∏ j∈Finset.Ico (K0 q n) r,RR t q n j x)*(RM t n r w x-RU t q n r x) *
   (∏ j∈Finset.Ioc r (Km q n),RU t q n j x)) o)
  ((C₁*C₂)*∫ o in Ico (0:ℝ) 1,G o*L3 (RJ^[m+2*RQ n+1] o))
 linarith
theorem Jz {t q:ℝ} (hη0:0 < q) (hη1:q<=1/16) :
 Tendsto (fun n:ℕ =>
  (∫ o in Ico (0:ℝ) 1,∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o) -
  (∫ o in Ico (0:ℝ) 1,∏ r∈Finset.Icc (K0 q n) (Km q n),RU t q n r o))
  atTop (𝓝 0):=by
 let L0 (n:ℕ):ℝ :=
  (40/(q*Rl)) *
   (36*((2*RQ n+1:ℕ):ℝ)/(q*log (n:ℝ)) +
    16*(5/6:ℝ)^(RQ n+1) +
    (|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2) +
    32*q⁻¹^4/(log (n:ℝ))^18)
 have H0:Tendsto (fun n:ℕ=>log (n:ℝ)) atTop atTop :=
  YN.comp KB
 have H1:Tendsto RQ atTop atTop:=by
  rw [KC];intro M
  have h1:∀ᶠ n:ℕ in atTop,(M:ℝ)<=80*log (log (n:ℝ)) :=
   ((YN.comp H0).const_mul_atTop (by norm_num)).eventually (Ku _)
  obtain ⟨n₀,hn₀⟩:=Kw.mp h1
  exact ⟨n₀,fun n hn=>by unfold RQ;have:=Yc (hn₀ n hn);omega⟩
 have H2:Tendsto L0 atTop (𝓝 0):=by
  have H3:Tendsto (fun n:ℕ=>36*((2*RQ n+1:ℕ):ℝ)/(q*log (n:ℝ))) atTop (𝓝 0):=by
   have H4:Tendsto (fun x:ℝ=>(160*log x+5)/x) atTop (𝓝 0):=by
    have H5:∀ᶠ x:ℝ in atTop,‖(160*log x+5)/x‖<=325/sqrt x:=by
     filter_upwards [Ku (4:ℝ)] with x hx
     have H6:0 < x:=by linarith
     have H7:log x<=2*sqrt x:=by
      have h1:=Z1 (Zc.mpr H6)
      have h2:log x=2*log (sqrt x):=by
       conv_lhs=>rw [<- Ze H6.le]
       rw [YR];ring
      linarith
     have H8:1<=sqrt x:=by rw [Zg (by norm_num) H6.le];linarith
     have H9:0<=160*log x+5:=by linarith [YP (by linarith:(1:ℝ)<=x)]
     rw [YF,KT (Wb H9 H6.le),Wh H6 (Zc.mpr H6)];have Ha:sqrt x*sqrt x=x:=Zf H6.le;nlinarith
    have Hb:Tendsto sqrt atTop atTop:=by
     rw [KC];intro M;refine ⟨max 0 M^2,fun x hx=>(WD 0 M).trans (Zh hx)⟩
    exact KD.mpr (Q8 Kz
     (by simpa [Wy] using (KA.comp Hb).const_mul 325)
     (Fh fun _=>FH _) H5)
   have Hc:∀ᶠ n:ℕ in atTop,
    36*((2*RQ n+1:ℕ):ℝ)/(q*log (n:ℝ)) <=
     (36/q)*((160*log (log (n:ℝ))+5)/log (n:ℝ)):=by
    filter_upwards [H0.eventually (Ku (4:ℝ))] with n hlog
    have Hd:0 < log (n:ℝ):=by linarith
    have He:0<=log (log (n:ℝ)):=YP (by linarith)
    have Hf:((2*RQ n+1:ℕ):ℝ)<=160*log (log (n:ℝ))+5:=by
     unfold RQ;push_cast;linarith [Ya (by positivity:0<=80*log (log (n:ℝ)))]
    rw [show (36/q)*((160*log (log (n:ℝ))+5)/log (n:ℝ)) =
     36*(160*log (log (n:ℝ))+5)/(q*log (n:ℝ)) by ring]
    exact Q2 (Q0 Hf (by norm_num)) (by positivity)
   exact Q8 Kz
    (by simpa using (H4.comp H0).const_mul (36/q))
    (H0.eventually (Ku (1:ℝ)) |>.mono fun n h=>Wb (by positivity) (by positivity)) Hc
  have Hg:Tendsto (fun n:ℕ=>16*(5/6:ℝ)^(RQ n+1)) atTop (𝓝 0):=by
   have h1:Tendsto (fun n:ℕ=>(5/6:ℝ)^(RQ n+1)) atTop (𝓝 0) :=
    (KE (by norm_num) (by norm_num)).comp
     ((tendsto_add_atTop_nat 1).comp H1)
   simpa using h1.const_mul 16
  have Hh:Tendsto (fun n:ℕ=>(|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2)) atTop (𝓝 0):=by
   have Hi:(1/2:ℝ)<=log 2:=by
    have h:=Z1 (by norm_num:(0:ℝ)<1/2);rw [YW one_ne_zero (by norm_num),YV,zero_sub] at h;linarith
   have Hj:∀ᶠ n:ℕ in atTop,
    (|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2)<=(|t| * q⁻¹^2)/log (n:ℝ):=by
    filter_upwards [H0.eventually (Ku (16:ℝ))] with n hlog
    have Hd:0 < log (n:ℝ):=by linarith
    have Hk:(log (n:ℝ))^21<=(2:ℝ)^(RQ n/2):=by
     have Hl:21*log (log (n:ℝ))<=((RQ n/2:ℕ):ℝ)*log 2:=by
      have h1:80*log (log (n:ℝ))<(RQ n:ℝ):=by
       unfold RQ;push_cast;exact Yb _
      have h2:(RQ n:ℝ)-1<=2*((RQ n/2:ℕ):ℝ):=by
       have:RQ n<=2*(RQ n/2)+1:=by omega
       have:(RQ n:ℝ)<=2*((RQ n/2:ℕ):ℝ)+1:=by exact_mod_cast this
       linarith
      have Hm:(2:ℝ)<=log (log (n:ℝ)):=by
       have Hn:exp 2<=16:=by
        have h2:2<=4*log 2:=by linarith
        have h3:exp (4*log 2)=16:=by
         rw [show (4:ℝ)*log 2=((4:ℕ):ℝ)*log 2 by norm_num,
          Z7,Z8 (by norm_num)];norm_num
        exact (Z9.mpr h2).trans_eq h3
       exact (Z0 Hd).mpr (Hn.trans hlog)
      have Ho:(7/12:ℝ)<=log 2:=by
       have Hp:(1/3:ℝ)<=log (3/2):=by
        have:=Z1 (by norm_num:(0:ℝ)<2/3)
        rw [show (2/3:ℝ)=(3/2)⁻¹ by norm_num,YT] at this;linarith
       have Hq:(1/4:ℝ)<=log (4/3):=by
        have:=Z1 (by norm_num:(0:ℝ)<3/4)
        rw [show (3/4:ℝ)=(4/3)⁻¹ by norm_num,YT] at this;linarith
       have Ha:log (2:ℝ)=log (3/2)+log (4/3):=by
        rw [<- YS (by norm_num) (by norm_num)];norm_num
       linarith
      nlinarith
     have Hr:log ((log (n:ℝ))^21)=21*log (log (n:ℝ)):=by
      rw [YR];ring
     have Hs:log ((2:ℝ)^(RQ n/2))=((RQ n/2:ℕ):ℝ)*log 2:=by
      rw [YR]
     exact (YY (FE Hd 21) (by positivity)).mp (by linarith)
    rw [Wh (by positivity) Hd]
    calc
     (|t| * q⁻¹^2*(log (n:ℝ))^20)*log (n:ℝ)
      = (|t| * q⁻¹^2)*(log (n:ℝ))^21:=by ring
     _ <= (|t| * q⁻¹^2)*(2:ℝ)^(RQ n/2):=Q0 Hk (by positivity)
   have Ht:Tendsto (fun n:ℕ=>(|t| * q⁻¹^2)/log (n:ℝ)) atTop (𝓝 0):=by
    have h1:=(KA.comp H0).const_mul (|t| * q⁻¹^2);simp only [Fu] at h1;simpa [Wy] using h1
   exact Q8 Kz Ht
    (Fh fun _=>by positivity) Hj
  have Hu:Tendsto (fun n:ℕ=>32*q⁻¹^4/(log (n:ℝ))^18) atTop (𝓝 0):=by
   have h1:Tendsto (fun n:ℕ=>((log (n:ℝ))⁻¹)^18) atTop (𝓝 0):=by
    simpa using (KA.comp H0).pow 18
   have h2:=h1.const_mul (32*q⁻¹^4);simp only [Fu] at h2;simpa [Wy,inv_pow] using h2
  have Hv:=(((H3.add Hg).add Hh).add Hu).const_mul (40/(q*Rl));simp only [Fs,Fu] at Hv;exact Hv
 have H5:∀ᶠ n:ℕ in atTop,
  |(∫ o in Ico (0:ℝ) 1,∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o) -
   (∫ o in Ico (0:ℝ) 1,∏ r∈Finset.Icc (K0 q n) (Km q n),RU t q n r o)| <= L0 n:=by
  filter_upwards [Ku 16,H0.eventually (Ku (max (4/q) Rl)),
   VN hη0 hη1] with n hn hlog_both hdom
  have Hw:4/q<=log (n:ℝ):=(WC _ _).trans hlog_both;have Hx:Rl<=log (n:ℝ):=(WD _ _).trans hlog_both;have Hy:0 < log (n:ℝ):=Fl (by positivity) Hw
  have Hz:1<=q*log (n:ℝ):=by
   have:=Q0 Hw hη0.le;rw [WA _ hη0.ne'] at this;linarith
  have HA:IntegrableOn (fun o=>∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o) (Ico (0:ℝ) 1) volume :=
   ZR vIcoLt
    (QA _ fun r _=>J8 hη0 (by omega) r).aestronglyMeasurable 1
    (Ky _ fun o=>by rw [YF,Qy];exact Qd (fun _ _=>KZ _) (fun r _=>Ja hη0 (by omega) r o))
  have HB:IntegrableOn (fun o=>∏ r∈Finset.Icc (K0 q n) (Km q n),RU t q n r o) (Ico (0:ℝ) 1) volume :=
   ZR vIcoLt
    (QA _ fun r _=>Jm t q n r).aestronglyMeasurable 1
    (Ky _ fun o=>by rw [YF,Qy];exact Qd (fun _ _=>KZ _) (fun r _=>Jd t q n r o))
  rw [<- Kn HA HB]
  have HC (o:ℝ) :
   (∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o)-(∏ r∈Finset.Icc (K0 q n) (Km q n),RU t q n r o) =
   ∑ r∈Finset.Icc (K0 q n) (Km q n),∑ w∈Js n q r,
    (RI w).indicator (fun x =>
     (∏ j∈Finset.Ico (K0 q n) r,RR t q n j x)*(RM t n r w x-RU t q n r x) *
     (∏ j∈Finset.Ioc r (Km q n),RU t q n j x)) o:=by
   rw [XG];apply Qf rfl;intro r _
   have HD:RR t q n r o-RU t q n r o =
    ∑ w∈Js n q r,(RI w).indicator (fun x=>RM t n r w x-RU t q n r x) o:=by
    unfold RR;ring
   rw [HD,Qw,Qx];apply Qf rfl;intro w _
   by_cases hα:o∈RI w <;> simp [hα]
  have HE (r:ℕ) (w:List ℕ) (hw:w∈Js n q r) :
   IntegrableOn (fun o=>(RI w).indicator (fun x =>
    (∏ j∈Finset.Ico (K0 q n) r,RR t q n j x)*(RM t n r w x-RU t q n r x) *
    (∏ j∈Finset.Ioc r (Km q n),RU t q n j x)) o) (Ico (0:ℝ) 1) volume:=by
   have hm:Measurable (fun o=>(RI w).indicator (fun x =>
    (∏ j∈Finset.Ico (K0 q n) r,RR t q n j x)*(RM t n r w x-RU t q n r x) *
    (∏ j∈Finset.Ioc r (Km q n),RU t q n j x)) o) :=
    (((QA _ fun j _=>J8 hη0 (by omega) j).mul
     ((Ux t n r w).sub (Jm t q n r))).mul
     (QA _ fun j _=>Jm t q n j)).indicator
     (XK ((Ut hη0 (by omega)).mp hw).1)
   refine ZR vIcoLt hm.aestronglyMeasurable 2 (Ky _ fun o=>?_);rw [YF];by_cases hα:o∈RI w
   . rw [Zy hα,W0,W0,Qy,Qy]
     have h1:∏ j∈Finset.Ico (K0 q n) r,|RR t q n j o| <= 1:=Qd (fun _ _=>KZ _) (fun j _=>Ja hη0 (by omega) j o)
     have h2:|RM t n r w o-RU t q n r o| <= 2:=by
      unfold RM;exact (W7 _ _).trans (by linarith [JV (((-1:ℝ)^r*t)*((w[r]?.getD 0:ℝ)/(2*log (n:ℝ)))) (((n-1:ℕ):ℝ)*RB w r ((RE (Rt (RJ^[w.length] o) (RQ n))).mobius (1/2))),Jd t q n r o])
     have h3:∏ j∈Finset.Ioc r (Km q n),|RU t q n j o| <= 1:=Qd (fun _ _=>KZ _) (fun j _=>Jd t q n j o)
     have HF:(∏ j∈Finset.Ico (K0 q n) r,|RR t q n j o|)*|RM t n r w o-RU t q n r o| <= 2 :=
      (W9 h1 h2 (KZ _) Wt).trans_eq (Fi _)
     exact (W9 HF h3 (Qe fun _ _=>KZ _) (by norm_num)).trans_eq (Fj _)
   . rw [Zz hα,W5];norm_num
  simp_rw [HC];rw [Ke _ (fun r _=>Kf _ fun w hw=>HE r w hw)]
  let L1:ℝ:=36*((2*RQ n+1:ℕ):ℝ)/(q*log (n:ℝ)) +
   16*(5/6:ℝ)^(RQ n+1) +
   (|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2) +
   32*q⁻¹^4/(log (n:ℝ))^18
  have HG:0<=L1:=by dsimp [L1];positivity
  have HH (r:ℕ):∑ w∈Js n q r,(volume (RI w)).toReal<=4/(q*log (n:ℝ)):=by
   have HI:Set.PairwiseDisjoint (Js n q r:Set (List ℕ)) RI:=fun w₁ h1 w₂ h2 hne =>
    X3 ((Ut hη0 (by omega)).mp h1) ((Ut hη0 (by omega)).mp h2) hne
   have HJ:(⋃ w∈Js n q r,RI w)⊆Ioo (0:ℝ) 1∩{o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}:=by
    intro x hx;obtain ⟨w,hw,hxw⟩:=Set.mem_iUnion₂.mp hx;have HK:=(Ut hη0 (by omega)).mp hw;refine ⟨UJ HK.1 hxw,?_⟩;obtain ⟨y,hy,rfl⟩:=hxw;have HL:=(V7 HK.1 hy).2
    have HM:r < w.length:=by have:=HK.2.1;omega
    have HN:Ry ((RE w).mobius y) r=w[r]'HM:=by
     have h1:(Rt ((RE w).mobius y) w.length)[r]'(by rw [Jc];exact HM) =
      Ry ((RE w).mobius y) r:=by simp [Rt]
     have h2:(Rt ((RE w).mobius y) w.length)[r]'(by rw [Jc];exact HM)=w[r]'HM:=by simp [HL]
     rw [<- h1,h2]
    have HO:=HK.2.2.2.1;simp only [HM,Fg,Ff] at HO;change q*log (n:ℝ)<(Ry ((RE w).mobius y) r:ℝ);rw [HN];exact HO
   have HP:∑ w∈Js n q r,(volume (RI w)).toReal =
    (volume (⋃ w∈Js n q r,RI w)).toReal:=by
    rw [measure_biUnion_finset HI (fun w hw=>XK ((Ut hη0 (by omega)).mp hw).1),
     Zw (fun w hw=>((KO (UJ ((Ut hη0 (by omega)).mp hw).1)).trans_lt
      vIooLt).ne)]
   rw [HP]
   have HQ:MeasurableSet {o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)} :=
    ZX ZZ ((ZM (f:=((↑):ℕ->ℝ))).comp (Ue r))
   have HR:MeasurableSet (Ioo (0:ℝ) 1∩{o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}) :=
    ZU.inter HQ
   have hvol_le_μG:(volume (Ioo (0:ℝ) 1∩{o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)})).toReal <=
    2*(μG {o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}).toReal:=by
    have h1:(volume (Ioo (0:ℝ) 1∩{o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)})).toReal =
     ∫ o in Ico (0:ℝ) 1,({o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}).indicator (fun _=>(1:ℝ)) o:=by
     rw [Q6,Ka HQ,
      ZC,K5,Wv,Fj];rfl
    rw [h1,Vm]
    have Hi:log 2<=1:=by linarith [Z1 (by norm_num:(0:ℝ)<2)]
    have HS:Integrable (({o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}).indicator (fun _=>(1:ℝ))) μG :=
     (Kg HQ).mpr (Kh (KM _ _))
    have HT:Integrable (fun o=>(log 2*(1+o)) *
     ({o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}).indicator (fun _=>(1:ℝ)) o) μG:=by
     refine ZT (HS.const_mul 2)
      ((show Measurable (fun o:ℝ=>log 2*(1+o)) by fun_prop).aestronglyMeasurable.mul HS.aestronglyMeasurable) ?_
     filter_upwards [JS] with o hα
     have Hd:0 < log 2:=YO (by norm_num)
     have H9:0<=({o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}).indicator (fun _=>(1:ℝ)) o :=
      ZA (fun _ _=>Wt) o
     rw [YF,W0,KT (by nlinarith [hα.1]),KT H9];exact Q1 (by nlinarith [hα.2]) H9
    calc
     _ <= ∫ o,2*({o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}).indicator (fun _=>(1:ℝ)) o ∂μG:=by
      apply Kr HT (HS.const_mul 2)
      filter_upwards [JS] with o hα
      have Hd:0 < log 2:=YO (by norm_num)
      have H9:0<=({o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}).indicator (fun _=>(1:ℝ)) o :=
       ZA (fun _ _=>Wt) o
      exact Q1 (by nlinarith [hα.2]) H9
     _ = 2*(μG {o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}).toReal:=by
      rw [Kj,Kd HQ,K5,Wv,Fj];rfl
   have HU:=Zu ((KO ZH).trans_lt vIooLt).ne (KO HJ);have hμ:=J0 Hz r
   have HV:2*(2/(q*log (n:ℝ)))=4/(q*log (n:ℝ)):=by ring
   linarith
  have HW:((Finset.Icc (K0 q n) (Km q n)).card:ℝ)<=10/Rl*log (n:ℝ):=by
   have h1:(Finset.Icc (K0 q n) (Km q n)).card<=Km q n+1:=by rw [Yh];omega
   have h2:(Km q n:ℝ)<=(1-q^2)/Rl*log (n:ℝ):=by
    unfold Km;exact Ya (Wb (by nlinarith) UG.le |> fun h=>Wa h Hy.le)
   have h3:(1:ℝ)<=1/Rl*log (n:ℝ):=by
    rw [Wz,one_le_div UG];exact Hx
   have HX:((Finset.Icc (K0 q n) (Km q n)).card:ℝ)<=(Km q n:ℝ)+1:=by exact_mod_cast h1
   have HY:(1-q^2)/Rl+1/Rl<=10/Rl:=by
    rw [<- FL];exact Q2 (by nlinarith) UG.le
   have Ha:=Q1 HY Hy.le;rw [FM] at Ha;linarith
  calc
   |∑ r∈Finset.Icc (K0 q n) (Km q n),∫ o in Ico (0:ℝ) 1,∑ w∈Js n q r,
    (RI w).indicator (fun x =>
     (∏ j∈Finset.Ico (K0 q n) r,RR t q n j x)*(RM t n r w x-RU t q n r x) *
     (∏ j∈Finset.Ioc r (Km q n),RU t q n j x)) o|
    <= ∑ r∈Finset.Icc (K0 q n) (Km q n),∑ w∈Js n q r,
     |∫ o in Ico (0:ℝ) 1,(RI w).indicator (fun x =>
      (∏ j∈Finset.Ico (K0 q n) r,RR t q n j x)*(RM t n r w x-RU t q n r x) *
      (∏ j∈Finset.Ioc r (Km q n),RU t q n j x)) o| := by
     refine (Q9 _ _).trans (Qa fun r _=>?_);rw [Ke _ fun w hw=>HE r w hw];exact Q9 _ _
   _ <= ∑ r∈Finset.Icc (K0 q n) (Km q n),∑ w∈Js n q r,L1*(volume (RI w)).toReal :=
    Qa fun r hr=>Qa fun w hw =>
     Xc hη0 hη1 hn Hw hdom (QO.mp hr).1 (QO.mp hr).2 hw
   _ <= ∑ _r∈Finset.Icc (K0 q n) (Km q n),(L1*(4/(q*log (n:ℝ)))):=by
    apply Qa;intro r _;rw [<- Qw];exact Q0 (HH r) HG
   _ = ((Finset.Icc (K0 q n) (Km q n)).card:ℝ)*(L1*(4/(q*log (n:ℝ)))):=by
    rw [Qb,Ww]
   _ <= (10/Rl*log (n:ℝ))*(L1*(4/(q*log (n:ℝ)))) :=
    Q1 HW (by positivity)
   _ = L0 n:=by dsimp [L0,L1];field_simp [Hy.ne',hη0.ne',UG.ne'];ring
 exact KD.mpr (Q8 Kz H2
  (Fh fun _=>FH _) H5)
lemma Vx {S:Set ℝ} (hS:MeasurableSet S) :
 (volume (Ico (0:ℝ) 1∩S)).toReal<=2*(μG S).toReal:=by
 have h1:(volume (Ico (0:ℝ) 1∩S)).toReal=∫ o in Ico (0:ℝ) 1,S.indicator (fun _=>(1:ℝ)) o:=by
  rw [Ka hS,ZC,K5,Wv,Fj];rfl
 rw [h1,Vm]
 have H0:log 2<=1:=by linarith [Z1 (by norm_num:(0:ℝ)<2)]
 have H1:Integrable (S.indicator (fun _=>(1:ℝ))) μG :=
  (Kg hS).mpr (Kh (KM _ _))
 have H2:Integrable (fun o=>(log 2*(1+o))*S.indicator (fun _=>(1:ℝ)) o) μG:=by
  refine ZT (H1.const_mul 2)
   ((show Measurable (fun o:ℝ=>log 2*(1+o)) by fun_prop).aestronglyMeasurable.mul H1.aestronglyMeasurable) ?_
  filter_upwards [JS] with o hα
  have H3:0 < log 2:=YO (by norm_num);have H4:0<=S.indicator (fun _=>(1:ℝ)) o:=ZA (fun _ _=>Wt) o;rw [YF,W0,KT (by nlinarith [hα.1]),KT H4];exact Q1 (by nlinarith [hα.2]) H4
 calc
  _ <= ∫ o,2*S.indicator (fun _=>(1:ℝ)) o ∂μG:=by
   apply Kr H2 (H1.const_mul 2)
   filter_upwards [JS] with o hα
   have H3:0 < log 2:=YO (by norm_num);have H4:0<=S.indicator (fun _=>(1:ℝ)) o:=ZA (fun _ _=>Wt) o;exact Q1 (by nlinarith [hα.2]) H4
  _ = 2*(μG S).toReal:=by
   rw [Kj,Kd hS,K5,Wv,Fj];rfl
lemma Xa {o:ℝ} (hα:Irrational o) (h01:o∈Ioo (0:ℝ) 1) {k:ℕ} (hk:1<=k) :
 (RH o (k-1))⁻¹/2<=(cfQ o k:ℝ)∧(cfQ o k:ℝ)<=(RH o (k-1))⁻¹:=by
 have H0:=JI hα h01 k;have hm:=XZ hα h01 k
 have H1:(RF o k:ℝ)<=(cfQ o k:ℝ):=by exact_mod_cast JB hα h01 k
 have hq:(1:ℝ)<=(cfQ o k:ℝ):=by exact_mod_cast RA hα h01 k
 have H2:RH o (k-1)=((cfQ o k:ℝ)+(RF o k:ℝ)*RJ^[k] o)⁻¹:=by
  unfold RH cfQ RF;rw [show k-1+1=k by omega];rw [FA] at H0;exact H0
 rw [H2,Fz];constructor
 . nlinarith [hm.2,Y5 (α:=ℝ) (RF o k)]
 . nlinarith [hm.1,Y5 (α:=ℝ) (RF o k)]
lemma JC (k:ℕ):Measurable (fun o:ℝ=>cfQ o k):=by
 unfold cfQ
 have H0:Measurable (fun o:ℝ=>(fun i:Fin k=>Ry o i.1)) :=
  K2 _ fun i=>Ue i.1
 have H1:(fun o:ℝ=>(RE (Rt o k)).d) =
  (fun v:Fin k->ℕ=>(RE (List.ofFn v)).d)∘(fun o:ℝ=>(fun i:Fin k=>Ry o i.1)):=by
  ext o;dsimp only [Function.comp_apply];congr 2;apply WO <;> simp [Rt]
 rw [H1];exact (ZM (f:=fun v:Fin k->ℕ=>(RE (List.ofFn v)).d)).comp H0
def Rz (n:ℕ) (q:ℝ):Set ℝ :=
 {o:ℝ |
  o∈Ioo (0:ℝ) 1 ∧
  Irrational o ∧
  (∀ r∈range (RX n),(Ry o r:ℝ)<=q⁻¹^2*log (n:ℝ)) ∧
  (∀ r∈range (K0 q n)∪Finset.Ioc (Km q n) (Kp q n),(Ry o r:ℝ)<=q*log (n:ℝ)) ∧
  (∀ r∈Finset.Icc (K0 q n) (Km q n),∀ s∈Finset.Icc (K0 q n) (Km q n),
   r < s->s < r+RT n->¬(q*log (n:ℝ)<(Ry o r:ℝ)∧q*log (n:ℝ)<(Ry o s:ℝ))) ∧
  ((Finset.Icc (K0 q n) (Km q n)).filter (fun r=>q*log (n:ℝ)<(Ry o r:ℝ))).card <=
   ⌈32/(q^2*Rl)⌉₊ ∧
  (n:ℝ)<(cfQ o (Kp q n):ℝ) ∧
  (cfQ o (Km q n):ℝ)<=(n:ℝ)*exp (-(q^2/2)*log (n:ℝ))}
lemma XF (n:ℕ) (q:ℝ):MeasurableSet (Rz n q):=by
 have H0 (r:ℕ):Measurable (fun o:ℝ=>(Ry o r:ℝ)) :=
  (ZM (f:=((↑):ℕ->ℝ))).comp (Ue r)
 have H1 (k:ℕ):Measurable (fun o:ℝ=>(cfQ o k:ℝ)) :=
  (ZM (f:=((↑):ℕ->ℝ))).comp (JC k)
 have H2:MeasurableSet {o:ℝ | Irrational o}:=by
  have:{o:ℝ | Irrational o}=(Set.range ((↑):ℚ->ℝ))ᶜ:=by ext o;simp [Irrational]
  rw [this];exact (ZG _).measurableSet.compl
 have H3:Measurable (fun o:ℝ =>
  ((Finset.Icc (K0 q n) (Km q n)).filter (fun r=>q*log (n:ℝ)<(Ry o r:ℝ))).card):=by
  have H4:(fun o:ℝ=>((Finset.Icc (K0 q n) (Km q n)).filter (fun r=>q*log (n:ℝ)<(Ry o r:ℝ))).card) =
   fun o=>∑ r∈Finset.Icc (K0 q n) (Km q n),if q*log (n:ℝ)<(Ry o r:ℝ) then 1 else 0:=by
   ext o;rw [QJ]
  rw [H4];exact Qz _ fun r _=>ZN (ZX ZZ (H0 r)) ZZ ZZ
 have H5:Rz n q =
  Ioo (0:ℝ) 1∩{o:ℝ | Irrational o} ∩
  (⋂ r∈(Finset.range (RX n):Set ℕ),{o:ℝ | (Ry o r:ℝ)<=q⁻¹^2*log (n:ℝ)}) ∩
  (⋂ r∈((range (K0 q n)∪Finset.Ioc (Km q n) (Kp q n):Finset ℕ):Set ℕ),{o:ℝ | (Ry o r:ℝ)<=q*log (n:ℝ)}) ∩
  (⋂ r∈(Finset.Icc (K0 q n) (Km q n):Set ℕ),⋂ s∈(Finset.Icc (K0 q n) (Km q n):Set ℕ),
   ⋂ (_ : r < s),⋂ (_ : s < r+RT n),
    ({o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}∩{o:ℝ | q*log (n:ℝ)<(Ry o s:ℝ)})ᶜ) ∩
  {o:ℝ | ((Finset.Icc (K0 q n) (Km q n)).filter (fun r=>q*log (n:ℝ)<(Ry o r:ℝ))).card<=⌈32/(q^2*Rl)⌉₊} ∩
  {o:ℝ | (n:ℝ)<(cfQ o (Kp q n):ℝ)} ∩
  {o:ℝ | (cfQ o (Km q n):ℝ)<=(n:ℝ)*exp (-(q^2/2)*log (n:ℝ))}:=by
  ext o;simp only [Rz,ZL,Set.mem_iInter,Set.mem_compl_iff,Finset.mem_coe,Set.mem_ofPred]
  tauto
 rw [H5]
 refine ((((((ZU.inter H2).inter
  (ZP (QN _) fun r _=>ZY (H0 r) ZZ)).inter
  (ZP (QN _) fun r _=>ZY (H0 r) ZZ)).inter
  (ZP (QN _) fun r _=>ZP (QN _) fun s _ =>
   ZQ fun _=>ZQ fun _ =>
    ((ZX ZZ (H0 r)).inter (ZX ZZ (H0 s))).compl)).inter
  (ZY H3 ZZ)).inter
  (ZX ZZ (H1 (Kp q n)))).inter
  (ZY (H1 (Km q n)) ZZ)
theorem V1 {q:ℝ} (hη0:0 < q) (hη1:q<=1/16) :
 ∀ᶠ n:ℕ in atTop,
  (volume (Ico (0:ℝ) 1 \ Rz n q)).toReal<=(80/Rl+30)*q:=by
 have H0:Tendsto (fun n:ℕ=>log (n:ℝ)) atTop atTop :=
  YN.comp KB
 have H1:=UG
 have H2:Tendsto (Kp q) atTop atTop:=by
  rw [KC];intro M
  have h1:∀ᶠ n:ℕ in atTop,(M:ℝ)<=(1+q^2)/Rl*log (n:ℝ) :=
   (H0.const_mul_atTop (by positivity)).eventually (Ku _)
  obtain ⟨n₀,hn₀⟩:=Kw.mp h1;exact ⟨n₀,fun n hn=>Yc (hn₀ n hn)⟩
 have H3:Tendsto (Km q) atTop atTop:=by
  rw [KC];intro M
  have h1:∀ᶠ n:ℕ in atTop,(M:ℝ)<=(1-q^2)/Rl*log (n:ℝ) :=
   (H0.const_mul_atTop (FD (by nlinarith) H1)).eventually (Ku _)
  obtain ⟨n₀,hn₀⟩:=Kw.mp h1;exact ⟨n₀,fun n hn=>Yc (hn₀ n hn)⟩
 have hε_pos:0 < q^2*Rl/4:=by positivity
 have H4:∀ᶠ n:ℕ in atTop,
  (μG {o:ℝ | q^2*Rl/4 < |(-log (RH o (Kp q n-1)))/(Kp q n:ℝ)-Rl|}).toReal<=q/4 :=
  ((JT hε_pos).comp H2).eventually (KL (by positivity))
 have H5:∀ᶠ n:ℕ in atTop,
  (μG {o:ℝ | q^2*Rl/4 < |(-log (RH o (Km q n-1)))/(Km q n:ℝ)-Rl|}).toReal<=q/4 :=
  ((JT hε_pos).comp H3).eventually (KL (by positivity))
 have H6:Tendsto (fun n:ℕ=>(72/(q^2*Rl))*(sqrt (log (n:ℝ))/log (n:ℝ))) atTop (𝓝 0):=by
  have H7:Tendsto (fun x:ℝ=>sqrt x/x) atTop (𝓝 0):=by
   have H8:Tendsto sqrt atTop atTop:=by
    rw [KC];intro M;refine ⟨max 0 M^2,fun x hx=>(WD 0 M).trans (Zh hx)⟩
   refine (KA.comp H8).congr' ?_
   filter_upwards [Ku (1:ℝ)] with x hx
   have H9:0 < sqrt x:=Zc.mpr (by linarith);rw [Function.comp_apply,FB,div_eq_div_iff H9.ne' (by linarith),Fi,Zf (by linarith)]
  simpa using (H7.comp H0).const_mul (72/(q^2*Rl))
 have Ha:∀ᶠ n:ℕ in atTop,
  (72/(q^2*Rl))*(sqrt (log (n:ℝ))/log (n:ℝ))<=q/2 :=
  H6.eventually (KL (by positivity))
 have Hb:∀ᶠ n:ℕ in atTop,max (16/(q^2*Rl)) (max (16/q^2) (4*Rl/q^2))<=log (n:ℝ) :=
  H0.eventually (Ku _)
 filter_upwards [Ku 16,Hb,H2.eventually (Ku 2),
  H3.eventually (Ku 2),H4,H5,Ha] with
  n hn hlogB hKp2 hKm2 hLp hLm hpair_le
 have Hc:0 < log (n:ℝ):=Fl (by positivity) ((WC _ _).trans hlogB);have hlog_η2:16/q^2<=log (n:ℝ):=((WC _ _).trans (WD _ _)).trans hlogB;have Hd:4*Rl/q^2<=log (n:ℝ):=((WD _ _).trans (WD _ _)).trans hlogB
 have He:1<=q*log (n:ℝ):=by
  have:16/q<=log (n:ℝ):=by
   have h1:16/q<=16/q^2:=Q3 (by norm_num) (by positivity) (by nlinarith);linarith
  have:=Q0 this hη0.le;rw [WA _ hη0.ne'] at this;linarith
 have Hf:1<=q⁻¹^2*log (n:ℝ):=by
  have:1<=q⁻¹:=(Wl hη0).mpr (by linarith)
  nlinarith [show (1:ℝ)<=log (n:ℝ) by nlinarith]
 let B1:Set ℝ:=⋃ r∈range (RX n),{o:ℝ | q⁻¹^2*log (n:ℝ)<(Ry o r:ℝ)}
 let B2:Set ℝ:=⋃ r∈range (K0 q n)∪Finset.Ioc (Km q n) (Kp q n),{o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}
 let L0:=((Finset.Icc (K0 q n) (Km q n)) ×ˢ (Finset.Icc (K0 q n) (Km q n))).filter (fun p=>p.1 < p.2∧p.2 < p.1+RT n)
 let B3:Set ℝ:=⋃ p∈L0,({o:ℝ | q*log (n:ℝ)<(Ry o p.1:ℝ)}∩{o:ℝ | q*log (n:ℝ)<(Ry o p.2:ℝ)})
 let B4:Set ℝ:={o:ℝ | ⌈32/(q^2*Rl)⌉₊<((Finset.Icc (K0 q n) (Km q n)).filter (fun r=>q*log (n:ℝ)<(Ry o r:ℝ))).card}
 let B5:Set ℝ:={o:ℝ | (cfQ o (Kp q n):ℝ)<=(n:ℝ)}
 let B6:Set ℝ:={o:ℝ | (n:ℝ)*exp (-(q^2/2)*log (n:ℝ))<(cfQ o (Km q n):ℝ)}
 have Hg (r:ℕ):Measurable (fun o:ℝ=>(Ry o r:ℝ)) :=
  (ZM (f:=((↑):ℕ->ℝ))).comp (Ue r)
 have Hh (k:ℕ):Measurable (fun o:ℝ=>(cfQ o k:ℝ)) :=
  (ZM (f:=((↑):ℕ->ℝ))).comp (JC k)
 have Hi:MeasurableSet B1:=ZO (QN _) fun r _=>ZX ZZ (Hg r);have Hj:MeasurableSet B2:=ZO (QN _) fun r _=>ZX ZZ (Hg r)
 have Hk:MeasurableSet B3:=ZO (QN _) fun p _ =>
  (ZX ZZ (Hg p.1)).inter (ZX ZZ (Hg p.2))
 have Hl:MeasurableSet B4:=by
  have Hm:Measurable (fun o:ℝ=>((Finset.Icc (K0 q n) (Km q n)).filter (fun r=>q*log (n:ℝ)<(Ry o r:ℝ))).card):=by
   have Hn:(fun o:ℝ=>((Finset.Icc (K0 q n) (Km q n)).filter (fun r=>q*log (n:ℝ)<(Ry o r:ℝ))).card) =
    fun o=>∑ r∈Finset.Icc (K0 q n) (Km q n),if q*log (n:ℝ)<(Ry o r:ℝ) then 1 else 0:=by
    ext o;rw [QJ]
   rw [Hn];exact Qz _ fun r _=>ZN (ZX ZZ (Hg r)) ZZ ZZ
  exact ZX ZZ Hm
 have Ho:MeasurableSet B5:=ZY (Hh (Kp q n)) ZZ;have Hp:MeasurableSet B6:=ZX ZZ (Hh (Km q n))
 have Hq:Ico (0:ℝ) 1 \ Rz n q ⊆
  ({(0:ℝ)}∪{o:ℝ | ¬ Irrational o})∪(Ico (0:ℝ) 1∩(B1∪B2∪B3∪B4∪B5∪B6)):=by
  intro o ⟨hαIco,hnotG⟩
  by_cases h0:o=0
  . left;left;exact h0
  . have hαIoo:o∈Ioo (0:ℝ) 1:=⟨Fm hαIco.1 (Ne.symm h0),hαIco.2⟩
    by_cases hirr:Irrational o
    . right;refine ⟨hαIco,?_⟩
      by_contra hnotU;apply hnotG
      simp only [Set.mem_union,not_or,B1,B2,B3,B4,B5,B6,L0,ZK,ZL,
       Set.mem_ofPred,QS,Finset.mem_product,not_exists,not_and,FX,not_le] at hnotU
      refine ⟨hαIoo,hirr,?_,?_,?_,?_,?_,?_⟩
      . intro r hr;exact hnotU.1.1.1.1.1 r hr
      . intro r hr;exact hnotU.1.1.1.1.2 r hr
      . intro r hr s hs hrs hgap ⟨h1,h2⟩
        exact not_le.mpr h2 (hnotU.1.1.1.2 (r,s) ⟨⟨hr,hs⟩,hrs,hgap⟩ h1)
      . exact hnotU.1.1.2
      . exact hnotU.1.2
      . exact hnotU.2
    . left;right;exact hirr
 have hμB1:(μG B1).toReal<=10*q:=by
  have h1:=KQ (μ:=μG) (range (RX n)) (fun r=>{o:ℝ | q⁻¹^2*log (n:ℝ)<(Ry o r:ℝ)});have h2:=Zu (Zx.mpr (fun _ _=>KN _ _)).ne h1;rw [Zw (fun _ _=>KM _ _)] at h2
  have Hr:(RX n:ℝ)<=5*log (n:ℝ):=by
   unfold RX;push_cast
   have h4:4<=log (n:ℝ):=by
    have:4<=16/q^2:=by rw [Wd (by positivity)];nlinarith
    linarith
   linarith [Yj (by positivity:0<=4*log (n:ℝ))]
  calc
   (μG B1).toReal<=∑ _r∈range (RX n),(2/(q⁻¹^2*log (n:ℝ))) :=
    h2.trans (Qa fun r _=>J0 Hf r)
   _ = (RX n:ℝ)*(2/(q⁻¹^2*log (n:ℝ))):=by rw [Qb,Qc,Ww]
   _ <= (5*log (n:ℝ))*(2/(q⁻¹^2*log (n:ℝ))):=Q1 Hr (by positivity)
   _ = 10*q^2:=by field_simp [Hc.ne',hη0.ne'];ring
   _ <= 10*q:=by nlinarith
 have hμB2:(μG B2).toReal<=(10/Rl)*q:=by
  have h1:=KQ (μ:=μG) (range (K0 q n)∪Finset.Ioc (Km q n) (Kp q n))
   (fun r=>{o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)})
  have h2:=Zu (Zx.mpr (fun _ _=>KN _ _)).ne h1;rw [Zw (fun _ _=>KM _ _)] at h2
  have Hs:((range (K0 q n)∪Finset.Ioc (Km q n) (Kp q n)).card:ℝ)<=5*q^2/Rl*log (n:ℝ):=by
   have Ht:(range (K0 q n)∪Finset.Ioc (Km q n) (Kp q n)).card<=K0 q n+(Kp q n-Km q n) :=
    (QY _ _).trans (by rw [Qc,Nat.card_Ioc])
   have Hu:(K0 q n:ℝ)<=q^2/Rl*log (n:ℝ):=Ya (by positivity);have Hv:(Kp q n:ℝ)<=(1+q^2)/Rl*log (n:ℝ):=Ya (by positivity)
   have Hw:(1-q^2)/Rl*log (n:ℝ)-1<(Km q n:ℝ):=by
    unfold Km;linarith [Yb ((1-q^2)/Rl*log (n:ℝ))]
   have Hx:(1:ℝ)<=q^2/Rl*log (n:ℝ):=by
    have:=Q0 Hd (by positivity:0<=q^2/Rl)
    have Hn:q^2/Rl*(4*Rl/q^2)=4:=by field_simp [hη0.ne',H1.ne']
    linarith
   have Hy:((Kp q n-Km q n:ℕ):ℝ)<=3*q^2/Rl*log (n:ℝ):=by
    by_cases hle:Km q n<=Kp q n
    . rw [Y6 hle]
      have:(Kp q n:ℝ)-(Km q n:ℝ)<=2*q^2/Rl*log (n:ℝ)+1:=by
       have Hn:(1+q^2)/Rl*log (n:ℝ)-(1-q^2)/Rl*log (n:ℝ) =
        2*q^2/Rl*log (n:ℝ):=by ring
       linarith
      have Hz:2*q^2/Rl*log (n:ℝ)+q^2/Rl*log (n:ℝ) =
       3*q^2/Rl*log (n:ℝ):=by ring
      linarith
    . rw [Nat.sub_eq_zero_of_le (by omega),Y8];positivity
   have HA:((range (K0 q n)∪Finset.Ioc (Km q n) (Kp q n)).card:ℝ)<=(K0 q n:ℝ)+((Kp q n-Km q n:ℕ):ℝ):=by
    exact_mod_cast Ht
   have HB:q^2/Rl*log (n:ℝ)+3*q^2/Rl*log (n:ℝ) <=
    5*q^2/Rl*log (n:ℝ):=by
    have HC:0<=q^2/Rl*log (n:ℝ):=by positivity
    have h5:5*q^2/Rl*log (n:ℝ) =
     q^2/Rl*log (n:ℝ)+3*q^2/Rl*log (n:ℝ)+q^2/Rl*log (n:ℝ):=by ring
    linarith
   linarith
  calc
   (μG B2).toReal<=∑ _r∈range (K0 q n)∪Finset.Ioc (Km q n) (Kp q n),(2/(q*log (n:ℝ))) :=
    h2.trans (Qa fun r _=>J0 He r)
   _ = ((range (K0 q n)∪Finset.Ioc (Km q n) (Kp q n)).card:ℝ)*(2/(q*log (n:ℝ))):=by
    rw [Qb,Ww]
   _ <= (5*q^2/Rl*log (n:ℝ))*(2/(q*log (n:ℝ))) :=
    Q1 Hs (by positivity)
   _ = (10/Rl)*q:=by field_simp [Hc.ne',hη0.ne',H1.ne'];ring
 have HD:((Finset.Icc (K0 q n) (Km q n)).card:ℝ)<=2/Rl*log (n:ℝ):=by
  have h1:(Finset.Icc (K0 q n) (Km q n)).card<=Km q n+1:=by rw [Yh];omega
  have hη2_le:q^2<=1:=by nlinarith only [hη0,hη1]
  have h2:(Km q n:ℝ)<=(1-q^2)/Rl*log (n:ℝ) :=
   Ya (Wa (Wb (by linarith) H1.le) Hc.le)
  have h3:(1:ℝ)<=1/Rl*log (n:ℝ):=by
   have HE:Rl<=log (n:ℝ):=by
    have h4:Rl<=4*Rl/q^2:=by
     rw [Wd (by positivity)]
     have:q^2<=4:=by linarith
     calc
      Rl*q^2<=Rl*4:=Q0 this H1.le
      _ = 4*Rl:=by ring
    linarith
   rw [Wz,one_le_div H1];exact HE
  have HF:((Finset.Icc (K0 q n) (Km q n)).card:ℝ)<=(Km q n:ℝ)+1:=by exact_mod_cast h1
  have HG:(1-q^2)/Rl+1/Rl<=2/Rl:=by
   rw [<- FL];exact Q2 (by linarith [Wq q]) H1.le
  have HH:=Q1 HG Hc.le;rw [FM] at HH;linarith
 have hμB3:(μG B3).toReal<=q/2:=by
  have h1:=KQ (μ:=μG) L0 (fun p =>
   {o:ℝ | q*log (n:ℝ)<(Ry o p.1:ℝ)}∩{o:ℝ | q*log (n:ℝ)<(Ry o p.2:ℝ)})
  have h2:=Zu (Zx.mpr (fun _ _=>KN _ _)).ne h1;rw [Zw (fun _ _=>KM _ _)] at h2
  have HI (r s:ℕ) (hrs:r < s) :
   (μG ({o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}∩{o:ℝ | q*log (n:ℝ)<(Ry o s:ℝ)})).toReal <=
    36/(q*log (n:ℝ))^2:=by
   let u (a:ℕ):ℝ:=if q*log (n:ℝ)<(a:ℝ) then 1 else 0
   have HJ:Integrable (fun o=>u (Ry o 0)) μG :=
    ZS ((ZM (f:=u)).comp (Ue 0)).aestronglyMeasurable 1
     (Ky _ fun o=>by dsimp [u];split_ifs <;> norm_num)
   have HK:=Xp hrs HJ HJ
   have HL:∫ o,u (Ry o 0) ∂μG=(μG {o:ℝ | q*log (n:ℝ)<(Ry o 0:ℝ)}).toReal:=by
    have:(fun o=>u (Ry o 0))=({o:ℝ | q*log (n:ℝ)<(Ry o 0:ℝ)}).indicator (fun _=>(1:ℝ)):=by
     ext o;dsimp [u];by_cases h:q*log (n:ℝ)<(Ry o 0:ℝ) <;> simp [h]
    rw [this,Kd (ZX ZZ (Hg 0)),K5,Wv,Fj];rfl
   have HM:∫ o,|u (Ry o 0)| ∂μG=∫ o,u (Ry o 0) ∂μG :=
    Kl (Ky _ fun o=>by dsimp [u];split_ifs <;> norm_num)
   have HN:∫ o,u (Ry o r)*u (Ry o s) ∂μG =
    (μG ({o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}∩{o:ℝ | q*log (n:ℝ)<(Ry o s:ℝ)})).toReal:=by
    have:(fun o=>u (Ry o r)*u (Ry o s)) =
     ({o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}∩{o:ℝ | q*log (n:ℝ)<(Ry o s:ℝ)}).indicator (fun _=>(1:ℝ)):=by
     ext o;dsimp [u]
     by_cases h1:q*log (n:ℝ)<(Ry o r:ℝ) <;> by_cases h2:q*log (n:ℝ)<(Ry o s:ℝ) <;> simp [h1,h2]
    rw [this,Kd ((ZX ZZ (Hg r)).inter (ZX ZZ (Hg s))),
     K5,Wv,Fj];rfl
   rw [HN,HM,HL] at HK;have HO:(5/6:ℝ)^(s-r-1)<=1:=FR (by norm_num) (by norm_num);have hμ0:=J0 He 0;have hμ0_nn:0<=(μG {o:ℝ | q*log (n:ℝ)<(Ry o 0:ℝ)}).toReal:=Zv;have HP:=(FW _).trans HK
   have h9:(μG ({o:ℝ | q*log (n:ℝ)<(Ry o r:ℝ)}∩{o:ℝ | q*log (n:ℝ)<(Ry o s:ℝ)})).toReal <=
    9*(μG {o:ℝ | q*log (n:ℝ)<(Ry o 0:ℝ)}).toReal^2:=by
    nlinarith only [HP,HO,Wq (μG {o:ℝ | q*log (n:ℝ)<(Ry o 0:ℝ)}).toReal]
   calc
    _ <= 9*(2/(q*log (n:ℝ)))^2:=h9.trans (by nlinarith only [hμ0,hμ0_nn])
    _ = 36/(q*log (n:ℝ))^2:=by ring
  have HQ:(L0.card:ℝ)<=(2/Rl*log (n:ℝ))*sqrt (log (n:ℝ)):=by
   have HR:L0⊆(Finset.Icc (K0 q n) (Km q n)).biUnion (fun r=>(Finset.Ico (r+1) (r+RT n)).image (fun s=>(r,s))):=by
    intro p hp;obtain ⟨hp12,hlt,hgap⟩:=QS.mp hp;obtain ⟨h1,_⟩:=Finset.mem_product.mp hp12
    exact Finset.mem_biUnion.mpr ⟨p.1,h1,QU.mpr ⟨p.2,QP.mpr ⟨by omega,hgap⟩,rfl⟩⟩
   have hc:L0.card<=(Finset.Icc (K0 q n) (Km q n)).card*RT n:=by
    calc
     L0.card<=((Finset.Icc (K0 q n) (Km q n)).biUnion (fun r=>(Finset.Ico (r+1) (r+RT n)).image (fun s=>(r,s)))).card :=
      QI HR
     _ <= ∑ r∈Finset.Icc (K0 q n) (Km q n),((Finset.Ico (r+1) (r+RT n)).image (fun s=>(r,s))).card :=
      card_biUnion_le
     _ <= ∑ _r∈Finset.Icc (K0 q n) (Km q n),RT n:=Qa fun r _ =>
      (card_image_le).trans (by rw [Yg];omega)
     _ = (Finset.Icc (K0 q n) (Km q n)).card*RT n:=by rw [Qb,Wv]
   have HS:(RT n:ℝ)<=sqrt (log (n:ℝ)):=Ya (Zd _)
   have HT:(L0.card:ℝ)<=((Finset.Icc (K0 q n) (Km q n)).card:ℝ)*(RT n:ℝ):=by exact_mod_cast hc
   exact HT.trans (W9 HD HS (Y5 _) (by positivity))
  calc
   (μG B3).toReal<=∑ _p∈L0,(36/(q*log (n:ℝ))^2) :=
    h2.trans (Qa fun p hp=>HI p.1 p.2 (QS.mp hp).2.1)
   _ = (L0.card:ℝ)*(36/(q*log (n:ℝ))^2):=by rw [Qb,Ww]
   _ <= ((2/Rl*log (n:ℝ))*sqrt (log (n:ℝ)))*(36/(q*log (n:ℝ))^2) :=
    Q1 HQ (by positivity)
   _ = (72/(q^2*Rl))*(sqrt (log (n:ℝ))/log (n:ℝ)):=by
    field_simp [Hc.ne',hη0.ne',H1.ne'];ring
   _ <= q/2:=hpair_le
 have hμB4:(μG B4).toReal<=q:=by
  let R0:ℕ:=⌈32/(q^2*Rl)⌉₊
  have HU:(0:ℝ)<(R0:ℝ):=Fl (by positivity) (Yk _)
  let L1 (o:ℝ):ℝ:=∑ r∈Finset.Icc (K0 q n) (Km q n),
   ({x:ℝ | q*log (n:ℝ)<(Ry x r:ℝ)}).indicator (fun _=>(1:ℝ)) o
  have HV:Integrable L1 μG:=Kf _ fun r _ =>
   (Kg (ZX ZZ (Hg r))).mpr (Kh (KM _ _))
  have HW:(R0:ℝ)*(μG B4).toReal<=∫ o,L1 o ∂μG:=by
   calc
    (R0:ℝ)*(μG B4).toReal=∫ _α in B4,(R0:ℝ) ∂μG:=by rw [K5,Wv,Fo];rfl
    _ <= ∫ o in B4,L1 o ∂μG:=by
     apply K8 (Kh (KM _ _)) HV.integrableOn
     filter_upwards [Kx Hl] with o hα
     have HX:L1 o=(((Finset.Icc (K0 q n) (Km q n)).filter (fun r=>q*log (n:ℝ)<(Ry o r:ℝ))).card:ℝ):=by
      dsimp only [L1];rw [QJ,Y9];apply Qf rfl;intro r _
      by_cases h:q*log (n:ℝ)<(Ry o r:ℝ) <;> simp [h]
     rw [HX];exact_mod_cast (show R0<=((Finset.Icc (K0 q n) (Km q n)).filter _).card by change R0 < _ at hα;omega)
    _ <= ∫ o,L1 o ∂μG:=Kc HV (Ky _ fun o=>Qk fun r _=>ZA (fun _ _=>Wt) o)
  have HY:∫ o,L1 o ∂μG<=4/(q*Rl):=by
   dsimp only [L1];rw [Ke _ fun r _=>(Kg (ZX ZZ (Hg r))).mpr (Kh (KM _ _))]
   have HZ (r:ℕ):∫ o,({x:ℝ | q*log (n:ℝ)<(Ry x r:ℝ)}).indicator (fun _=>(1:ℝ)) o ∂μG<=2/(q*log (n:ℝ)):=by
    rw [Kd (ZX ZZ (Hg r)),K5,Wv,Fj];exact J0 He r
   calc
    _ <= ∑ _r∈Finset.Icc (K0 q n) (Km q n),(2/(q*log (n:ℝ))):=Qa fun r _=>HZ r
    _ = ((Finset.Icc (K0 q n) (Km q n)).card:ℝ)*(2/(q*log (n:ℝ))):=by rw [Qb,Ww]
    _ <= (2/Rl*log (n:ℝ))*(2/(q*log (n:ℝ))):=Q1 HD (by positivity)
    _ = 4/(q*Rl):=by field_simp [Hc.ne',hη0.ne',H1.ne'];ring
  have H00:32/(q^2*Rl)<=(R0:ℝ):=Yk _;have h1:=(We HU).mpr (HW.trans HY)
  calc
   (μG B4).toReal<=(4/(q*Rl))/(R0:ℝ):=h1
   _ <= (4/(q*Rl))/(32/(q^2*Rl)):=Q3 (by positivity) (by positivity) H00
   _ = q/8:=by field_simp [hη0.ne',H1.ne'];ring
   _ <= q:=by linarith
 have hμB5:(μG B5).toReal<=q/4:=by
  have H01:∀ᵐ o ∂μG,o∈B5->q^2*Rl/4 < |(-log (RH o (Kp q n-1)))/(Kp q n:ℝ)-Rl| := by
   filter_upwards [J7,JS] with o hirr hα hB5
   have H02:=(Xa hirr hα (by omega:1<=Kp q n)).1
   have hθpos:0 < RH o (Kp q n-1):=by
    unfold RH;exact prod_pos fun k _=>(XZ hirr hα k).1
   have H03:-log (RH o (Kp q n-1))<=log (n:ℝ)+log 2:=by
    have h1:(RH o (Kp q n-1))⁻¹<=2*(n:ℝ):=by linarith [show (cfQ o (Kp q n):ℝ)<=(n:ℝ) from hB5]
    have h2:=YX (Wo.mpr hθpos) h1;rw [YT,YS (by norm_num) (by positivity)] at h2;linarith
   have H04:(1+q^2)/Rl*log (n:ℝ)-1<(Kp q n:ℝ):=by
    unfold Kp;linarith [Yb ((1+q^2)/Rl*log (n:ℝ))]
   have H05:(0:ℝ)<(Kp q n:ℝ):=by exact_mod_cast (show 0 < Kp q n by omega)
   have H06:log 2<=1:=by linarith [Z1 (by norm_num:(0:ℝ)<2)]
   have H07:4*Rl<=q^2*log (n:ℝ):=by
    have:=Q0 Hd (by positivity:0<=q^2)
    rwa [show q^2*(4*Rl/q^2)=4*Rl by field_simp [hη0.ne']] at this
   have H08:-log (RH o (Kp q n-1))<(Kp q n:ℝ)*(Rl-q^2*Rl/4):=by
    have h1:(1+q^2/2)*log (n:ℝ)-Rl<(Kp q n:ℝ)*(Rl-q^2*Rl/4):=by
     have hη2_le:q^2<=1:=by nlinarith only [hη0,hη1]
     have H09:0 < Rl-q^2*Rl/4:=by nlinarith only [hη2_le,H1]
     have H0a:=FG H04 H09
     have H0b:((1+q^2)/Rl*log (n:ℝ)-1)*(Rl-q^2*Rl/4) =
      (1+3*q^2/4-q^4/4)*log (n:ℝ)-Rl+q^2*Rl/4:=by
      field_simp [H1.ne'];ring
     rw [H0b] at H0a
     have hη4:q^4<=q^2:=calc q^4=q^2*q^2:=by ring
      _ <= q^2*1:=Q0 hη2_le (Wq q)
      _ = q^2:=Fj _
     nlinarith only [H0a,hη4,Hc,hη0,H1]
    have H0c:16<=q^2*log (n:ℝ):=by
     have:=Q0 hlog_η2 (by positivity:0<=q^2)
     rwa [WA _ (by positivity)] at this
    linarith
   have H0d:(-log (RH o (Kp q n-1)))/(Kp q n:ℝ) < Rl-q^2*Rl/4:=by
    rw [Fo] at H08;exact (Wg H05).mpr H08
   rw [lt_abs];right;linarith
  exact (Zu (KM _ _) (measure_mono_ae H01)).trans hLp
 have hμB6:(μG B6).toReal<=q/4:=by
  have H01:∀ᵐ o ∂μG,o∈B6->q^2*Rl/4 < |(-log (RH o (Km q n-1)))/(Km q n:ℝ)-Rl| := by
   filter_upwards [J7,JS] with o hirr hα hB6
   have H0e:=(Xa hirr hα (by omega:1<=Km q n)).2
   have hθpos:0 < RH o (Km q n-1):=by
    unfold RH;exact prod_pos fun k _=>(XZ hirr hα k).1
   have H0f:(1-q^2/2)*log (n:ℝ) < -log (RH o (Km q n-1)):=by
    have h1:(n:ℝ)*exp (-(q^2/2)*log (n:ℝ))<(RH o (Km q n-1))⁻¹:=Fl hB6 H0e;have h2:=Real.log_lt_log (by positivity) h1;rw [YT,YS (by positivity) (Z6 _).ne',YU] at h2;linarith
   have H0g:(Km q n:ℝ)<=(1-q^2)/Rl*log (n:ℝ) :=
    Ya (Wa (Wb (by nlinarith only [hη0,hη1]) H1.le) Hc.le)
   have H0h:(0:ℝ)<(Km q n:ℝ):=by exact_mod_cast (show 0 < Km q n by omega)
   have H0i:(Km q n:ℝ)*(Rl+q^2*Rl/4) < -log (RH o (Km q n-1)):=by
    have h1:(Km q n:ℝ)*(Rl+q^2*Rl/4)<=(1-3*q^2/4-q^4/4)*log (n:ℝ):=by
     have:=Q1 H0g (by positivity:0<=Rl+q^2*Rl/4)
     refine this.trans_eq ?_;field_simp [H1.ne'];ring
    have hη4:0<=q^4:=by positivity
    nlinarith only [h1,H0f,hη4,Hc,hη0]
   have H0j:Rl+q^2*Rl/4<(-log (RH o (Km q n-1)))/(Km q n:ℝ):=by
    rw [Fo] at H0i;exact (Wf H0h).mpr H0i
   rw [lt_abs];left;linarith
  exact (Zu (KM _ _) (measure_mono_ae H01)).trans hLm
 have H0k:volume ({(0:ℝ)}∪{o:ℝ | ¬ Irrational o})=0:=by
  refine measure_union_null (by simp) ?_
  exact KP (fun o h=>by simpa [Irrational] using h) (Set.Countable.measure_zero (ZG _) _)
 have H0l:MeasurableSet (B1∪B2∪B3∪B4∪B5∪B6) :=
  ((((Hi.union Hj).union Hk).union Hl).union Ho).union Hp
 have H0m:(volume (Ico (0:ℝ) 1 \ Rz n q)).toReal <=
  (volume (Ico (0:ℝ) 1∩(B1∪B2∪B3∪B4∪B5∪B6))).toReal:=by
  have h1:volume (Ico (0:ℝ) 1 \ Rz n q)<=volume (Ico (0:ℝ) 1∩(B1∪B2∪B3∪B4∪B5∪B6)):=by
   calc
    volume (Ico (0:ℝ) 1 \ Rz n q)
     <= volume (({(0:ℝ)}∪{o:ℝ | ¬ Irrational o})∪(Ico (0:ℝ) 1∩(B1∪B2∪B3∪B4∪B5∪B6))):=KO Hq
    _ <= volume ({(0:ℝ)}∪{o:ℝ | ¬ Irrational o})+volume (Ico (0:ℝ) 1∩(B1∪B2∪B3∪B4∪B5∪B6)):=measure_union_le _ _
    _ = volume (Ico (0:ℝ) 1∩(B1∪B2∪B3∪B4∪B5∪B6)):=by rw [H0k,Ft]
  exact Zu ((KO ZH).trans_lt vIcoLt).ne h1
 have hμU:(μG (B1∪B2∪B3∪B4∪B5∪B6)).toReal <=
  (μG B1).toReal+(μG B2).toReal+(μG B3).toReal+(μG B4).toReal+(μG B5).toReal+(μG B6).toReal:=by
  have H0a (A B:Set ℝ):(μG (A∪B)).toReal<=(μG A).toReal+(μG B).toReal:=by
   have:=Zu (ENNReal.add_ne_top.mpr ⟨KM μG A,KM μG B⟩) (measure_union_le (μ:=μG) A B)
   rwa [ENNReal.toReal_add (KM μG A) (KM μG B)] at this
  linarith [H0a (B1∪B2∪B3∪B4∪B5) B6,H0a (B1∪B2∪B3∪B4) B5,
   H0a (B1∪B2∪B3) B4,H0a (B1∪B2) B3,H0a B1 B2]
 have H0n:=Vx H0l
 have H0o:0<=(60/Rl)*q:=by positivity
 have Hz:(80/Rl+30)*q=2*((10/Rl)*q)+(60/Rl)*q+30*q:=by ring
 linarith
lemma JE {t q s:ℝ} (hη0:0 < q) (hη1:q<=1/16)
 {n:ℕ} (hn:16<=n) (hlog_pos:0 < log (n:ℝ)) (hlog1:1<=log (n:ℝ))
 (hnR:(0:ℝ)<(n:ℝ)) (hKm_lt_Kp:Km q n+2<=Kp q n)
 (hstop:4*q⁻¹^4*(log (n:ℝ))^22*exp (-(q^2/2)*log (n:ℝ))<1)
 (hmid:((⌈32/(q^2*Rl)⌉₊:ℕ):ℝ)*((|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2))<=s/4)
 {o:ℝ} (hαG:o∈Rz n q) :
 let L0:Finset ℕ:=(Finset.Icc (K0 q n) (Km q n)).filter (fun r=>q*log (n:ℝ)<(Ry o r:ℝ))
 let L:List ℕ:=L0.sort (·<=·)
 let L1 (r:ℕ):ℝ:=((-1:ℝ)^r*t)*((Ry o r:ℝ)/(2*log (n:ℝ)))
 let φ (r:ℕ):ℝ:=((n-1:ℕ):ℝ)*RK o r
 |(L.map (fun r=>Ψ (L1 r) (φ r))).prod-∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o| <= s/4:=by
 intro L0 L L1 φ
 let R0:ℕ:=⌈32/(q^2*Rl)⌉₊
 let z (r:ℕ):ℝ:=RK o r
 obtain ⟨h01,hirr,hmax_dig,_hsmall_out,hsep_G,hcard_G,hKp_gt,hKm_le⟩:=hαG
 have H0:∀ {a b:ℕ},a<=b->cfQ o a<=cfQ o b:=by
  intro a b hab;induction b,hab using Yw with
  | base=>exact Fk
  | succ b hab ih =>
   have:cfQ o b<=cfQ o (b+1):=by rw [<- R3];exact JB hirr h01 (b+1)
   exact ih.trans this
 have H1:(L.map (fun r=>Ψ (L1 r) (φ r))).prod =
  ∏ r∈Finset.Icc (K0 q n) (Km q n),(if q*log (n:ℝ)<(Ry o r:ℝ) then Ψ (L1 r) (φ r) else 1):=by
  rw [<- prod_filter];change (L.map (fun r=>Ψ (L1 r) (φ r))).prod=∏ r∈L0,Ψ (L1 r) (φ r);have H2:=L0.sort_nodup (·<=·)
  have h1:L0=L.toFinset:=by ext x;simp [L]
  conv_rhs=>rw [h1]
  exact (List.prod_toFinset _ H2).symm
 rw [H1]
 have H3 (r:ℕ) (hr:r∈Finset.Icc (K0 q n) (Km q n)) :
  |(if q*log (n:ℝ)<(Ry o r:ℝ) then Ψ (L1 r) (φ r) else 1)-RR t q n r o| <=
  if r∈L0 then (|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2) else 0:=by
  by_cases hlg:q*log (n:ℝ)<(Ry o r:ℝ)
  . rw [if_pos hlg,if_pos (QS.mpr ⟨hr,hlg⟩)]
    have H4:∃ k:ℕ,r+1<=k∧k<=Kp q n ∧
     (n:ℝ)*(cfQ o r:ℝ)/RP n<=(cfQ o k:ℝ)^2:=by
     refine ⟨Kp q n,by have:=(QO.mp hr).2;omega,Fk,?_⟩
     have H5:(cfQ o r:ℝ)<=(n:ℝ):=by
      have h1:(cfQ o r:ℝ)<=(cfQ o (Km q n):ℝ):=by exact_mod_cast H0 (QO.mp hr).2
      have h2:exp (-(q^2/2)*log (n:ℝ))<=1:=Zb.mpr (by rw [FT];exact neg_nonpos.mpr (by positivity));nlinarith only [h1,hKm_le,h2,hnR]
     have hW:1<=RP n:=Wm hlog1
     have H6:(n:ℝ)*(cfQ o r:ℝ)/RP n<=(n:ℝ)^2:=by
      calc
       _ <= (n:ℝ)*(n:ℝ)/1:=Wj (by positivity) (Q0 H5 hnR.le) Wu hW
       _ = (n:ℝ)^2:=by ring
     nlinarith only [H6,hKp_gt,hnR]
    classical
    let m:=Nat.find H4
    have H7:r+1<=m∧m<=Kp q n∧(n:ℝ)*(cfQ o r:ℝ)/RP n<=(cfQ o m:ℝ)^2:=Nat.find_spec H4
    have H8:∀ k < m,¬(r+1<=k∧k<=Kp q n∧(n:ℝ)*(cfQ o r:ℝ)/RP n<=(cfQ o k:ℝ)^2) :=
     fun k hk=>Nat.find_min H4 hk
    have H9:r+2<=m:=by
     by_contra hlt;push Not at hlt
     have Ha:m=r+1:=by omega
     have Hb:(cfQ o (r+1):ℝ)^2<(n:ℝ)*(cfQ o r:ℝ)/RP n:=by
      have Hc:r < RX n:=by
       by_contra hge;push Not at hge
       have Hd:n<=cfQ o r:=Uw hirr h01 (by omega) hge
       have He:(cfQ o r:ℝ)<=(cfQ o (Km q n):ℝ):=by exact_mod_cast H0 (QO.mp hr).2
       have Hf:(n:ℝ)<=(cfQ o r:ℝ):=by exact_mod_cast Hd
       have Hg:exp (-(q^2/2)*log (n:ℝ))<1:=Za.mpr (by rw [FT];exact neg_lt_zero.mpr (by positivity));nlinarith only [Hf,He,hKm_le,Hg,hnR]
      have Hh:=hmax_dig r (QT.mpr Hc)
      have Hi:cfQ o (r+1)<=cfQ o r*(Ry o r+1):=by
       rw [Rs];have Hj:=JB hirr h01 r;nlinarith only [Hj]
      have hη1':1<=q⁻¹^2*log (n:ℝ):=by
       have Hk:1<=q⁻¹:=(Wl hη0).mpr (by linarith)
       have Hl:1<=q⁻¹^2:=by nlinarith only [Hk]
       nlinarith only [Hl,hlog1]
      have Hm:(cfQ o (r+1):ℝ)<=(cfQ o r:ℝ)*(2*q⁻¹^2*log (n:ℝ)):=by
       have h1:(cfQ o (r+1):ℝ)<=(cfQ o r:ℝ)*((Ry o r:ℝ)+1):=by exact_mod_cast Hi
       nlinarith only [h1,Hh,hη1',Y5 (α:=ℝ) (cfQ o r)]
      have Hn:(cfQ o r:ℝ)<=(n:ℝ)*exp (-(q^2/2)*log (n:ℝ)) :=
       (by exact_mod_cast H0 (QO.mp hr).2:(cfQ o r:ℝ)<=(cfQ o (Km q n):ℝ)).trans hKm_le
      have Ho:(0:ℝ)<(cfQ o r:ℝ):=by exact_mod_cast RA hirr h01 r
      calc
       (cfQ o (r+1):ℝ)^2
        <= ((cfQ o r:ℝ)*(2*q⁻¹^2*log (n:ℝ)))^2:=by
         nlinarith only [Hm,Y5 (α:=ℝ) (cfQ o (r+1))]
       _ = (4*q⁻¹^4*(log (n:ℝ))^2)*(cfQ o r:ℝ)*(cfQ o r:ℝ):=by ring
       _ <= (4*q⁻¹^4*(log (n:ℝ))^2)*((n:ℝ)*exp (-(q^2/2)*log (n:ℝ)))*(cfQ o r:ℝ) :=
        Q1 (Q0 Hn (by positivity)) Ho.le
       _ = (4*q⁻¹^4*(log (n:ℝ))^22*exp (-(q^2/2)*log (n:ℝ)))*((n:ℝ)*(cfQ o r:ℝ)/RP n):=by
        unfold RP;field_simp [hlog_pos.ne']
       _ < 1*((n:ℝ)*(cfQ o r:ℝ)/RP n):=FG hstop (by unfold RP;positivity)
       _ = (n:ℝ)*(cfQ o r:ℝ)/RP n:=Fi _
     have:=H7.2.2;rw [Ha] at this;linarith
    let w:=Rt o m
    have Hp (k:ℕ) (hk:k<=m):w.take k=Rt o k:=by
     apply WO
     . simp [w,Jc,hk]
     . intro i hi1 hi2;simp [w,Rt]
    have Hq (k:ℕ) (hk:k < m):w[k]?.getD 0=Ry o k:=by
     simp [w,Rt,hk]
    have Hr:R2 n q r w:=by
     refine ⟨Uj hirr h01 m,by simp [w,Jc,H9],
      by simp [w,Jc,H7.2.1],?_,?_,?_,?_,?_⟩
     . rw [Hq r (by omega)];exact hlg
     . intro k hk;rw [Jc] at hk;rw [Hq k hk]
       by_cases hk_rM:k < RX n
       . exact hmax_dig k (QT.mpr hk_rM)
       ·
        push Not at hk_rM;exfalso
        have Hs:r+1<=k:=by
         by_contra hlt;push Not at hlt
         have Hd:n<=cfQ o k:=Uw hirr h01 (by omega) hk_rM
         have He:(cfQ o k:ℝ)<=(cfQ o (Km q n):ℝ):=by exact_mod_cast H0 (by have:=(QO.mp hr).2;omega)
         have Hf:(n:ℝ)<=(cfQ o k:ℝ):=by exact_mod_cast Hd
         have Hg:exp (-(q^2/2)*log (n:ℝ))<1:=Za.mpr (by rw [FT];exact neg_lt_zero.mpr (by positivity));nlinarith only [Hf,He,hKm_le,Hg,hnR]
        have Hd:(n:ℝ)<=(cfQ o k:ℝ):=by exact_mod_cast Uw hirr h01 (by omega) hk_rM
        have H5:(cfQ o r:ℝ)<=(n:ℝ):=by
         have h1:(cfQ o r:ℝ)<=(cfQ o (Km q n):ℝ):=by exact_mod_cast H0 (QO.mp hr).2
         have h2:exp (-(q^2/2)*log (n:ℝ))<=1:=Zb.mpr (by rw [FT];exact neg_nonpos.mpr (by positivity));nlinarith only [h1,hKm_le,h2,hnR]
        have hW:1<=RP n:=Wm hlog1
        have H6:(n:ℝ)*(cfQ o r:ℝ)/RP n<=(cfQ o k:ℝ)^2:=by
         calc
          _ <= (n:ℝ)*(n:ℝ)/1:=Wj (by positivity) (Q0 H5 hnR.le) Wu hW
          _ = (n:ℝ)^2:=by ring
          _ <= (cfQ o k:ℝ)^2:=by nlinarith only [Hd,hnR]
        exact H8 k hk ⟨Hs,by omega,H6⟩
     . intro j hjr hj0 HN
       rw [Hq j (by omega)] at HN
       by_contra hltg;push Not at hltg
       exact hsep_G j (QO.mpr ⟨hj0,by have:=(QO.mp hr).2;omega⟩) r hr hjr hltg ⟨HN,hlg⟩
     . rw [Hp r (by omega)];exact H7.2.2
     . intro k hk1 hkm;rw [Jc] at hkm
       rw [Hp k hkm.le,Hp r (by omega)]
       by_contra hge;push Not at hge
       exact H8 k hkm ⟨hk1,by omega,hge⟩
    have Ht:w∈Js n q r:=(Ut hη0 (by omega)).mpr Hr;have hα_cyl:o∈RI w:=⟨RJ^[m] o,XZ hirr h01 m,UI hirr h01 m⟩
    have Hu:RR t q n r o=RM t n r w o:=by
     unfold RR
     have Hv:∑ u∈Js n q r,(RI u).indicator (fun x=>RM t n r u x-RU t q n r x) o =
      RM t n r w o-RU t q n r o:=by
      rw [QF w]
      . exact Zy hα_cyl _
      . intro u hu hne
        have Hw:=X3 ((Ut hη0 (by omega)).mp hu) Hr hne;exact Zz (fun hm=>ZF.mp Hw hm hα_cyl) _
      . intro h;exact absurd Ht h
     rw [Hv,FV]
    rw [Hu]
    let y:=RJ^[m] o
    have hy:y∈Ioo (0:ℝ) 1:=XZ hirr h01 m;have Hx:Irrational y:=Xt hirr m
    let v:=Rt y (RQ n)
    have hv:Ri v:=Uj Hx hy (RQ n)
    have hα_wv:o=(RE (w ++ v)).mobius (RJ^[RQ n] y):=by
     have Hy:((RE v).c:ℝ)*RJ^[RQ n] y+((RE v).d:ℝ)≠0:=by
      have:(1:ℝ)<=((RE v).d:ℝ):=by exact_mod_cast UX hv
      have:=(XZ Hx hy (RQ n)).1;positivity
     rw [Jt,Mat2N.mobius_mul _ _ _ Hy,UI Hx hy (RQ n)];exact (UI hirr h01 m).symm
    have Hz:=U5 Hr.1 hv (r:=r) (by simp [w,Jc];omega) (XZ Hx hy (RQ n));rw [<- hα_wv,Jc] at Hz;unfold RM;rw [Jc,Hq r (by omega)]
    refine (Rm (L1 r) _ _).trans ?_
    dsimp only [φ,z]
    have HA:|((n-1:ℕ):ℝ)*RK o r-((n-1:ℕ):ℝ)*RB w r ((RE v).mobius (1/2))| =
     ((n-1:ℕ):ℝ)*|RK o r-RB w r ((RE v).mobius (1/2))| := by
     rw [<- FJ,W0,KT (Y5 _)]
    rw [HA]
    have HB:|L1 r| <= |t| * q⁻¹^2:=by
     have Hc:r < RX n:=by
      by_contra hge;push Not at hge
      have Hd:n<=cfQ o r:=Uw hirr h01 (by omega) hge
      have He:(cfQ o r:ℝ)<=(cfQ o (Km q n):ℝ):=by exact_mod_cast H0 (QO.mp hr).2
      have Hf:(n:ℝ)<=(cfQ o r:ℝ):=by exact_mod_cast Hd
      have Hg:exp (-(q^2/2)*log (n:ℝ))<1:=Za.mpr (by rw [FT];exact neg_lt_zero.mpr (by positivity));nlinarith only [Hf,He,hKm_le,Hg,hnR]
     have Hh:=hmax_dig r (QT.mpr Hc);dsimp only [L1]
     rw [W0,W0,W2,W3,W4,Fy,Fi,W1,
      KT (Y5 (Ry o r):(0:ℝ)<=(Ry o r:ℝ)),
      KU (by positivity:0<2*log (n:ℝ))]
     have H6:(Ry o r:ℝ)/(2*log (n:ℝ))<=q⁻¹^2:=by
      rw [Wc (by positivity)]
      have HC:0<=q⁻¹^2*log (n:ℝ):=by positivity
      linarith
     exact Q0 H6 (KZ t)
    have HD:0<((RE w).d:ℝ)^2:=by
     have:(1:ℝ)<=((RE w).d:ℝ):=by exact_mod_cast UX Hr.1
     positivity
    have HE:((n-1:ℕ):ℝ)*(((RE (w.take r)).d:ℝ)/(((RE w).d:ℝ)^2*(2:ℝ)^(RQ n/2))) <=
     (log (n:ℝ))^20/(2:ℝ)^(RQ n/2):=by
     have HF:((n-1:ℕ):ℝ)<=(n:ℝ):=by exact_mod_cast Yv n 1
     have HG:(n:ℝ)*((RE (w.take r)).d:ℝ)/((RE w).d:ℝ)^2<=(log (n:ℝ))^20:=by
      rw [Wc HD]
      have:=(Wc (by unfold RP;positivity:0 < RP n)).mp Hr.2.2.2.2.2.2.1
      unfold RP at this;linarith
     calc
      _ = (((n-1:ℕ):ℝ)*((RE (w.take r)).d:ℝ)/((RE w).d:ℝ)^2)/(2:ℝ)^(RQ n/2):=by ring
      _ <= ((n:ℝ)*((RE (w.take r)).d:ℝ)/((RE w).d:ℝ)^2)/(2:ℝ)^(RQ n/2) :=
       Q2 (Q2 (Q1 HF (Y5 _)) HD.le) (by positivity)
      _ <= (log (n:ℝ))^20/(2:ℝ)^(RQ n/2):=Q2 HG (by positivity)
    calc
     |L1 r| * (((n-1:ℕ):ℝ)*|RK o r-RB w r ((RE v).mobius (1/2))|)
      <= (|t| * q⁻¹^2)*(((n-1:ℕ):ℝ)*(((RE (w.take r)).d:ℝ)/(((RE w).d:ℝ)^2*(2:ℝ)^(RQ n/2)))) :=
       W9 HB (Q0 Hz (Y5 _)) (by positivity) (by positivity)
     _ <= (|t| * q⁻¹^2)*((log (n:ℝ))^20/(2:ℝ)^(RQ n/2)):=Q0 HE (by positivity)
     _ = (|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2):=by ring
  . rw [if_neg hlg,if_neg (by simp [L0,hlg])]
    have HH:RR t q n r o=1:=by
     unfold RR
     have HI:RU t q n r o=1:=by unfold RU Rd;rw [if_neg (fun h=>hlg h.1),Fr]
     have HJ:∑ u∈Js n q r,(RI u).indicator (fun x=>RM t n r u x-RU t q n r x) o=0:=by
      apply QG;intro u hu;have HK:=(Ut hη0 (by omega)).mp hu;apply Zz;intro hαu;obtain ⟨y,hy,rfl⟩:=hαu;have HL:=(V7 HK.1 hy).2
      have HM:r < u.length:=by have:=HK.2.1;omega
      have Hh:Ry ((RE u).mobius y) r=u[r]'HM:=by
       have h1:(Rt ((RE u).mobius y) u.length)[r]'(by rw [Jc];exact HM) =
        Ry ((RE u).mobius y) r:=by simp [Rt]
       have h2:(Rt ((RE u).mobius y) u.length)[r]'(by rw [Jc];exact HM)=u[r]'HM:=by simp [HL]
       rw [<- h1,h2]
      have HN:=HK.2.2.2.1;simp only [HM,Fg,Ff] at HN;rw [Hh] at hlg;exact hlg HN
     rw [HI,HJ,Fs]
    rw [HH,FU,W5]
 rw [XG]
 calc
  _ <= ∑ r∈Finset.Icc (K0 q n) (Km q n),
   |(∏ j∈Finset.Ico (K0 q n) r,if q*log (n:ℝ)<(Ry o j:ℝ) then Ψ (L1 j) (φ j) else 1) *
    ((if q*log (n:ℝ)<(Ry o r:ℝ) then Ψ (L1 r) (φ r) else 1)-RR t q n r o) *
    (∏ j∈Finset.Ioc r (Km q n),RR t q n j o)| := Q9 _ _
  _ <= ∑ r∈Finset.Icc (K0 q n) (Km q n),
   (if r∈L0 then (|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2) else 0):=by
   apply Qa;intro r hr;rw [W0,W0,Qy,Qy]
   have h1:∏ j∈Finset.Ico (K0 q n) r,|if q*log (n:ℝ)<(Ry o j:ℝ) then Ψ (L1 j) (φ j) else 1| <= 1 :=
    Qd (fun _ _=>KZ _) (fun j _=>by split_ifs;exact JV _ _;simp)
   have h3:∏ j∈Finset.Ioc r (Km q n),|RR t q n j o| <= 1 :=
    Qd (fun _ _=>KZ _) (fun j _=>Ja hη0 (by omega) j o)
   have HO:=(W9 h1 (H3 r hr) (KZ _) Wt).trans_eq (Fi _);exact (W9 HO h3 (Qe fun _ _=>KZ _) (by split_ifs <;> positivity)).trans_eq (Fj _)
  _ = (L0.card:ℝ)*((|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2)):=by
   rw [<- QH,show (Finset.Icc (K0 q n) (Km q n)).filter (fun r=>r∈L0)=L0 by
    ext r;simp only [L0,QS];tauto,Qb,Ww]
  _ <= (R0:ℝ)*((|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2)) :=
   Q1 (by exact_mod_cast hcard_G) (by positivity)
  _ <= s/4:=hmid
lemma Xg {t q y:ℝ} (hη0:0 < q) (hη1:q<=1/16)
 {n:ℕ} (hn:16<=n) (hlogB:max (4/q) (2*Rl/q^2)<=log (n:ℝ))
 (hsaw:6*|t| * ((⌈32/(q^2*Rl)⌉₊:ℕ):ℝ)/log (n:ℝ)<=y/4)
 (hrho:((⌈32/(q^2*Rl)⌉₊:ℕ):ℝ)*(4*((⌈32/(q^2*Rl)⌉₊:ℕ):ℝ)*(|t| * q⁻¹^2)*(2*(1/2:ℝ)^(RT n/2)))<=y/8)
 (htmax:(1/2:ℝ)^(K0 q n/2)<=1/4∧((⌈32/(q^2*Rl)⌉₊:ℕ):ℝ)*((3*(|t| * q⁻¹^2)+4)*(1/2:ℝ)^(K0 q n/2))<=y/8)
 (htmin:((⌈32/(q^2*Rl)⌉₊:ℕ):ℝ)*(4*q⁻¹^2*log (n:ℝ)*exp (-(q^2/2)*log (n:ℝ)))<=y/4)
 (hstop:4*q⁻¹^4*(log (n:ℝ))^22*exp (-(q^2/2)*log (n:ℝ))<1)
 (hmid:((⌈32/(q^2*Rl)⌉₊:ℕ):ℝ)*((|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2))<=y/4)
 (hg4:4<=RT n) :
 ∀ o∈Rz n q,
  |(n:ℝ)⁻¹*(∑ j∈range n,
   cos (t*((RS (n-1-j) o-RS j o-JL o n q j)/log (n:ℝ)))) -
   ∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o| <= y:=by
 let R0:ℕ:=⌈32/(q^2*Rl)⌉₊
 have H0:=UG;have H1:0 < log (n:ℝ):=Fl (by positivity) ((WC _ _).trans hlogB)
 have H2:1<=log (n:ℝ):=by
  have:1<=4/q:=by rw [Wd hη0];linarith
  linarith [(WC _ _).trans hlogB]
 have H3:1<=n:=by omega
 have H4:(0:ℝ)<(n:ℝ):=by exact_mod_cast H3
 have H5:K0 q n<=Km q n:=Yd (Q1
  (Q2 (by nlinarith only [hη0,hη1]) UG.le) H1.le)
 have H6:Km q n+2<=Kp q n:=by
  have h2:2*Rl/q^2<=log (n:ℝ):=(WD _ _).trans hlogB
  have H7:4<=(1+q^2)/Rl*log (n:ℝ)-(1-q^2)/Rl*log (n:ℝ):=by
   have:2*q^2/Rl*log (n:ℝ)>=4:=by
    have:=Q0 h2 (by positivity:0<=2*q^2/Rl)
    have H8:2*q^2/Rl*(2*Rl/q^2)=4:=by field_simp [hη0.ne',UG.ne'];ring
    linarith
   have H9:(1+q^2)/Rl*log (n:ℝ)-(1-q^2)/Rl*log (n:ℝ)=2*q^2/Rl*log (n:ℝ):=by ring
   linarith
  have h1:(Km q n:ℝ)<=(1-q^2)/Rl*log (n:ℝ):=Ya (Wa (Wb (by nlinarith only [hη0,hη1]) UG.le) H1.le)
  have h3:(1+q^2)/Rl*log (n:ℝ)-1<(Kp q n:ℝ):=by unfold Kp;linarith [Yb ((1+q^2)/Rl*log (n:ℝ))]
  have h4:(Km q n:ℝ)+2<(Kp q n:ℝ):=by linarith
  have:Km q n+2 < Kp q n:=by exact_mod_cast h4
  omega
 intro o hαG;obtain ⟨h01,hirr,hmax_dig,hsmall_out,hsep_G,hcard_G,hKp_gt,hKm_le⟩:=hαG
 let L0:Finset ℕ:=(Finset.Icc (K0 q n) (Km q n)).filter (fun r=>q*log (n:ℝ)<(Ry o r:ℝ))
 let L:List ℕ:=L0.sort (·<=·)
 have Ha:L.length<=R0:=by rw [QL];exact hcard_G
 have Hb:(L.length:ℝ)<=(R0:ℝ):=by exact_mod_cast Ha
 have Hc (j:ℕ) (hj:j < n) :
  RS (n-1-j) o-RS j o-JL o n q j =
   (L.map (fun r=>(-1:ℝ)^r*RW o n j r)).sum:=by
  rw [XE hirr h01 (by omega) hj];unfold JL;rw [<- Qh]
  have Hd (r:ℕ) :
   (-1:ℝ)^r*RW o n j r-(if (Ry o r:ℝ)<=q*log (n:ℝ) then (-1:ℝ)^r*RW o n j r else 0) =
   if q*log (n:ℝ)<(Ry o r:ℝ) then (-1:ℝ)^r*RW o n j r else 0:=by
   by_cases h:(Ry o r:ℝ)<=q*log (n:ℝ)
   . rw [if_pos h,if_neg (FX.mpr h),FU]
   . rw [if_neg h,if_pos (lt_of_not_ge h),Fr]
  simp_rw [Hd,<- QH]
  have He:(L.map (fun r=>(-1:ℝ)^r*RW o n j r)).sum=∑ r∈L0,(-1:ℝ)^r*RW o n j r:=by
   have Hf:=L0.sort_nodup (·<=·)
   have h1:L0=L.toFinset:=by ext x;simp [L]
   conv_rhs=>rw [h1]
   exact (List.sum_toFinset _ Hf).symm
  rw [He]
  have Hg:∀ {a b:ℕ},a<=b->cfQ o a<=cfQ o b:=by
   intro a b hab;induction b,hab using Yw with
   | base=>exact Fk
   | succ b hab ih =>
    have:cfQ o b<=cfQ o (b+1):=by rw [<- R3];exact JB hirr h01 (b+1)
    exact ih.trans this
  have Hh:n<=cfQ o (Kp q n):=by exact_mod_cast hKp_gt.le
  have Hi:∀ r,(r∈(range (RX n)).filter (fun r=>q*log (n:ℝ)<(Ry o r:ℝ))↔r∈L0) ∨
   (-1:ℝ)^r*RW o n j r=0:=by
   intro r
   by_cases hr_lt:r < Kp q n
   . by_cases hr_in:r∈Finset.Icc (K0 q n) (Km q n)
     . left;simp only [L0,QS,QT]
       constructor
       . intro ⟨_,hgt⟩;exact ⟨hr_in,hgt⟩
       . intro ⟨_,hgt⟩
         have Hj:r < RX n:=by
          by_contra hge;push Not at hge
          have Hk:n<=cfQ o r:=Uw hirr h01 (by omega) hge;have Hl:cfQ o r<=cfQ o (Km q n):=Hg (QO.mp hr_in).2
          have Hm:(n:ℝ)<=(cfQ o (Km q n):ℝ):=by exact_mod_cast (Hk.trans Hl)
          have Hn:exp (-(q^2/2)*log (n:ℝ))<1:=Za.mpr (by rw [FT];exact neg_lt_zero.mpr (by positivity));nlinarith only [Hm,hKm_le,Hn,H4]
         exact ⟨Hj,hgt⟩
     . left
       have Ho:r∈range (K0 q n)∪Finset.Ioc (Km q n) (Kp q n):=by
        simp only [QQ,QT,Finset.mem_Ioc,QO] at hr_in ⊢;omega
       have Hp:=hsmall_out r Ho;simp only [L0,QS,FX.mpr Hp,and_false]
   . right
     have hq:n<=cfQ o r:=Hh.trans (Hg (by omega));rw [Xk hirr h01 hj hq,Fu]
  let S1:=(range (RX n)).filter (fun r=>q*log (n:ℝ)<(Ry o r:ℝ))
  have h1:∑ r∈S1,(-1:ℝ)^r*RW o n j r=∑ r∈S1∩L0,(-1:ℝ)^r*RW o n j r:=by
   symm;apply Y2 Finset.inter_subset_left;intro r hr hnot;rcases Hi r with hiff | h0
   . exact absurd (Finset.mem_inter.mpr ⟨hr,hiff.mp hr⟩) hnot
   . exact h0
  have h2:∑ r∈L0,(-1:ℝ)^r*RW o n j r=∑ r∈S1∩L0,(-1:ℝ)^r*RW o n j r:=by
   symm;apply Y2 Finset.inter_subset_right;intro r hr hnot;rcases Hi r with hiff | h0
   . exact absurd (Finset.mem_inter.mpr ⟨hiff.mpr hr,hr⟩) hnot
   . exact h0
  rw [h1,h2]
 let L1 (r:ℕ):ℝ:=((-1:ℝ)^r*t)*((Ry o r:ℝ)/(2*log (n:ℝ)))
 let z (r:ℕ):ℝ:=RK o r
 let φ (r:ℕ):ℝ:=((n-1:ℕ):ℝ)*RK o r
 have Hq:|(n:ℝ)⁻¹*(∑ j∈range n,
  cos (t*((RS (n-1-j) o-RS j o-JL o n q j)/log (n:ℝ)))) -
  (n:ℝ)⁻¹*(∑ j∈range n,
   cos ((L.map (fun r=>L1 r*(RY (φ r-(j:ℝ)*z r)-RY ((j:ℝ)*z r)))).sum))| <= y/4:=by
  rw [<- FJ,<- Qh,W0,KU (Wo.mpr H4)]
  calc
   (n:ℝ)⁻¹*|∑ j∈range n,_|
    <= (n:ℝ)⁻¹*∑ j∈range n,
     |cos (t*((RS (n-1-j) o-RS j o-JL o n q j)/log (n:ℝ))) -
      cos ((L.map (fun r=>L1 r*(RY (φ r-(j:ℝ)*z r)-RY ((j:ℝ)*z r)))).sum)| :=
     Q0 (Q9 _ _) (Wn.mpr H4.le)
   _ <= (n:ℝ)⁻¹*∑ _j∈range n,(6*|t| * (R0:ℝ)/log (n:ℝ)):=by
    apply Q0 _ (Wn.mpr H4.le);apply Qa;intro j hj;rw [Hc j (QT.mp hj)]
    refine (Ud _ _).trans ?_
    have Hr:t*((L.map (fun r=>(-1:ℝ)^r*RW o n j r)).sum/log (n:ℝ)) =
     (L.map (fun r=>(t/log (n:ℝ))*((-1:ℝ)^r*RW o n j r))).sum:=by
     rw [show t*((L.map (fun r=>(-1:ℝ)^r*RW o n j r)).sum/log (n:ℝ))=(t/log (n:ℝ))*(L.map (fun r=>(-1:ℝ)^r*RW o n j r)).sum by ring,<- List.sum_map_mul_left]
    rw [Hr]
    have Hs:∀ (l:List ℕ),
     |(l.map (fun r=>(t/log (n:ℝ))*((-1:ℝ)^r*RW o n j r))).sum -
      (l.map (fun r=>L1 r*(RY (φ r-(j:ℝ)*z r)-RY ((j:ℝ)*z r)))).sum| <=
     6*|t| * (l.length:ℝ)/log (n:ℝ):=by
     intro l;induction l with
     | nil=>simp
     | cons r l' ihl =>
      simp only [F1,F9,WY]
      have Ht:|(t/log (n:ℝ))*((-1:ℝ)^r*RW o n j r) -
       L1 r*(RY (φ r-(j:ℝ)*z r)-RY ((j:ℝ)*z r))| <= 6*|t| / log (n:ℝ):=by
       have Hu:(t/log (n:ℝ))*((-1:ℝ)^r*RW o n j r) -
        L1 r*(RY (φ r-(j:ℝ)*z r)-RY ((j:ℝ)*z r)) =
        ((-1:ℝ)^r*t/log (n:ℝ))*(RW o n j r-((Ry o r:ℝ)/2) *
         (RY (φ r-(j:ℝ)*z r)-RY ((j:ℝ)*z r))):=by dsimp [L1];ring
       rw [Hu,W0,W1,W0,W2,W3,W4,Fy,Fi,KU H1]
       calc
        |t| / log (n:ℝ)*_ <= |t| / log (n:ℝ)*6 :=
         Q0 (UY hirr h01 (QT.mp hj) r) (by positivity)
        _ = 6*|t| / log (n:ℝ):=by ring
      have Hv:∀ a b c d:ℝ,(a+b)-(c+d)=(a-c)+(b-d):=fun _ _ _ _=>by ring
      rw [Hv];refine ((KV _ _).trans (W8 Ht ihl)).trans_eq ?_
      push_cast;ring
    exact (Hs L).trans (Q2 (Q0 Hb (by positivity)) H1.le)
   _ = 6*|t| * (R0:ℝ)/log (n:ℝ):=by
    rw [Qb,Qc,Ww,<- Fp,WB H4.ne',Fi]
   _ <= y/4:=hsaw
 have Hw:|(n:ℝ)⁻¹*(∑ j∈range n,
  cos ((L.map (fun r=>L1 r*(RY (φ r-(j:ℝ)*z r)-RY ((j:ℝ)*z r)))).sum)) -
  (L.map (fun r=>Ψ (L1 r) (φ r))).prod| <= y/2:=by
  have Hg:∀ {a b:ℕ},a<=b->cfQ o a<=cfQ o b:=by
   intro a b hab;induction b,hab using Yw with
   | base=>exact Fk
   | succ b hab ih =>
    have:cfQ o b<=cfQ o (b+1):=by rw [<- R3];exact JB hirr h01 (b+1)
    exact ih.trans this
  have Hx:∀ r∈L,r∈Finset.Icc (K0 q n) (Km q n):=fun r hr =>
   (QS.mp ((QM (·<=·)).mp hr)).1
  have Hy:∀ r∈L,q*log (n:ℝ)<(Ry o r:ℝ):=fun r hr =>
   (QS.mp ((QM (·<=·)).mp hr)).2
  have Hz:∀ r∈L,r < RX n:=fun r hr=>by
   by_contra hge;push Not at hge
   have Hk:n<=cfQ o r:=Uw hirr h01 (by omega) hge;have Hl:cfQ o r<=cfQ o (Km q n):=Hg (QO.mp (Hx r hr)).2
   have Hm:(n:ℝ)<=(cfQ o (Km q n):ℝ):=by exact_mod_cast (Hk.trans Hl)
   have Hn:exp (-(q^2/2)*log (n:ℝ))<1:=Za.mpr (by rw [FT];exact neg_lt_zero.mpr (by positivity));nlinarith only [Hm,hKm_le,Hn,H4]
  have HA:∀ r∈L,|L1 r| <= |t| * q⁻¹^2:=fun r hr=>by
   dsimp only [L1]
   rw [W0,W0,W2,W3,W4,Fy,Fi,W1,
    KT (Y5 (Ry o r):(0:ℝ)<=(Ry o r:ℝ)),
    KU (by positivity:0<2*log (n:ℝ))]
   have HB:=hmax_dig r (QT.mpr (Hz r hr))
   have HC:(Ry o r:ℝ)/(2*log (n:ℝ))<=q⁻¹^2:=by
    rw [Wc (by positivity)]
    have HD:0<=q⁻¹^2*log (n:ℝ):=by positivity
    linarith
   exact Q0 HC (KZ t)
  have hθ_hi:∀ r∈L,z r<=(1/2:ℝ)^(K0 q n/2):=fun r hr=>by
   dsimp only [z,RK]
   have hq:(2:ℝ)^(K0 q n/2)<=(cfQ o (r+1):ℝ):=by
    have h1:=Jw hirr h01 (r+1)
    have h2:K0 q n/2<=(r+1)/2:=by have:=(QO.mp (Hx r hr)).1;omega
    exact_mod_cast (Yi (by norm_num) h2).trans h1
   have HE:(2:ℝ)^(K0 q n/2)<=(cfQ o (r+1):ℝ)+(cfQ o r:ℝ)*RJ^[r+1] o:=by
    have HD:0<=(cfQ o r:ℝ)*RJ^[r+1] o:=Wa (Y5 _) (XZ hirr h01 (r+1)).1.le;linarith
   rw [Q00,FA];exact (inv_le_inv₀ (Fl (by positivity) HE) (by positivity)).mpr HE
  let θ_min:ℝ:=(2*q⁻¹^2*log (n:ℝ)*((n:ℝ)*exp (-(q^2/2)*log (n:ℝ))))⁻¹
  have hθ_lo:∀ r∈L,θ_min<=z r:=fun r hr=>by
   dsimp only [θ_min,z,RK];have HB:=hmax_dig r (QT.mpr (Hz r hr))
   have HF:(cfQ o (r+1):ℝ)+(cfQ o r:ℝ)*RJ^[r+1] o <=
    (2*q⁻¹^2*log (n:ℝ))*(cfQ o (Km q n):ℝ):=by
    have HG:cfQ o (r+1)<=cfQ o r*(Ry o r+1):=by
     rw [Rs];have HH:=JB hirr h01 r;nlinarith only [HH]
    have HI:(cfQ o r:ℝ)<=(cfQ o (Km q n):ℝ):=by exact_mod_cast Hg (QO.mp (Hx r hr)).2
    have HJ:=(XZ hirr h01 (r+1)).2
    have h1:(cfQ o (r+1):ℝ)<=(cfQ o r:ℝ)*((Ry o r:ℝ)+1):=by exact_mod_cast HG
    have h2:(2:ℝ)<=q⁻¹^2*log (n:ℝ):=by
     have h4:(4:ℝ)<=log (n:ℝ):=by
      have:4<=4/q:=by rw [Wd hη0];linarith
      linarith [(WC _ _).trans hlogB]
     have HK:1<=q⁻¹:=(Wl hη0).mpr (by linarith)
     have HL:1<=q⁻¹^2:=by nlinarith only [HK]
     nlinarith only [HL,h4]
    nlinarith only [h1,h2,HB,HI,HJ,Y5 (α:=ℝ) (cfQ o r)]
   have HM:(cfQ o (r+1):ℝ)+(cfQ o r:ℝ)*RJ^[r+1] o <=
    2*q⁻¹^2*log (n:ℝ)*((n:ℝ)*exp (-(q^2/2)*log (n:ℝ))) :=
    HF.trans (Q0 hKm_le (by positivity))
   exact inv_le_inv₀ (by positivity) (by have:=Rh hirr h01 r;exact Wo.mp this) |>.mpr HM
  have HN:L.IsChain (fun r s=>z s<=(2*(1/2:ℝ)^(RT n/2))*z r):=by
   rw [WI];intro i hi;have HO:L[i]'(by omega)∈L:=WQ (by omega);have HP:L[i+1]'hi∈L:=WQ hi
   have HQ:L[i]'(by omega) < L[i+1]'hi:=by
    dsimp only [L] at hi ⊢;have Hp:=WM.mp (L0.pairwise_sort (·<=·)) i (i+1) (by omega) hi (by omega)
    have HR:(L0.sort (·<=·))[i]'(by omega)≠(L0.sort (·<=·))[i+1]'hi:=fun h=>by
     have:=(List.Nodup.getElem_inj_iff (L0.sort_nodup (·<=·))).mp h;omega
    omega
   have HS:L[i]'(by omega)+RT n<=L[i+1]'hi:=by
    by_contra hltg;push Not at hltg
    exact hsep_G _ (Hx _ HO) _ (Hx _ HP) HQ hltg ⟨Hy _ HO,Hy _ HP⟩
   let r1:=L[i]'(by omega);let r2:=L[i+1]'hi
   have HT:Rt o (r2+1)=Rt o (r1+1) ++ Rt (RJ^[r1+1] o) (r2-r1):=by
    have:=JY o (r1+1) (r2-r1);rwa [show r1+1+(r2-r1)=r2+1 by omega] at this
   have HU:2^(RT n/2)<=(RE (Rt (RJ^[r1+1] o) (r2-r1))).d:=by
    have hv:=Uj (Xt hirr (r1+1)) (XZ hirr h01 (r1+1)) (r2-r1);have h1:=Xd hv;rw [Jc] at h1;exact (Yi (by norm_num) (by omega:RT n/2<=(r2-r1)/2)).trans h1
   have HV:cfQ o (r1+1)*2^(RT n/2)<=cfQ o (r2+1):=by
    unfold cfQ;rw [HT];exact (Yt _ HU).trans Vr
   have HW:(cfQ o (r1+1):ℝ)*(2:ℝ)^(RT n/2)<=(cfQ o (r2+1):ℝ):=by exact_mod_cast HV
   have HX:(cfQ o (r1+1):ℝ)+(cfQ o r1:ℝ)*RJ^[r1+1] o<=2*(cfQ o (r1+1):ℝ):=by
    have HH:(cfQ o r1:ℝ)<=(cfQ o (r1+1):ℝ):=by exact_mod_cast Hg (Yo r1)
    have HY:=(XZ hirr h01 (r1+1)).2
    have HZ:(cfQ o r1:ℝ)*RJ^[r1+1] o<=(cfQ o r1:ℝ) :=
     (Q0 HY.le (Y5 _)).trans_eq (Fj _)
    linarith
   have H00:(cfQ o (r2+1):ℝ)<=(cfQ o (r2+1):ℝ)+(cfQ o r2:ℝ)*RJ^[r2+1] o:=by
    have HD:0<=(cfQ o r2:ℝ)*RJ^[r2+1] o:=Wa (Y5 _) (XZ hirr h01 (r2+1)).1.le;linarith
   dsimp only [z,RK]
   rw [show (2*(1/2:ℝ)^(RT n/2))*((cfQ o (r1+1):ℝ)+(cfQ o r1:ℝ)*RJ^[r1+1] o)⁻¹ =
    2/((2:ℝ)^(RT n/2)*((cfQ o (r1+1):ℝ)+(cfQ o r1:ℝ)*RJ^[r1+1] o)) by
     have H01:(2:ℝ)^(RT n/2)≠0:=by positivity
     have H02:(cfQ o (r1+1):ℝ)+(cfQ o r1:ℝ)*RJ^[r1+1] o≠0:=(Wo.mp (Rh hirr h01 r1)).ne'
     rw [Q00];field_simp [H01,H02],
    FB,Wh (by have:=Rh hirr h01 r2;exact Wo.mp this)
     (by have:=Rh hirr h01 r1;exact FC (by positivity) (Wo.mp this))]
   have H03:(0:ℝ)<(2:ℝ)^(RT n/2):=by positivity
   nlinarith only [HW,HX,H00,H03]
  have hρ1:2*(1/2:ℝ)^(RT n/2)<=1:=by
   have h1:(1/2:ℝ)^(RT n/2)<=(1/2:ℝ)^2:=FS (by norm_num) (by norm_num) (by omega);norm_num at h1;linarith
  have H04:=UT H3 L L1 φ z (by positivity) HA (fun r _=>Rh hirr h01 r)
   hθ_hi hθ_lo htmax.1 (by dsimp [θ_min];positivity) (by positivity) hρ1 HN
  refine H04.trans ?_
  have H05:2/((n:ℝ)*θ_min)=4*q⁻¹^2*log (n:ℝ)*exp (-(q^2/2)*log (n:ℝ)):=by
   dsimp only [θ_min];rw [Wy,mul_inv,Fz];have H06:(n:ℝ)⁻¹*(n:ℝ)=1:=WB H4.ne';linear_combination (4*q⁻¹^2*log (n:ℝ)*exp (-(q^2/2)*log (n:ℝ)))*H06
  rw [H05]
  have H07:(L.length:ℝ)*(4*(L.length:ℝ)*(|t| * q⁻¹^2)*(2*(1/2:ℝ)^(RT n/2)) +
   (3*(|t| * q⁻¹^2)+4)*(1/2:ℝ)^(K0 q n/2) +
   4*q⁻¹^2*log (n:ℝ)*exp (-(q^2/2)*log (n:ℝ))) <=
   (R0:ℝ)*(4*(R0:ℝ)*(|t| * q⁻¹^2)*(2*(1/2:ℝ)^(RT n/2)) +
   (3*(|t| * q⁻¹^2)+4)*(1/2:ℝ)^(K0 q n/2) +
   4*q⁻¹^2*log (n:ℝ)*exp (-(q^2/2)*log (n:ℝ))):=by
   apply W9 Hb _ (by positivity) (Y5 _)
   have HD:0<=4*(|t| * q⁻¹^2)*(2*(1/2:ℝ)^(RT n/2)):=by positivity
   have h1:=Q1 Hb HD;linarith
  rw [FN,FN] at H07;linarith [H07]
 have H08:|(L.map (fun r=>Ψ (L1 r) (φ r))).prod-∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o| <= y/4 :=
  JE hη0 hη1 hn H1 H2 H4 H6 hstop hmid ⟨h01,hirr,hmax_dig,hsmall_out,hsep_G,hcard_G,hKp_gt,hKm_le⟩
 have H09:=KW
  ((n:ℝ)⁻¹*∑ j∈range n,cos (t*((RS (n-1-j) o-RS j o-JL o n q j)/log (n:ℝ))))
  ((n:ℝ)⁻¹*∑ j∈range n,cos ((L.map (fun r=>L1 r*(RY (φ r-(j:ℝ)*z r)-RY ((j:ℝ)*z r)))).sum))
  (∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o)
 have H0a:=KW
  ((n:ℝ)⁻¹*∑ j∈range n,cos ((L.map (fun r=>L1 r*(RY (φ r-(j:ℝ)*z r)-RY ((j:ℝ)*z r)))).sum))
  ((L.map (fun r=>Ψ (L1 r) (φ r))).prod)
  (∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o)
 linarith
theorem XN {t q:ℝ} (hη0:0 < q) (hη1:q<=1/16) :
 ∀ z>0,∀ᶠ n:ℕ in atTop,∀ o∈Rz n q,
  |(n:ℝ)⁻¹*(∑ j∈range n,
   cos (t*((RS (n-1-j) o-RS j o-JL o n q j)/log (n:ℝ)))) -
   ∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o| <= z:=by
 intro z hε;have H0:=UG
 let R0:ℕ:=⌈32/(q^2*Rl)⌉₊
 have H1:Tendsto (fun n:ℕ=>log (n:ℝ)) atTop atTop :=
  YN.comp KB
 have H2:Tendsto (K0 q) atTop atTop:=by
  rw [KC];intro M;obtain ⟨n₀,hn₀⟩:=Kw.mp ((H1.const_mul_atTop (by positivity:0 < q^2/Rl)).eventually (Ku (M:ℝ)));exact ⟨n₀,fun n hn=>Yc (hn₀ n hn)⟩
 have H3:Tendsto RT atTop atTop:=by
  rw [KC];intro M
  have H4:Tendsto (fun n:ℕ=>sqrt (log (n:ℝ))) atTop atTop:=by
   have:Tendsto sqrt atTop atTop:=by
    rw [KC];intro B;refine ⟨max 0 B^2,fun x hx=>(WD 0 B).trans (Zh hx)⟩
   exact this.comp H1
  obtain ⟨n₀,hn₀⟩:=Kw.mp (H4.eventually (Ku (M:ℝ)));exact ⟨n₀,fun n hn=>Yc (hn₀ n hn)⟩
 have H5:Tendsto RQ atTop atTop:=by
  rw [KC];intro M;obtain ⟨n₀,hn₀⟩:=Kw.mp (((YN.comp H1).const_mul_atTop (by norm_num:(0:ℝ)<80)).eventually (Ku (M:ℝ)))
  exact ⟨n₀,fun n hn=>by have h1:=Yc (hn₀ n hn);dsimp only [Function.comp_apply] at h1;unfold RQ;omega⟩
 have H6:∀ C:ℝ,∀ p:ℕ,
  Tendsto (fun n:ℕ=>C*(log (n:ℝ))^p*exp (-(q^2/2)*log (n:ℝ))) atTop (𝓝 0):=by
  intro C p
  have h1:Tendsto (fun x:ℝ=>x^p*exp (-(q^2/2)*x)) atTop (𝓝 0):=by
   have H7:Tendsto (fun x:ℝ=>((q^2/2)*x)^p*exp (-((q^2/2)*x))) atTop (𝓝 0):=by
    have H8:=tendsto_pow_mul_exp_neg_atTop_nhds_zero p;exact H8.comp (tendsto_id.const_mul_atTop (by positivity))
   have H9:(fun x:ℝ=>x^p*exp (-(q^2/2)*x)) =
    fun x=>(q^2/2)⁻¹^p*(((q^2/2)*x)^p*exp (-((q^2/2)*x))):=by
    ext x;rw [<- Fp,<- FP,<- Fp,WB (by positivity:q^2/2≠0),Fi,FT]
   rw [H9];have h2:=H7.const_mul ((q^2/2)⁻¹^p);rw [Fu] at h2;exact h2
  have h2:=(h1.comp H1).const_mul C;simpa [Fp] using h2
 have Ha:∀ᶠ n:ℕ in atTop,6*|t| * (R0:ℝ)/log (n:ℝ)<=z/4 :=
  ((by simpa [Wy] using (KA.comp H1).const_mul (6*|t| * (R0:ℝ)) :
   Tendsto (fun n:ℕ=>6*|t| * (R0:ℝ)/log (n:ℝ)) atTop (𝓝 0))).eventually (KL (by positivity))
 have Hb:∀ᶠ n:ℕ in atTop,
  (R0:ℝ)*(4*(R0:ℝ)*(|t| * q⁻¹^2)*(2*(1/2:ℝ)^(RT n/2)))<=z/8:=by
  have h1:Tendsto (fun n:ℕ=>(1/2:ℝ)^(RT n/2)) atTop (𝓝 0) :=
   (KE (by norm_num) (by norm_num)).comp
    (KC.mpr fun M=>by
     obtain ⟨n₀,hn₀⟩:=Kw.mp (H3.eventually (Ku (2*M)))
     exact ⟨n₀,fun n hn=>by have:=hn₀ n hn;omega⟩)
  have h2:Tendsto (fun n:ℕ=>(R0:ℝ)*(4*(R0:ℝ)*(|t| * q⁻¹^2)*(2*(1/2:ℝ)^(RT n/2)))) atTop (𝓝 0):=by
   have Hc:=h1.const_mul ((R0:ℝ)*(4*(R0:ℝ)*(|t| * q⁻¹^2)*2))
   rw [Fu] at Hc;exact Hc.congr fun n=>by ring
  exact h2.eventually (KL (by positivity))
 have Hd:∀ᶠ n:ℕ in atTop,
  (1/2:ℝ)^(K0 q n/2)<=1/4 ∧
  (R0:ℝ)*((3*(|t| * q⁻¹^2)+4)*(1/2:ℝ)^(K0 q n/2))<=z/8:=by
  have h1:Tendsto (fun n:ℕ=>(1/2:ℝ)^(K0 q n/2)) atTop (𝓝 0) :=
   (KE (by norm_num) (by norm_num)).comp
    (KC.mpr fun M=>by
     obtain ⟨n₀,hn₀⟩:=Kw.mp (H2.eventually (Ku (2*M)))
     exact ⟨n₀,fun n hn=>by have:=hn₀ n hn;omega⟩)
  have h2:Tendsto (fun n:ℕ=>(R0:ℝ)*((3*(|t| * q⁻¹^2)+4)*(1/2:ℝ)^(K0 q n/2))) atTop (𝓝 0):=by
   have Hc:=h1.const_mul ((R0:ℝ)*(3*(|t| * q⁻¹^2)+4))
   rw [Fu] at Hc;exact Hc.congr fun n=>by ring
  exact (h1.eventually (KL (by norm_num))).and (h2.eventually (KL (by positivity)))
 have He:∀ᶠ n:ℕ in atTop,
  (R0:ℝ)*(4*q⁻¹^2*log (n:ℝ)*exp (-(q^2/2)*log (n:ℝ)))<=z/4:=by
  have h:=H6 ((R0:ℝ)*(4*q⁻¹^2)) 1;simpa [pow_one,Fp] using h.eventually (KL (by positivity))
 have Hf:∀ᶠ n:ℕ in atTop,
  4*q⁻¹^4*(log (n:ℝ))^22*exp (-(q^2/2)*log (n:ℝ))<1 :=
  (H6 (4*q⁻¹^4) 22).eventually (KK Wu)
 have Hg:∀ᶠ n:ℕ in atTop,
  (R0:ℝ)*((|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2))<=z/4:=by
  have Hh:(7/12:ℝ)<=log 2:=by
   have Hi:(1/3:ℝ)<=log (3/2):=by
    have:=Z1 (by norm_num:(0:ℝ)<2/3)
    rw [show (2/3:ℝ)=(3/2)⁻¹ by norm_num,YT] at this;linarith
   have Hj:(1/4:ℝ)<=log (4/3):=by
    have:=Z1 (by norm_num:(0:ℝ)<3/4)
    rw [show (3/4:ℝ)=(4/3)⁻¹ by norm_num,YT] at this;linarith
   have Hk:log (2:ℝ)=log (3/2)+log (4/3):=by
    rw [<- YS (by norm_num) (by norm_num)];norm_num
   linarith
  have Hl:Tendsto (fun n:ℕ=>(R0:ℝ)*((|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2))) atTop (𝓝 0):=by
   have Hm:∀ᶠ n:ℕ in atTop,
    (R0:ℝ)*((|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2))<=(R0:ℝ)*(|t| * q⁻¹^2)/log (n:ℝ):=by
    filter_upwards [H1.eventually (Ku (16:ℝ))] with n hlog
    have Hn:0 < log (n:ℝ):=by linarith
    have Ho:(log (n:ℝ))^21<=(2:ℝ)^(RQ n/2):=by
     have h1:80*log (log (n:ℝ))<(RQ n:ℝ):=by unfold RQ;push_cast;exact Yb _
     have h2:(RQ n:ℝ)-1<=2*((RQ n/2:ℕ):ℝ):=by
      have:RQ n<=2*(RQ n/2)+1:=by omega
      have Hp:(RQ n:ℝ)<=2*((RQ n/2:ℕ):ℝ)+1:=by exact_mod_cast this
      linarith
     have Hq:(2:ℝ)<=log (log (n:ℝ)):=by
      have Hr:exp 2<=16:=by
       have Hc:2<=4*log 2:=by linarith
       have h3:exp (4*log 2)=16:=by
        rw [show (4:ℝ)*log 2=((4:ℕ):ℝ)*log 2 by norm_num,
         Z7,Z8 (by norm_num)];norm_num
       exact (Z9.mpr Hc).trans_eq h3
      exact (Z0 Hn).mpr (Hr.trans hlog)
     have Hs:log ((log (n:ℝ))^21)=21*log (log (n:ℝ)):=by rw [YR];ring
     have Ht:log ((2:ℝ)^(RQ n/2))=((RQ n/2:ℕ):ℝ)*log 2:=by rw [YR]
     exact (YY (FE Hn 21) (by positivity)).mp (by nlinarith only [h1,h2,Hq,Hh,Hs,Ht])
    rw [show (R0:ℝ)*((|t| * q⁻¹^2*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2)) =
     ((R0:ℝ)*(|t| * q⁻¹^2)*(log (n:ℝ))^20)/(2:ℝ)^(RQ n/2) by ring,
     Wh (by positivity) Hn]
    have:(R0:ℝ)*(|t| * q⁻¹^2)*(log (n:ℝ))^21<=(R0:ℝ)*(|t| * q⁻¹^2)*(2:ℝ)^(RQ n/2) :=
     Q0 Ho (by positivity)
    have Hu:(log (n:ℝ))^20*log (n:ℝ)=(log (n:ℝ))^21:=by ring
    rw [Fp,Hu];exact this
   have Hv:Tendsto (fun n:ℕ=>(R0:ℝ)*(|t| * q⁻¹^2)/log (n:ℝ)) atTop (𝓝 0):=by
    have h1:=(KA.comp H1).const_mul ((R0:ℝ)*(|t| * q⁻¹^2));rw [Fu] at h1
    exact h1.congr fun n=>by dsimp only [Function.comp_apply];rw [Wy]
   exact Q8 Kz Hv
    (Fh fun _=>by positivity) Hm
  exact Hl.eventually (KL (by positivity))
 filter_upwards [Ku 16,H1.eventually (Ku (max (4/q) (2*Rl/q^2))),
  Ha,Hb,Hd,He,Hf,Hg,H3.eventually (Ku 4)] with
  n hn hlogB hsaw hrho htmax htmin hstop hmid hg4
 exact Xg hη0 hη1 hn hlogB hsaw hrho htmax htmin hstop hmid hg4
lemma Vf {t:ℝ} (ht:t≠0) :
 Tendsto (fun o:ℝ =>
  ((1-2*o^2)/Rl)*((|t| / (2*log 2)) *
   ∫ u in Ioo (|t| * o/2) (|t| * o⁻¹^2/2),(1-RV u)/u^2))
  (𝓝[>] (0:ℝ)) (𝓝 ((kestenGamma:ℝ)*|t|)):=by
 have H0:0 < |t| := abs_pos.mpr ht
 have H1:Tendsto (fun o:ℝ=>∫ u in Ioo (|t| * o/2) (|t| * o⁻¹^2/2),(1-RV u)/u^2)
  (𝓝[>] (0:ℝ)) (𝓝 (∫ u in Ioi (0:ℝ),(1-RV u)/u^2)):=by
  have H2:Tendsto (fun o:ℝ=>∫ u in Ioi (0:ℝ),
   (Ioo (|t| * o/2) (|t| * o⁻¹^2/2)).indicator (fun x=>(1-RV x)/x^2) u)
   (𝓝[>] (0:ℝ)) (𝓝 (∫ u in Ioi (0:ℝ),(1-RV u)/u^2)):=by
   apply tendsto_integral_filter_of_dominated_convergence (fun u=>(1-RV u)/u^2)
   . exact Fh fun o =>
      ((ZZ.sub Jo.measurable).div (K1.pow_const 2) |>.indicator ZU).aestronglyMeasurable
   . exact Fh fun o=>Ky _ fun u=>by
      rw [YF]
      by_cases hu:u∈Ioo (|t| * o/2) (|t| * o⁻¹^2/2)
      . rw [Zy hu,KT (Wb (by linarith [(R4 u).2]) (Wq u))]
      . rw [Zz hu,W5];exact Wb (by linarith [(R4 u).2]) (Wq u)
   . exact VH
   . filter_upwards [Kx measurableSet_Ioi] with u hu
     have H3:0 < u:=hu;apply Kz.congr'
     have H4:∀ᶠ o:ℝ in 𝓝[>] (0:ℝ),|t| * o/2 < u:=by
      have h1:Tendsto (fun o:ℝ=>|t| * o/2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
       have hc:Continuous (fun o:ℝ=>|t| * o/2):=by fun_prop
       have H5:=(hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left (KI (s:=Ioi (0:ℝ)));rw [Fu,zero_div] at H5;exact H5
      exact h1.eventually (KK H3)
     have H6:∀ᶠ o:ℝ in 𝓝[>] (0:ℝ),u < |t| * o⁻¹^2/2:=by
      have H7:Tendsto (fun o:ℝ=>o⁻¹) (𝓝[>] (0:ℝ)) atTop:=tendsto_inv_nhdsGT_zero
      have H8:Tendsto (fun o:ℝ=>|t| * o⁻¹^2/2) (𝓝[>] (0:ℝ)) atTop:=by
       have h1:Tendsto (fun x:ℝ=>x^2) atTop atTop:=tendsto_pow_atTop (by norm_num);have h2:=(h1.comp H7).const_mul_atTop H0;simpa [Wy,Fo,mul_left_comm,Fp] using h2.const_mul_atTop (by norm_num:(0:ℝ)<1/2)
      exact H8.eventually (Kv u)
     filter_upwards [H4,H6] with o h1 h2
     exact (Zy (show u∈Ioo (|t| * o/2) (|t| * o⁻¹^2/2) from ⟨h1,h2⟩) (fun x:ℝ=>(1-RV x)/x^2)).symm
  refine H2.congr' ?_
  have hpos_η:∀ᶠ o:ℝ in 𝓝[>] (0:ℝ),(0:ℝ) < o:=KJ
  filter_upwards [hpos_η] with o hη
  have H9:Ioo (|t| * o/2) (|t| * o⁻¹^2/2)⊆Ioi (0:ℝ) :=
   fun x hx=>lt_of_le_of_lt (by positivity) hx.1
  rw [Ka ZU,ZB.mpr H9]
 have Ha:Tendsto (fun o:ℝ=>(1-2*o^2)/Rl) (𝓝[>] (0:ℝ)) (𝓝 (1/Rl)):=by
  have hc:Continuous (fun o:ℝ=>(1-2*o^2)/Rl):=by fun_prop
  have h1:=(hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left (KI (s:=Ioi (0:ℝ)));rw [show (1-2*(0:ℝ)^2)/Rl=1/Rl by ring] at h1;exact h1
 have Hb:=Ha.mul (H1.const_mul (|t| / (2*log 2)));have Hc:(kestenGamma:ℝ)=(∫ u in Ioi (0:ℝ),(1-RV u)/u^2)/(2*Rl*log 2):=rfl
 have Hd:(1/Rl)*((|t| / (2*log 2))*∫ u in Ioi (0:ℝ),(1-RV u)/u^2)=(kestenGamma:ℝ)*|t| := by
  rw [Hc];ring
 rwa [Hd] at Hb
theorem kesten_cos_limit (t:ℝ) :
 Tendsto (fun n:ℕ=>∫ o in Ico (0:ℝ) 1,
  (n:ℝ)⁻¹*∑ j∈range n,
   cos (t*((RS (n-1-j) o-RS j o)/log (n:ℝ))))
  atTop (𝓝 (exp (-(kestenGamma:ℝ)*|t|))):=by
 by_cases ht:t=0
 . subst ht
   simp only [Fv,Real.cos_zero,W5,Fu,Real.exp_zero];apply Kz.congr'
   filter_upwards [Ku 1] with n hn
   have H0:(0:ℝ)<(n:ℝ):=by exact_mod_cast hn
   rw [Qb,Qc,Ww,Fj,WB H0.ne',
    K5,Wv,Fj]
   change 1=(volume (Ico (0:ℝ) 1)).toReal;rw [YH,Fr,Zt Wt]
 ·
  rw [KG];intro y hε;have H1:=UG
  let L0:ℝ:=80/Rl+30
  have H2:0 < L0:=by dsimp [L0];have:=UG;positivity
  have H3:Tendsto (fun q:ℝ=>exp (-(((1-2*q^2)/Rl)*((|t| / (2*log 2)) *
   ∫ u in Ioo (|t| * q/2) (|t| * q⁻¹^2/2),(1-RV u)/u^2))))
   (𝓝[>] (0:ℝ)) (𝓝 (exp (-(kestenGamma:ℝ)*|t|))):=by
   have h1:=(continuous_exp.continuousAt.tendsto.comp ((Vf ht).neg));rw [show -((kestenGamma:ℝ)*|t|)=-(kestenGamma:ℝ)*|t| by ring] at h1;exact h1
  have hev_η:∀ᶠ q:ℝ in 𝓝[>] (0:ℝ),
   q<=1/16∧40*|t| * sqrt q < y/7∧2*L0*q < y/7 ∧
   |exp (-(((1-2*q^2)/Rl)*((|t| / (2*log 2)) *
    ∫ u in Ioo (|t| * q/2) (|t| * q⁻¹^2/2),(1-RV u)/u^2))) -
    exp (-(kestenGamma:ℝ)*|t|)| < y/7:=by
   have h1:∀ᶠ q:ℝ in 𝓝[>] (0:ℝ),q<=1/16:=Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1/16) |> Filter.mem_of_superset <| fun _ h=>h.2.le
   have h2:∀ᶠ q:ℝ in 𝓝[>] (0:ℝ),40*|t| * sqrt q < y/7:=by
    have hc:Tendsto (fun q:ℝ=>40*|t| * sqrt q) (𝓝[>] (0:ℝ)) (𝓝 0):=by
     have H4:Continuous (fun q:ℝ=>40*|t| * sqrt q):=by fun_prop
     have H5:=(H4.continuousAt (x:=(0:ℝ))).tendsto.mono_left (KI (s:=Ioi (0:ℝ)));rw [Real.sqrt_zero,Fu] at H5;exact H5
    exact hc.eventually (KK (by positivity))
   have h3:∀ᶠ q:ℝ in 𝓝[>] (0:ℝ),2*L0*q < y/7:=by
    have hc:Tendsto (fun q:ℝ=>2*L0*q) (𝓝[>] (0:ℝ)) (𝓝 0):=by
     have H4:Continuous (fun q:ℝ=>2*L0*q):=by fun_prop
     have H5:=(H4.continuousAt (x:=(0:ℝ))).tendsto.mono_left (KI (s:=Ioi (0:ℝ)));rw [Fu] at H5;exact H5
    exact hc.eventually (KK (by positivity))
   have h4:∀ᶠ q:ℝ in 𝓝[>] (0:ℝ),
    |exp (-(((1-2*q^2)/Rl)*((|t| / (2*log 2)) *
     ∫ u in Ioo (|t| * q/2) (|t| * q⁻¹^2/2),(1-RV u)/u^2))) -
     exp (-(kestenGamma:ℝ)*|t|)| < y/7 :=
    Metric.tendsto_nhds.mp H3 (y/7) (by positivity)
   exact (h1.and (h2.and (h3.and h4)))
  have hpos_η:∀ᶠ q:ℝ in 𝓝[>] (0:ℝ),(0:ℝ) < q:=KJ;obtain ⟨q,hη0,hη1,hη_sm,hη_gd,hη_exp⟩:=(hpos_η.and hev_η).exists
  have H6:Tendsto (fun n:ℕ=>log (n:ℝ)) atTop atTop :=
   YN.comp KB
  have H7:Tendsto (K0 q) atTop atTop:=by
   rw [KC];intro M;obtain ⟨n₀,hn₀⟩:=Kw.mp ((H6.const_mul_atTop (by positivity:0 < q^2/Rl)).eventually (Ku (M:ℝ)));exact ⟨n₀,fun n hn=>Yc (hn₀ n hn)⟩
  let cη:ℝ:=((1-2*q^2)/Rl)*((|t| / (2*log 2)) *
   ∫ u in Ioo (|t| * q/2) (|t| * q⁻¹^2/2),(1-RV u)/u^2)
  let L1 (n:ℕ):ℕ:=Km q n+1-K0 q n
  have H8:Tendsto (fun n:ℕ=>(L1 n:ℝ)/log (n:ℝ)) atTop (𝓝 ((1-2*q^2)/Rl)):=by
   have H9:Tendsto (fun n:ℕ=>1/log (n:ℝ)) atTop (𝓝 0) :=
    (KA.comp H6).congr fun n=>by dsimp only [Function.comp_apply];rw [FA]
   have Ha:Tendsto (fun n:ℕ=>(K0 q n:ℝ)/log (n:ℝ)) atTop (𝓝 (q^2/Rl)):=by
    have Hb:∀ᶠ n:ℕ in atTop,q^2/Rl-1/log (n:ℝ)<=(K0 q n:ℝ)/log (n:ℝ):=by
     filter_upwards [H6.eventually (Ku (1:ℝ))] with n hlog
     have Hc:0 < log (n:ℝ):=by linarith
     rw [show q^2/Rl-1/log (n:ℝ)=(q^2/Rl*log (n:ℝ)-1)/log (n:ℝ) by field_simp [Hc.ne'],
      Wi Hc]
     unfold K0;linarith [Yb (q^2/Rl*log (n:ℝ))]
    have Hd:∀ᶠ n:ℕ in atTop,(K0 q n:ℝ)/log (n:ℝ)<=q^2/Rl:=by
     filter_upwards [H6.eventually (Ku (1:ℝ))] with n hlog
     rw [Wc (by linarith:0 < log (n:ℝ))];exact Ya (by positivity)
    have He:Tendsto (fun n:ℕ=>q^2/Rl-1/log (n:ℝ)) atTop (𝓝 (q^2/Rl)):=by
     have h1:=(Kz (x:=q^2/Rl)).sub H9;rwa [Fr] at h1
    exact Q8 He Kz Hb Hd
   have Hf:Tendsto (fun n:ℕ=>(Km q n:ℝ)/log (n:ℝ)) atTop (𝓝 ((1-q^2)/Rl)):=by
    have Hb:∀ᶠ n:ℕ in atTop,(1-q^2)/Rl-1/log (n:ℝ)<=(Km q n:ℝ)/log (n:ℝ):=by
     filter_upwards [H6.eventually (Ku (1:ℝ))] with n hlog
     have Hc:0 < log (n:ℝ):=by linarith
     rw [show (1-q^2)/Rl-1/log (n:ℝ)=((1-q^2)/Rl*log (n:ℝ)-1)/log (n:ℝ) by field_simp [Hc.ne'],
      Wi Hc]
     unfold Km;linarith [Yb ((1-q^2)/Rl*log (n:ℝ))]
    have Hd:∀ᶠ n:ℕ in atTop,(Km q n:ℝ)/log (n:ℝ)<=(1-q^2)/Rl:=by
     filter_upwards [H6.eventually (Ku (1:ℝ))] with n hlog
     rw [Wc (by linarith:0 < log (n:ℝ))];exact Ya (Wb (by nlinarith) UG.le |> fun h=>Wa h (by linarith))
    have He:Tendsto (fun n:ℕ=>(1-q^2)/Rl-1/log (n:ℝ)) atTop (𝓝 ((1-q^2)/Rl)):=by
     have h1:=(Kz (x:=(1-q^2)/Rl)).sub H9;rwa [Fr] at h1
    exact Q8 He Kz Hb Hd
   have h1:Tendsto (fun n:ℕ=>(Km q n:ℝ)/log (n:ℝ)+1/log (n:ℝ)-(K0 q n:ℝ)/log (n:ℝ))
    atTop (𝓝 ((1-2*q^2)/Rl)):=by
    have H5:=(Hf.add H9).sub Ha;rwa [show (1-q^2)/Rl+0-q^2/Rl=(1-2*q^2)/Rl by ring] at H5
   refine h1.congr' ?_
   filter_upwards [H6.eventually (Ku (1:ℝ))] with n hlog
   have Hg:K0 q n<=Km q n+1:=(Yd (Q1
    (Q2 (by nlinarith only [hη0,hη1]) UG.le) (by linarith))).trans (Yo _)
   dsimp only [L1];rw [Y6 Hg,Y7,Nat.cast_one];ring
  have Hh:Tendsto L1 atTop atTop:=by
   rw [KC];intro M;have Hi:0<(1-2*q^2)/Rl:=FD (by nlinarith) UG;have h1:=H8.eventually (le_mem_nhds (by linarith:((1-2*q^2)/Rl)/2<(1-2*q^2)/Rl));have h2:=H6.eventually (Ku (max 1 ((M:ℝ)/(((1-2*q^2)/Rl)/2))));obtain ⟨n₀,hn₀⟩:=Kw.mp (h1.and h2);refine ⟨n₀,fun n hn=>?_⟩;have ⟨hr,hlog⟩:=hn₀ n hn;have Hj:1<=log (n:ℝ):=(WC _ _).trans hlog;have Hk:(M:ℝ)/(((1-2*q^2)/Rl)/2)<=log (n:ℝ):=(WD _ _).trans hlog
   have Hl:(M:ℝ)<=(L1 n:ℝ):=by
    have H5:=(Wd (by linarith:0 < log (n:ℝ))).mp hr;have Hm:=(Wc (by positivity:0<((1-2*q^2)/Rl)/2)).mp Hk;nlinarith
   exact_mod_cast Hl
  have Hn:Tendsto RT atTop atTop:=by
   rw [KC];intro M
   have Ho:Tendsto (fun n:ℕ=>sqrt (log (n:ℝ))) atTop atTop:=by
    have:Tendsto sqrt atTop atTop:=by
     rw [KC];intro B;refine ⟨max 0 B^2,fun x hx=>(WD 0 B).trans (Zh hx)⟩
    exact this.comp H6
   obtain ⟨n₀,hn₀⟩:=Kw.mp (Ho.eventually (Ku (M:ℝ)));exact ⟨n₀,fun n hn=>Yc (hn₀ n hn)⟩
  have Hp:Tendsto (fun n:ℕ=>(RT n:ℝ)/(L1 n:ℝ)) atTop (𝓝 0):=by
   have Hq:Tendsto (fun n:ℕ=>sqrt (log (n:ℝ))/log (n:ℝ)) atTop (𝓝 0):=by
    have Hr:Tendsto (fun x:ℝ=>sqrt x/x) atTop (𝓝 0):=by
     have Hs:Tendsto sqrt atTop atTop:=by
      rw [KC];intro B;refine ⟨max 0 B^2,fun x hx=>(WD 0 B).trans (Zh hx)⟩
     refine (KA.comp Hs).congr' ?_
     filter_upwards [Ku (1:ℝ)] with x hx
     have Ht:0 < sqrt x:=Zc.mpr (by linarith);rw [Function.comp_apply,FB,div_eq_div_iff Ht.ne' (by linarith),Fi,Zf (by linarith)]
    exact Hr.comp H6
   have Hu:=Hq.div H8 (FD (by nlinarith) UG).ne';rw [zero_div] at Hu
   refine Q8 Kz Hu
    (Fh fun _=>by positivity) ?_
   filter_upwards [H6.eventually (Ku (1:ℝ)),Hh.eventually (Ku 1)] with n hlog hNn
   have Hv:(0:ℝ)<(L1 n:ℝ):=by exact_mod_cast hNn
   have Hc:0 < log (n:ℝ):=by linarith
   dsimp only [Pi.div_apply];rw [div_div_div_cancel_right₀ Hc.ne'];exact Q2 (Ya (Zd _)) Hv.le
  have Hw:Tendsto (fun n:ℕ=>(L1 n:ℝ)*∫ o,Rd t q n (Ry o 0) ∂μG) atTop (𝓝 cη):=by
   have Hx:=H8.mul (X8 ht hη0 hη1)
   refine Hx.congr' ?_
   filter_upwards [H6.eventually (Ku (1:ℝ))] with n hlog
   have Hc:0 < log (n:ℝ):=by linarith
   field_simp [Hc.ne']
  have Hy:=VQ (fun n a=>(Ug t q n a).1) (fun n a=>(Ug t q n a).2)
   Hh Hn Hp Hw
  have Hz:=V9 hη0 (by linarith:q<=1/4);have HA:=V1 hη0 hη1;have HB:=XN (t:=t) hη0 hη1 (y/7) (by positivity);have HC:=(KG.mp (Jz (t:=t) hη0 hη1)) (y/7) (by positivity)
  have HD:∀ᶠ n:ℕ in atTop,8*(5/6:ℝ)^(K0 q n) < y/7:=by
   have h1:Tendsto (fun n:ℕ=>8*(5/6:ℝ)^(K0 q n)) atTop (𝓝 0):=by
    have H5:=((KE (by norm_num:(0:ℝ)<=5/6)
     (by norm_num:(5/6:ℝ)<1)).comp H7).const_mul 8
    rwa [Fu] at H5
   exact h1.eventually (KK (by positivity))
  have HE:=(KG.mp Hy) (y/7) (by positivity)
  have HF:=(Ku 16).and ((H6.eventually (Ku (1:ℝ))).and
   (Hz.and (HA.and (HB.and ((Kw.mpr HC).and (HD.and (Kw.mpr HE)))))))
  obtain ⟨n₀,hn₀⟩:=Kw.mp HF;refine ⟨n₀,fun n hn=>?_⟩;obtain ⟨hn16,Hj,hsm_bd,hgd_bd,hdec_bd,hph_bd,hmix_bd,hpois_bd⟩:=hn₀ n hn
  have H0:(0:ℝ)<(n:ℝ):=by exact_mod_cast (show 0 < n by omega)
  have HG:0 < log (n:ℝ):=by linarith
  have HH:K0 q n<=Km q n:=Yd (Q1
   (Q2 (by nlinarith only [hη0,hη1]) UG.le) HG.le)
  let L2:=∫ o in Ico (0:ℝ) 1,(n:ℝ)⁻¹*∑ j∈range n,
   cos (t*((RS (n-1-j) o-RS j o)/log (n:ℝ)))
  let L3:=∫ o in Ico (0:ℝ) 1,(n:ℝ)⁻¹*∑ j∈range n,
   cos (t*((RS (n-1-j) o-RS j o-JL o n q j)/log (n:ℝ)))
  let L4:=∫ o in Ico (0:ℝ) 1,∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o
  let L5:=∫ o in Ico (0:ℝ) 1,∏ r∈Finset.Icc (K0 q n) (Km q n),RU t q n r o
  let I_μG:=∫ o,(∏ i∈range (L1 n),(1-Rd t q n (Ry o i))) ∂μG
  have HI (m:ℕ):Measurable (fun o:ℝ=>RS m o):=by
   unfold RS;apply Qz;intro k _
   have HJ:Measurable (fun x:ℝ=>Int.fract x):=by
    have:(fun x:ℝ=>Int.fract x)=fun x=>x-((⌊x⌋:ℤ):ℝ):=by ext x;rfl
    rw [this]
    have HK:Measurable (fun x:ℝ=>(⌊x⌋:ℤ)):=measurable_to_countable' fun z=>by
     have:(fun x:ℝ=>(⌊x⌋:ℤ)) ⁻¹' {z}=Ico (z:ℝ) ((z:ℝ)+1):=by ext x;simp
     rw [this];exact ZV
    exact K1.sub ((ZM (f:=((↑):ℤ->ℝ))).comp HK)
   exact (HJ.comp (K1.mul ZZ)).sub ZZ
  have HL (j:ℕ):Measurable (fun o:ℝ=>JL o n q j):=by
   unfold JL
   exact Qz _ fun r _=>ZN
    (ZY ((ZM (f:=((↑):ℕ->ℝ))).comp (Ue r)) ZZ)
    (ZZ.mul (Jh n j r)) ZZ
  have HM:IntegrableOn (fun o=>(n:ℝ)⁻¹*∑ j∈range n,
   cos (t*((RS (n-1-j) o-RS j o)/log (n:ℝ)))) (Ico (0:ℝ) 1) volume :=
   ZR vIcoLt
    (ZZ.mul (Qz _ fun j _=>YL.measurable.comp
     (ZZ.mul (((HI _).sub (HI _)).div_const _)))).aestronglyMeasurable 1
    (Ky _ fun o=>by
     rw [YF,W0,KU (Wo.mpr H0)]
     calc
      _ <= (n:ℝ)⁻¹*∑ _j∈range n,(1:ℝ) :=
       Q0 ((Q9 _ _).trans (Qa fun _ _=>YJ _)) (Wn.mpr H0.le)
      _ = 1:=by rw [Qb,Qc,Ww,Fj,WB H0.ne'])
  have HN:IntegrableOn (fun o=>(n:ℝ)⁻¹*∑ j∈range n,
   cos (t*((RS (n-1-j) o-RS j o-JL o n q j)/log (n:ℝ)))) (Ico (0:ℝ) 1) volume :=
   ZR vIcoLt
    (ZZ.mul (Qz _ fun j _=>YL.measurable.comp
     (ZZ.mul ((((HI _).sub (HI _)).sub (HL j)).div_const _)))).aestronglyMeasurable 1
    (Ky _ fun o=>by
     rw [YF,W0,KU (Wo.mpr H0)]
     calc
      _ <= (n:ℝ)⁻¹*∑ _j∈range n,(1:ℝ) :=
       Q0 ((Q9 _ _).trans (Qa fun _ _=>YJ _)) (Wn.mpr H0.le)
      _ = 1:=by rw [Qb,Qc,Ww,Fj,WB H0.ne'])
  have HO:IntegrableOn (fun o=>∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o) (Ico (0:ℝ) 1) volume :=
   ZR vIcoLt
    (QA _ fun r _=>J8 hη0 (by omega) r).aestronglyMeasurable 1
    (Ky _ fun o=>by rw [YF,Qy];exact Qd (fun _ _=>KZ _) (fun r _=>Ja hη0 (by omega) r o))
  have HP:|L2-L3| < y/7:=by
   dsimp only [L2,L3];rw [<- Kn HM HN]
   have HQ:IntegrableOn (fun o=>|t| * ((n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)|)) (Ico (0:ℝ) 1) volume:=by
    have hm:Measurable (fun o=>|t| * ((n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)|)) :=
     ZZ.mul (ZZ.mul (Qz _ fun j _=>((HL j).div_const _).abs))
    have HR:∀ᵐ o ∂(volume.restrict (Ico (0:ℝ) 1)),Irrational o∧o∈Ioo (0:ℝ) 1:=by
     have h0:(volume:Measure ℝ) ({(0:ℝ)}∪{o:ℝ | ¬ Irrational o})=0 :=
      measure_union_null (by simp) (KP (fun o h=>by simpa [Irrational] using h) (Set.Countable.measure_zero (ZG _) _))
     have HS:(volume.restrict (Ico (0:ℝ) 1)) ({(0:ℝ)}∪{o:ℝ | ¬ Irrational o})=0:=by
      rw [KR ZV];exact KP ZH h0
     have HT:∀ᵐ o ∂(volume.restrict (Ico (0:ℝ) 1)),o∉({(0:ℝ)}∪{o:ℝ | ¬ Irrational o}):=by
      rw [ae_iff];simpa using HS
     filter_upwards [Kx ZV,HT] with o hIco hnot
     simp only [Set.mem_union,Set.mem_singleton_iff,Set.mem_ofPred,not_or,not_not] at hnot;exact ⟨hnot.2,⟨Fm hIco.1 (Ne.symm hnot.1),hIco.2⟩⟩
    refine ZR vIcoLt hm.aestronglyMeasurable
     (|t| * (2*(RX n:ℝ)*(q*log (n:ℝ)+1)/log (n:ℝ))) ?_
    filter_upwards [HR] with o ⟨hirr,hα⟩
    rw [YF,KT (Wa (KZ t) (Wa (Wn.mpr H0.le) (Qk fun _ _=>KZ _)))];apply Q0 _ (KZ t)
    calc
     (n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)|
      <= (n:ℝ)⁻¹*∑ _j∈range n,(2*(RX n:ℝ)*(q*log (n:ℝ)+1)/log (n:ℝ)):=by
       apply Q0 _ (Wn.mpr H0.le);apply Qa;intro j _;rw [W1,KU HG];apply Q2 _ HG.le;unfold JL
       calc
        _ <= ∑ r∈range (RX n),|if (Ry o r:ℝ)<=q*log (n:ℝ) then (-1:ℝ)^r*RW o n j r else 0| :=
         Q9 _ _
        _ <= ∑ _r∈range (RX n),(2*(q*log (n:ℝ)+1)):=by
         apply Qa;intro r _;split_ifs with Hg
         . rw [W0,W2,W3,W4,Fy,Fi]
           exact (R6 hirr hα n j r).trans (by linarith)
         . rw [W5];positivity
        _ = 2*(RX n:ℝ)*(q*log (n:ℝ)+1):=by rw [Qb,Qc,Ww];ring
     _ = 2*(RX n:ℝ)*(q*log (n:ℝ)+1)/log (n:ℝ):=by
      rw [Qb,Qc,Ww,<- Fp,WB H0.ne',Fi]
   calc
    _ <= ∫ o in Ico (0:ℝ) 1,|(n:ℝ)⁻¹*∑ j∈range n,
     cos (t*((RS (n-1-j) o-RS j o)/log (n:ℝ))) -
     (n:ℝ)⁻¹*∑ j∈range n,
      cos (t*((RS (n-1-j) o-RS j o-JL o n q j)/log (n:ℝ)))| := Q4
    _ <= ∫ o in Ico (0:ℝ) 1,|t| * ((n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)|):=by
     apply K6 (HM.sub HN).abs HQ ZV;intro o _;dsimp only [Pi.sub_apply]
     rw [<- FJ,<- Qh,W0,KU (Wo.mpr H0),
      show |t| * ((n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)|) =
       (n:ℝ)⁻¹*∑ j∈range n,|t| * |JL o n q j/log (n:ℝ)| by rw [<- Qw];ring]
     apply Q0 _ (Wn.mpr H0.le);refine (Q9 _ _).trans (Qa fun j _=>?_)
     refine (Ud _ _).trans_eq ?_
     rw [show t*((RS (n-1-j) o-RS j o)/log (n:ℝ)) -
      t*((RS (n-1-j) o-RS j o-JL o n q j)/log (n:ℝ)) =
      t*(JL o n q j/log (n:ℝ)) by ring,W0]
    _ = |t| * ∫ o in Ico (0:ℝ) 1,(n:ℝ)⁻¹*∑ j∈range n,|JL o n q j/log (n:ℝ)| := Kj _ _
    _ <= |t| * (40*sqrt q):=Q0 hsm_bd (KZ t)
    _ < y/7:=by linarith
  have HU:|L3-L4| < 2*y/7:=by
   dsimp only [L3,L4];rw [<- Kn HN HO]
   have HV:IntegrableOn (fun o=>y/7+(Ico (0:ℝ) 1 \ Rz n q).indicator (fun _=>(2:ℝ)) o) (Ico (0:ℝ) 1) volume :=
    (Kh vIco).add
     ((Kh vIco).indicator (ZV.diff (XF n q)))
   calc
    _ <= ∫ o in Ico (0:ℝ) 1,
     |(n:ℝ)⁻¹*(∑ j∈range n,cos (t*((RS (n-1-j) o-RS j o-JL o n q j)/log (n:ℝ)))) -
      ∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o| := Q4
    _ <= ∫ o in Ico (0:ℝ) 1,(y/7+(Ico (0:ℝ) 1 \ Rz n q).indicator (fun _=>(2:ℝ)) o):=by
     apply K6 (HN.sub HO).abs HV ZV;intro o hαI;dsimp only [Pi.sub_apply]
     by_cases hα:o∈Rz n q
     . rw [Zz (fun h=>h.2 hα),Fs];exact hdec_bd o hα
     . rw [Zy (show o∈Ico (0:ℝ) 1 \ Rz n q from ⟨hαI,hα⟩)]
       have h1:|(n:ℝ)⁻¹*∑ j∈range n,cos (t*((RS (n-1-j) o-RS j o-JL o n q j)/log (n:ℝ)))| <= 1:=by
        rw [W0,KU (Wo.mpr H0)]
        calc
         _ <= (n:ℝ)⁻¹*∑ _j∈range n,(1:ℝ) :=
          Q0 ((Q9 _ _).trans (Qa fun _ _=>YJ _)) (Wn.mpr H0.le)
         _ = 1:=by rw [Qb,Qc,Ww,Fj,WB H0.ne']
       have h2:|∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o| <= 1:=by
        rw [Qy];exact Qd (fun _ _=>KZ _) (fun r _=>Ja hη0 (by omega) r o)
       linarith [W7 ((n:ℝ)⁻¹*∑ j∈range n,cos (t*((RS (n-1-j) o-RS j o-JL o n q j)/log (n:ℝ))))
        (∏ r∈Finset.Icc (K0 q n) (Km q n),RR t q n r o)]
    _ = y/7+2*(volume (Ico (0:ℝ) 1 \ Rz n q)).toReal:=by
     have HW:IntegrableOn (fun _ : ℝ=>y/7) (Ico (0:ℝ) 1) volume :=
      Kh vIco
     have HX:IntegrableOn (fun o:ℝ=>(Ico (0:ℝ) 1 \ Rz n q).indicator (fun _=>(2:ℝ)) o) (Ico (0:ℝ) 1) volume :=
      (Kh vIco).indicator (ZV.diff (XF n q))
     rw [Ko HW HX,
      K5,Ka (ZV.diff (XF n q)),
      ZB.mpr Set.sdiff_subset,K5,Wv,Wv]
     change (volume (Ico (0:ℝ) 1)).toReal*(y/7)+(volume (Ico (0:ℝ) 1 \ Rz n q)).toReal*2=_;rw [YH,Fr,Zt Wt,Fi,Fo]
    _ <= y/7+2*(L0*q):=by linarith
    _ < 2*y/7:=by linarith
  have HY:|L4-L5| < y/7:=by simpa [Zi,L4,L5] using hph_bd
  have HZ:|L5-I_μG| < y/7:=by
   let H (u:ℝ):ℝ:=∏ i∈range (L1 n),(1-Rd t q n (Ry u i))
   have H00 (o:ℝ):∏ r∈Finset.Icc (K0 q n) (Km q n),RU t q n r o=H (RJ^[K0 q n] o):=by
    dsimp only [H]
    refine prod_bij (fun r _=>r-K0 q n) ?_ ?_ ?_ ?_
    . intro r hr;simp only [QO] at hr;exact QT.mpr (by dsimp [L1];omega)
    . intro r₁ h1 r₂ h2 heq;simp only [QO] at h1 h2;omega
    . intro i hi;simp only [QT,L1] at hi
      exact ⟨K0 q n+i,QO.mpr ⟨by omega,by omega⟩,by omega⟩
    . intro r hr;simp only [QO] at hr
      unfold RU;congr 2;simp [Ry,<- Fb,show r-K0 q n+K0 q n=r by omega]
   have H01:Integrable H μG :=
    ZS (QA _ fun i _=>ZZ.sub ((ZM (f:=Rd t q n)).comp (Ue i))).aestronglyMeasurable
     1 (Ky _ fun u=>by
      rw [YF,KT (Qe fun i _=>by linarith [(Ug t q n (Ry u i)).2])]
      exact Qd (fun i _=>by linarith [(Ug t q n (Ry u i)).2])
       (fun i _=>by linarith [(Ug t q n (Ry u i)).1]))
   have H02:∫ u,|H u| ∂μG<=1:=by
    calc
     _ <= ∫ _u,(1:ℝ) ∂μG:=Kq H01.abs (Ki 1) (fun u=>by
      rw [KT (Qe fun i _=>by linarith [(Ug t q n (Ry u i)).2])]
      exact Qd (fun i _=>by linarith [(Ug t q n (Ry u i)).2])
       (fun i _=>by linarith [(Ug t q n (Ry u i)).1]))
     _ = 1:=by rw [Kk,KS,Wx]
   have H03:=J6 (K0 q n) H01
   have H04:L5=∫ o in Ico (0:ℝ) 1,H (RJ^[K0 q n] o):=by
    dsimp only [L5];simp_rw [H00]
   rw [H04]
   calc
    |(∫ o in Ico (0:ℝ) 1,H (RJ^[K0 q n] o))-I_μG|
     <= 8*(5/6:ℝ)^(K0 q n)*(∫ u,|H u| ∂μG):=H03
    _ <= 8*(5/6:ℝ)^(K0 q n)*1:=Q0 H02 (by positivity)
    _ < y/7:=by linarith
  have H05:|I_μG-exp (-cη)| < y/7:=by simpa [Zi,I_μG] using hpois_bd
  rw [Zi];have H06:=KW L2 L3 (exp (-(kestenGamma:ℝ)*|t|));have H07:=KW L3 L4 (exp (-(kestenGamma:ℝ)*|t|));have H08:=KW L4 L5 (exp (-(kestenGamma:ℝ)*|t|));have H09:=KW L5 I_μG (exp (-(kestenGamma:ℝ)*|t|));have H0a:=KW I_μG (exp (-cη)) (exp (-(kestenGamma:ℝ)*|t|));linarith
end
end Kesten1002
theorem OMA.solution : type_of% @Erdos1002.erdos_1002.variants.kesten :=
  Kesten1002.kesten_of_cos_limit ⟨Kesten1002.kestenGamma, Kesten1002.kestenGamma_pos, Kesten1002.kesten_cos_limit⟩
