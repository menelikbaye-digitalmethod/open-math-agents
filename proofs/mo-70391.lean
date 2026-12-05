import OMAStatements.S_mo_70391
section
open MeasureTheory Set Filter Topology Real
abbrev LE.le.t:=@le_trans
abbrev LT.lt.t:=@lt_trans
abbrev Eq.t:=@Eq.trans
abbrev HasSubset.Subset.t:=@Set.Subset.trans
abbrev IntervalIntegrable.t:=@IntervalIntegrable.trans
abbrev LT.lt.tl:=@lt_of_lt_of_le
abbrev Eq.tl:=@Eq.trans_le
abbrev LE.le.tt:=@lt_of_le_of_lt
abbrev Eq.tt:=@Eq.trans_lt
abbrev LE.le.te:=@le_of_le_of_eq
abbrev LT.lt.te:=@lt_of_lt_of_eq
abbrev LT.lt.l:=@LT.lt.le
abbrev Eq.l:=@Eq.le
abbrev LT.lt.z:=@LT.lt.ne'
abbrev Iff.r:=@Iff.mpr
abbrev Iff.p:=@Iff.mp
abbrev Eq.y:=@Eq.symm
abbrev Ne.y:=@Ne.symm
abbrev Filter.EventuallyEq.y:=@Filter.EventuallyEq.symm
abbrev IntervalIntegrable.y:=@IntervalIntegrable.symm
abbrev ContinuousOn.i:=@ContinuousOn.intervalIntegrable_of_Icc
abbrev ContinuousOn.ii:=@ContinuousOn.intervalIntegrable
abbrev ContinuousOn.p:=@ContinuousOn.prodMk
abbrev ContinuousOn.dc:=@ContinuousOn.div_const
abbrev ContinuousOn.cm:=@ContinuousOn.const_mul
abbrev ContinuousOn.mc:=@ContinuousOn.mul_const
abbrev ContinuousOn.ct:=@ContinuousOn.continuousAt
abbrev ContinuousOn.ae:=@ContinuousOn.aestronglyMeasurable
abbrev ContinuousOn.o:=@ContinuousOn.comp
abbrev ContinuousOn.m:=@ContinuousOn.mul
abbrev ContinuousOn.s:=@ContinuousOn.sub
abbrev ContinuousOn.a:=@ContinuousOn.add
abbrev ContinuousOn.k:=@ContinuousOn.pow
abbrev ContinuousOn.v:=@ContinuousOn.div
abbrev ContinuousOn.n:=@ContinuousOn.neg
abbrev ContinuousOn.u:=@ContinuousOn.mono
abbrev ContinuousOn.q:=@ContinuousOn.sqrt
abbrev ContinuousOn.g:=@ContinuousOn.congr
abbrev Continuous.c:=@Continuous.continuousOn
abbrev Continuous.ii:=@Continuous.intervalIntegrable
abbrev Continuous.p:=@Continuous.prodMk
abbrev Continuous.dc:=@Continuous.div_const
abbrev Continuous.cm:=@Continuous.const_mul
abbrev Continuous.mc:=@Continuous.mul_const
abbrev Continuous.cc:=@Continuous.comp_continuousOn
abbrev Continuous.w:=@Continuous.continuousWithinAt
abbrev Continuous.ct:=@Continuous.continuousAt
abbrev Continuous.td:=@Continuous.tendsto
abbrev Continuous.ae:=@Continuous.aestronglyMeasurable
abbrev Continuous.o:=@Continuous.comp
abbrev Continuous.m:=@Continuous.mul
abbrev Continuous.s:=@Continuous.sub
abbrev Continuous.a:=@Continuous.add
abbrev Continuous.k:=@Continuous.pow
abbrev Continuous.v:=@Continuous.div
abbrev Continuous.n:=@Continuous.neg
abbrev Continuous.q:=@Continuous.sqrt
abbrev ContinuousAt.w:=@ContinuousAt.continuousWithinAt
abbrev ContinuousAt.td:=@ContinuousAt.tendsto
abbrev ContinuousAt.e:=@ContinuousAt.congr_of_eventuallyEq
abbrev ContinuousAt.o:=@ContinuousAt.comp
abbrev ContinuousAt.m:=@ContinuousAt.mul
abbrev ContinuousAt.s:=@ContinuousAt.sub
abbrev ContinuousAt.a:=@ContinuousAt.add
abbrev ContinuousAt.k:=@ContinuousAt.pow
abbrev ContinuousAt.v:=@ContinuousAt.div
abbrev ContinuousAt.n:=@ContinuousAt.neg
abbrev ContinuousAt.q:=@ContinuousAt.sqrt
abbrev ContinuousAt.g:=@ContinuousAt.congr
abbrev ContinuousWithinAt.td:=@ContinuousWithinAt.tendsto
abbrev ContinuousWithinAt.e:=@ContinuousWithinAt.congr_of_eventuallyEq
abbrev ContinuousWithinAt.mn:=@ContinuousWithinAt.mono_of_mem_nhdsWithin
abbrev ContinuousWithinAt.u:=@ContinuousWithinAt.mono
abbrev HasDerivAt.d:=@HasDerivAt.congr_deriv
abbrev HasDerivAt.e:=@HasDerivAt.congr_of_eventuallyEq
abbrev HasDerivAt.fa:=@HasDerivAt.fun_add
abbrev HasDerivAt.fs:=@HasDerivAt.fun_sub
abbrev HasDerivAt.fm:=@HasDerivAt.fun_mul
abbrev HasDerivAt.a:=@HasDerivAt.add
abbrev HasDerivAt.s:=@HasDerivAt.sub
abbrev HasDerivAt.m:=@HasDerivAt.mul
abbrev HasDerivAt.o:=@HasDerivAt.comp
abbrev HasDerivAt.v:=@HasDerivAt.div
abbrev HasDerivAt.n:=@HasDerivAt.neg
abbrev HasDerivAt.q:=@HasDerivAt.sqrt
abbrev HasDerivAt.pw:=@HasDerivAt.fun_pow
abbrev HasDerivAt.cm:=@HasDerivAt.const_mul
abbrev HasDerivAt.mc:=@HasDerivAt.mul_const
abbrev HasDerivAt.dc:=@HasDerivAt.div_const
abbrev HasDerivAt.ca:=@HasDerivAt.const_add
abbrev HasDerivAt.cs:=@HasDerivAt.const_sub
abbrev HasDerivAt.ac:=@HasDerivAt.add_const
abbrev HasDerivAt.sc:=@HasDerivAt.sub_const
abbrev HasDerivAt.ct:=@HasDerivAt.continuousAt
abbrev IsCompact.b:=@IsCompact.exists_bound_of_continuousOn
abbrev IsCompact.uc:=@IsCompact.uniformContinuousOn_of_continuous
abbrev IntervalIntegrable.ms:=@IntervalIntegrable.mono_set
abbrev IntervalIntegrable.mf:=@IntervalIntegrable.mono_fun
abbrev IntervalIntegrable.cm:=@IntervalIntegrable.const_mul
abbrev IntervalIntegrable.mc:=@IntervalIntegrable.mul_const
abbrev IntervalIntegrable.a:=@IntervalIntegrable.add
abbrev IntervalIntegrable.s:=@IntervalIntegrable.sub
abbrev IntervalIntegrable.n:=@IntervalIntegrable.neg
abbrev IntervalIntegrable.g:=@IntervalIntegrable.congr
abbrev MeasureTheory.IntegrableOn.ms:=@MeasureTheory.IntegrableOn.mono_set
abbrev MeasureTheory.Integrable.cm:=@MeasureTheory.Integrable.const_mul
abbrev MeasureTheory.AEStronglyMeasurable.g:=@MeasureTheory.AEStronglyMeasurable.congr
abbrev MeasureTheory.MeasurePreserving.t:=@MeasureTheory.MeasurePreserving.trans
abbrev MeasureTheory.MeasurePreserving.y:=@MeasureTheory.MeasurePreserving.symm
abbrev MeasurableEquiv.t:=@MeasurableEquiv.trans
abbrev MeasurableEquiv.y:=@MeasurableEquiv.symm
abbrev Measurable.ae:=@Measurable.aestronglyMeasurable
abbrev Measurable.o:=@Measurable.comp
abbrev Measurable.a:=@Measurable.add
abbrev Measurable.s:=@Measurable.sub
abbrev Measurable.m:=@Measurable.mul
abbrev Measurable.v:=@Measurable.div
abbrev Measurable.q:=@Measurable.sqrt
abbrev Measurable.k:=@Measurable.pow
abbrev Measurable.n:=@Measurable.neg
abbrev StrictAntiOn.an:=@StrictAntiOn.antitoneOn
abbrev StrictAntiOn.n:=@StrictAntiOn.neg
abbrev Filter.Tendsto.cm:=@Filter.Tendsto.const_mul
abbrev Filter.Tendsto.mc:=@Filter.Tendsto.mul_const
abbrev Filter.Tendsto.dc:=@Filter.Tendsto.div_const
abbrev Filter.Tendsto.o:=@Filter.Tendsto.comp
abbrev Filter.Tendsto.m:=@Filter.Tendsto.mul
abbrev Filter.Tendsto.s:=@Filter.Tendsto.sub
abbrev Filter.Tendsto.a:=@Filter.Tendsto.add
abbrev Filter.Tendsto.k:=@Filter.Tendsto.pow
abbrev Filter.Tendsto.v:=@Filter.Tendsto.div
abbrev Filter.Tendsto.n:=@Filter.Tendsto.neg
abbrev Filter.Eventually.u:=@Filter.Eventually.mono
end
namespace Klee3D
open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal
noncomputable section
abbrev Z:=ℝ
abbrev E0:=ℝ≥0∞
abbrev N0:=ℝ≥0
abbrev J {α β:Type*} [TopologicalSpace α] [TopologicalSpace β]:=@ContinuousOn α β _ _
abbrev K0 {α β:Type*} [TopologicalSpace α] [TopologicalSpace β]:=@Continuous α β _ _
abbrev T0 {α β:Type*}:=@Tendsto α β
abbrev Y (f:Z->Z) (f' x:Z):=HasDerivAt f f' x
abbrev I0 {E:Type*} [NormedAddCommGroup E] (f:Z->E) (μ:Measure Z) (a b:Z):=IntervalIntegrable f μ a b
abbrev V0 {α:Type*} [MeasureSpace α]:Measure α:=volume
abbrev C1 {s:Set Z}:=Real.continuous_cos.continuousOn (s:=s)
abbrev C2 {s:Set Z}:=Real.continuous_sin.continuousOn (s:=s)
abbrev C3 {s:Set Z}:=Real.continuous_arccos.continuousOn (s:=s)
abbrev C4 {s:Set Z}:=Real.continuous_sqrt.continuousOn (s:=s)
abbrev Em {a b:Z} (h:-b<=a/\a<=b):|a|<=b:=abs_le.mpr h
abbrev Ep {a b:Z} (h:|a|<=b):-b<=a/\a<=b:=abs_le.mp h
abbrev Sp {a b:Z} (h:a<b):0<b-a:=sub_pos.mpr h
abbrev Sn {a b:Z} (h:a<=b):0<=b-a:=sub_nonneg.mpr h
abbrev Sr {x:Z} (h:0<x):0<√x:=Real.sqrt_pos.mpr h
abbrev U0:Set Z:=Icc (0:Z) 1
abbrev U1:Set Z:=Icc (1/2:Z) 1
abbrev U2:Set Z:=Icc (0:Z) (π/2)
abbrev I {α:Type*} [Preorder α]:=@Icc α _
abbrev O {α:Type*} [Preorder α]:=@Ioo α _
abbrev Li {a b:Z} (h:a<=b):a∈Icc a b:=left_mem_Icc.mpr h
abbrev Ri {a b:Z} (h:a<=b):b∈Icc a b:=right_mem_Icc.mpr h
lemma S1 {α β γ:Sort*} (f:β->γ) (g:α->β):f ∘ g=λx=>f (g x):=rfl
lemma S2 {α β γ:Sort*} (f:β->γ) (g:α->β) (x:α):(f ∘ g) x=f (g x):=rfl
lemma Q3 (x:Z):‖x‖=|x|:=Real.norm_eq_abs x
lemma S4 {α:Type*} [Mul α] (a b:α):a • b=a*b:=smul_eq_mul a b
lemma S5 {α:Type*} [Monoid α] (a:α):a^1=a:=pow_one a
lemma S6 {α:Type*} [AddZeroClass α] (a:α):a+0=a:=add_zero a
lemma S7 {α:Type*} [SubNegZeroMonoid α] (a:α):a-0=a:=sub_zero a
lemma S8 {α β:Type*} [Mul β] (f g:α->β) (x:α):(f*g) x=f x*g x:=rfl
lemma S9 {α β:Type*} [Zero β] {s:Set α} {x:α} (h:x∈s) (f:α->β):s.indicator f x=f x:=Set.indicator_of_mem h f
lemma S0 {α β:Type*} [Zero β] {s:Set α} {x:α} (h:x∉s) (f:α->β):s.indicator f x=0:=Set.indicator_of_notMem h f
lemma Sa {a b c:Z}:∫ _ in a..b,c=(b-a) • c:=intervalIntegral.integral_const c
lemma Sb {α β:Type*} [Neg β] (f:α->β) (x:α):(-f) x=-f x:=rfl
lemma Sc {α:Type*} [MulOneClass α] (a:α):1*a=a:=one_mul a
lemma Sd {α:Type*} [MulZeroClass α] (a:α):a*0=0:=mul_zero a
lemma Se {α:Type*} [MulZeroClass α] (a:α):0*a=0:=zero_mul a
lemma Sf {α:Type*} [AddGroup α] (a:α):a-a=0:=sub_self a
lemma Sg (x y:Z):dist x y=|x-y|:=Real.dist_eq x y
lemma Sh (f:Z->Z) (a b:Z):slope f a b=(f b-f a)/(b-a):=slope_def_field f a b
abbrev A0:=@tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
abbrev A3:=@intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
abbrev A4:=@MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
abbrev A5:=@intervalIntegral.norm_integral_le_of_norm_le_const
abbrev A6:=@MeasureTheory.ofReal_integral_eq_lintegral_ofReal
abbrev A7:=@intervalIntegral.continuousOn_primitive_interval'
abbrev A8:=@intervalIntegral.integral_add_adjacent_intervals
abbrev A9:=@intervalIntegral.integral_eq_sub_of_hasDerivAt
abbrev Aa:=@intervalIntegrable_iff_integrableOn_Ioo_of_le
abbrev Ab:=@intervalIntegral.abs_integral_le_integral_abs
abbrev Ac:=@intervalIntegral.integral_hasDerivAt_right
abbrev Ad:=@MeasureTheory.integral_Ioc_eq_integral_Ioo
abbrev Ae:=@intervalIntegral.integral_comp_mul_deriv'
abbrev Af:=@intervalIntegral.integral_hasDerivAt_left
abbrev Ag:=@Real.sin_le_sin_of_le_of_le_pi_div_two
abbrev Ah:=@MeasureTheory.integral_integral_swap
abbrev Ai:=@MeasureTheory.setLIntegral_indicator
abbrev Aj:=@intervalIntegral.integral_mul_const
abbrev Ak:=@MeasureTheory.setIntegral_congr_fun
abbrev Al:=@intervalIntegral.integral_const_mul
abbrev Am:=@MeasureTheory.setIntegral_indicator
abbrev An:=@Real.sin_nonneg_of_nonneg_of_le_pi
abbrev Ao:=@intervalIntegral.integral_comp_neg
abbrev Ap:=@Real.cos_lt_cos_of_nonneg_of_le_pi
abbrev Aq:=@MeasureTheory.lintegral_prod_symm
abbrev Ar:=@intervalIntegral.integral_mono_on
abbrev As:=@intervalIntegral.integral_nonneg
abbrev At:=@MeasureTheory.integral_const_mul
abbrev Au:=@intervalIntegral.integral_congr
abbrev Av:=@intervalIntegral.integral_of_le
abbrev Aw:=@intervalIntegral.integral_same
abbrev Ax:=@intervalIntegral.integral_symm
abbrev Ay:=@Metric.uniformContinuousOn_iff
abbrev Az:=@intervalIntegral.integral_zero
abbrev B0:=@intervalIntegral.integral_add
abbrev B3:=@intervalIntegral.integral_sub
abbrev B4:=@intervalIntegral.integral_neg
abbrev B5:=@Metric.continuousWithinAt_iff
abbrev B6:=@Real.sin_pos_of_pos_of_lt_pi
abbrev B7:=@hasDerivAt_iff_tendsto_slope
abbrev B8:=@continuous_iff_continuousAt
abbrev B9:=@tendsto_natCast_atTop_atTop
abbrev Ba:=@exists_hasDerivAt_eq_slope
abbrev Bb:=@mul_le_mul_of_nonneg_right
abbrev Bc:=@div_le_div_of_nonneg_right
abbrev Bd:=@Real.cos_nonneg_of_mem_Icc
abbrev Be:=@Set.EqOn.of_subset_closure
abbrev Bf:=@Metric.eventually_nhds_iff
abbrev Bg:=@mem_nhdsWithin_of_mem_nhds
abbrev Bh:=@Measure.restrict_congr_set
abbrev Bi:=@strictAntiOn_of_deriv_neg
abbrev Bj:=@mul_le_mul_of_nonneg_left
abbrev Bk:=@sq_eq_sq_iff_eq_or_eq_neg
abbrev Bl:=@div_le_div_of_nonneg_left
abbrev Bm:=@ae_restrict_of_forall_mem
abbrev Bn:=@ENNReal.measurable_ofReal
abbrev Bo:=@continuousWithinAt_const
abbrev Bp:=@ENNReal.ofReal_le_ofReal
abbrev Bq:=@intervalIntegrable_const
abbrev Br:=@Metric.continuousAt_iff
abbrev Bs:=@Real.cos_pos_of_mem_Ioo
abbrev Bt:=@Metric.continuousOn_iff
abbrev Bu:=@Real.tan_eq_sin_div_cos
abbrev Bv:=@Real.continuous_arccos
abbrev Bw:=@Filter.mem_of_superset
abbrev Bx:=@div_lt_div_of_pos_left
abbrev By:=@Real.hasDerivAt_arcsin
abbrev Bz:=@mul_le_of_le_one_right
abbrev C0:=@Real.continuous_arcsin
abbrev C5:=@Real.arctan_strictMono
abbrev C6:=@Real.sin_sq_add_cos_sq
abbrev C7:=@mul_neg_of_neg_of_pos
abbrev C8:=@Measure.prod_restrict
abbrev C9:=@Real.strictMonoOn_tan
abbrev Ca:=@Real.arccos_lt_arccos
abbrev Cb:=@Real.strictAntiOn_cos
abbrev Cc:=@Real.arccos_le_arccos
abbrev Cd:=@Eventually.of_forall
abbrev Ce:=@Real.cos_pi_div_four
abbrev Cf:=@Ioo_subset_Ioo_right
abbrev Cg:=@Icc_subset_Icc_right
abbrev Ch:=@Real.cos_pi_div_two
abbrev Ci:=@Real.hasDerivAt_sin
abbrev Cj:=@Real.continuous_sin
abbrev Ck:=@Ioo_subset_Ioo_left
abbrev Cl:=@Real.hasDerivAt_cos
abbrev Cm:=@Real.antitoneOn_cos
abbrev Cn:=@Real.continuous_cos
abbrev Co:=@tendsto_nhds_unique
abbrev Cp:=@Icc_subset_Icc_left
abbrev Cq:=@Ico_subset_Icc_self
abbrev Cr:=@self_mem_nhdsWithin
abbrev o:=@Ioo_subset_Icc_self
abbrev Cs:=@nhdsWithin_le_nhds
abbrev Ct:=@measurableSet_uIoc
abbrev Cu:=@tendsto_const_nhds
abbrev Cv:=@continuousAt_const
abbrev Cw:=@Real.cos_sq_le_one
abbrev Cx:=@Set.inter_eq_right
abbrev Cy:=@Real.arccos_nonneg
abbrev X:=@continuousOn_const
abbrev Cz:=@Real.arccos_le_pi
abbrev D0:=@Real.sqrt_lt_sqrt
abbrev D1:=@pow_le_pow_right₀
abbrev D4:=@measurableSet_Ioo
abbrev D5:=@Real.sqrt_le_sqrt
abbrev D6:=@lintegral_mono_ae
abbrev D7:=@continuousOn_fst
abbrev D8:=@measurable_const
abbrev D9:=@Real.sqrt_nonneg
abbrev Da:=@hasDerivAt_const
abbrev Db:=@Nat.succ_lt_succ
abbrev Dc:=@continuous_const
abbrev Dd:=@Function.uncurry
abbrev De:=@continuousOn_neg
abbrev Df:=@continuousOn_snd
abbrev Dg:=@pow_le_pow_left₀
abbrev Dh:=@uIcc_subset_uIcc
abbrev Di:=@Filter.inter_mem
abbrev Dj:=@Real.arccos_zero
abbrev Dk:=@Real.sqrt_le_one
abbrev Dl:=@Real.cos_arctan
abbrev Dm:=@continuousAt_id
abbrev Dn:=@div_lt_div_iff₀
abbrev Do:=@Real.tan_arctan
abbrev Dp:=@Real.arctan_tan
abbrev Dq:=@continuousOn_id
abbrev Dr:=@Real.cos_arccos
abbrev Ds:=@uIcc_subset_Icc
abbrev Dt:=@Real.sin_le_one
abbrev Du:=@div_mul_cancel₀
abbrev Dv:=@lintegral_const
abbrev Dw:=@Real.cos_le_one
abbrev Dx:=@Real.pi_lt_four
abbrev Dy:=@div_le_div_iff₀
abbrev Dz:=@ae_restrict_mem
abbrev E1:=@Real.arccos_cos
abbrev E4:=@Real.sin_arccos
abbrev E5:=@continuous_snd
abbrev E6:=@lt_of_le_of_ne
abbrev E7:=@lt_of_le_of_lt
abbrev E8:=@Icc_subset_Icc
abbrev E9:=@Ioo_mem_nhdsGT
abbrev Ea:=@continuous_fst
abbrev Eb:=@Real.sqrt_zero
abbrev Ec:=@lt_of_lt_of_le
abbrev Ed:=@Ioo_subset_Ioo
abbrev Ee:=@hasDerivAt_neg
abbrev Ef:=@continuous_id
abbrev Eg:=@Real.sqrt_lt'
abbrev Eh:=@Real.sqrt_div
abbrev Ei:=@sq_pos_of_pos
abbrev Ej:=@Ioo_ae_eq_Ioc
abbrev Ek:=@left_mem_uIcc
abbrev El:=@hasDerivAt_id
abbrev En:=@Real.cos_zero
abbrev Eo:=@abs_of_nonneg
abbrev Er:=@isCompact_Icc
abbrev Es:=@Real.sqrt_one
abbrev Et:=@Real.sqrt_mul
abbrev Eu:=@Ioi_mem_nhds
abbrev Ev:=@le_max_right
abbrev Ew:=@Real.sq_sqrt
abbrev Ex:=@Nat.succ_pos
abbrev Ey:=@Prod.dist_eq
abbrev Ez:=@Icc_mem_nhds
abbrev F3:=@not_le_of_gt
abbrev F4:=@le_of_not_gt
abbrev F5:=@Real.sqrt_sq
abbrev F6:=@min_le_right
abbrev F7:=@le_of_not_ge
abbrev F8:=@Ioo_mem_nhds
abbrev F9:=@Iio_mem_nhds
abbrev Fa:=@lt_of_not_ge
abbrev Fb:=@abs_sub_comm
abbrev Fc:=@interior_Icc
abbrev Fd:=@div_le_iff₀
abbrev Fe:=@pow_ne_zero
abbrev Ff:=@le_div_iff₀
abbrev Fg:=@le_antisymm
abbrev Fh:=@zero_le_one
abbrev Fi:=@lt_div_iff₀
abbrev Fj:=@neg_lt_zero
abbrev Fk:=@mul_ne_zero
abbrev Fl:=@zero_lt_one
abbrev Fm:=@div_lt_iff₀
abbrev Fn:=@le_max_left
abbrev Fo:=@Set.mem_Iio
abbrev Fq:=@dist_nonneg
abbrev Fr:=@one_div_pos
abbrev Fs:=@mul_eq_zero
abbrev Ft:=@sub_ne_zero
abbrev Fu:=@Set.mem_Ioi
abbrev Fv:=@norm_nonneg
abbrev Fw:=@min_le_left
abbrev Fx:=@zero_le_two
abbrev L:=@Real.pi_pos
abbrev Fy:=@two_ne_zero
abbrev Fz:=@uIoc_of_le
abbrev G0:=@add_nonneg
abbrev G1:=@convex_Icc
abbrev G2:=@abs_of_pos
abbrev G3:=@mul_nonneg
abbrev G4:=@div_eq_iff
abbrev G5:=@pow_nonneg
abbrev G6:=@div_le_one
abbrev G7:=@uIcc_of_le
abbrev G8:=@abs_nonneg
abbrev G9:=@abs_of_neg
abbrev Ga:=@Set.MapsTo
abbrev Gb:=@abs_add_le
abbrev Gd:=@add_le_add
abbrev Ge:=@div_nonneg
abbrev Gf:=@mul_le_mul
abbrev Gg:=@eq_div_iff
abbrev Gh:=@abs_sub_le
abbrev Gi:=@isOpen_Ioo
abbrev Gj:=@sq_nonneg
abbrev Gk:=@zero_div
abbrev Gl:=@neg_zero
abbrev Gm:=@div_self
abbrev Gn:=@zero_sub
abbrev Go:=@mul_one
abbrev Gp:=@one_pos
abbrev Gq:=@abs_mul
abbrev Gr:=@div_pos
abbrev Gs:=@neg_neg
abbrev Gt:=@abs_div
abbrev Gu:=@abs_pow
abbrev Gv:=@mul_pos
abbrev Gw:=@one_pow
abbrev Gx:=@pow_pos
abbrev Gy:=@div_pow
abbrev Gz:=@two_pos
abbrev H0:=@abs_neg
abbrev H1:=@abs_sub
abbrev H2:=@if_neg
abbrev H3:=@abs_le
abbrev H4:=@abs_lt
abbrev H5:=@Or.inl
abbrev H6:=@Or.inr
abbrev H7:=@if_pos
abbrev H8:=@max_lt
abbrev H9:=@lt_min
abbrev Ha:=@le_rfl
abbrev Hb:=@atTop
abbrev E3:=OMA.S_mo_70391.E
abbrev E2:=EuclideanSpace Z (Fin 2)
def Oj (a b c:Z):E3:= WithLp.toLp 2 ![a,b,c]
@[simp] lemma Mp (a b c:Z):Oj a b c 0=a:=rfl
@[simp] lemma My (a b c:Z):Oj a b c 1=b:=rfl
@[simp] lemma Mz (a b c:Z):Oj a b c 2=c:=rfl
lemma N1 (u x:E3):inner Z u x=u 0*x 0+u 1*x 1+u 2*x 2:=by rw[EuclideanSpace.inner_eq_star_dotProduct];simp[dotProduct,Fin.sum_univ_three,mul_comm]
lemma Mh (x:E3):‖x‖^2=(x 0)^2+(x 1)^2+(x 2)^2:=by rw[EuclideanSpace.norm_sq_eq];simp[Fin.sum_univ_three,sq_abs]
lemma Mi (x y:E3):dist x y^2=(x 0-y 0)^2+(x 1-y 1)^2+(x 2-y 2)^2:=by rw[dist_eq_norm,Mh];simp
def Ok (a b:Z):E2:= WithLp.toLp 2 ![a,b]
@[simp] lemma Mq (a b:Z):Ok a b 0=a:=rfl
@[simp] lemma N2 (a b:Z):Ok a b 1=b:=rfl
lemma Mj (p:E2):‖p‖^2=(p 0)^2+(p 1)^2:=by rw[EuclideanSpace.norm_sq_eq];simp[Fin.sum_univ_two,sq_abs]
lemma Kz {a b:Z} {f g:Z->Z} (d:a< b) (i:J f (I a b)) (j:J g (I a b)) (e:∀x∈O a b,f x=g x):∀x∈I a b,f x=g x:=λx c=>by have:(𝓝[O a b] x).NeBot:=mem_closure_iff_nhdsWithin_neBot.p (by rw[closure_Ioo d.ne];exact c);exact Co ((i x c).u o).td (((j x c).u o).td.congr' (eventually_nhdsWithin_of_forall λy h=>(e y h).y))
def Na (f:Z->Z) (a b:Z):Set E3:= {x | x 0∈I a b/\(x 1)^2+(x 2)^2<=(f (x 0))^2}
lemma Ju {f:Z->Z} {a b:Z} (l:J f (I a b)):IsClosed (Na f a b):=by
 have m:IsClosed {x:E3 | x 0∈I a b}:=isClosed_Icc.preimage (EuclideanSpace.proj (0:Fin 3)).continuous;have j:J (λx:E3=>(f (x 0))^2-((x 1)^2+(x 2)^2)) {x:E3 | x 0∈I a b}:=by have e:K0 λx:E3=>x 0:=(EuclideanSpace.proj (0:Fin 3)).continuous;have g:K0 λx:E3=>x 1:=(EuclideanSpace.proj (1:Fin 3)).continuous;have d:K0 λx:E3=>x 2:=(EuclideanSpace.proj (2:Fin 3)).continuous;have h:J (λx:E3=>f (x 0)) {x:E3 | x 0∈I a b}:=l.o e.c (λ_ n=>n);exact (h.k 2).s ((g.c.k 2).a (d.c.k 2))
 have i:Na f a b={x:E3 | x 0∈I a b} ∩ (λx:E3=>(f (x 0))^2-((x 1)^2+(x 2)^2)) ⁻¹' Ici 0:=(by ext x;simp[Na,sub_nonneg]);rw[i];exact j.preimage_isClosed_of_isClosed m isClosed_Ici
lemma Ja {f:Z->Z} {a b:Z} (d:J f (I a b)):IsCompact (Na f a b):=by
 obtain ⟨M,i⟩:=(Er (a:=a) (b:=b)).b d;have e:Na f a b ⊆ Metric.closedBall 0 (max |a| |b|+max M 0):=by
  intro x c;rw[Metric.mem_closedBall,dist_zero_right];have m:|x 0|<=max |a| |b|:=by
   have ⟨ha,hb⟩:=c.1;rw[H3];constructor
   ·have:-max |a| |b|<=-|a|:=neg_le_neg (Fn _ _);linarith[neg_abs_le a]
   ·exact hb.t ((le_abs_self b).t (Ev _ _))
  have n:|f (x 0)|<=max M 0:=(by have:=i (x 0) c.1;rw[Q3] at this;exact this.t (Fn _ _));have h:0<=max |a| |b|:=(G8 a).t (Fn _ _);have g:0<=max M 0:=Ev _ _;have l:(x 0)^2<=(max |a| |b|)^2:=(by rw[<-sq_abs (x 0)];nlinarith[G8 (x 0)]);have k:(f (x 0))^2<=(max M 0)^2:=(by rw[<-sq_abs (f (x 0))];nlinarith[G8 (f (x 0))]);have j:‖x‖^2<=(max |a| |b|+max M 0)^2:=(by rw[Mh];nlinarith[c.2,G3 h g]);nlinarith[Fv x]
 exact (isCompact_closedBall (0:E3) _).of_isClosed_subset (Ju d) e
lemma L0 {f:Z->Z} {a b:Z} (e:∀t∈I a b,0<=f t) (k:ConcaveOn Z (I a b) f):Convex Z (Na f a b):=by
 intro x d y c u v g h j;refine ⟨G1 a b d.1 c.1 g h j,?_⟩;have q:(u*x 1+v*y 1)^2+(u*x 2+v*y 2)^2<=(u*f (x 0)+v*f (y 0))^2:=by
  have p:0<=f (x 0):=e _ d.1;have n:0<=f (y 0):=e _ c.1;have m:x 1*y 1+x 2*y 2<=f (x 0)*f (y 0):=by have z:(x 1*y 1+x 2*y 2)^2<=((x 1)^2+(x 2)^2)*((y 1)^2+(y 2)^2):=(by nlinarith[Gj (x 1*y 2-x 2*y 1)]);have w:((x 1)^2+(x 2)^2)*((y 1)^2+(y 2)^2)<=(f (x 0)*f (y 0))^2:=(by rw[mul_pow];exact Gf d.2 c.2 (by positivity) (by positivity));nlinarith[G3 p n]
  calc (u*x 1+v*y 1)^2+(u*x 2+v*y 2)^2
      = u^2*((x 1)^2+(x 2)^2)+2*(u*v)*(x 1*y 1+x 2*y 2) +
          v^2*((y 1)^2+(y 2)^2):=by ring
    _<=u^2*(f (x 0))^2+2*(u*v)*(f (x 0)*f (y 0)) +
          v^2*(f (y 0))^2:=by
        nlinarith[d.2,c.2,m,Gj u,Gj v,G3 g h]
    _=(u*f (x 0)+v*f (y 0))^2:=by ring
 have A:u*f (x 0)+v*f (y 0)<=f (u*x 0+v*y 0):=(by simpa [S4] using k.2 d.1 c.1 g h j);have s:0<=u*f (x 0)+v*f (y 0):=G0 (G3 g (e _ d.1)) (G3 h (e _ c.1));have r:(u*f (x 0)+v*f (y 0))^2<=(f (u*x 0+v*y 0))^2:=(by nlinarith);have l:∀i:Fin 3,(u • x+v • y) i=u*x i+v*y i:=λ_=>rfl;simpa [l] using q.t r
lemma Hz {f:Z->Z} {a b r:Z} (e:0< r) (d:a<=-r) (g:r<=b) (h:∀t∈I (-r) r,r<=f t):(interior (Na f a b)).Nonempty:=by refine ⟨0,mem_interior.r ⟨Metric.ball 0 r,?_,Metric.isOpen_ball,Metric.mem_ball_self e⟩⟩;intro x i;rw[Metric.mem_ball,dist_zero_right] at i;have j:(x 0)^2+(x 1)^2+(x 2)^2< r^2:=(by rw[<-Mh];nlinarith[Fv x]);have c:x 0∈I (-r) r:=(by constructor <;> nlinarith[Gj (x 1),Gj (x 2)]);refine ⟨⟨d.t c.1,c.2.t g⟩,?_⟩;have k:=h (x 0) c;nlinarith[Gj (x 0)]
lemma Hd:(μH[2]:Measure E2).IsAddHaarMeasure:=by have h:=MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E:=E2);have a:(Module.finrank Z E2:Z)=(2:Z):=(by simp[E2]);rwa[a] at h
def Kk:E0:=
 letI:(μH[2]:Measure E2).IsAddHaarMeasure:=Hd
 Measure.addHaarScalarFactor (μH[2]:Measure E2) (V0:Measure E2)
lemma I4:(μH[2]:Measure E2)=Kk • (V0:Measure E2):=by have:(μH[2]:Measure E2).IsAddHaarMeasure:=Hd;have h:=Measure.isAddLeftInvariant_eq_smul (μH[2]:Measure E2) (V0:Measure E2);rw[h];rfl
def N3:E2 ≃ᵐ Z × Z:= (MeasurableEquiv.toLp 2 (Fin 2->Z)).y.t (MeasurableEquiv.piFinTwo (λ_=>Z))
lemma Hs:MeasurePreserving N3 (V0:Measure E2) (V0:Measure (Z × Z)):= (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).t (MeasureTheory.volume_preserving_piFinTwo (λ_=>Z))
lemma Is (q:Z × Z):N3.y q=Ok q.1 q.2:=by ext i;fin_cases i <;> rfl
lemma Jb (S:Set E2):(V0:Measure E2) S=(V0:Measure (Z × Z)) (N3.y ⁻¹' S):=by rw[<-Hs.y.measure_preimage_emb N3.y.measurableEmbedding]
def N4 (u b a:E3) (t:Z) (p:E2):E3:= t • u+p 0 • b+p 1 • a
lemma Jc {u b a:E3} (e:‖b‖=1) (d:‖a‖=1) (c:inner Z b a=0) (t:Z):Isometry (N4 u b a t):=by
 refine Isometry.of_dist_eq λp q=>?_
 have f:N4 u b a t p-N4 u b a t q=(p 0-q 0) • b+(p 1-q 1) • a:=(by simp only[N4];module);rw[dist_eq_norm,dist_eq_norm,f];have h:‖(p 0-q 0) • b+(p 1-q 1) • a‖^2=(p 0-q 0)^2+(p 1-q 1)^2:=(by rw[norm_add_sq_real,norm_smul,norm_smul,e,d,Go,Go,Q3,Q3,sq_abs,sq_abs,inner_smul_left,inner_smul_right,c];ring);have g:‖p-q‖^2=(p 0-q 0)^2+(p 1-q 1)^2:=(by rw[Mj];rfl);nlinarith[Fv ((p 0-q 0) • b+(p 1-q 1) • a),Fv (p-q)]
lemma L1 {u e d:E3} (k:‖u‖=1) (s:‖e‖=1) (r:‖d‖=1) (g:inner Z u e=0) (f:inner Z u d=0) (h:inner Z e d=0) (t:Z):Set.range (N4 u e d t)={x:E3 | inner Z u x=t}:=by
 ext x;constructor
 ·rintro ⟨p,rfl⟩;change inner Z u (t • u+p 0 • e+p 1 • d)=t;simp only[inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,k,g,f];ring
 ·intro N;change inner Z u x=t at N;refine ⟨Ok (inner Z e x) (inner Z d x),?_⟩;set w:=x-(t • u+inner Z e x • e+inner Z d x • d);have q:inner Z e u=0:=(by rw[real_inner_comm];exact g);have n:inner Z d u=0:=(by rw[real_inner_comm];exact f);have m:inner Z d e=0:=(by rw[real_inner_comm];exact h);have G:inner Z u w=0:=by
   simp only[w,inner_sub_right,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,k,g,f];linarith
  have A:inner Z e w=0:=(by simp only[w,inner_sub_right,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,s,h,q];ring);have B:inner Z d w=0:=(by simp only[w,inner_sub_right,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,r,n,m];ring);let v:Fin 3->E3:=![u,e,d];have F:Orthonormal Z v:=by
   rw[orthonormal_iff_ite];intro i j
   fin_cases i <;> fin_cases j <;>
    simp[v,k,s,r,g,f,h,q,n,m]
  have C:Submodule.span Z (Set.range v)=⊤:=F.linearIndependent.span_eq_top_of_card_eq_finrank (by simp[E3]);have z:w∈Submodule.span Z (Set.range v):=(by rw[C];trivial);have K:inner Z w w=0:=by
   refine Submodule.span_induction (p:=λy _=>inner Z y w=0) ?_ (by simp)
    (λa b _ _ l M=>by rw[inner_add_left,l,M,S6])
    (λc a _ l=>by rw[inner_smul_left,l,Sd]) z
   rintro _ ⟨i,rfl⟩;fin_cases i
   ·exact G
   ·exact A
   ·exact B
  have H:w=0:=inner_self_eq_zero.p K;have D:x-(t • u+inner Z e x • e+inner Z d x • d)=0:=H;simpa [N4] using (sub_eq_zero.p D).y
lemma Ig {K:Set E3} {u b a:E3} (j:‖u‖=1) (e:‖b‖=1) (d:‖a‖=1) (f:inner Z u b=0) (g:inner Z u a=0) (c:inner Z b a=0) (t:Z):μH[2] (K ∩ {x | inner Z u x=t})=Kk*(V0:Measure (Z × Z)) {q:Z × Z | N4 u b a t (Ok q.1 q.2)∈K}:=by
 have h:=Jc (u:=u) e d c t;have i:N4 u b a t '' (N4 u b a t ⁻¹' K)=K ∩ {x | inner Z u x=t}:=by rw[Set.image_preimage_eq_inter_range,L1 j e d f g c t]
 rw[<-i,h.hausdorffMeasure_image (H5 (by norm_num:(0:Z)<=2)),
   I4,Measure.smul_apply,S4,Jb]
 rfl
lemma L2 (K:Set E3) (u:E3):OMA.S_mo_70391.maxSection K (-u)=OMA.S_mo_70391.maxSection K u:=by
 simp only[OMA.S_mo_70391.maxSection];refine Fg (iSup_le λt=>?_) (iSup_le λt=>?_)
 ·refine le_iSup_of_le (-t) ?_
  have a:{x:E3 | inner Z (-u) x=t}={x:E3 | inner Z u x=-t}:=(by ext x;simp[inner_neg_left,neg_eq_iff_eq_neg]);rw[a]
 ·refine le_iSup_of_le (-t) ?_
  have a:{x:E3 | inner Z u x=t}={x:E3 | inner Z (-u) x=-t}:=(by ext x;simp[inner_neg_left]);rw[a]
lemma Jd {f:Z->Z} {a b:Z} (k:∀D∈I a b,0<=f D) {u:E3} (C:‖u‖=1) (j:u 1=0) (i:u 2=0) (t:Z):μH[2] (Na f a b ∩ {x | inner Z u x=t})=Kk*ENNReal.ofReal (if u 0*t∈I a b then Real.pi*(f (u 0*t))^2 else 0):=by
 let d:E3:=Oj 0 1 0;let c:E3:=Oj 0 0 1;have v:‖d‖=1:=(by have:=Mh d;simp only[d,Mp,My,Mz] at this;nlinarith[Fv d]);have s:‖c‖=1:=(by have:=Mh c;simp only[c,Mp,My,Mz] at this;nlinarith[Fv c]);have r:inner Z u d=0:=(by rw[N1];simp[d,j,i]);have p:inner Z u c=0:=(by rw[N1];simp[c,j,i]);have n:inner Z d c=0:=(by rw[N1];simp[d,c]);rw[Ig C v s r p n t];congr 1
 have w:{q:Z × Z | N4 u d c t (Ok q.1 q.2)∈Na f a b}=if u 0*t∈I a b then
    N3.y ⁻¹' Metric.closedBall (0:E2) (f (u 0*t))
   else ∅:=by
  split_ifs with e
  ·ext ⟨q1,q2⟩;simp only[Set.mem_ofPred_eq,Set.mem_preimage,Is,Metric.mem_closedBall,dist_zero_right,Na,N4,d,c,Mq,N2];have g:(t • u+q1 • Oj 0 1 0+q2 • Oj 0 0 1) 0=u 0*t:=(by change t*u 0+q1*0+q2*0=u 0*t;ring);have A:(t • u+q1 • Oj 0 1 0+q2 • Oj 0 0 1) 1=q1:=(by change t*u 1+q1*1+q2*0=q1;rw[j];ring);have z:(t • u+q1 • Oj 0 1 0+q2 • Oj 0 0 1) 2=q2:=(by change t*u 2+q1*0+q2*1=q2;rw[i];ring);rw[g,A,z];have m:0<=f (u 0*t):=k _ e;have F:‖Ok q1 q2‖^2=q1^2+q2^2:=(by rw[Mj];rfl);constructor
   ·intro ⟨_,B⟩;nlinarith[Fv (Ok q1 q2)]
   ·intro B;exact ⟨e,by nlinarith[Fv (Ok q1 q2)]⟩
  ·ext ⟨q1,q2⟩;simp only[Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,Na,N4,d,c,Mq,N2];have g:(t • u+q1 • Oj 0 1 0+q2 • Oj 0 0 1) 0=u 0*t:=(by change t*u 0+q1*0+q2*0=u 0*t;ring);rw[g];exact λh=>e h.1
 rw[w]
 split_ifs with e
 ·rw[<-Jb,EuclideanSpace.volume_closedBall_fin_two];have m:0<=f (u 0*t):=k _ e;rw[ENNReal.ofReal_mul L.l,ENNReal.ofReal_pow m,mul_comm]
 ·simp
lemma It {f:Z->Z} {a b:Z} (ae:a<=b) (K:J f (I a b)) {u:E3} (Q:‖u‖=1) (aa:u 1≠0\/u 2≠0) (t:Z):let r:=√((u 1)^2+(u 2)^2)
  let s:=-u 0/r;let h:=t/r
  μH[2] (Na f a b ∩ {x | inner Z u x=t})=Kk*ENNReal.ofReal (2*√(1+s^2)*∫ e in a..b,√(max 0 ((f e)^2-(s*e+h)^2))):=by
 intro r s h;have M:0<(u 1)^2+(u 2)^2:=(by rcases aa with B | G <;> positivity);have p:0< r:=Sr M;have w:r^2=(u 1)^2+(u 2)^2:=Ew M.l;have N:(u 0)^2+r^2=1:=(by have:=Mh u;rw[Q,Gw] at this;linarith);have ab:1+s^2=1/r^2:=(by dsimp only[s];field_simp[p.z];linarith);have V:√(1+s^2)=1/r:=(by rw[ab,Eh Fh,Es,F5 p.l]);let n:E3:=Oj r (-u 0*u 1/r) (-u 0*u 2/r);let j:E3:=Oj 0 (-u 2/r) (u 1/r);have a7:‖n‖=1:=by
  have P:‖n‖^2=1:=by
   rw[Mh];simp only[n,Mp,My,Mz]
   calc r^2+(-u 0*u 1/r)^2+(-u 0*u 2/r)^2
       = r^2+(u 0)^2*((u 1)^2+(u 2)^2)/r^2:=by ring
     _=r^2+(u 0)^2*r^2/r^2:=by rw[<-w]
     _=(u 0)^2+r^2:=by field_simp[p.z];ring
     _=1:=N
  nlinarith[Fv n]
 have a6:‖j‖=1:=by
  have P:‖j‖^2=1:=by
   rw[Mh];simp only[j,Mp,My,Mz]
   calc (0:Z)^2+(-u 2/r)^2+(u 1/r)^2
       = ((u 1)^2+(u 2)^2)/r^2:=by ring
     _=r^2/r^2:=by rw[<-w]
     _=1:=Gm (Fe 2 p.z)
  nlinarith[Fv j]
 have a2:inner Z u n=0:=by
  rw[N1];simp only[n,Mp,My,Mz]
  calc u 0*r+u 1*(-u 0*u 1/r)+u 2*(-u 0*u 2/r)
      = u 0*r-u 0*((u 1)^2+(u 2)^2)/r:=by ring
    _=u 0*r-u 0*r^2/r:=by rw[<-w]
    _=0:=by field_simp[p.z];ring
 have a0:inner Z u j=0:=(by rw[N1];simp only[j,Mp,My,Mz];ring);have R:inner Z n j=0:=(by rw[N1];simp only[n,j,Mp,My,Mz];ring);rw[Ig Q a7 a6 a2 a0 R t];congr 1;let i:Z->Z:=λd=>t*u 0+d*r;let g:Z->Z:=λe=>√(max 0 ((f e)^2-(s*e+h)^2));let S:Set (Z × Z):={q | i q.1∈I a b/\(s*i q.1+h)^2+q.2^2<=(f (i q.1))^2};have a3:{q:Z × Z | N4 u n j t (Ok q.1 q.2)∈Na f a b}=S:=(by ext ⟨d,q2⟩;simp only[S,Na,Set.mem_ofPred_eq,N4,n,j,Mq,N2];have ad:(t • u+d • Oj r (-u 0*u 1/r) (-u 0*u 2/r)+q2 • Oj 0 (-u 2/r) (u 1/r)) 0=i d:=(by change t*u 0+d*r+q2*0=t*u 0+d*r;ring);have ah:(t • u+d • Oj r (-u 0*u 1/r) (-u 0*u 2/r)+q2 • Oj 0 (-u 2/r) (u 1/r)) 1=(t-d*u 0/r)*u 1-q2*u 2/r:=(by change t*u 1+d*(-u 0*u 1/r)+q2*(-u 2/r)=_;ring);have ag:(t • u+d • Oj r (-u 0*u 1/r) (-u 0*u 2/r)+q2 • Oj 0 (-u 2/r) (u 1/r)) 2=(t-d*u 0/r)*u 2+q2*u 1/r:=(by change t*u 2+d*(-u 0*u 2/r)+q2*(u 1/r)=_;ring);rw[ad,ah,ag];have af:s*i d+h=(t-d*u 0/r)*r:=(by dsimp only[s,h,i];field_simp[p.z];linear_combination -t*N);have T:((t-d*u 0/r)*u 1-q2*u 2/r)^2+((t-d*u 0/r)*u 2+q2*u 1/r)^2=(s*i d+h)^2+q2^2:=(by rw[af,show ((t-d*u 0/r)*u 1-q2*u 2/r)^2+((t-d*u 0/r)*u 2+q2*u 1/r)^2=((t-d*u 0/r)^2+(q2/r)^2)*(u 1^2+u 2^2) by ring,<-w];field_simp[p.z]);rw[T]);rw[a3];have a5:MeasurableSet S:=by have v:K0 (λq:Z × Z=>i q.1):=Dc.a (Ea.m Dc);have G:J (λq:Z × Z=>(f (i q.1))^2-((s*i q.1+h)^2+q.2^2)) {q:Z × Z | i q.1∈I a b}:=((K.o v.c λ_ hx=>hx).k 2).s (((X.m v.c).a X).k 2 |>.a (E5.c.k 2));rw[show S={q:Z × Z | i q.1∈I a b} ∩ (λq:Z × Z=>(f (i q.1))^2-((s*i q.1+h)^2+q.2^2)) ⁻¹' Ici 0 by ext q;simp[S,sub_nonneg]];exact (G.preimage_isClosed_of_isClosed (isClosed_Icc.preimage v) isClosed_Ici).measurableSet
 dsimp only[V0];rw[Measure.volume_eq_prod,Measure.prod_apply a5];have W:∀d:Z,V0 (Prod.mk d ⁻¹' S)=(I a b).indicator (λe=>ENNReal.ofReal (2*g e)) (i d):=λd=>by
  by_cases y:i d∈I a b
  ·rw[S9 y]
   by_cases D:0<=(f (i d))^2-(s*i d+h)^2
   ·have A:Prod.mk d ⁻¹' S=I (-g (i d)) (g (i d)):=by
     ext q2;simp only[S,Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_Icc,g,max_eq_right D];have P:=Ew D;have ai:=D9 ((f (i d))^2-(s*i d+h)^2);exact ⟨λ⟨_,hle⟩=>⟨by nlinarith,by nlinarith⟩,λ⟨B,G⟩=>⟨y,by nlinarith⟩⟩
    rw[A,Real.volume_Icc];congr 1;ring
   ·have ac:=Fa D
    rw[show Prod.mk d ⁻¹' S=∅ by ext q2;simp only[S,Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false];intro ⟨_,hle⟩;nlinarith[Gj q2],
      measure_empty];simp[g,max_eq_left ac.le]
  ·rw[S0 y,show Prod.mk d ⁻¹' S=∅ by ext q2;simp only[S,Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false];exact λh'=>y h'.1,measure_empty]
 simp_rw[W];have H:J g (I a b):=ContinuousOn.q (ContinuousOn.sup X ((K.k 2).s (((X.m Dq).a X).k 2)));have U:Measurable (λe:Z=>(I a b).indicator (λe=>ENNReal.ofReal (2*g e)) e):=by
  have a8:J (λe=>ENNReal.ofReal (2*g e)) (I a b):=ENNReal.continuous_ofReal.cc (X.m H)
  classical
  refine measurable_of_isClosed λC hC=>?_
  have A:(I a b).indicator (λe=>ENNReal.ofReal (2*g e)) ⁻¹' C=((I a b) ∩ (λe=>ENNReal.ofReal (2*g e)) ⁻¹' C) ∪ (if (0:E0)∈C then (I a b)ᶜ else ∅):=by
   ext e;by_cases v:e∈I a b <;> by_cases h0:(0:E0)∈C <;> simp[v,h0]
  rw[A]
  exact (a8.preimage_isClosed_of_isClosed isClosed_Icc hC).measurableSet.union (by split_ifs;exact measurableSet_Icc.compl;exact MeasurableSet.empty)
 have a9:∫⁻ d:Z,(I a b).indicator (λe=>ENNReal.ofReal (2*g e)) (i d)=ENNReal.ofReal (1/r)*∫⁻ e:Z,(I a b).indicator (λe=>ENNReal.ofReal (2*g e)) e:=by
  let F:Z->E0:=(I a b).indicator (λe=>ENNReal.ofReal (2*g e));have B:∫⁻ d:Z,F (t*u 0+d*r)=∫⁻ x:Z,F (t*u 0+x) ∂(Measure.map (λd:Z=>r*d) V0):=by rw[MeasureTheory.lintegral_map (f:=λx=>F (t*u 0+x)) (g:=λd:Z=>r*d) (U.o (D8.a measurable_id)) (D8.m measurable_id)];congr 1;ext d;simp[mul_comm]
  change ∫⁻ d:Z,F (t*u 0+d*r)=ENNReal.ofReal (1/r)*∫⁻ e:Z,F e;rw[B,Real.map_volume_mul_left p.z,MeasureTheory.lintegral_smul_measure,MeasureTheory.lintegral_add_left_eq_self F (t*u 0),S4,abs_inv,G2 p,one_div]
 rw[a9];have a1:IntegrableOn (λe=>2*g e) (I a b) V0:=(X.m H).integrableOn_Icc;have a4:∫⁻ e:Z,(I a b).indicator (λe=>ENNReal.ofReal (2*g e)) e=ENNReal.ofReal (∫ e in a..b,2*g e):=by rw[MeasureTheory.lintegral_indicator measurableSet_Icc,<-A6 a1 (ae_of_all _ λe=>G3 Fx (D9 _)),Av ae,MeasureTheory.integral_Icc_eq_integral_Ioc]
 rw[a4,Al,<-ENNReal.ofReal_mul (by positivity),V];congr 1;ring
lemma Jv {f:Z->Z} {a b:Z} (ha:a< -1/√2) (hb:1/√2< b) (a6:∀d∈I a b,0<=f d) (A:∀d∈I (-1/√2) (1/√2),f d=√(1-d^2)) (a9:∃g∈I a b,f g≠√(max 0 (1-g^2))):¬ ∃ (c:E3) (r:Z),Na f a b=Metric.closedBall c r:=by
 rintro ⟨c,r,ah⟩;have s:∀x:E3,x∈Na f a b ↔ dist x c<=r:=λx=>(by rw[ah,Metric.mem_closedBall]);have ar:(1/2:Z)<1/√2:=(by have P:√2<2:=(by rw[Eg (by norm_num)];norm_num);have q:0<√2:=Sr (by norm_num);rw[Dn (by norm_num) q];linarith);have an:-1/√2< -(1/2:Z):=(by have:-1/√2=-(1/√2):=(by ring);linarith);have a8:(0:Z)∈I (-1/√2) (1/√2):=(by constructor <;> linarith);have j:f 0=1:=(by rw[A 0 a8];norm_num);have a5:(1/2:Z)∈I (-1/√2) (1/√2):=(by constructor <;> linarith);have a0:(-1/2:Z)∈I (-1/√2) (1/√2):=(by constructor <;> linarith);have D:f (1/2)=√(3/4):=(by rw[A (1/2) a5];norm_num);have C:f (-1/2)=√(3/4):=(by rw[A (-1/2) a0];norm_num);have n:∀ (d y z:Z),d∈I a b->y^2+z^2=(f d)^2->0< f d->dist (Oj d y z) c=r:=by
  intro d y z ak B q;have am:dist (Oj d y z) c<=r:=(s _).p ⟨ak,B.l⟩;refine Fg am ?_
  by_contra P;have ap:dist (Oj d y z) c< r:=Fa P;set e:=(r-dist (Oj d y z) c)/(2*f d);have aj:0< e:=(by positivity);have aa:Oj d ((1+e)*y) ((1+e)*z) ∉ Na f a b:=by
   intro af;have aq:((1+e)*y)^2+((1+e)*z)^2<=(f d)^2:=af.2;have ao:((1+e)*y)^2+((1+e)*z)^2=(1+e)^2*(f d)^2:=by
    calc ((1+e)*y)^2+((1+e)*z)^2
        = (1+e)^2*(y^2+z^2):=by ring
      _=(1+e)^2*(f d)^2:=by rw[B]
   have as:1<(1+e)^2:=(by nlinarith);nlinarith[Ei q]
  have a1:dist (Oj d ((1+e)*y) ((1+e)*z)) (Oj d y z)=e*f d:=by
   have k:dist (Oj d ((1+e)*y) ((1+e)*z)) (Oj d y z)^2=(e*f d)^2:=by
    rw[Mi];simp only[Mp,My,Mz]
    calc (d-d)^2+((1+e)*y-y)^2+((1+e)*z-z)^2
        = e^2*(y^2+z^2):=by ring
      _=e^2*(f d)^2:=by rw[B]
      _=(e*f d)^2:=by ring
   nlinarith[Fq (x:=Oj d ((1+e)*y) ((1+e)*z)) (y:=Oj d y z),G3 aj.l q.l]
  have ab:dist (Oj d ((1+e)*y) ((1+e)*z)) c<=r:=by
   calc dist (Oj d ((1+e)*y) ((1+e)*z)) c
       <= dist (Oj d ((1+e)*y) ((1+e)*z)) (Oj d y z)+dist (Oj d y z) c:= dist_triangle _ _ _
     _=e*f d+dist (Oj d y z) c:=by rw[a1]
     _=(r+dist (Oj d y z) c)/2:=by dsimp only[e];field_simp[q.z];ring
     _<=r:=by linarith
  exact aa ((s _).r ab)
 have t:(0:Z)∈I a b:=⟨by linarith,by linarith⟩;have a7:(1/2:Z)∈I a b:=⟨by linarith,by linarith⟩;have a2:(-1/2:Z)∈I a b:=⟨by linarith,by linarith⟩;have T:=n 0 1 0 t (by rw[j];norm_num) (by rw[j];norm_num);have w:=n 0 (-1) 0 t (by rw[j];norm_num) (by rw[j];norm_num);have h3:=n 0 0 1 t (by rw[j];norm_num) (by rw[j];norm_num);have h4:=n 0 0 (-1) t (by rw[j];norm_num) (by rw[j];norm_num);have h5:=n (1/2) (√(3/4)) 0 a7 (by rw[D];norm_num) (by rw[D];positivity);have h6:=n (-1/2) (√(3/4)) 0 a2 (by rw[C];norm_num) (by rw[C];positivity);have m:∀ {x:E3},dist x c=r->(x 0-c 0)^2+(x 1-c 1)^2+(x 2-c 2)^2=r^2:=λh=>(by rw[<-Mi,h]);have v:=m T;simp only[Mp,My,Mz] at v;have V:=m w;simp only[Mp,My,Mz] at V;have e3:=m h3;simp only[Mp,My,Mz] at e3;have U:=m h4;simp only[Mp,My,Mz] at U;have S:=m h5;simp only[Mp,My,Mz] at S;have W:=m h6;simp only[Mp,My,Mz] at W;have R:c 1=0:=(by linarith);have Q:c 2=0:=(by linarith);have N:c 0=0:=(by linarith);have a4:0<=r:=(by rw[<-T];exact Fq);have ai:r^2=1:=(by rw[N,R,Q] at v;linarith);have M:r=1:=(by nlinarith only[a4,ai]);have F:c=0:=by
  ext i;fin_cases i
  ·exact N
  ·exact R
  ·exact Q
 obtain ⟨g,G,al⟩:=a9;have ag:0<=f g:=a6 g G;have K:dist (Oj g (f g) 0) c<=r:=(s _).p ⟨G,by simp⟩;rw[F,M,dist_zero_right] at K;have H:g^2+(f g)^2<=1:=(by have k:=Mh (Oj g (f g) 0);simp only[Mp,My,Mz,zero_pow two_ne_zero,S6] at k;nlinarith only[K,k,Fv (Oj g (f g) 0)]);have u:0<=1-g^2:=(by linarith[H,Gj (f g)]);have a3:dist (Oj g (√(1-g^2)) 0) c<=r:=(by rw[F,M,dist_zero_right];have k:‖Oj g (√(1-g^2)) 0‖^2=1:=(by rw[Mh];simp only[Mp,My,Mz,Real.sq_sqrt u,zero_pow two_ne_zero,S6];ring);nlinarith only[k,Fv (Oj g (√(1-g^2)) 0)]);have ac:Oj g (√(1-g^2)) 0∈Na f a b:=(s _).r a3;have ad:1-g^2<=(f g)^2:=(by have w:=ac.2;simp only[Mp,My,Mz,Real.sq_sqrt u,zero_pow two_ne_zero,S6] at w;exact w);have ae:f g=√(max 0 (1-g^2)):=(by rw[max_eq_right u];have k:(f g)^2=(√(1-g^2))^2:=(by rw[Ew u];linarith);nlinarith only[k,ag,D9 (1-g^2)]);exact al ae
def M6 (f:Z->Z) (a b s h:Z):Z:= ∫ c in a..b,√(max 0 ((f c)^2-(s*c+h)^2))
lemma I5 {d c a b u v:Z} (g:0<=u) (h:0<=v) (x:|a|<=d) (y:|b|<=c):u*√(d^2-a^2)+v*√(c^2-b^2)<=√((u*d+v*c)^2-(u*a+v*b)^2):=by have k:0<=d:=(G8 a).t x;have m:0<=c:=(G8 b).t y;have j:0<=d^2-a^2:=(by rw[<-sq_abs a];nlinarith[G8 a]);have i:0<=c^2-b^2:=(by rw[<-sq_abs b];nlinarith[G8 b]);have e:(√(d^2-a^2))^2=d^2-a^2:=Ew j;have f:(√(c^2-b^2))^2=c^2-b^2:=Ew i;have p:a*b+√(d^2-a^2)*√(c^2-b^2)<=d*c:=(by have C:(a*b+√(d^2-a^2)*√(c^2-b^2))^2<=(d*c)^2:=(by have B:(d*c)^2-(a*b+√(d^2-a^2)*√(c^2-b^2))^2=(a*√(c^2-b^2)-b*√(d^2-a^2))^2:=(by nlinarith[e,f]);nlinarith[Gj (a*√(c^2-b^2)-b*√(d^2-a^2))]);nlinarith[G3 k m]);have s:(u*√(d^2-a^2)+v*√(c^2-b^2))^2<=(u*d+v*c)^2-(u*a+v*b)^2:=(by have n:(u*d+v*c)^2-(u*a+v*b)^2-(u*√(d^2-a^2)+v*√(c^2-b^2))^2=2*(u*v)*(d*c-(a*b+√(d^2-a^2)*√(c^2-b^2))):=(by have w:u^2*√(d^2-a^2)^2=u^2*(d^2-a^2):=(by rw[e]);have r:v^2*√(c^2-b^2)^2=v^2*(c^2-b^2):=(by rw[f]);linarith[w,r,show (u*√(d^2-a^2)+v*√(c^2-b^2))^2=u^2*√(d^2-a^2)^2+2*(u*v)*(√(d^2-a^2)*√(c^2-b^2))+v^2*√(c^2-b^2)^2 by ring,show (u*d+v*c)^2-(u*a+v*b)^2=u^2*(d^2-a^2)+2*(u*v)*(d*c-a*b)+v^2*(c^2-b^2) by ring]);have l:0<=2*(u*v)*(d*c-(a*b+√(d^2-a^2)*√(c^2-b^2))):=G3 (G3 Fx (G3 g h)) (Sn p);linarith);have q:0<=(u*d+v*c)^2-(u*a+v*b)^2:=(Gj _).t s;have A:(√((u*d+v*c)^2-(u*a+v*b)^2))^2=(u*d+v*c)^2-(u*a+v*b)^2:=Ew q;have z:0<=u*√(d^2-a^2)+v*√(c^2-b^2):=G0 (G3 g (D9 _)) (G3 h (D9 _));nlinarith[D9 ((u*d+v*c)^2-(u*a+v*b)^2)]
lemma I2 {f:Z->Z} {a b s h:Z} (e:a< b) (a5:J f (I a b)) (B:ConcaveOn Z (I a b) f) (G:f a=0) (K:f b=0) (aw:0< M6 f a b s h):∃l r:Z,a<=l/\l< r/\r<=b/\(∀c∈O l r,|s*c+h|< f c)/\(∀c∈I a b,c ∉ O l r->√(max 0 ((f c)^2-(s*c+h)^2))=0):=by
 let g:Z->Z:=λc=>√(max 0 ((f c)^2-(s*c+h)^2));let S:Set Z:={c∈I a b | |s*c+h|< f c};have w:S.Nonempty:=by
  by_contra hempty;rw[Set.not_nonempty_iff_eq_empty] at hempty;have ac:∀c∈I a b,g c=0:=by
   intro c d;have W:¬ (|s*c+h|< f c):=λn=>(by have:c∈S:=⟨d,n⟩;rw[hempty] at this;exact this);have aq:f c<=|s*c+h|:=F4 W;have ao:0<=f c:=by
    have h1:f a=0:=G;have h2:f b=0:=K;have N:∃u v:Z,0<=u/\0<=v/\u+v=1/\c=u*a+v*b:=by
     refine ⟨(b-c)/(b-a),(c-a)/(b-a),
       Ge (Sn d.2) (Sp e).l,
       Ge (Sn d.1) (Sp e).l,
       by field_simp[(Sp e).z];ring,
       by field_simp[(Sp e).z];ring⟩
    obtain ⟨u,v,j,k,i,rfl⟩:=N;have:=B.2 (Li e.l) (Ri e.l) j k i;simp only[S4,h1,h2,Sd,S6] at this;exact this
   have M:(f c)^2-(s*c+h)^2<=0:=(by rw[<-sq_abs (s*c+h)];nlinarith[G8 (s*c+h)]);simp[g,max_eq_left M]
  have ax:M6 f a b s h=0:=by unfold M6;rw[Av e.l];exact A4 λc d=>ac c ⟨d.1.l,d.2⟩
  linarith
 have aa:S ⊆ O a b:=by
  intro c ⟨d,n⟩;refine ⟨E6 d.1 ?_,E6 d.2 ?_⟩
  ·intro H;rw[<-H] at n;linarith[G8 (s*a+h),G]
  ·intro H;rw[H] at n;linarith[G8 (s*b+h),K]
 have a3:Convex Z S:=by
  intro x P y A u v j k i;refine ⟨G1 a b P.1 A.1 j k i,?_⟩;have V:=B.2 P.1 A.1 j k i;simp only[S4] at V;have ai:|s*(u*x+v*y)+h|<=u*|s*x+h|+v*|s*y+h|:=by
   have am:s*(u*x+v*y)+h=u*(s*x+h)+v*(s*y+h):=by
    calc s*(u*x+v*y)+h=s*(u*x+v*y)+(u+v)*h:=by rw[i,Sc]
      _=u*(s*x+h)+v*(s*y+h):=by ring
   rw[am]
   calc |u*(s*x+h)+v*(s*y+h)|
       <= |u*(s*x+h)|+|v*(s*y+h)|:=Gb _ _
     _=u*|s*x+h|+v*|s*y+h|:=by rw[Gq,Gq,Eo j,Eo k]
  have a7:u*|s*x+h|+v*|s*y+h|< u*f x+v*f y:=by
   by_cases a1:u=0
   ·subst a1;simp only[zero_add] at i;subst i;simp[A.2]
   ·have ar:0< u:=E6 j (Ne.y a1);nlinarith[P.2,A.2]
  exact E7 ai (Ec a7 V)
 have a8:IsOpen S:=by rw[isOpen_iff_forall_mem_open];intro c d;have C:c∈O a b:=aa d;have a2:ContinuousAt (λt=>f t-|s*t+h|) c:=(by have ah:ContinuousAt f c:=a5.ct (Ez C.1 C.2);exact ah.s (((Dc.m Ef).a Dc).abs.ct));have a4:0< f c-|s*c+h|:=Sp d.2;obtain ⟨U,ab,a6,al⟩:=mem_nhds_iff.p (a2.preimage_mem_nhds (Eu a4));refine ⟨U ∩ O a b,λt ⟨htU,ht_oo⟩=>⟨⟨ht_oo.1.l,ht_oo.2.l⟩,sub_pos.p (ab htU)⟩,a6.inter Gi,⟨al,C⟩⟩
 set l:=sInf S;set r:=sSup S;have R:BddBelow S:=⟨a,λ_ h=>h.1.1⟩;have Q:BddAbove S:=⟨b,λ_ h=>h.1.2⟩;have ae:a<=l:=le_csInf w λ_ h=>h.1.1;have ag:r<=b:=csSup_le w λ_ h=>h.1.2;have F:S=O l r:=by
  ext c;constructor
  ·intro d;have au:l<=c:=csInf_le R d;have as:c<=r:=le_csSup Q d;obtain ⟨q,a0,T⟩:=Metric.isOpen_iff.p a8 c d
   have af:c-q/2∈S:=T (by
     rw[Metric.mem_ball,Sg,show c-q/2-c=-(q/2) by ring,
       H0,G2 (half_pos a0)];linarith)
   have a9:c+q/2∈S:=T (by
     rw[Metric.mem_ball,Sg,show c+q/2-c=q/2 by ring,
       G2 (half_pos a0)];linarith)
   exact ⟨E7 (csInf_le R af) (by linarith),Ec (by linarith) (le_csSup Q a9)⟩
  ·intro ⟨hlξ,hξr⟩;obtain ⟨x,ap,ak⟩:=exists_lt_of_csInf_lt w hlξ;obtain ⟨y,an,aj⟩:=exists_lt_of_lt_csSup w hξr;exact a3.ordConnected.out ap an ⟨ak.l,aj.l⟩
 obtain ⟨av,D⟩:=w;rw[F] at D;refine ⟨l,r,ae,D.1.t D.2,ag,?_,?_⟩
 ·intro c d;rw[<-F] at d;exact d.2
 ·intro c d W;have ad:c ∉ S:=(by rwa[F]);have aq:f c<=|s*c+h|:=F4 λn=>ad ⟨d,n⟩;have ao:0<=f c:=by
   have N:∃u v:Z,0<=u/\0<=v/\u+v=1/\c=u*a+v*b:=by
    refine ⟨(b-c)/(b-a),(c-a)/(b-a),
      Ge (Sn d.2) (Sp e).l,
      Ge (Sn d.1) (Sp e).l,
      by field_simp[(Sp e).z];ring,
      by field_simp[(Sp e).z];ring⟩
   obtain ⟨u,v,j,k,i,rfl⟩:=N;have:=B.2 (Li e.l) (Ri e.l) j k i;simp only[S4,G,K,Sd,S6] at this;exact this
  have M:(f c)^2-(s*c+h)^2<=0:=(by rw[<-sq_abs (s*c+h)];nlinarith[G8 (s*c+h)]);simp[max_eq_left M]
lemma Hk {f:Z->Z} {a b s Q R u v:Z} (br:a< b) (b1:J f (I a b)) (az:ConcaveOn Z (I a b) f) (bv:f a=0) (bu:f b=0) (hu:0<=u) (hv:0<=v) (ae:u+v=1) (ac:0< M6 f a b s Q) (ab:0< M6 f a b s R):(u*√(M6 f a b s Q)+v*√(M6 f a b s R))^2<=M6 f a b s (u*Q+v*R):=by
 by_cases bt:u=0
 ·subst bt;simp only[zero_add] at ae;subst ae;simp[Real.sq_sqrt ab.le]
 by_cases bs:v=0
 ·subst bs;simp only[S6] at ae;subst ae;simp[Real.sq_sqrt ac.le]
 have ci:0< u:=E6 hu (Ne.y bt);have cl:0< v:=E6 hv (Ne.y bs);set D:=M6 f a b s Q;set P:=M6 f a b s R;set w:Z->Z:=λe=>√(max 0 ((f e)^2-(s*e+Q)^2));set K:Z->Z:=λe=>√(max 0 ((f e)^2-(s*e+R)^2));set gₘ:Z->Z:=λe=>√(max 0 ((f e)^2-(s*e+(u*Q+v*R))^2));have ao:∀h:Z,J (λe=>√(max 0 ((f e)^2-(s*e+h)^2))) (I a b):=λh=>ContinuousOn.q (ContinuousOn.sup X ((b1.k 2).s (((X.m Dq).a X).k 2)));have af:J w (I a b):=ao Q;have c4:J K (I a b):=ao R;have hgₘ_cont:J gₘ (I a b):=ao (u*Q+v*R);obtain ⟨B,G,a5,a2,a6,b9,c6⟩:=I2 br b1 az bv bu ac;obtain ⟨a1,a9,aq,ba,ar,b7,c3⟩:=I2 br b1 az bv bu ab
 have bo:∀ {h l r:Z},0< M6 f a b s h->a<=l->l< r->r<=b->(∀e∈O l r,|s*e+h|< f e)->(∀e∈I a b,e ∉ O l r->√(max 0 ((f e)^2-(s*e+h)^2))=0) ->
   let g:=λe=>√(max 0 ((f e)^2-(s*e+h)^2));let A:=M6 f a b s h;let Φ:=λe=>(∫ t in l..e,g t)/A
   (∀e∈O l r,0< g e)/\(∫ e in l..r,g e=A) /\
   (∀e∈O l r,Y Φ (g e/A) e)/\J Φ (I l r) /\
   StrictMonoOn Φ (I l r)/\Φ l=0/\Φ r=1:=λ{h l r} hA hal hlr hrb hSp hSz=>by
  intro g A Φ;have al:J g (I a b):=ao h;have bx:∀e∈O l r,0< g e:=λe j=>(by have bq:=hSp e j;have hd:0<(f e)^2-(s*e+h)^2:=(by rw[<-sq_abs (s*e+h)];nlinarith[G8 (s*e+h)]);exact Sr (Ec hd (Ev _ _)));have bm:∫ e in l..r,g e=A:=by
   have ad:∀x y,a<=x->x<=y->y<=b->I0 g V0 x y:=λx y M b6 H=>(al.u (E8 M H)).i b6;have be:∫ e in a..b,g e=(∫ e in a..l,g e)+(∫ e in l..r,g e)+(∫ e in r..b,g e):=(by rw[A8 (ad a l Ha hal (hlr.l.t hrb)) (ad l r hal hlr.l hrb),A8 (ad a r Ha (hal.t hlr.l) hrb) (ad r b (hal.t hlr.l) hrb Ha)]);have de:∫ e in a..l,g e=0:=by rw[Av hal];exact A4 λe j=>hSz e ⟨j.1.l,j.2.t (hlr.l.t hrb)⟩ (λh=>not_lt.r j.2 h.1)
   have df:∫ e in r..b,g e=0:=by rw[Av hrb];exact A4 λe j=>hSz e ⟨(hal.t hlr.l).t j.1.l,j.2⟩ (λh=>not_lt.r j.1.l h.2)
   change ∫ e in l..r,g e=∫ e in a..b,g e;linarith
  have bl:∀e∈O l r,Y Φ (g e/A) e:=λe j=>(Ac ((al.u (E8 hal (j.2.l.t hrb))).i j.1.l) ((al.u o).stronglyMeasurableAtFilter Gi e ⟨hal.tt j.1,j.2.tl hrb⟩) (al.ct (Ez (hal.tt j.1) (j.2.tl hrb)))).dc A;have bj:J Φ (I l r):=(by have ad:I0 g V0 l r:=(al.u (E8 hal hrb)).i hlr.l;have h1:=A7 ad Ek;rw[G7 hlr.l] at h1;exact h1.dc A);have cz:StrictMonoOn Φ (I l r):=strictMonoOn_of_deriv_pos (G1 l r) bj λe j=>by rw[Fc] at j;rw[(bl e j).deriv];exact Gr (bx e j) hA
  exact ⟨bx,bm,bl,bj,cz,by dsimp only[Φ];rw[Aw,Gk],
    by dsimp only[Φ];rw[bm,Gm hA.z]⟩
 obtain ⟨ca,bd,c0,c1,am,cc,ce⟩:=bo ac a5 a2 a6 b9 c6;obtain ⟨an,_,bz,c2,aw,bb,bc⟩:=bo ab aq ba ar b7 c3;change ∫ e in B..G,w e=D at bd;dsimp only at bb bc;let U:Z->Z:=λe=>(∫ t in B..e,w t)/D;let S:Z->Z:=λe=>(∫ t in a1..e,K t)/P;have b3:∀e∈O B G,∃y∈O a1 a9,S y=U e:=λe j=>by
  have bn:=intermediate_value_Ioo ba.l c2;rw[bb,bc] at bn
  exact bn (by rw[<-cc,<-ce];exact ⟨am (Li a2.l) (o j) j.1,
    am (o j) (Ri a2.l) j.2⟩)
 classical
 let T:Z->Z:=λe=>if j:e∈O B G then (b3 e j).choose else a1
 have N:∀e∈O B G,T e∈O a1 a9:=λe j=>(by simp only[T,dif_pos j];exact (b3 e j).choose_spec.1);have a7:∀e∈O B G,S (T e)=U e:=λe j=>(by simp only[T,dif_pos j];exact (b3 e j).choose_spec.2);have ax:∀ {x y:Z},x∈I a1 a9->y∈I a1 a9->S x< S y->x< y:=λM H bq=>(by by_contra hge;exact not_lt.r (aw.monotoneOn H M (F4 hge)) bq);have b0:StrictMonoOn T (O B G):=λx M y H b6=>ax (o (N x M)) (o (N y H)) (by rw[a7 x M,a7 y H];exact am (o M) (o H) b6);have b2:J T (O B G):=λe j=>by rw[B5];intro ε db;set y:=T e;have H:=N e j;set aj:=max ((a1+y)/2) (y-ε/2);set ai:=min ((y+a9)/2) (y+ε/2);have bg:aj∈O a1 a9:=⟨Ec (by linarith[H.1]) (Fn _ _),H8 (by linarith[H.2]) (by linarith[H.2])⟩;have bf:ai∈O a1 a9:=⟨H9 (by linarith[H.1]) (by linarith[H.1]),E7 (Fw _ _) (by linarith[H.2])⟩;have cn:S aj< U e:=(by rw[<-a7 e j];exact aw (o bg) (o H) (H8 (by linarith[H.1]) (by linarith)));have ck:U e< S ai:=(by rw[<-a7 e j];exact aw (o H) (o bf) (H9 (by linarith[H.2]) (by linarith)));obtain ⟨δ,d2,cf⟩:=Br.p (c1.ct (Ez j.1 j.2)) (min (U e-S aj) (S ai-U e)) (H9 (Sp cn) (Sp ck));refine ⟨δ,d2,λx M d6=>?_⟩;have da:=H4.p (by simpa only[Sg] using cf d6);have bp:=o (N x M);have dg:=ax (o bg) bp (by rw[a7 x M];linarith[Fw (U e-S aj) (S ai-U e)]);have dd:=ax bp (o bf) (by rw[a7 x M];linarith[F6 (U e-S aj) (S ai-U e)]);rw[Sg,H4];exact ⟨by linarith[Ev ((a1+y)/2) (y-ε/2)],by linarith[F6 ((y+a9)/2) (y+ε/2)]⟩
 have cd:∀e∈O B G,Y T ((P/D)*(w e/K (T e))) e:=λe j=>by
  have cp:K (T e)/P≠0:=(Gr (an (T e) (N e j)) ab).z;have bw:∀ {F:Z->Z} {d x:Z},Y F d x->T0 (λy=>(F y-F x)/(y-x)) (𝓝[≠] x) (𝓝 d):=λ{F d x} hd=>by simpa only[show slope F x=λy=>(F y-F x)/(y-x) from funext (Sh F x)] using B7.p hd
  dsimp only[Y];rw[B7]
  have ch:T0 T (𝓝[≠] e) (𝓝[≠] (T e)):=tendsto_nhdsWithin_iff.r
   ⟨(b2.ct (F8 j.1 j.2)).td.mono_left Cs,by
     filter_upwards [Cs (F8 j.1 j.2),Cr] with x M ak d4;exact ak (b0.injOn M j d4)⟩
  have bi:=(bw (c0 e j)).v ((bw (bz (T e) (N e j))).o ch) cp;rw[show (w e/D)/(K (T e)/P)=(P/D)*(w e/K (T e)) by field_simp[ac.z,ab.z,(an (T e) (N e j)).z]] at bi;refine bi.congr' ?_
  filter_upwards [Cs (F8 j.1 j.2),Cr] with x M ak;have d0:T x-T e≠0:=Ft.r λh=>ak (b0.injOn M j h);have cr:U x-U e≠0:=Ft.r λh=>ak (am.injOn (o M) (o j) h);simp only[Pi.div_apply,S2,Sh];change ((U x-U e)/(x-e))/((S (T x)-S (T e))/(T x-T e))=(T x-T e)/(x-e);rw[a7 x M,a7 e j];field_simp[d0,cr,Ft.r ak]
 let C:Z->Z:=λe=>u*e+v*T e;let aa:Z->Z:=λe=>u+v*((P/D)*(w e/K (T e)));have c5:∀c d,B< c->c< d->d< G->(u+v*√(P/D))^2*(∫ e in c..d,w e)<=M6 f a b s (u*Q+v*R):=λc d av V au=>by
  have W:I c d ⊆ O B G:=λe j=>⟨av.tl j.1,j.2.tt au⟩;have c9:∀e∈I c d,Y C (aa e) e:=λe j=>(by simpa using (El e).cm u:Y (λx=>u*x) u e).fa ((cd e (W j)).cm v);have c7:J aa (I c d):=X.a (X.m (X.m ((af.u λe j=>⟨a5.t (av.tl j.1).l,(j.2.tt au).l.t a6⟩).v (c4.o (b2.u W) λe j=>⟨aq.t (N e (W j)).1.l,(N e (W j)).2.l.t ar⟩) λe j=>(an (T e) (N e (W j))).z)));have ap:∀e∈I c d,C e∈I a b:=λe j=>G1 a b ⟨a5.t (av.tl j.1).l,(j.2.tt au).l.t a6⟩ ⟨aq.t (N e (W j)).1.l,(N e (W j)).2.l.t ar⟩ hu hv ae;have b8:C c<=C d:=by have cx:=b0 (W (Li V.l)) (W (Ri V.l)) V;dsimp only[C];nlinarith only[ci,cl,V,cx]
  have d1:∫ z in C c..C d,gₘ z=∫ e in c..d,gₘ (C e)*aa e:=
   (Ae (f:=C) (f':=aa) (g:=gₘ) (a:=c) (b:=d)
     (λe j=>c9 e (by rwa[G7 V.l] at j)) (by rwa[G7 V.l])
     (hgₘ_cont.u λz ⟨e,j,hEq⟩=>by subst hEq;rw[G7 V.l] at j;exact ap e j)).y
  have d5:∀e∈I c d,(u+v*√(P/D))^2*w e<=gₘ (C e)*aa e:=λe j=>by
   have a8:=W j;have b5:=b9 e a8;have b4:=b7 (T e) (N e a8);have cg:u*f e+v*f (T e)<=f (C e):=(by simpa [C,S4] using az.2 ⟨a5.t a8.1.l,a8.2.l.t a6⟩ ⟨aq.t (N e a8).1.l,(N e a8).2.l.t ar⟩ hu hv ae);have cq:0<=(f e)^2-(s*e+Q)^2:=(by rw[<-sq_abs (s*e+Q)];nlinarith only[b5,G8 (s*e+Q)]);have cs:0<=(f (T e))^2-(s*T e+R)^2:=(by rw[<-sq_abs (s*T e+R)];nlinarith only[b4,G8 (s*T e+R)]);have hgₘ_ge:u*w e+v*K (T e)<=gₘ (C e):=by
    rw[show w e=√((f e)^2-(s*e+Q)^2) by simp only[w,max_eq_right cq],
      show K (T e)=√((f (T e))^2-(s*T e+R)^2) by simp only[K,max_eq_right cs]]
    refine (I5 hu hv b5.l b4.l).t (D5 ?_);rw[show s*C e+(u*Q+v*R)=u*(s*e+Q)+v*(s*T e+R) by dsimp only[C];ring];refine le_trans ?_ (Ev 0 _);nlinarith only[cg,G0 (G3 hu ((G8 _).t b5.l)) (G3 hv ((G8 _).t b4.l))]
   have M:0< w e:=ca e a8;have H:0< K (T e):=an (T e) (N e a8);have cu:(u+v*√(P/D))^2*w e<=(u*w e+v*K (T e))*aa e:=by
    set q:=√(P/D);dsimp only[aa];rw[<-Ew (Ge ab.l ac.l)]
    linarith[show (u*w e+v*K (T e))*(u+v*(q^2*(w e/K (T e))))-(u+v*q)^2*w e=u*v*(K (T e)-q*w e)^2/K (T e) by field_simp[H.z];ring,
      show 0<=u*v*(K (T e)-q*w e)^2/K (T e) by positivity]
   exact cu.t (Bb hgₘ_ge (by dsimp only[aa];positivity))
  have co:(u+v*√(P/D))^2*(∫ e in c..d,w e)<=∫ z in C c..C d,gₘ z:=by rw[d1,<-Al];exact Ar V.l ((X.m (af.u λe j=>⟨a5.t (av.tl j.1).l,(j.2.tt au).l.t a6⟩)).i V.l) (((hgₘ_cont.o ((X.m Dq).a (X.m (b2.u W))) ap).m c7).i V.l) d5
  have cj:∫ z in C c..C d,gₘ z<=∫ z in a..b,gₘ z:=by have ah:=ap c (Li V.l);have ag:=ap d (Ri V.l);have be:∫ z in a..b,gₘ z=(∫ z in a..C c,gₘ z)+(∫ z in C c..C d,gₘ z)+(∫ z in C d..b,gₘ z):=(by rw[A8 ((hgₘ_cont.u (E8 Ha ah.2)).i ah.1) ((hgₘ_cont.u (E8 ah.1 ag.2)).i b8),A8 ((hgₘ_cont.u (E8 Ha ag.2)).i (ah.1.t b8)) ((hgₘ_cont.u (E8 ag.1 Ha)).i ag.2)]);linarith[be,As ah.1 (μ:=V0) (f:=gₘ) λ_ _=>D9 _,As ag.2 (μ:=V0) (f:=gₘ) λ_ _=>D9 _]
  exact co.t cj
 let a4:ℕ->Z:=λn=>B+(G-B)/(n+3:Z);let a3:ℕ->Z:=λn=>G-(G-B)/(n+3:Z);have bk:T0 (λn:ℕ=>(G-B)/(n+3:Z)) Hb (𝓝 0):=Cu.div_atTop (B9.atTop_add Cu);have a0:∀n:ℕ,B< a4 n/\a4 n< a3 n/\a3 n< G:=λn=>(by have cw:(3:Z)<=(n+3:Z):=(by exact_mod_cast Nat.le_add_left 3 n);have d8:0<(G-B)/(n+3:Z):=Gr (Sp a2) (by linarith);have d9:(G-B)/(n+3:Z)<=(G-B)/3:=Bl (Sp a2).l (by norm_num) cw;dsimp only[a4,a3];exact ⟨by linarith,by linarith,by linarith⟩);have c8:T0 (λn=>∫ e in a4 n..a3 n,w e) Hb (𝓝 D):=by have ay:=A7 (μ:=V0) ((af.u (E8 a5 a6)).i a2.l) Ek;rw[G7 a2.l] at ay;have as:∀n,a4 n∈I B G:=λn=>⟨(a0 n).1.l,((a0 n).2.1.t (a0 n).2.2).l⟩;have bh:∀n,a3 n∈I B G:=λn=>⟨((a0 n).1.t (a0 n).2.1).l,(a0 n).2.2.l⟩;have d7:T0 (λn=>∫ e in B..a4 n,w e) Hb (𝓝 0):=(by simpa [S1] using (ay B (Li a2.l)).td.o (A0 _ (by simpa [a4] using Cu.a bk) (Cd as)));have d3:T0 (λn=>∫ e in B..a3 n,w e) Hb (𝓝 D):=(by simpa [S1,bd] using (ay G (Ri a2.l)).td.o (A0 _ (by simpa [a3] using Cu.s bk) (Cd bh)));have cv:∀n,∫ e in a4 n..a3 n,w e=(∫ e in B..a3 n,w e)-(∫ e in B..a4 n,w e):=λn=>(by linarith[A8 (μ:=V0) ((af.u (E8 a5 ((as n).2.t a6))).i (as n).1) ((af.u (E8 (a5.t (as n).1) ((bh n).2.t a6))).i (a0 n).2.1.l)]);simp_rw[cv];simpa using d3.s d7
 have cy:(u+v*√(P/D))^2*D<=M6 f a b s (u*Q+v*R):=le_of_tendsto (c8.cm _) (Cd λn=>c5 _ _ (a0 n).1 (a0 n).2.1 (a0 n).2.2);have cb:(u+v*√(P/D))^2*D=(u*√D+v*√P)^2:=(by rw[Eh ab.l,show (u+v*(√P/√D))^2*D=((u+v*(√P/√D))*√D)^2 by rw[mul_pow,Ew ac.l]];congr 1;field_simp[(Sr ac).z]);rw[<-cb];exact cy
lemma Hn {f:Z->Z} {a b s c:Z} (M:a< b) (r:J f (I a b)) (n:ConcaveOn Z (I a b) f) (K:f a=0) (P:f b=0) (e:0< M6 f a b s c) (A:Y (M6 f a b s) 0 c):∀h:Z,M6 f a b s h<=M6 f a b s c:=by
 intro h
 by_cases g:0< M6 f a b s h
 ·have m:Y (λt:Z=>√(M6 f a b s (c+t*(h-c)))) 0 0:=by
   have G:Y (λt:Z=>c+t*(h-c)) (h-c) (0:Z):=(by simpa using ((El (0:Z)).mc (h-c)).ca c);have k:Y (λt:Z=>M6 f a b s (c+t*(h-c))) (0*(h-c)) (0:Z):=(by have w:Y (M6 f a b s) 0 (c+(0:Z)*(h-c)):=(by simpa using A);exact HasDerivAt.o (0:Z) w G);rw[Se] at k;have H:=k.q (by simpa using e.z);simpa using H
  have B:T0 (λt:Z=>(√(M6 f a b s (c+t*(h-c)))-√(M6 f a b s c))/t) (𝓝[>] (0:Z)) (𝓝 0):=by have j:=B7.p m;have D:slope (λt:Z=>√(M6 f a b s (c+t*(h-c)))) 0=λt:Z=>(√(M6 f a b s (c+t*(h-c)))-√(M6 f a b s c))/t:=(by ext t;rw[Sh];simp);rw[D] at j;exact j.mono_left (nhdsWithin_mono (0:Z) λx (R:0< x)=>R.z)
  have Q:∀ᶠ t:Z in 𝓝[>] 0,√(M6 f a b s h)-√(M6 f a b s c)<=(√(M6 f a b s (c+t*(h-c)))-√(M6 f a b s c))/t:=(by filter_upwards [E9 Fl] with t d;have i:=Hk M r n K P (u:=1-t) (v:=t) (by linarith[d.2]) d.1.l (by ring) e g;have F:(1-t)*c+t*h=c+t*(h-c):=(by ring);rw[F] at i;have N:0<=(1-t)*√(M6 f a b s c)+t*√(M6 f a b s h):=G0 (G3 (by linarith[d.2]) (D9 _)) (G3 d.1.l (D9 _));have T:(1-t)*√(M6 f a b s c)+t*√(M6 f a b s h)<=√(M6 f a b s (c+t*(h-c))):=(by have C:0<=M6 f a b s (c+t*(h-c)):=(Gj _).t i;have y:(√(M6 f a b s (c+t*(h-c))))^2=M6 f a b s (c+t*(h-c)):=Ew C;nlinarith only[i,N,y,D9 (M6 f a b s (c+t*(h-c)))]);rw[Ff d.1];linarith);have S:√(M6 f a b s h)-√(M6 f a b s c)<=0:=ge_of_tendsto B Q;have U:√(M6 f a b s h)<=√(M6 f a b s c):=(by linarith);have j:=Ew g.l;have V:=Ew e.l;nlinarith[D9 (M6 f a b s h),D9 (M6 f a b s c)]
 ·exact (F4 g).t e.l
lemma He {a b:Z} (e:a<=b):I0 (λt:Z=>1/√(t-a)) V0 a b:=by
 have g:I0 (λu:Z=>u^(-(1/2:Z))) V0 0 (b-a):=intervalIntegral.intervalIntegrable_rpow' (by norm_num:(-1:Z)< -(1/2));have f:I0 (λt:Z=>(t-a)^(-(1/2:Z))) V0 a b:=(by simpa [Sf] using g.comp_sub_right a);refine f.congr_ae ?_
 filter_upwards [Dz Ct] with t c;rw[Fz e] at c;have d:0< t-a:=Sp c.1;rw[Real.rpow_neg d.l,<-one_div,Real.sqrt_eq_rpow]
lemma Ht {a b:Z} (e:a<=b):∫ t in a..b,(1/√(t-a))=2*√(b-a):=by
 have f:∫ t in a..b,(1/√(t-a))=∫ t in a..b,(t-a)^(-(1/2:Z)):=by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t c;rw[Fz e] at c;have d:0< t-a:=Sp c.1;rw[Real.sqrt_eq_rpow,one_div,<-Real.rpow_neg d.l]
 rw[f,intervalIntegral.integral_comp_sub_right (λu:Z=>u^(-(1/2:Z))) a,
   Sf,integral_rpow (H5 (by norm_num:(-1:Z)< -(1/2)))]
 have g:-(1/2:Z)+1=1/2:=(by norm_num);rw[g,Real.zero_rpow (by norm_num:(1/2:Z)≠0),S7,<-Real.sqrt_eq_rpow];ring
lemma Hc {a b:Z} (c:a<=b):I0 (λt:Z=>1/√(b-t)) V0 a b:=by have d:I0 (λu:Z=>1/√u) V0 0 (b-a):=(by simpa using He (a:=0) (b:=b-a) (Sn c));have e:=d.y.comp_sub_left b;simpa [Sf] using e
lemma Ho {a b:Z} (h:a< b) {F:Z->Z} (p:J F (I a b)):I0 (λt=>F t/(√(t-a)*√(b-t))) V0 a b:=by
 have e:a<=(a+b)/2:=(by linarith);have d:(a+b)/2<=b:=(by linarith);obtain ⟨M,r⟩:=(Er (a:=a) (b:=b)).b p;have k:0<=max M 0:=Ev _ _;have i:0<√((b-a)/2):=Sr (by linarith);have j:AEStronglyMeasurable (λt=>F t/(√(t-a)*√(b-t))) (V0.restrict (uIoc a b)):=by
  have w:J (λt=>F t/(√(t-a)*√(b-t))) (O a b):=by
   refine (p.u o).v ?_ λt c=>?_
   ·exact ((Dq.s X).q).m
     ((X.s Dq).q)
   ·exact (Gv (Sr (Sp c.1)) (Sr (Sp c.2))).z
  have N:(V0.restrict (uIoc a b))=(V0.restrict (O a b)):=(by rw[Fz h.l];exact Bh Ej.y);rw[N];exact w.ae D4
 have G:I0 (λt=>F t/(√(t-a)*√(b-t))) V0 a ((a+b)/2):=by
  have g:I0 (λt=>(max M 0/√((b-a)/2))*(1/√(t-a))) V0 a ((a+b)/2):=(He e).cm _
  refine g.mf (j.mono_measure (Measure.restrict_mono (by
    rw[Fz e,Fz h.l];exact Ioc_subset_Ioc_right d) Ha)) ?_
  filter_upwards [Dz Ct] with t c;rw[Fz e] at c;have f:t∈I a b:=⟨c.1.l,c.2.t d⟩;have K:(b-a)/2<=b-t:=(by linarith[c.2]);have D:√((b-a)/2)<=√(b-t):=D5 K;have P:|F t|<=max M 0:=(by have:=r t f;rw[Q3] at this;exact this.t (Fn _ _));have x:0<√(t-a):=Sr (Sp c.1);have A:0<√(b-t):=i.tl D;simp only[Q3];rw[Gt,Eo (G3 (D9 _) (D9 _)),Eo (G3 (Ge k (D9 _)) (by positivity))]
  calc |F t| / (√(t-a)*√(b-t))
      <= max M 0/(√(t-a)*√((b-a)/2)):=by gcongr
    _=max M 0/√((b-a)/2)*(1/√(t-a)):=by ring
 have B:I0 (λt=>F t/(√(t-a)*√(b-t))) V0 ((a+b)/2) b:=by
  have g:I0 (λt=>(max M 0/√((b-a)/2))*(1/√(b-t))) V0 ((a+b)/2) b:=(Hc d).cm _
  refine g.mf (j.mono_measure (Measure.restrict_mono (by
    rw[Fz d,Fz h.l];exact Ioc_subset_Ioc_left e) Ha)) ?_
  filter_upwards [Dz Ct] with t c;rw[Fz d] at c;have f:t∈I a b:=⟨e.t c.1.l,c.2⟩;have H:(b-a)/2<=t-a:=(by linarith[c.1]);have C:√((b-a)/2)<=√(t-a):=D5 H;have P:|F t|<=max M 0:=by have:=r t f;rw[Q3] at this;exact this.t (Fn _ _)
  by_cases n:t=b
  ·rw[n];simp[Real.sqrt_zero]
  ·have A:0<√(b-t):=Sr (Sp (E6 c.2 n));have x:0<√(t-a):=i.tl C;simp only[Q3];rw[Gt,Eo (G3 (D9 _) (D9 _)),Eo (G3 (Ge k (D9 _)) (by positivity))]
   calc |F t| / (√(t-a)*√(b-t))
       <= max M 0/(√((b-a)/2)*√(b-t)):=by gcongr
     _=max M 0/√((b-a)/2)*(1/√(b-t)):=by ring
 exact G.t B
lemma Hf {a:Type*} [TopologicalSpace a] [MeasurableSpace a] [BorelSpace a] {s:Set a} (d:IsOpen s) {f:a->Z} (j:J f s):Measurable (s.indicator f):=by
 refine measurable_of_isOpen λU i=>?_
 obtain ⟨V,g,e⟩:=continuousOn_iff'.p j U i
 by_cases h:(0:Z)∈U
 ·have c:s.indicator f ⁻¹' U=(V ∩ s) ∪ sᶜ:=by
   ext x;by_cases b:x∈s
   ·simp[b,<-e]
   ·simp[b,h]
  rw[c];exact (g.measurableSet.inter d.measurableSet).union d.measurableSet.compl
 ·have c:s.indicator f ⁻¹' U=V ∩ s:=by
   ext x;by_cases b:x∈s
   ·simp[b,<-e]
   ·simp[b,h]
  rw[c];exact g.measurableSet.inter d.measurableSet
lemma J2 {a b:Z} (r:a< b) {F:Z->Z} (hF:J F (I a b)):∫ t in a..b,F t/(√(t-a)*√(b-t))=2*∫ d in (0:Z)..(π/2),F (a+(sin d)^2*(b-a)):=by
 let e:Z->Z:=λd=>a+(sin d)^2*(b-a);let K:Z->Z:=λd=>2*sin d*cos d*(b-a);have a8:∀d:Z,Y e (K d) d:=λd=>by have M:Y (λx=>(sin x)^2) (2*sin d*cos d) d:=(by have h:=(Ci d).pw 2;simpa [S5] using h);simpa [e,K] using (M.mc (b-a)).ca a
 have aa:∀k,0< k->k<π/4->∫ t in e k..e (π/2-k),F t/(√(t-a)*√(b-t))=2*∫ d in k..(π/2-k),F (e d):=by
  intro k a6 al;have H:k<=π/2-k:=(by linarith);have ac:∀d∈I k (π/2-k),e d∈O a b:=(by intro d p;have D:0< sin d:=B6 (a6.tl p.1) (by linarith[p.2,L]);have G:0< cos d:=Bs ⟨by linarith[p.1,L],by linarith[p.2]⟩;have M:(sin d)^2<1:=(by nlinarith[C6 d,Ei G]);dsimp only[e];exact ⟨by nlinarith[Ei D,Sp r],by nlinarith[Sp r]⟩);have ab:J (λt=>F t/(√(t-a)*√(b-t))) (e '' uIcc k (π/2-k)):=by
   refine ContinuousOn.u ?_ (λt N=>by
     obtain ⟨d,p,rfl⟩:=N;rw[G7 H] at p
     exact ac d p)
   refine (hF.u o).v ?_ λt N=>?_
   ·exact ((Dq.s X).q).m
     ((X.s Dq).q)
   ·exact (Gv (Sr (Sp N.1)) (Sr (Sp N.2))).z
  have ag:=Ae (f:=e) (f':=K) (g:=λt=>F t/(√(t-a)*√(b-t))) (a:=k) (b:=π/2-k) (λd _=>a8 d)
   (by fun_prop)
   ab
  rw[<-ag,<-Al];refine Au λd p=>?_
  rw[G7 H] at p;have D:0< sin d:=B6 (a6.tl p.1) (by linarith[p.2,L]);have G:0< cos d:=Bs ⟨by linarith[p.1,L],by linarith[p.2]⟩;have a7:0< b-a:=Sp r;have U:e d-a=(sin d)^2*(b-a):=(by dsimp only[e];ring);have ah:b-e d=(cos d)^2*(b-a):=(by dsimp only[e];have:=C6 d;nlinarith);have af:√(e d-a)*√(b-e d)=sin d*cos d*(b-a):=by
   rw[U,ah,Et (Gj _),Et (Gj _),F5 D.l,F5 G.l];have ae:√(b-a)*√(b-a)=b-a:=Real.mul_self_sqrt a7.l
   calc sin d*√(b-a)*(cos d*√(b-a))
       = sin d*cos d*(√(b-a)*√(b-a)):=by ring
     _=sin d*cos d*(b-a):=by rw[ae]
  simp only[S2,af,K];field_simp[D.z,G.z,a7.z]
 let j:ℕ->Z:=λn=>π/(4*(n+2:Z));have y:∀n,0< j n:=λn=>(by dsimp only[j];positivity);have A:∀n,j n<π/4:=λn=>(by dsimp only[j];have M:(1:Z)<(n+2:Z):=(by exact_mod_cast Db (Ex n));exact Bx L (by norm_num) (by linarith));have C:T0 j Hb (𝓝 0):=Cu.div_atTop ((B9.atTop_add Cu).const_mul_atTop (by norm_num));have P:K0 e:=(by unfold e;fun_prop);have Q:∀d∈U2,e d∈I a b:=λd _=>(by have M:0<=(sin d)^2:=Gj _;have h2:(sin d)^2<=1:=(by nlinarith[C6 d,Gj (cos d)]);dsimp only[e];exact ⟨by nlinarith[Sp r],by nlinarith[Sp r]⟩);have S:I0 (λt=>F t/(√(t-a)*√(b-t))) V0 a b:=Ho r hF;have a5:J (λx=>∫ t in a..x,F t/(√(t-a)*√(b-t))) (I a b):=(by have h:=A7 S Ek;rwa[G7 r.l] at h);have a3:T0 (λn=>∫ t in e (j n)..e (π/2-j n),F t/(√(t-a)*√(b-t))) Hb (𝓝 (∫ t in a..b,F t/(√(t-a)*√(b-t)))):=by
  have U:T0 (λn=>e (j n)) Hb (𝓝 a):=(by have h:=(P.td 0).o C;simpa [e,S1] using h);have ai:T0 (λn=>e (π/2-j n)) Hb (𝓝 b):=by have T:T0 (λn=>π/2-j n) Hb (𝓝 (π/2)):=(by simpa using Cu.s C);have h:=(P.td (π/2)).o T;simpa [e,S1] using h
  have w:∀n,e (j n)∈I a b:=λn=>Q _ ⟨(y n).l,by linarith[A n,L]⟩;have B:∀n,e (π/2-j n)∈I a b:=λn=>Q _ ⟨by linarith[A n,L],by linarith[y n]⟩;have a1:T0 (λn=>∫ t in a..e (j n),F t/(√(t-a)*√(b-t))) Hb (𝓝 0):=(by have h:=(a5 a (Li r.l)).td.o (A0 _ U (Cd w));simpa [S1] using h);have a0:T0 (λn=>∫ t in a..e (π/2-j n),F t/(√(t-a)*√(b-t))) Hb (𝓝 (∫ t in a..b,F t/(√(t-a)*√(b-t)))):=(by have h:=(a5 b (Ri r.l)).td.o (A0 _ ai (Cd B));simpa [S1] using h);have W:∀n,∫ t in e (j n)..e (π/2-j n),F t/(√(t-a)*√(b-t))=(∫ t in a..e (π/2-j n),F t/(√(t-a)*√(b-t)))-(∫ t in a..e (j n),F t/(√(t-a)*√(b-t))):=λn=>by
   have a2:=S.ms (by rw[G7 (w n).1,G7 r.l];exact Cg (w n).2)
   have V:=S.ms (by
     have H:e (j n)<=e (π/2-j n):=by have am:sin (j n)<=sin (π/2-j n):=Ag (by linarith[y n,L]) (by linarith[y n]) (by linarith[A n]);have ak:0<=sin (j n):=An (y n).l (by linarith[A n,L]);have aj:(sin (j n))^2<=(sin (π/2-j n))^2:=(by nlinarith);dsimp only[e];nlinarith[Sp r]
     rw[G7 H,G7 r.l];exact E8 (w n).1 (B n).2)
   linarith[A8 a2 V]
  simp_rw[W];simpa using a0.s a1
 have R:I0 (λd=>F (e d)) V0 (0:Z) (π/2):=(hF.o P.c Q).i (by positivity);have a4:J (λx=>∫ d in (0:Z)..x,F (e d)) U2:=(by have h:=A7 R Ek;rwa[G7 (by positivity:(0:Z)<=π/2)] at h);have a9:T0 (λn=>2*∫ d in j n..(π/2-j n),F (e d)) Hb (𝓝 (2*∫ d in (0:Z)..(π/2),F (e d))):=by
  have w:∀n,j n∈U2:=λn=>⟨(y n).l,by linarith[A n,L]⟩;have B:∀n,π/2-j n∈U2:=λn=>⟨by linarith[A n,L],by linarith[y n]⟩;have a1:T0 (λn=>∫ d in (0:Z)..j n,F (e d)) Hb (𝓝 0):=(by have h:=(a4 0 (Li (by positivity))).td.o (A0 _ C (Cd w));simpa [S1] using h);have a0:T0 (λn=>∫ d in (0:Z)..(π/2-j n),F (e d)) Hb (𝓝 (∫ d in (0:Z)..(π/2),F (e d))):=by have T:T0 (λn=>π/2-j n) Hb (𝓝 (π/2)):=(by simpa using Cu.s C);have h:=(a4 (π/2) (Ri (by positivity))).td.o (A0 _ T (Cd B));simpa [S1] using h
  have W:∀n,∫ d in j n..(π/2-j n),F (e d)=(∫ d in (0:Z)..(π/2-j n),F (e d))-(∫ d in (0:Z)..j n,F (e d)):=λn=>by
   have a2:=R.ms (by
     rw[G7 (w n).1,G7 (by positivity:(0:Z)<=π/2)]
     exact Cg (w n).2)
   have V:=R.ms (by
     rw[G7 (by linarith[A n]:j n<=π/2-j n),
       G7 (by positivity:(0:Z)<=π/2)]
     exact E8 (w n).1 (B n).2)
   linarith[A8 a2 V]
  simp_rw[W];simpa using (a0.s a1).cm 2
 have ad:(λn=>∫ t in e (j n)..e (π/2-j n),F t/(√(t-a)*√(b-t)))=(λn=>2*∫ d in j n..(π/2-j n),F (e d)):=funext λn=>aa (j n) (y n) (A n);rw[ad] at a3;exact Co a3 a9
lemma Hu {a b:Z} (c:a< b):∫ t in a..b,(1/(√(t-a)*√(b-t)))=π:=by have h:=J2 c (F:=λ_=>(1:Z)) X;simp only[Sa,S7,S4,mul_one] at h;linarith
lemma Le {s b:Z} (G:s< b) {U:Z->Z->Z} (C:J (λp:Z × Z=>U p.1 p.2) (I s b ×ˢ I s b)):∫ c in s..b,(1/√(c-s))*(∫ d in c..b,U c d/√(d-c))=∫ d in s..b,2*∫ D in (0:Z)..(π/2),U (s+(sin D)^2*(d-s)) d:=by
 let e:Measure Z:=V0.restrict (O s b);have:SigmaFinite e:=inferInstance
 let W:Z->Z->Z:=λc d=>if c< d then U c d/(√(c-s)*√(d-c)) else 0
 obtain ⟨M,hM⟩:=((Er (a:=s) (b:=b)).prod (Er (a:=s) (b:=b))).b C;have aa:0<=max M 0:=Ev _ _;have S:AEStronglyMeasurable (Dd W) (e.prod e):=by
  let r:Set (Z × Z):={p:Z × Z | p.1∈O s b/\p.2∈O s b/\p.1< p.2};have V:IsOpen r:=(Gi.preimage Ea).inter ((Gi.preimage E5).inter (isOpen_lt Ea E5));have H:J (λp:Z × Z=>U p.1 p.2/(√(p.1-s)*√(p.2-p.1))) r:=by
   refine (C.u λp n=>⟨o n.1,o n.2.1⟩).v ?_ λp n=>?_
   ·exact ((D7.s X).q).m
     ((Df.s D7).q)
   ·exact (Gv (Sr (Sp n.1.1)) (Sr (Sp n.2.2))).z
  have P:∀p∈O s b ×ˢ O s b,Dd W p=r.indicator (λp=>U p.1 p.2/(√(p.1-s)*√(p.2-p.1))) p:=by
   intro p n
   by_cases k:p.1< p.2
   ·have A:p∈r:=⟨n.1,n.2,k⟩;simp[Function.uncurry,W,k,S9 A]
   ·have A:p ∉ r:=λh=>k h.2.2;simp[Function.uncurry,W,k,S0 A]
  have B:Dd W =ᵐ[e.prod e] r.indicator (λp=>U p.1 p.2/(√(p.1-s)*√(p.2-p.1))):=(by rw[C8];filter_upwards [Dz (D4.prod D4)] with p n;exact P p n);have a7:AEStronglyMeasurable (r.indicator (λp=>U p.1 p.2/(√(p.1-s)*√(p.2-p.1)))) (e.prod e):=(Hf V H).ae;exact a7.g B.y
 have a1:Integrable (Dd W) (e.prod e):=by
  refine ⟨S,?_⟩;rw[hasFiniteIntegral_iff_norm]
  let K:Z × Z->E0:=λp=>if p.1< p.2 then ENNReal.ofReal (max M 0/(√(p.1-s)*√(p.2-p.1))) else 0
  have a9:∀ᵐ p ∂(e.prod e),ENNReal.ofReal ‖Dd W p‖<=K p:=by
   rw[C8];filter_upwards [Dz (D4.prod D4)] with p n
   by_cases k:p.1< p.2
   ·simp only[Function.uncurry,W,K,if_pos k];refine Bp ?_
    rw[Q3,Gt,Eo (G3 (D9 _) (D9 _)),<-Q3];have ab:‖U p.1 p.2‖<=max M 0:=(hM p ⟨o n.1,o n.2⟩).t (Fn _ _);gcongr
   ·simp[Function.uncurry,W,K,k]
  refine E7 (D6 a9) ?_
  have N:Measurable K:=(by refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ D8;refine Bn.o (D8.v ?_);exact ((measurable_fst.s D8).q).m ((measurable_snd.s measurable_fst).q));rw[Aq K N.aemeasurable];have a0:∀d∈O s b,∫⁻ c:Z,K (c,d) ∂ e=ENNReal.ofReal (max M 0*π):=by
   intro d j;have f:∫⁻ c:Z,K (c,d) ∂ e=∫⁻ c in O s d,ENNReal.ofReal (max M 0/(√(c-s)*√(d-c))):=by
    dsimp only[e];rw[<-lintegral_indicator D4,<-lintegral_indicator D4];congr 1;ext c
    by_cases f:c∈O s b <;> by_cases i:c∈O s d
    ·simp[K,f,i,i.2]
    ·have w:¬ c< d:=λk=>i ⟨f.1,k⟩;simp[K,f,i,w]
    ·exfalso;exact f ⟨i.1,i.2.t j.2⟩
    ·simp[f,i]
   rw[f];have a5:IntegrableOn (λc=>max M 0/(√(c-s)*√(d-c))) (O s d) V0:=by have h:=Ho j.1 (F:=λ_=>max M 0) X;dsimp only[I0,V0] at h ⊢;rwa[Aa j.1.l] at h
   have a4:∫ c in O s d,max M 0/(√(c-s)*√(d-c))=max M 0*π:=by rw[<-Ad,<-Av j.1.l];have a6:(λc=>max M 0/(√(c-s)*√(d-c)))=(λc=>max M 0*(1/(√(c-s)*√(d-c)))):=(by ext c;ring);rw[a6,Al,Hu j.1]
   rw[<-A6 a5 (ae_of_all _ λc=>by positivity),a4]
  have a2:∫⁻ d:Z,(∫⁻ c:Z,K (c,d) ∂ e) ∂ e=ENNReal.ofReal (max M 0*π)*e univ:=by have B:(λd=>∫⁻ c:Z,K (c,d) ∂ e) =ᵐ[e] λ_=>ENNReal.ofReal (max M 0*π):=(by dsimp only[e];filter_upwards [Dz D4] with d j;exact a0 d j);rw[lintegral_congr_ae B,Dv]
  rw[a2];have Q:e univ< ∞:=(by simp[e,Real.volume_Ioo]);exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top Q
 have a3:=Ah a1;have T:∫ c:Z,(∫ d:Z,W c d ∂ e) ∂ e=∫ c in s..b,(1/√(c-s))*(∫ d in c..b,U c d/√(d-c)):=by
  rw[Av G.l,Ad];refine Ak D4 λc x=>?_
  have f:∫ d:Z,W c d ∂ e=∫ d in O c b,U c d/(√(c-s)*√(d-c)):=by
   dsimp only[e];rw[<-integral_indicator D4,<-integral_indicator D4];congr 1;ext d
   by_cases f:d∈O s b <;> by_cases i:d∈O c b
   ·simp[W,f,i,i.1]
   ·have w:¬ c< d:=λk=>i ⟨k,f.2⟩;simp[W,f,i,w]
   ·exfalso;exact f ⟨x.1.t i.1,i.2⟩
   ·simp[f,i]
  rw[f,<-Ad,<-Av x.2.l,<-Al];refine Au λd _=>by ring
 have R:∫ d:Z,(∫ c:Z,W c d ∂ e) ∂ e=∫ d in s..b,2*∫ D in (0:Z)..(π/2),U (s+(sin D)^2*(d-s)) d:=by
  rw[Av G.l,Ad];refine Ak D4 λd j=>?_
  have f:∫ c:Z,W c d ∂ e=∫ c in O s d,U c d/(√(c-s)*√(d-c)):=by
   dsimp only[e];rw[<-integral_indicator D4,<-integral_indicator D4];congr 1;ext c
   by_cases f:c∈O s b <;> by_cases i:c∈O s d
   ·simp[W,f,i,i.2]
   ·have w:¬ c< d:=λk=>i ⟨f.1,k⟩;simp[W,f,i,w]
   ·exfalso;exact f ⟨i.1,i.2.t j.2⟩
   ·simp[f,i]
  rw[f,<-Ad,<-Av j.1.l];have a8:J (λc=>U c d) (I s d):=by refine C.o (Dq.p X) λc x=>⟨⟨x.1,x.2.t j.2.l⟩,o j⟩
  exact J2 j.1 a8
 rw[<-T,<-R];exact a3
lemma Je {a b:Z} (h:a< b) {g:Z->Z} (j:J g (I a b)) (T:∀s∈Ico a b,∫ f in s..b,g f/√(f-s)=0):∀s∈I a b,g s=0:=by
 have P:∀t∈I a b,∫ c in t..b,g c=0:=by
  intro t d
  by_cases H:t=b
  ·rw[H];simp
  ·have F:t< b:=E6 d.2 H;have hU:J (λp:Z × Z=>(λ_ c=>g c) p.1 p.2) (I t b ×ˢ I t b):=j.o Df λp K=>⟨d.1.t K.2.1,K.2.2⟩;have D:=Le (U:=λ_ c=>g c) F hU;have a0:∫ f in t..b,(1/√(f-t))*(∫ c in f..b,g c/√(c-f))=0:=by
    rw[Av F.l,Ad];exact A4 λf G=>by rw[T f ⟨d.1.t G.1.l,G.2⟩,Sd]
   have a1:∫ c in t..b,2*∫ φ in (0:Z)..(π/2),g c=π*∫ c in t..b,g c:=by have m:∀c,2*(∫ φ in (0:Z)..(π/2),g c)=π*g c:=λc=>(by simp only[Sa,S7,S4];ring);simp_rw[m];rw[Al]
   rw[a0,a1] at D;exact (Fs.p D.y).resolve_left L.z
 have v:∀t∈O a b,g t=0:=by intro t d;have S:(λx=>∫ c in x..b,g c) =ᶠ[𝓝 t] λ_=>(0:Z):=(by filter_upwards [Ez d.1 d.2] with x hx;exact P x hx);have a3:Y (λx=>∫ c in x..b,g c) 0 t:=(Da t (0:Z)).e S;have R:I0 g V0 t b:=(j.u (E8 d.1.l Ha)).i d.2.l;have V:StronglyMeasurableAtFilter g (𝓝 t) V0:=(j.u o).stronglyMeasurableAtFilter Gi t d;have Q:ContinuousAt g t:=j.ct (Ez d.1 d.2);have a2:Y (λx=>∫ c in x..b,g c) (-g t) t:=Af R V Q;linarith[a3.unique a2]
 intro s M
 by_cases m:s=a
 ·rw[m];have r:T0 (λn:ℕ=>a+(b-a)/(n+2:Z)) Hb (𝓝 a):=by
   have C:T0 (λn:ℕ=>(b-a)/(n+2:Z)) Hb (𝓝 0):=Cu.div_atTop (B9.atTop_add Cu);simpa using Cu.a C
  have k:∀n:ℕ,a+(b-a)/(n+2:Z)∈O a b:=λn=>(by have q:(2:Z)<=(n+2:Z):=(by exact_mod_cast Nat.le_add_left 2 n);have W:0<(b-a)/(n+2:Z):=Gr (Sp h) (by linarith);have a4:(b-a)/(n+2:Z)<=(b-a)/2:=Bl (Sp h).l (by norm_num) q;exact ⟨by linarith,by linarith⟩);have A:T0 (λn:ℕ=>g (a+(b-a)/(n+2:Z))) Hb (𝓝 (g a)):=(j a (Li h.l)).td.o (A0 _ r (Cd λn=>o (k n)));have w:T0 (λn:ℕ=>g (a+(b-a)/(n+2:Z))) Hb (𝓝 0):=by have B:(λn:ℕ=>g (a+(b-a)/(n+2:Z)))=λ_=>0:=funext λn=>v _ (k n);rw[B];exact Cu
  exact Co A w
 ·by_cases N:s=b
  ·rw[N];have r:T0 (λn:ℕ=>b-(b-a)/(n+2:Z)) Hb (𝓝 b):=by
    have C:T0 (λn:ℕ=>(b-a)/(n+2:Z)) Hb (𝓝 0):=Cu.div_atTop (B9.atTop_add Cu);simpa using Cu.s C
   have k:∀n:ℕ,b-(b-a)/(n+2:Z)∈O a b:=λn=>(by have q:(2:Z)<=(n+2:Z):=(by exact_mod_cast Nat.le_add_left 2 n);have W:0<(b-a)/(n+2:Z):=Gr (Sp h) (by linarith);have a4:(b-a)/(n+2:Z)<=(b-a)/2:=Bl (Sp h).l (by norm_num) q;exact ⟨by linarith,by linarith⟩);have A:T0 (λn:ℕ=>g (b-(b-a)/(n+2:Z))) Hb (𝓝 (g b)):=(j b (Ri h.l)).td.o (A0 _ r (Cd λn=>o (k n)));have w:T0 (λn:ℕ=>g (b-(b-a)/(n+2:Z))) Hb (𝓝 0):=by have B:(λn:ℕ=>g (b-(b-a)/(n+2:Z)))=λ_=>0:=funext λn=>v _ (k n);rw[B];exact Cu
   exact Co A w
  ·exact v s ⟨E6 M.1 (Ne.y m),E6 M.2 N⟩
lemma Hv {a b:Z} (au:a< b) {U:Z->Z->Z} (W:J (λp:Z × Z=>U p.1 p.2) (I a b ×ˢ I a b)):J (λs=>∫ e in s..b,U s e/√(e-s)) (I a b):=by
 let F:Z->Z:=λs=>∫ e in s..b,U s e/√(e-s);obtain ⟨M,hM⟩:=((Er (a:=a) (b:=b)).prod (Er (a:=a) (b:=b))).b W;have ao:0<=max M 0:=Ev _ _;have a4:∀x y,x∈I a b->y∈I a b->|U x y|<=max M 0:=λx y hx hy=>(by have:=hM (x,y) ⟨hx,hy⟩;rw[Q3] at this;exact this.t (Fn _ _));have n:∀s∈I a b,∀c d,s<=c->c<=d->d<=b->I0 (λe=>U s e/√(e-s)) V0 c d:=by
  intro s i c d w G D
  have am:I0 (λe=>max M 0*(1/√(e-s))) V0 c d:=
   ((He (w.t G)).ms
     (by rw[G7 G,G7 (w.t G)];exact Cp w)).cm _
  have a8:J (λe=>U s e/√(e-s)) (O c d):=by
   refine (W.o (X.p Dq) λe j=>⟨i,⟨i.1.t (w.t j.1.l),j.2.l.t D⟩⟩).v ?_ λe j=>?_
   ·exact (Dq.s X).q
   ·exact (Sr (Sp (w.tt j.1))).z
  have ai:AEStronglyMeasurable (λe=>U s e/√(e-s)) (V0.restrict (uIoc c d)):=(by have as:V0.restrict (uIoc c d)=V0.restrict (O c d):=(by rw[Fz G];exact Bh Ej.y);rw[as];exact a8.ae D4);refine am.mf ai ?_
  filter_upwards [Dz Ct] with e j;rw[Fz G] at j;have al:e∈I a b:=⟨i.1.t (w.t j.1.l),j.2.t D⟩;simp only[Q3];rw[Gt,Eo (D9 _),Eo (G3 ao (by positivity))]
  calc |U s e| / √(e-s)<=max M 0/√(e-s):=by gcongr;exact a4 s e i al
    _=max M 0*(1/√(e-s)):=by ring
 have R:∀s∈I a b,∀d,s<=d->d<=b->|∫ e in s..d,U s e/√(e-s)|<=2*max M 0*√(d-s):=by
  intro s i d C D
  calc |∫ e in s..d,U s e/√(e-s)|
      <= ∫ e in s..d,|U s e/√(e-s)|:= Ab C
    _<=∫ e in s..d,max M 0*(1/√(e-s)):=by
        refine Ar C (n s i s d Ha C D).abs
          ((He C).cm _) λe j=>?_
        rw[Gt,Eo (D9 _)]
        calc |U s e| / √(e-s)<=max M 0/√(e-s):=by
              gcongr;exact a4 s e i ⟨i.1.t j.1,j.2.t D⟩
          _=max M 0*(1/√(e-s)):=by ring
    _=2*max M 0*√(d-s):=by rw[Al,Ht C];ring
 intro s i;rw[B5];intro h b4
 by_cases a3:s=b
 ·rw[a3];set N:=(h/(4*(max M 0+1)))^2;have aa:0< N:=(by positivity);refine ⟨N,aa,λg m A=>?_⟩;rw[Sg] at A ⊢;change |F g-F b|< h;have av:F b=0:=(by simp[F]);rw[av,S7];have aw:=R g m b m.2 Ha;have aq:b-g< N:=by
   have:|g-b|< N:=A;rw[H4] at this;linarith
  have a6:√(b-g)< h/(4*(max M 0+1)):=by
   calc √(b-g)<√N:=D0 (Sn m.2) aq
     _=h/(4*(max M 0+1)):=F5 (by positivity)
  calc |F g|<=2*max M 0*√(b-g):=aw
    _<=2*(max M 0+1)*√(b-g):=by nlinarith[D9 (b-g)]
    _<2*(max M 0+1)*(h/(4*(max M 0+1))):=by nlinarith
    _=h/2:=by field_simp[(by positivity:max M 0+1≠0)];ring
    _< h:=by linarith
 ·have b0:s< b:=E6 i.2 a3;set f:=min ((b-s)/2) ((h/(16*(max M 0+1)))^2);have a9:0< f:=H9 (by linarith) (by positivity);have ax:f<=(b-s)/2:=Fw _ _;have af:f<=(h/(16*(max M 0+1)))^2:=F6 _ _;have k:s+f< b:=(by linarith);let a0:Set (Z × Z):=I (max a (s-f/2)) (s+f/2) ×ˢ I (s+f) b;have ac:IsCompact a0:=Er.prod Er;have ab:J (λp:Z × Z=>U p.1 p.2/√(p.2-p.1)) a0:=by
   refine (W.u λp r=>⟨⟨(Fn _ _).t r.1.1,r.1.2.t (by linarith)⟩,⟨i.1.t (by linarith[r.2.1]),r.2.2⟩⟩).v ?_ λp r=>?_
   ·exact (Df.s D7).q
   ·exact (Sr (by linarith[r.1.2,r.2.1])).z
  have a5:=ac.uc ab;rw[Ay] at a5;obtain ⟨S,a7,ag⟩:=a5 (h/(4*(b-a))) (by positivity);refine ⟨min (f/2) S,H9 (half_pos a9) a7,λg m A=>?_⟩;rw[Sg] at A ⊢;have T:|g-s|< f/2:=Ec A (Fw _ _);have ak:|g-s|< S:=Ec A (F6 _ _);have B:g< s+f:=(by rw[H4] at T;linarith);have ah:g∈I (max a (s-f/2)) (s+f/2):=(by rw[H4] at T;exact ⟨max_le m.1 (by linarith),by linarith⟩);have aj:s∈I (max a (s-f/2)) (s+f/2):=⟨max_le i.1 (by linarith),by linarith⟩;have ap:F g=(∫ e in g..(s+f),U g e/√(e-g))+(∫ e in (s+f)..b,U g e/√(e-g)):=(A8 (n g m g (s+f) Ha B.l k.l) (n g m (s+f) b B.l k.l Ha)).y;have ar:F s=(∫ e in s..(s+f),U s e/√(e-s))+(∫ e in (s+f)..b,U s e/√(e-s)):=(A8 (n s i s (s+f) Ha (by linarith) k.l) (n s i (s+f) b (by linarith) k.l Ha)).y;have b3:|∫ e in g..(s+f),U g e/√(e-g)|<=h/4:=by
   have V:=R g m (s+f) B.l k.l;have an:s+f-g<=2*f:=(by rw[H4] at T;linarith);have a6:√(s+f-g)<=√(2*f):=D5 an;have az:√(2*f)<=2*(h/(16*(max M 0+1))):=by
    have:2*f<=(2*(h/(16*(max M 0+1))))^2:=by nlinarith
    calc √(2*f)<=√((2*(h/(16*(max M 0+1))))^2):=D5 this
      _=2*(h/(16*(max M 0+1))):=F5 (by positivity)
   calc |∫ e in g..(s+f),U g e/√(e-g)|
       <= 2*max M 0*√(s+f-g):=V
     _<=2*(max M 0+1)*√(2*f):=by nlinarith[D9 (s+f-g),D9 (2*f)]
     _<=2*(max M 0+1)*(2*(h/(16*(max M 0+1)))):=by nlinarith
     _=h/4:=by field_simp[(by positivity:max M 0+1≠0)];ring
  have b6:|∫ e in s..(s+f),U s e/√(e-s)|<=h/4:=by
   have V:=R s i (s+f) (by linarith) k.l;have a6:√(s+f-s)<=h/(16*(max M 0+1)):=by
    rw[show s+f-s=f by ring]
    calc √f<=√((h/(16*(max M 0+1)))^2):=D5 af
      _=h/(16*(max M 0+1)):=F5 (by positivity)
   calc |∫ e in s..(s+f),U s e/√(e-s)|
       <= 2*max M 0*√(s+f-s):=V
     _<=2*(max M 0+1)*(h/(16*(max M 0+1))):=by nlinarith[D9 (s+f-s)]
     _=h/8:=by field_simp[(by positivity:max M 0+1≠0)];ring
     _<=h/4:=by linarith
  have b5:|(∫ e in (s+f)..b,U g e/√(e-g))-(∫ e in (s+f)..b,U s e/√(e-s))|<=h/4:=by
   rw[<-B3 (n g m (s+f) b B.l k.l Ha) (n s i (s+f) b (by linarith) k.l Ha)]
   calc |∫ e in (s+f)..b,(U g e/√(e-g)-U s e/√(e-s))|
       <= ∫ e in (s+f)..b,|U g e/√(e-g)-U s e/√(e-s)|:= Ab k.l
     _<=∫ _ in (s+f)..b,(h/(4*(b-a))):=by
         refine Ar k.l
           ((n g m (s+f) b B.l k.l Ha).s
             (n s i (s+f) b (by linarith) k.l Ha)).abs
           Bq λe j=>?_
         have ad:dist (g,e) (s,e)< S:=(by rw[Ey,Sg,dist_self,max_eq_left (G8 _)];exact ak);have:=ag (g,e) ⟨ah,j⟩ (s,e) ⟨aj,j⟩ ad;rw[Sg] at this;exact this.l
     _=(b-(s+f))*(h/(4*(b-a))):=by simp only[Sa,S4]
     _<=(b-a)*(h/(4*(b-a))):=by gcongr;linarith[i.1]
     _=h/4:=by field_simp[(Sp au).z]
  have ay:|F g-F s|<=|∫ e in g..(s+f),U g e/√(e-g)|+|∫ e in s..(s+f),U s e/√(e-s)|+|(∫ e in (s+f)..b,U g e/√(e-g))-(∫ e in (s+f)..b,U s e/√(e-s))|:=by
   rw[ap,ar];set K:=∫ e in g..(s+f),U g e/√(e-g);set H:=∫ e in s..(s+f),U s e/√(e-s);set Q:=∫ e in (s+f)..b,U g e/√(e-g);set P:=∫ e in (s+f)..b,U s e/√(e-s)
   calc |K+Q-(H+P)|=|(K-H)+(Q-P)|:=by ring_nf
     _<=|K-H|+|Q-P|:=Gb _ _
     _<=|K|+|H|+|Q-P|:=by linarith[H1 K H]
  linarith
lemma Hm {a b:Z} (a4:a< b) {V q:Z->Z->Z} (n:J (λp:Z × Z=>V p.1 p.2) (I a b ×ˢ I a b)) (H:J (λp:Z × Z=>q p.1 p.2) (I a b ×ˢ I a b)) (B:∀s∈O a b,∀c∈I a b,Y (λx=>V x c) (q s c) s):∀s∈O a b,Y (λx=>∫ c in x..b,V x c) (-V s s+∫ c in s..b,q s c) s:=by
 intro s g;obtain ⟨k,K⟩:=((Er (a:=a) (b:=b)).prod (Er (a:=a) (b:=b))).b H;have a7:0<=max k 0:=Ev _ _;have S:Y (λx=>∫ c in s..b,V x c) (∫ c in s..b,q s c) s:=by
  have h:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=V0) (F:=V) (F':=q) (x₀:=s) (a:=s) (b:=b) (s:=O a b) (bound:=λ_=>max k 0) (F8 g.1 g.2)
   (by
     filter_upwards [F8 g.1 g.2] with x j
     exact (n.o (X.p Dq) λc d=>by
       rw[Fz g.2.l] at d;exact ⟨o j,⟨g.1.l.t d.1.l,d.2⟩⟩
       ).ae Ct)
   ((n.o (X.p Dq) λc d=>⟨o g,⟨g.1.l.t d.1,d.2⟩⟩).i g.2.l)
   ((H.o (X.p Dq) λc d=>by
     rw[Fz g.2.l] at d;exact ⟨o g,⟨g.1.l.t d.1.l,d.2⟩⟩
     ).ae Ct)
   (ae_of_all _ λc d x j=>by
     rw[Fz g.2.l] at d
     exact (K (x,c) ⟨o j,⟨g.1.l.t d.1.l,d.2⟩⟩).t (Fn _ _))
   Bq
   (ae_of_all _ λc d x j=>by
     rw[Fz g.2.l] at d
     exact B x j c ⟨g.1.l.t d.1.l,d.2⟩)
  exact h.2
 have T:Y (λx=>∫ c in x..s,V s c) (-V s s) s:=by
  have A:J (λc=>V s c) (I a b):=n.o (X.p Dq) λc d=>⟨o g,d⟩
  exact Af
   (by simp)
   ((A.u o).stronglyMeasurableAtFilter Gi s g)
   (A.ct (Ez g.1 g.2))
 have a1:Y (λx=>∫ c in x..s,(V x c-V s c)) 0 s:=by
  dsimp only[Y];rw[B7];have a2:slope (λx=>∫ c in x..s,(V x c-V s c)) s=λx=>(∫ c in x..s,(V x c-V s c))/(x-s):=(by ext x;rw[Sh];simp);rw[a2];have U:T0 (λx=>max k 0*|x-s|) (𝓝[≠] s) (𝓝 0):=by have h1:T0 (λx=>max k 0*|x-s|) (𝓝 s) (𝓝 (max k 0*|s-s|)):=(Dc.m (Ef.s Dc).abs).ct.td;simpa using h1.mono_left Cs
  refine squeeze_zero_norm' ?_ U;filter_upwards [Cs (F8 g.1 g.2),Cr] with x j a5;rw[Q3,Gt];have a3:∀c∈uIcc x s,|V x c-V s c|<=max k 0*|x-s|:=by intro c d;have D:c∈I a b:=(by have v:uIcc x s ⊆ I a b:=Ds (o j) (o g);exact v d);have a0:‖V x c-V s c‖<=max k 0*‖x-s‖:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=λy=>V y c) (f':=λy=>q y c) (λy w=>(B y w c D).hasDerivWithinAt) (λy w=>(K (y,c) ⟨o w,D⟩).t (Fn _ _)) (convex_Ioo a b) g j;simpa only[Q3] using a0
  have a6:I0 (λc=>V x c-V s c) V0 x s:=by have v:uIcc x s ⊆ I a b:=Ds (o j) (o g);have hc:J (λc=>V x c-V s c) (uIcc x s):=(n.o (X.p Dq) λc d=>⟨o j,v d⟩).s (n.o (X.p Dq) λc d=>⟨o g,v d⟩);exact hc.ii
  have N:|∫ c in x..s,(V x c-V s c)|<=(max k 0*|x-s|)*|s-x|:=by simpa only[Q3] using A5 (f:=λc=>V x c-V s c) (C:=max k 0*|x-s|) λc d=>a3 c (Ioc_subset_Icc_self d)
  have R:0< |x-s|:=abs_pos.r (Ft.r a5);rw[Fd R];simpa [abs_sub_comm s x,mul_assoc] using N
 have M:Y (λx=>(∫ c in x..s,V s c)+(∫ c in x..s,(V x c-V s c))+(∫ c in s..b,V x c)) (-V s s+0+∫ c in s..b,q s c) s:=(T.fa a1).fa S;rw[S6] at M;refine M.e ?_
 filter_upwards [F8 g.1 g.2] with x j;have G:uIcc x s ⊆ I a b:=Ds (o j) (o g);have W:uIcc s b ⊆ I a b:=Ds (o g) (Ri a4.l);have z:I0 (λc=>V x c) V0 x s:=(n.o (X.p Dq) λc d=>⟨o j,G d⟩).ii;have Q:I0 (λc=>V s c) V0 x s:=(n.o (X.p Dq) λc d=>⟨o g,G d⟩).ii;have P:I0 (λc=>V x c) V0 s b:=(n.o (X.p Dq) λc d=>⟨o j,W d⟩).ii;rw[B3 z Q,<-A8 z P];ring
lemma L3 {a b:Z} (Q:a< b) {U S:Z->Z->Z} {R Rtilde:Z->Z} (hU:J (λp:Z × Z=>U p.1 p.2) (I a b ×ˢ I a b)) (b0:J (λp:Z × Z=>S p.1 p.2) (I a b ×ˢ I a b)) (an:∀s∈O a b,∀j∈I a b,Y (λx=>2*∫ w in (0:Z)..(π/2),U (x+(sin w)^2*(j-x)) j) (S s j) s) (a6:J R (I a b)) (aa:∀s∈O a b,Y (λx=>∫ d in x..b,R d/√(d-x)) (Rtilde s) s):(∀s∈Ico a b,∫ j in s..b,U s j/√(j-s)=R s) ↔ (∀s∈O a b,-(π*U s s)+∫ j in s..b,S s j=Rtilde s):=by
 let V:Z->Z->Z:=λs j=>2*∫ w in (0:Z)..(π/2),U (s+(sin w)^2*(j-s)) j;have ar:∀s,V s s=π*U s s:=λs=>(by simp only[V,Sf,Sd,S6,Sa,S4];ring);have a1:J (λp:Z × Z=>V p.1 p.2) (I a b ×ˢ I a b):=by
  refine X.m ?_
  rw[Bt];intro p hp A b5;have as:IsCompact ((I a b ×ˢ I a b) ×ˢ U2):=(Er.prod Er).prod Er;have ag:J (λq:(Z × Z) × Z=>U (q.1.1+(sin q.2)^2*(q.1.2-q.1.1)) q.1.2) ((I a b ×ˢ I a b) ×ˢ U2):=by
   have av:K0 (λq:(Z × Z) × Z=>(q.1.1+(sin q.2)^2*(q.1.2-q.1.1),q.1.2)):=(by fun_prop);refine hU.o av.c λq N=>?_
   have be:0<=(sin q.2)^2/\(sin q.2)^2<=1:=⟨Gj _,by nlinarith[C6 q.2,Gj (cos q.2)]⟩;exact ⟨⟨by nlinarith[N.1.1.1,N.1.2.1],by nlinarith[N.1.1.2,N.1.2.2]⟩,N.1.2⟩
  have a5:=as.uc ag;rw[Ay] at a5;obtain ⟨δ,b6,am⟩:=a5 (A/π) (by positivity);refine ⟨δ,b6,λp' a7 b1=>?_⟩;rw[Sg];have a3:∀q∈I a b ×ˢ I a b,I0 (λw=>U (q.1+(sin w)^2*(q.2-q.1)) q.2) V0 0 (π/2):=λq N=>(ag.o (X.p Dq) λw a4=>⟨N,a4⟩).i (by positivity);rw[<-B3 (a3 p' a7) (a3 p hp)]
  calc |∫ w in (0:Z)..(π/2),(U (p'.1+(sin w)^2*(p'.2-p'.1)) p'.2 -
          U (p.1+(sin w)^2*(p.2-p.1)) p.2)|
      <= ∫ w in (0:Z)..(π/2),|U (p'.1+(sin w)^2*(p'.2-p'.1)) p'.2 -
          U (p.1+(sin w)^2*(p.2-p.1)) p.2|:=Ab (by positivity)
    _<=∫ _ in (0:Z)..(π/2),(A/π):=by
        refine Ar (by positivity) ((a3 p' a7).s (a3 p hp)).abs Bq λw a4=>?_
        have hd:dist (p',w) (p,w)< δ:=(by rw[Ey,dist_self,max_eq_left Fq];exact b1);have:=am (p',w) ⟨a7,a4⟩ (p,w) ⟨hp,a4⟩ hd;rw[Sg] at this;exact this.l
    _=(π/2)*(A/π):=by rw[Sa,S4,S7]
    _=A/2:=by field_simp[L.z]
    _< A:=by linarith
 let B:Z->Z:=λs=>∫ j in s..b,V s j;let D:Z->Z:=λs=>∫ d in s..b,R d/√(d-s);have a9:∀s∈O a b,Y B (-(π*U s s)+∫ j in s..b,S s j) s:=λs k=>(by rw[<-ar s];exact Hm Q a1 b0 an s k);have aq:J B (I a b):=by
  obtain ⟨M,hM⟩:=((Er (a:=a) (b:=b)).prod (Er (a:=a) (b:=b))).b a1;have af:0<=max M 0:=Ev _ _;have a5:=Ay.p (((Er (a:=a) (b:=b)).prod (Er (a:=a) (b:=b))).uc a1);intro s k;rw[B5];intro A b5;obtain ⟨ad,au,ap⟩:=a5 (A/(2*(b-a))) (by positivity);set a2:=A/(2*(max M 0+1));refine ⟨min ad a2,H9 au (by positivity),λd n hd=>?_⟩;rw[Sg] at hd ⊢;have P:∀ {x y z:Z},x∈I a b->y∈I a b->z∈I a b->I0 (V x) V0 y z:=λF hy hz=>(a1.o (X.p Dq) λj H=>⟨F,Ds hy hz H⟩).ii;have T:b∈I a b:=Ri Q.l;have aw:B d-B s=(∫ j in d..s,V d j)+∫ j in s..b,(V d j-V s j):=(by dsimp only[B];rw[<-A8 (P n n k) (P n k T),B3 (P n k T) (P k k T)];ring);have bd:|∫ j in d..s,V d j|< A/2:=by
   have aj:=A5 (f:=λj=>V d j) (a:=d) (b:=s) (C:=max M 0) λj H=>(hM (d,j) ⟨n,Ds n k (Ioc_subset_Icc_self H)⟩).t (Fn _ _);rw[Q3,Fb] at aj;have b9:|d-s|< a2:=Ec hd (F6 _ _)
   calc |∫ j in d..s,V d j|<=max M 0*|d-s|:=aj
     _<=(max M 0+1)*|d-s|:=by nlinarith[G8 (d-s)]
     _<(max M 0+1)*a2:=by nlinarith
     _=A/2:=by dsimp only[a2];field_simp[(by positivity:max M 0+1≠0)]
  have bc:|∫ j in s..b,(V d j-V s j)|<=A/2:=by
   calc |∫ j in s..b,(V d j-V s j)|
       <= ∫ j in s..b,|V d j-V s j|:=Ab k.2
     _<=∫ _ in s..b,(A/(2*(b-a))):=by
         refine Ar k.2 ((P n k T).s (P k k T)).abs Bq λj H=>?_
         have b7:dist (d,j) (s,j)< ad:=(by rw[Ey,Sg,dist_self,max_eq_left (G8 _)];exact Ec hd (Fw _ _));have:=ap (d,j) ⟨n,⟨k.1.t H.1,H.2⟩⟩ (s,j) ⟨k,⟨k.1.t H.1,H.2⟩⟩ b7;rw[Sg] at this;exact this.l
     _=(b-s)*(A/(2*(b-a))):=by rw[Sa,S4]
     _<=(b-a)*(A/(2*(b-a))):=by gcongr;exact k.1
     _=A/2:=by field_simp[(Sp Q).z]
  rw[aw];linarith[Gb (∫ j in d..s,V d j) (∫ j in s..b,(V d j-V s j))]
 have ak:J D (I a b):=Hv Q (U:=λ_ j=>R j) (a6.o Df λp hp=>hp.2);have al:(∀s∈I a b,B s=D s) ↔ (∀s∈O a b,-(π*U s s)+∫ j in s..b,S s j=Rtilde s):=by
  constructor
  ·intro a0 s k;have b8:B =ᶠ[𝓝 s] D:=by
    filter_upwards [Ez k.1 k.2] with x F;exact a0 x F
   exact (a9 s k).unique ((aa s k).e b8)
  ·intro b2 s k
   by_cases W:s=b
   ·rw[W];simp[B,D]
   ·have ah:s< b:=E6 k.2 W
    obtain ⟨c,hc,ai⟩:=Ba (λx=>B x-D x) (λ_=>0) ah ((aq.s ak).u (Cp k.1))
     (λx F=>by
       have h:=(a9 x ⟨k.1.tt F.1,F.2⟩).s (aa x ⟨k.1.tt F.1,F.2⟩)
       rwa[b2 x ⟨k.1.tt F.1,F.2⟩,Sf] at h)
    have b3:B b=0:=(by simp[B]);have b4:D b=0:=(by simp[D]);rw[b3,b4,Sf,Gn] at ai;have ba:-(B s-D s)=0:=(by have:=(G4 (Sp ah).z).p ai.y;linarith);linarith
 let G:Z->Z:=λs=>∫ j in s..b,U s j/√(j-s);have ac:J G (I a b):=Hv Q hU;have a8:∀s∈Ico a b,∫ d in s..b,G d/√(d-s)=B s:=λs k=>by have h1:=Le k.2 (hU.u (Set.prod_mono (Cp k.1) (Cp k.1)));have ao:∫ d in s..b,G d/√(d-s)=∫ d in s..b,(1/√(d-s))*(∫ j in d..b,U d j/√(j-d)):=Au λd _=>(by dsimp only[G];ring);rw[ao,h1]
 rw[<-al];constructor
 ·intro a0 s k
  by_cases W:s=b
  ·rw[W];simp[B,D]
  ·have ay:s∈Ico a b:=⟨k.1,E6 k.2 W⟩;rw[<-a8 s ay];dsimp only[D];rw[Av k.2,Av k.2,Ad,Ad];refine Ak D4 λd n=>?_
   dsimp only[G];rw[a0 d ⟨k.1.t n.1.l,n.2⟩]
 ·intro a0 s k;have az:∀t∈Ico a b,∫ d in t..b,(G d-R d)/√(d-t)=0:=λt K=>by
   have ab:∀ {g:Z->Z},J g (I a b)->I0 (λd=>g d/√(d-t)) V0 t b:=λ{g} hg=>by
    obtain ⟨M,hM⟩:=(Er (a:=a) (b:=b)).b hg;have af:0<=max M 0:=Ev _ _;refine ((He K.2.l).cm (max M 0)).mf ?_ ?_
    ·rw[show V0.restrict (uIoc t b)=V0.restrict (O t b) by rw[Fz K.2.l];exact Bh Ej.y];exact ((hg.u λd n=>⟨K.1.t n.1.l,n.2.l⟩).v ((Dq.s X).q) λd n=>(Sr (Sp n.1)).z).ae D4
    ·filter_upwards [Dz Ct] with d n;rw[Fz K.2.l] at n;have bb:|g d|<=max M 0:=(by have:=hM d ⟨K.1.t n.1.l,n.2⟩;rw[Q3] at this;exact this.t (Fn _ _));simp only[Q3];rw[Gt,Eo (D9 _),Eo (G3 af (by positivity))]
     calc |g d| / √(d-t)<=max M 0/√(d-t):=by gcongr
       _=max M 0*(1/√(d-t)):=by ring
   rw[show (λd=>(G d-R d)/√(d-t))=(λd=>G d/√(d-t)-R d/√(d-t)) by ext d;ring,
     B3 (ab ac) (ab a6),a8 t K]
   exact sub_eq_zero.r (a0 t ⟨K.1,K.2.l⟩)
  have ax:=Je Q (ac.s a6) az s ⟨k.1,k.2.l⟩;exact sub_eq_zero.p ax
def Nb (G:Z->Z) (y:Z):Z:= ∫ a in (0:Z)..(π/2),G (y*cos a)
def Nc (F':Z->Z) (x:Z):Z:= (2/π)*x*∫ a in (0:Z)..(π/2),F' (x*sin a)
lemma Iu {G:Z->Z} {y:Z} (w:0< y) (D:J G (I 0 y)):Nb G y=∫ x in (0:Z)..y,G x/√(y^2-x^2):=by
 have W:I0 (λx=>G x/√(y^2-x^2)) V0 0 y:=by
  obtain ⟨M,hM⟩:=(Er (a:=(0:Z)) (b:=y)).b D;have ab:=(Hc w.l).cm (max M 0/√y);have a7:AEStronglyMeasurable (λx=>G x/√(y^2-x^2)) (V0.restrict (uIoc 0 y)):=by have an:J (λx=>G x/√(y^2-x^2)) (O 0 y):=(D.u o).v ((X.s (Dq.k 2)).q) λx r=>(Sr (by nlinarith[r.1,r.2])).z;have al:V0.restrict (uIoc 0 y)=V0.restrict (O 0 y):=(by rw[Fz w.l];exact Bh Ej.y);rw[al];exact an.ae D4
  refine ab.mf a7 ?_
  filter_upwards [Dz Ct] with x r;rw[Fz w.l] at r
  by_cases U:x=y
  ·rw[U];simp[Real.sqrt_zero]
  ·have aj:x< y:=E6 r.2 U;have ad:y^2-x^2=(y+x)*(y-x):=(by ring);have ar:|G x|<=max M 0:=(by have:=hM x ⟨r.1.l,r.2⟩;rw[Q3] at this;exact this.t (Fn _ _));have aa:0<=max M 0:=Ev _ _;rw[ad,Et (by linarith[r.1])];simp only[Q3];rw[Gt,Eo (G3 (D9 _) (D9 _)),Eo (G3 (Ge aa (D9 _)) (by positivity))];have as:√y<=√(y+x):=D5 (by linarith[r.1]);have ao:0<√y:=Sr w;have ap:0<√(y-x):=Sr (Sp aj)
   calc |G x| / (√(y+x)*√(y-x))
       <= max M 0/(√y*√(y-x)):=by gcongr
     _=max M 0/√y*(1/√(y-x)):=by ring
 have ag:∀p,0< p->p<π/2->∫ x in (0:Z)..(y*cos p),G x/√(y^2-x^2)=∫ c in p..(π/2),G (y*cos c):=by
  intro p V Q;let d:Z->Z:=λc=>y*cos c;let B:Z->Z:=λc=>-y*sin c;have a6:∀c:Z,Y d (B c) c:=λc=>(by simpa [d,B] using (Cl c).cm y);have a2:∀c∈I p (π/2),d c∈Ico 0 y:=λc j=>(by have a8:0<=cos c:=Bd ⟨by linarith[j.1,L],j.2⟩;have C:0< sin c:=B6 (V.tl j.1) (by linarith[j.2,L]);have aq:cos c<1:=(by nlinarith[C6 c,Ei C]);exact ⟨G3 w.l a8,by nlinarith⟩);have a0:J (λx=>G x/√(y^2-x^2)) (d '' uIcc p (π/2)):=by
   refine ContinuousOn.u ?_ (λx r=>by
     obtain ⟨c,j,rfl⟩:=r;rw[G7 Q.l] at j;exact a2 c j)
   refine (D.u Cq).v ((X.s (Dq.k 2)).q) λx r=>(Sr (by nlinarith[r.1,r.2])).z
  have S:=Ae (f:=d) (f':=B) (g:=λx=>G x/√(y^2-x^2)) (a:=p) (b:=π/2) (λc _=>a6 c) (by fun_prop) a0;have a1:d (π/2)=0:=(by simp[d]);have af:∫ x in (d p)..(0:Z),G x/√(y^2-x^2)=-(∫ x in (0:Z)..(d p),G x/√(y^2-x^2)):=Ax _ _;rw[a1,af] at S;have N:∫ c in p..(π/2),(G (d c)/√(y^2-(d c)^2))*B c=-(∫ c in p..(π/2),G (y*cos c)):=by
   rw[<-B4];refine Au λc j=>?_
   rw[G7 Q.l] at j;have C:0< sin c:=B6 (V.tl j.1) (by linarith[j.2,L]);have R:√(y^2-(d c)^2)=y*sin c:=(by have ai:y^2-(d c)^2=(y*sin c)^2:=(by dsimp only[d];have:=C6 c;nlinarith);rw[ai,F5 (G3 w.l C.l)]);dsimp only[d,B] at R ⊢;rw[R];field_simp[w.z,C.z]
  have a9:∫ c in p..(π/2),(G (d c)/√(y^2-(d c)^2))*B c=-(∫ x in (0:Z)..(y*cos p),G x/√(y^2-x^2)):=(by simpa [S1,d] using S);linarith[a9,N]
 let e:ℕ->Z:=λn=>π/(2*(n+2:Z));have F:∀n,0< e n:=λn=>(by dsimp only[e];positivity);have H:∀n,e n<π/2:=λn=>(by dsimp only[e];have W:(1:Z)<(n+2:Z):=(by exact_mod_cast Db (Ex n));exact Bx L (by norm_num) (by linarith));have P:T0 e Hb (𝓝 0):=Cu.div_atTop ((B9.atTop_add Cu).const_mul_atTop (by norm_num));have a4:J (λz=>∫ x in (0:Z)..z,G x/√(y^2-x^2)) (I 0 y):=(by have h:=A7 W Ek;rwa[G7 w.l] at h);have K:I0 (λc=>G (y*cos c)) V0 0 (π/2):=by refine (D.o (X.m C1) λc j=>?_).i (by positivity);exact ⟨G3 w.l (Bd ⟨by linarith[j.1,L],j.2⟩),Bz w.l (Dw c)⟩
 have a3:J (λz=>∫ c in (0:Z)..z,G (y*cos c)) U2:=(by have h:=A7 K Ek;rwa[G7 (by positivity:(0:Z)<=π/2)] at h);have T:T0 (λn=>∫ x in (0:Z)..(y*cos (e n)),G x/√(y^2-x^2)) Hb (𝓝 (∫ x in (0:Z)..y,G x/√(y^2-x^2))):=by have ac:T0 (λn=>y*cos (e n)) Hb (𝓝 y):=(by have h:=(((Dc (y:=y)).m Cn).td 0).o P;simpa [S1] using h);have A:∀n,y*cos (e n)∈I 0 y:=λn=>⟨G3 w.l (Bd ⟨by linarith[F n,L],(H n).l⟩),Bz w.l (Dw (e n))⟩;have h:=(a4 y (Ri w.l)).td.o (A0 _ ac (Cd A));simpa [S1] using h
 have ah:T0 (λn=>∫ c in e n..(π/2),G (y*cos c)) Hb (𝓝 (Nb G y)):=by
  have A:∀n,e n∈U2:=λn=>⟨(F n).l,(H n).l⟩;have h0:T0 (λn=>∫ c in (0:Z)..e n,G (y*cos c)) Hb (𝓝 0):=(by have h:=(a3 0 (Li (by positivity))).td.o (A0 _ P (Cd A));simpa [S1] using h);have N:∀n,∫ c in e n..(π/2),G (y*cos c)=Nb G y-∫ c in (0:Z)..e n,G (y*cos c):=λn=>by
   have am:=K.ms (by
     rw[G7 (A n).1,G7 (by positivity:(0:Z)<=π/2)]
     exact Cg (A n).2)
   have ak:=K.ms (by
     rw[G7 (A n).2,G7 (by positivity:(0:Z)<=π/2)]
     exact Cp (A n).1)
   dsimp only[Nb];linarith[A8 am ak]
  simp_rw[N];simpa using Cu.s h0
 have a5:(λn=>∫ x in (0:Z)..(y*cos (e n)),G x/√(y^2-x^2))=(λn=>∫ c in e n..(π/2),G (y*cos c)):=funext λn=>ag (e n) (F n) (H n);rw[a5] at T;exact (Co T ah).y
lemma Iv {F':Z->Z} {x:Z} (i:0< x) (g:J F' (I 0 x)):Nc F' x=(2/π)*x*∫ t in (0:Z)..x,F' t/√(x^2-t^2):=by
 have d:=Iu i g;have e:∫ c in (0:Z)..(π/2),F' (x*sin c)=∫ c in (0:Z)..(π/2),F' (x*cos c):=by have h:=intervalIntegral.integral_comp_sub_left (f:=λc=>F' (x*sin c)) (a:=(0:Z)) (b:=π/2) (π/2);simp only[S7,Sf,Real.sin_pi_div_two_sub] at h;exact h.y
 dsimp only[Nc,Nb] at d ⊢;rw[e,d]
lemma J3 {t y:Z} (U:0<=t) (w:t< y):∫ x in t..y,x/(√(y^2-x^2)*√(x^2-t^2))=π/2:=by
 have a2:t^2< y^2:=(by nlinarith);let e:Z->Z:=λc=>√(t^2+(sin c)^2*(y^2-t^2));let g:Z->Z:=λx=>x/(√(y^2-x^2)*√(x^2-t^2));have a3:J g (O t y):=Dq.v (((X.s (Dq.k 2)).q).m (((Dq.k 2).s X).q)) λx r=>(Gv (Sr (by nlinarith[r.1,r.2])) (Sr (by nlinarith[r.1,r.2]))).z;have R:I0 g V0 t y:=by
  refine (Ho w (F:=λ_=>(1:Z)) X).mf ?_ ?_
  ·rw[show V0.restrict (uIoc t y)=V0.restrict (O t y) by rw[Fz w.l];exact Bh Ej.y];exact a3.ae D4
  ·filter_upwards [Dz Ct] with x r;rw[Fz w.l] at r
   by_cases a6:x=y
   ·rw[a6];simp[g,Real.sqrt_zero]
   ·have T:=E6 r.2 a6;have a1:=U.tt r.1;have au:=a1.t T;simp only[Q3];rw[Eo (Ge a1.l (by positivity)),Eo (by positivity),show y^2-x^2=(y+x)*(y-x) by ring,show x^2-t^2=(x+t)*(x-t) by ring,Et (by linarith),Et (by linarith)];have K:x<=√(y+x)*√(x+t):=by
     have aj:x^2<=(√(y+x)*√(x+t))^2:=(by rw[mul_pow,Ew (by linarith),Ew (by linarith)];nlinarith);nlinarith[G3 (D9 (y+x)) (D9 (x+t))]
    have ad:0<√(x-t)*√(y-x):=Gv (Sr (Sp r.1)) (Sr (Sp T));have a9:0<√(y+x)*√(y-x)*(√(x+t)*√(x-t)):=Gv (Gv (Sr (by linarith)) (Sr (Sp T))) (Gv (Sr (by linarith)) (Sr (Sp r.1)));rw[Dy a9 ad];nlinarith
 have S:∀p,0< p->p<π/4->∫ x in e p..e (π/2-p),g x=π/2-2*p:=λp A ax=>by
  have C:p<=π/2-p:=(by linarith);have G:∀c∈I p (π/2-p),0< t^2+(sin c)^2*(y^2-t^2):=λc j=>(by nlinarith[Gj t,Ei (B6 (A.tl j.1) (by linarith[j.2,L]))]);let D:Z->Z:=λc=>sin c*cos c*(y^2-t^2)/e c;have a7:∀c∈I p (π/2-p),Y e (D c) c:=λc j=>by have K:Y (λx=>(sin x)^2) (2*sin c*cos c) c:=(by simpa [S5] using (Ci c).pw 2);have ac:Y (λx=>t^2+(sin x)^2*(y^2-t^2)) (2*sin c*cos c*(y^2-t^2)) c:=(by simpa using (K.mc (y^2-t^2)).ca (t^2));exact (ac.q (G c j).z).d (by dsimp only[D,e];ring)
  have aa:∀c∈I p (π/2-p),e c∈O t y:=λc j=>(by have N:=B6 (A.tl j.1) (by linarith[j.2,A,L]);have M:=Bs (x:=c) ⟨by linarith[j.1,A,L],by linarith[j.2,A]⟩;have ab:=Ew (G c j).l;have K:t^2<(e c)^2:=(by nlinarith[Ei N]);have h2:(e c)^2< y^2:=(by nlinarith[C6 c,Ei M]);exact ⟨by nlinarith[D9 (t^2+(sin c)^2*(y^2-t^2))],by nlinarith[D9 (t^2+(sin c)^2*(y^2-t^2))]⟩);have as:J D (I p (π/2-p)):=ContinuousOn.v (by fun_prop) (by fun_prop) λc j=>(Sr (G c j)).z
  have ai:=Ae (f:=e) (f':=D) (g:=g) (a:=p) (b:=π/2-p)
   (λc j=>a7 c (by rwa[G7 C] at j)) (by rwa[G7 C])
   (a3.u λx r=>by obtain ⟨c,j,rfl⟩:=r;rw[G7 C] at j;exact aa c j)
  rw[<-ai];have ah:∀c∈uIcc p (π/2-p),(g ∘ e) c*D c=1:=λc j=>(by rw[G7 C] at j;have N:=B6 (A.tl j.1) (by linarith[j.2,A,L]);have M:=Bs (x:=c) ⟨by linarith[j.1,A,L],by linarith[j.2,A]⟩;have ab:=Ew (G c j).l;have ag:√(y^2-(e c)^2)*√((e c)^2-t^2)=sin c*cos c*(y^2-t^2):=(by rw[show y^2-(e c)^2=(cos c)^2*(y^2-t^2) by nlinarith[C6 c],show (e c)^2-t^2=(sin c)^2*(y^2-t^2) by linarith,Et (Gj _),Et (Gj _),F5 M.l,F5 N.l];linear_combination (sin c*cos c)*Real.mul_self_sqrt (Sn a2.l));simp only[S2,g,D,ag];dsimp only[e];field_simp[N.z,M.z,(Sp a2).z,(Sr (G c j)).z]);rw[Au ah,Sa,S4,Go];ring
 let i:ℕ->Z:=λn=>π/(4*(n+2:Z));have B:∀n,0< i n:=λn=>(by dsimp only[i];positivity);have H:∀n,i n<π/4:=λn=>(by dsimp only[i];have K:(1:Z)<(n+2:Z):=(by exact_mod_cast Db (Ex n));exact Bx L (by norm_num) (by linarith));have Q:T0 i Hb (𝓝 0):=Cu.div_atTop ((B9.atTop_add Cu).const_mul_atTop (by norm_num));have W:K0 e:=(by unfold e;fun_prop);have a4:J (λx=>∫ u in t..x,g u) (I t y):=(by have h:=A7 R Ek;rwa[G7 w.l] at h);have a0:∀c∈U2,e c∈I t y:=λc _=>(by have K:0<=(sin c)^2:=Gj _;have h2:(sin c)^2<=1:=(by nlinarith[C6 c,Gj (cos c)]);have ak:0<=t^2+(sin c)^2*(y^2-t^2):=(by nlinarith[Gj t]);have aj:(e c)^2=t^2+(sin c)^2*(y^2-t^2):=Ew ak;exact ⟨by nlinarith[D9 (t^2+(sin c)^2*(y^2-t^2))],by nlinarith[D9 (t^2+(sin c)^2*(y^2-t^2))]⟩);have P:∀n,e (i n)∈I t y:=λn=>a0 _ ⟨(B n).l,by linarith[H n,L]⟩;have a5:∀n,e (π/2-i n)∈I t y:=λn=>a0 _ ⟨by linarith[H n,L],by linarith[B n]⟩;have al:T0 (λn=>e (i n)) Hb (𝓝 t):=(by have h:=(W.td 0).o Q;simpa [e,S1,Real.sqrt_sq U] using h);have ar:T0 (λn=>e (π/2-i n)) Hb (𝓝 y):=by have S:T0 (λn=>π/2-i n) Hb (𝓝 (π/2)):=(by simpa using Cu.s Q);have h:=(W.td (π/2)).o S;simpa [e,S1,Real.sqrt_sq (U.trans w.le)] using h
 have ap:T0 (λn=>∫ u in t..e (i n),g u) Hb (𝓝 0):=(by have h:=(a4 t (Li w.l)).td.o (A0 _ al (Cd P));simpa [S1] using h);have ao:T0 (λn=>∫ u in t..e (π/2-i n),g u) Hb (𝓝 (∫ u in t..y,g u)):=(by have h:=(a4 y (Ri w.l)).td.o (A0 _ ar (Cd a5));simpa [S1] using h);have V:T0 (λn=>∫ x in e (i n)..e (π/2-i n),g x) Hb (𝓝 (∫ u in t..y,g u)):=by have an:∀n,∫ x in e (i n)..e (π/2-i n),g x=(∫ u in t..e (π/2-i n),g u)-(∫ u in t..e (i n),g u):=λn=>(by have aq:=R.ms (by rw[G7 (P n).1,G7 w.l];exact Cg (P n).2);have C:e (i n)<=e (π/2-i n):=(by have ay:sin (i n)<=sin (π/2-i n):=Ag (by linarith[B n,L]) (by linarith[B n]) (by linarith[H n]);have aw:0<=sin (i n):=An (B n).l (by linarith[H n,L]);have av:(sin (i n))^2<=(sin (π/2-i n))^2:=(by nlinarith);exact D5 (by nlinarith));have am:=R.ms (by rw[G7 C,G7 w.l];exact E8 (P n).1 (a5 n).2);linarith[A8 aq am]);simp_rw[an];simpa using ao.s ap
 have a8:T0 (λn=>π/2-2*i n) Hb (𝓝 (π/2)):=(by simpa using Cu.s (Q.cm 2));have af:(λn=>∫ x in e (i n)..e (π/2-i n),g x)=(λn=>π/2-2*i n):=funext λn=>S (i n) (B n) (H n);rw[af] at V;exact Co V a8
lemma L4 {y:Z} (D:0< y) {h:Z->Z} (G:J h (I 0 y)):∫ x in (0:Z)..y,(x/√(y^2-x^2))*(∫ t in (0:Z)..x,h t/√(x^2-t^2))=(π/2)*∫ t in (0:Z)..y,h t:=by
 let c:Measure Z:=V0.restrict (O 0 y);have:SigmaFinite c:=inferInstance
 let W:Z->Z->Z:=λx t=>if t< x then h t*(x/(√(y^2-x^2)*√(x^2-t^2))) else 0
 obtain ⟨M,hM⟩:=(Er (a:=(0:Z)) (b:=y)).b G;have w:0<=max M 0:=Ev _ _;have R:AEStronglyMeasurable (Dd W) (c.prod c):=by
  let r:Set (Z × Z):={p:Z × Z | p.1∈O 0 y/\p.2∈O 0 y/\p.2< p.1};have S:IsOpen r:=(Gi.preimage Ea).inter ((Gi.preimage E5).inter (isOpen_lt E5 Ea));have a5:J (λp:Z × Z=>h p.2*(p.1/(√(y^2-p.1^2)*√(p.1^2-p.2^2)))) r:=by
   refine (G.o Df λp n=>o n.2.1).m ?_
   refine D7.v ?_ λp n=>?_
   ·exact ((X.s (D7.k 2)).q).m
     (((D7.k 2).s (Df.k 2)).q)
   ·exact (Gv (Sr (by nlinarith[n.1.1,n.1.2])) (Sr (by nlinarith[n.2.1.1,n.2.2]))).z
  have C:Dd W =ᵐ[c.prod c] r.indicator (λp=>h p.2*(p.1/(√(y^2-p.1^2)*√(p.1^2-p.2^2)))):=by
   rw[C8];filter_upwards [Dz (D4.prod D4)] with p n
   by_cases j:p.2< p.1
   ·have B:p∈r:=⟨n.1,n.2,j⟩;simp[Function.uncurry,W,j,S9 B]
   ·have B:p ∉ r:=λh=>j h.2.2;simp[Function.uncurry,W,j,S0 B]
  exact (Hf S a5).ae.g C.y
 have V:Integrable (Dd W) (c.prod c):=by
  refine ⟨R,?_⟩;rw[hasFiniteIntegral_iff_norm]
  let K:Z × Z->E0:=λp=>if p.2< p.1 then ENNReal.ofReal (max M 0*(p.1/(√(y^2-p.1^2)*√(p.1^2-p.2^2)))) else 0
  have ac:∀ᵐ p ∂(c.prod c),ENNReal.ofReal ‖Dd W p‖<=K p:=by
   rw[C8];filter_upwards [Dz (D4.prod D4)] with p n
   by_cases j:p.2< p.1
   ·simp only[Function.uncurry,W,K,if_pos j];refine Bp ?_
    have a0:0<=p.1/(√(y^2-p.1^2)*√(p.1^2-p.2^2)):=Ge n.1.1.l (G3 (D9 _) (D9 _));rw[norm_mul,Q3 (p.1/_),Eo a0];have ag:‖h p.2‖<=max M 0:=(hM p.2 (o n.2)).t (Fn _ _);gcongr
   ·simp[Function.uncurry,W,K,j]
  refine E7 (D6 ac) ?_
  have P:Measurable K:=(by refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ D8;refine Bn.o (D8.m (measurable_fst.v ?_));exact ((D8.s (measurable_fst.pow_const 2)).q).m (((measurable_fst.pow_const 2).s (measurable_snd.pow_const 2)).q));rw[Aq K P.aemeasurable];have U:∀t∈O 0 y,∫⁻ x:Z,K (x,t) ∂ c=ENNReal.ofReal (max M 0*(π/2)):=by
   intro t f;have d:∫⁻ x:Z,K (x,t) ∂ c=∫⁻ x in O t y,ENNReal.ofReal (max M 0*(x/(√(y^2-x^2)*√(x^2-t^2)))):=by
    dsimp only[c];rw[<-lintegral_indicator D4,<-lintegral_indicator D4];congr 1;ext x
    by_cases d:x∈O 0 y <;> by_cases e:x∈O t y
    ·simp[K,d,e,e.1]
    ·have u:¬ t< x:=λj=>e ⟨j,d.2⟩;simp[K,d,e,u]
    ·exfalso;exact d ⟨f.1.t e.1,e.2⟩
    ·simp[d,e]
   rw[d];have a7:IntegrableOn (λx=>max M 0*(x/(√(y^2-x^2)*√(x^2-t^2)))) (O t y) V0:=by
    have A:=(Ho f.2 (F:=λ_=>max M 0) X);dsimp only[I0,V0] at A ⊢;rw[Aa f.2.l] at A;refine A.mono' ?_ ?_
    ·have ad:J (λx=>max M 0*(x/(√(y^2-x^2)*√(x^2-t^2)))) (O t y):=by
      refine X.m (Dq.v ?_ λx i=>?_)
      ·exact ((X.s (Dq.k 2)).q).m
        (((Dq.k 2).s X).q)
      ·exact (Gv (Sr (by nlinarith[f.1,i.1,i.2])) (Sr (by nlinarith[f.1,i.1,i.2]))).z
     exact ad.ae D4
    ·filter_upwards [Dz D4] with x i;have a3:0< x:=f.1.t i.1;have N:0<√(y^2-x^2)*√(x^2-t^2):=Gv (Sr (by nlinarith[i.2])) (Sr (by nlinarith[f.1,i.1]));rw[Q3,Eo (G3 w (Ge a3.l N.l))];have aa:y^2-x^2=(y+x)*(y-x):=(by ring);have ab:x^2-t^2=(x+t)*(x-t):=(by ring);rw[aa,ab,Et (by linarith),Et (by linarith[f.1])];have d:x<=√(y+x)*√(x+t):=by
      have af:x^2<=(√(y+x)*√(x+t))^2:=(by rw[mul_pow,Ew (by linarith),Ew (by linarith[f.1])];nlinarith[f.1,i.1,i.2]);nlinarith[G3 (D9 (y+x)) (D9 (x+t))]
     have a1:0<√(x-t)*√(y-x):=Gv (Sr (Sp i.1)) (Sr (Sp i.2));have H:0<√(y+x)*√(y-x)*(√(x+t)*√(x-t)):=Gv (Gv (Sr (by linarith)) (Sr (Sp i.2))) (Gv (Sr (by linarith[f.1])) (Sr (Sp i.1)));have T:x/(√(y+x)*√(y-x)*(√(x+t)*√(x-t)))<=1/(√(x-t)*√(y-x)):=by rw[Dy H a1];nlinarith
     calc max M 0*(x/(√(y+x)*√(y-x)*(√(x+t)*√(x-t))))
         <= max M 0*(1/(√(x-t)*√(y-x))):=Bj T w
       _=max M 0/(√(x-t)*√(y-x)):=by ring
   have a6:∫ x in O t y,max M 0*(x/(√(y^2-x^2)*√(x^2-t^2)))=max M 0*(π/2):=(by rw[<-Ad,<-Av f.2.l,Al,J3 f.1.l f.2]);rw[<-A6 a7 (Bm D4 λx i=>G3 w (Ge (f.1.t i.1).l (G3 (D9 _) (D9 _)))),a6]
  have a2:∫⁻ t:Z,(∫⁻ x:Z,K (x,t) ∂ c) ∂ c=ENNReal.ofReal (max M 0*(π/2))*c univ:=by have C:(λt=>∫⁻ x:Z,K (x,t) ∂ c) =ᵐ[c] λ_=>ENNReal.ofReal (max M 0*(π/2)):=(by dsimp only[c];filter_upwards [Dz D4] with t f;exact U t f);rw[lintegral_congr_ae C,Dv]
  rw[a2];have Q:c univ< ∞:=(by simp[c,Real.volume_Ioo]);exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top Q
 have a4:=Ah V;have a8:∫ x:Z,(∫ t:Z,W x t ∂ c) ∂ c=∫ x in (0:Z)..y,(x/√(y^2-x^2))*(∫ t in (0:Z)..x,h t/√(x^2-t^2)):=by
  rw[Av D.l,Ad];refine Ak D4 λx i=>?_
  have d:∫ t:Z,W x t ∂ c=∫ t in O 0 x,h t*(x/(√(y^2-x^2)*√(x^2-t^2))):=by
   dsimp only[c];rw[<-integral_indicator D4,<-integral_indicator D4];congr 1;ext t
   by_cases d:t∈O 0 y <;> by_cases e:t∈O 0 x
   ·simp[W,d,e,e.2]
   ·have u:¬ t< x:=λj=>e ⟨d.1,j⟩;simp[W,d,e,u]
   ·exfalso;exact d ⟨e.1,e.2.t i.2⟩
   ·simp[d,e]
  rw[d,<-Ad,<-Av i.1.l,<-Al];refine Au λt _=>by ring
 have a9:∫ t:Z,(∫ x:Z,W x t ∂ c) ∂ c=(π/2)*∫ t in (0:Z)..y,h t:=by
  rw[Av D.l,Ad,<-At];refine Ak D4 λt f=>?_
  have d:∫ x:Z,W x t ∂ c=∫ x in O t y,h t*(x/(√(y^2-x^2)*√(x^2-t^2))):=by
   dsimp only[c];rw[<-integral_indicator D4,<-integral_indicator D4];congr 1;ext x
   by_cases d:x∈O 0 y <;> by_cases e:x∈O t y
   ·simp[W,d,e,e.1]
   ·have u:¬ t< x:=λj=>e ⟨j,d.2⟩;simp[W,d,e,u]
   ·exfalso;exact d ⟨f.1.t e.1,e.2⟩
   ·simp[d,e]
  rw[d,<-Ad,<-Av f.2.l,Al,J3 f.1.l f.2,mul_comm]
 rw[<-a8,<-a9];exact a4
lemma Kl {F F':Z->Z} (K:∀x∈U0,Y F (F' x) x) (g:J F' U0) (A:F 0=0):∀y∈U0,Nb (Nc F') y=F y:=by
 intro y e
 by_cases D:y=0
 ·rw[D,A];simp[Nb,Nc]
 ·have j:0< y:=E6 e.1 (Ne.y D);have H:J (Nc F') (I 0 y):=by
   refine (X.m Dq).m ?_
   rw[Bt];intro x f k T
   have w:=((Er (a:=(0:Z)) (b:=y)).prod (Er (a:=(0:Z)) (b:=π/2))).uc
    (g.o (D7.m (C2.o Df
      λ_ h=>h.2)) λp q=>by
      dsimp only[S8,S2];have R:=An q.2.1 (by linarith[q.2.2,L])
      exact ⟨G3 q.1.1 R,(Bz q.1.1 (Dt p.2)).t (q.1.2.t e.2)⟩)
   rw[Ay] at w;obtain ⟨G,P,N⟩:=w (k/π) (by positivity);refine ⟨G,P,λn r S=>?_⟩;rw[Sg]
   have C:I0 (λc=>F' (n*sin c)) V0 0 (π/2):=
    (g.o (X.m C2) λc d=>by
      dsimp only[S8]
      exact ⟨G3 r.1 (An d.1 (by linarith[d.2,L])),
        (Bz r.1 (Dt c)).t (r.2.t e.2)⟩).i (by positivity)
   have B:I0 (λc=>F' (x*sin c)) V0 0 (π/2):=
    (g.o (X.m C2) λc d=>by
      dsimp only[S8]
      exact ⟨G3 f.1 (An d.1 (by linarith[d.2,L])),
        (Bz f.1 (Dt c)).t (f.2.t e.2)⟩).i (by positivity)
   rw[<-B3 C B]
   calc |∫ c in (0:Z)..(π/2),(F' (n*sin c)-F' (x*sin c))|
       <= ∫ c in (0:Z)..(π/2),|F' (n*sin c)-F' (x*sin c)|:= Ab (by positivity)
     _<=∫ _ in (0:Z)..(π/2),(k/π):=by
         refine Ar (by positivity) (C.s B).abs Bq λc d=>?_
         have Q:dist (n,c) (x,c)< G:=(by rw[Ey,dist_self,max_eq_left Fq];exact S);have:=N (n,c) ⟨r,d⟩ (x,c) ⟨f,d⟩ Q;rw[Sg] at this;exact this.l
     _=(π/2)*(k/π):=by rw[Sa,S4,S7]
     _=k/2:=by field_simp[L.z]
     _< k:=by linarith
  rw[Iu j H];have M:∫ x in (0:Z)..y,Nc F' x/√(y^2-x^2)=(2/π)*∫ x in (0:Z)..y,(x/√(y^2-x^2))*(∫ t in (0:Z)..x,F' t/√(x^2-t^2)):=by
   rw[<-Al];refine intervalIntegral.integral_congr_ae ?_
   filter_upwards with x f;rw[Fz j.l] at f;rw[Iv f.1 (g.u (E8 Ha (f.2.t e.2)))];ring
  rw[M,L4 j (g.u (E8 Ha e.2)),
    A9
      (λt v=>K t (by rw[G7 j.l] at v;exact ⟨v.1,v.2.t e.2⟩))
      ((g.u (E8 Ha e.2)).i j.l),
    A,S7]
  field_simp[L.z]
lemma Jf {a:Z} (w:0< a) {h j:Z->Z} (H:J h (I 0 a)) (K:J j (I 0 a)) (a2:∀y∈I 0 a,Nb h y=Nb j y):∀x∈I 0 a,h x=j x:=by
 let g:Z->Z:=λx=>h x-j x;have d:J g (I 0 a):=H.s K;have R:∀y∈I 0 a,Nb g y=0:=λy c=>by
  have a4:I0 (λf=>h (y*cos f)) V0 0 (π/2):=
   (H.o (X.m C1) λf q=>by
     dsimp only[S8]
     exact ⟨G3 c.1 (Bd ⟨by linarith[q.1,L],q.2⟩),
       (Bz c.1 (Dw f)).t c.2⟩).i (by positivity)
  have a1:I0 (λf=>j (y*cos f)) V0 0 (π/2):=
   (K.o (X.m C1) λf q=>by
     dsimp only[S8]
     exact ⟨G3 c.1 (Bd ⟨by linarith[q.1,L],q.2⟩),
       (Bz c.1 (Dw f)).t c.2⟩).i (by positivity)
  dsimp only[Nb,g];rw[B3 a4 a1];exact sub_eq_zero.r (a2 y c)
 have Q:∀x∈I 0 a,∫ t in (0:Z)..x,g t=0:=by
  intro x b
  by_cases N:x=0
  ·rw[N];simp
  ·have F:0< x:=E6 b.1 (Ne.y N);have G:=L4 F (d.u (E8 Ha b.2));have V:∫ y in (0:Z)..x,(y/√(x^2-y^2))*(∫ t in (0:Z)..y,g t/√(y^2-t^2))=0:=by
    rw[Av F.l,Ad];exact A4 λy c=>by rw[<-Iu c.1 (d.u (E8 Ha (c.2.l.t b.2))),R y ⟨c.1.l,c.2.l.t b.2⟩,Sd]
   rw[V] at G;have U:π/2≠0:=(by positivity);exact (Fs.p G.y).resolve_left U
 have B:∀x∈O 0 a,g x=0:=λx b=>by have S:(λz=>∫ t in (0:Z)..z,g t) =ᶠ[𝓝 x] λ_=>0:=(by filter_upwards [Ez b.1 b.2] with z v;exact Q z v);have a3:Y (λz=>∫ t in (0:Z)..z,g t) 0 x:=(Da x (0:Z)).e S;have W:Y (λz=>∫ t in (0:Z)..z,g t) (g x) x:=Ac ((d.u (E8 Ha b.2.l)).i b.1.l) ((d.u o).stronglyMeasurableAtFilter Gi x b) (d.ct (Ez b.1 b.2));exact (W.unique a3)
 intro x b;apply sub_eq_zero.p
 by_cases P:x=0
 ·rw[P];have A:T0 (λn:ℕ=>a/(n+2:Z)) Hb (𝓝 0):=Cu.div_atTop (B9.atTop_add Cu);have k:∀n:ℕ,a/(n+2:Z)∈O 0 a:=λn=>by
   have T:(1:Z)<(n+2:Z):=(by exact_mod_cast Db (Ex n));exact ⟨by positivity,(Fm (by linarith)).r (by nlinarith)⟩
  have D:T0 (λn:ℕ=>g (a/(n+2:Z))) Hb (𝓝 (g 0)):=(d 0 (Li w.l)).td.o (A0 _ A (Cd λn=>o (k n)));have C:T0 (λn:ℕ=>g (a/(n+2:Z))) Hb (𝓝 0):=by have v:(λn:ℕ=>g (a/(n+2:Z)))=λ_=>0:=funext λn=>B _ (k n);rw[v];exact Cu
  exact Co D C
 ·by_cases M:x=a
  ·rw[M];have A:T0 (λn:ℕ=>a-a/(n+2:Z)) Hb (𝓝 a):=by
    have a0:T0 (λn:ℕ=>a/(n+2:Z)) Hb (𝓝 0):=Cu.div_atTop (B9.atTop_add Cu);simpa using Cu.s a0
   have k:∀n:ℕ,a-a/(n+2:Z)∈O 0 a:=λn=>(by have T:(1:Z)<(n+2:Z):=(by exact_mod_cast Db (Ex n));have a5:a/(n+2:Z)< a:=(Fm (by linarith)).r (by nlinarith);exact ⟨by linarith,by linarith[Gr w (by linarith:(0:Z)< n+2)]⟩);have D:T0 (λn:ℕ=>g (a-a/(n+2:Z))) Hb (𝓝 (g a)):=(d a (Ri w.l)).td.o (A0 _ A (Cd λn=>o (k n)));have C:T0 (λn:ℕ=>g (a-a/(n+2:Z))) Hb (𝓝 0):=by have v:(λn:ℕ=>g (a-a/(n+2:Z)))=λ_=>0:=funext λn=>B _ (k n);rw[v];exact Cu
   exact Co D C
  ·exact B x ⟨E6 b.1 (Ne.y P),E6 b.2 M⟩
lemma I1 {g t:Z} (j:0< t) (f:t<1) (e:0< g) (m:g< arccos t):IntegrableOn (λa=>cos a/√((cos a)^2-t^2)) (O g (arccos t)) V0:=by
 have y:0<1-t^2:=(by nlinarith);have C:0<√(1-t^2):=Sr y;have A:arccos t<π/2:=(by rw[<-Dj];exact Ca (by linarith) j f.l);have i:=(Hc m.l).cm (1/√(t*√(1-t^2)));dsimp only[I0,V0] at i ⊢;rw[Aa m.l] at i;refine i.mono' ?_ ?_
 ·have M:J (λa=>cos a/√((cos a)^2-t^2)) (O g (arccos t)):=by
   refine C1.v (((C1.k 2).s X).q) λa b=>?_
   have u:t< cos a:=(by have:=Ap (e.t b.1).l (Cz t) b.2;rwa[Dr (by linarith) f.l] at this);exact (Sr (by nlinarith)).z
  exact M.ae D4
 ·filter_upwards [Dz D4] with a b;have u:t< cos a:=by
   have:=Ap (e.t b.1).l (Cz t) b.2;rwa[Dr (by linarith) f.l] at this
  have d:0< arccos t-a:=Sp b.2;have w:t*(arccos t-a)<=√(1-t^2)-sin a:=by obtain ⟨c,n,r⟩:=Ba sin cos b.2 C2 (λx _=>Ci x);have H:t<=cos c:=(by have:=Ap (e.t (b.1.t n.1)).l (Cz t) n.2;rw[Dr (by linarith) f.l] at this;exact this.l);rw[E4 t,Gg d.z] at r;nlinarith only[H,r,d]
  have P:0<=sin a:=An (e.t b.1).l (by linarith[b.2,A,L]);have B:t*√(1-t^2)*(arccos t-a)<=(cos a)^2-t^2:=(by have N:(cos a)^2-t^2=(√(1-t^2)-sin a)*(√(1-t^2)+sin a):=(by have K:=C6 a;have G:=Ew y.l;nlinarith only[K,G]);rw[N];have F:0<=√(1-t^2)-sin a:=(G3 j.l d.l).t w;have D:√(1-t^2)<=√(1-t^2)+sin a:=(by linarith);nlinarith only[w,F,D,C]);have p:√(t*√(1-t^2))*√(arccos t-a)<=√((cos a)^2-t^2):=(by rw[<-Et (by positivity)];exact D5 B);rw[Q3,Eo (Ge (j.t u).l (D9 _))];have h:0<√(t*√(1-t^2))*√(arccos t-a):=Gv (Sr (by positivity)) (Sr d)
  calc cos a/√((cos a)^2-t^2)
      <= 1/(√(t*√(1-t^2))*√(arccos t-a)):=by rw[Dy (h.tl p) h];nlinarith only[Dw a,h,p]
    _=1/√(t*√(1-t^2))*(1/√(arccos t-a)):=by ring
lemma Ii {C B:Z} (D:0< C) (a2:C< B) (G:B<1) {F F':Z->Z} (au:∀t∈U0,Y F (F' t) t) (a0:J F' U0) (bc:∀t∈U0,t ∉ O C B->F' t=0) (b6:F C=0) (b9:F B=0) {f:Z} (a1:0< f) (ab:f< arccos B):∫ e in f..(π/2),Nc F' (cos e)=-(2/π)*∫ t in C..B,F' t*arcsin (sin f/√(1-t^2)):=by
 have ax:arccos B<π/2:=(by rw[<-Dj];exact Ca (by linarith) (by linarith) (by linarith));have af:f<π/2:=ab.t ax;have ad:∀t∈O C B,∫ e in f..(arccos t),cos e/√((cos e)^2-t^2)=π/2-arcsin (sin f/√(1-t^2)):=by
  intro t j;have a4:0< t:=D.t j.1;have V:t<1:=j.2.t G;have a6:0<1-t^2:=(by nlinarith);have ai:0<√(1-t^2):=Sr a6;have P:f< arccos t:=ab.t (Ca (by linarith) j.2 G.l);let g:Z->Z:=λe=>cos e/√((cos e)^2-t^2);have al:I0 g V0 f (arccos t):=(by dsimp only[I0,V0];rw[Aa P.l];exact I1 a4 V a1 P);let S:Z->Z:=λe=>arcsin (sin e/√(1-t^2));have b2:∀b',f<=b'->b'< arccos t->∫ e in f..b',g e=S b'-S f:=by
   intro b' an ao;refine A9 (λe N=>?_) ?_
   ·rw[G7 an] at N;have b8:e< arccos t:=N.2.tt ao;have bo:t< cos e:=by
     have:=Ap (a1.tl N.1).l (Cz t) b8;rwa[Dr (by linarith) V.l] at this
    have a7:(sin e/√(1-t^2))^2<1:=(by rw[Gy,Ew a6.l,div_lt_one a6];have:=C6 e;nlinarith);have bh:sin e/√(1-t^2)≠1:=λh=>(by rw[h] at a7;norm_num at a7);have be:sin e/√(1-t^2)≠-1:=λh=>(by rw[h] at a7;norm_num at a7);have b7:Y (λx=>sin x/√(1-t^2)) (cos e/√(1-t^2)) e:=(Ci e).dc _;have b3:=(By be bh).o e b7;refine b3.d ?_
    have bl:1-(sin e/√(1-t^2))^2=((cos e)^2-t^2)/(1-t^2):=(by rw[Gy,Ew a6.l];have:=C6 e;field_simp[a6.z];linarith);rw[bl,Eh (by nlinarith)];have ay:√((cos e)^2-t^2)≠0:=(Sr (by nlinarith)).z;dsimp only[g];field_simp[ai.z,ay]
   ·exact al.ms (by rw[G7 an,G7 P.l];exact Cg ao.l)
  let T:ℕ->Z:=λn=>arccos t-(arccos t-f)/(n+2:Z);have a9:∀n,f<=T n/\T n< arccos t:=λn=>(by have bg:(2:Z)<=(n+2:Z):=(by exact_mod_cast Nat.le_add_left 2 n);have bp:0<(arccos t-f)/(n+2:Z):=Gr (Sp P) (by linarith);have ap:(arccos t-f)/(n+2:Z)<=(arccos t-f)/2:=Bl (Sp P).l (by norm_num) bg;dsimp only[T];exact ⟨by linarith,by linarith⟩);have ag:T0 T Hb (𝓝 (arccos t)):=by have h0:T0 (λn:ℕ=>(arccos t-f)/(n+2:Z)) Hb (𝓝 0):=Cu.div_atTop (B9.atTop_add Cu);simpa [T] using Cu.s h0
  have ar:J (λz=>∫ e in f..z,g e) (I f (arccos t)):=(by have h:=A7 al Ek;rwa[G7 P.l] at h);have aa:T0 (λn=>∫ e in f..T n,g e) Hb (𝓝 (∫ e in f..(arccos t),g e)):=by have h:=(ar (arccos t) (Ri P.l)).td.o (A0 _ ag (Cd λn=>⟨(a9 n).1,(a9 n).2.l⟩));simpa [S1] using h
  have ac:T0 (λn=>S (T n)-S f) Hb (𝓝 (π/2-S f)):=(by have bm:K0 S:=C0.o (Cj.dc _);have w:=(bm.td (arccos t)).o ag;have av:S (arccos t)=π/2:=(by dsimp only[S];rw[E4 t,Gm ai.z,Real.arcsin_one]);rw[av] at w;simpa [S1] using w.s Cu);have bb:(λn=>∫ e in f..T n,g e)=(λn=>S (T n)-S f):=funext λn=>b2 (T n) (a9 n).1 (a9 n).2;rw[bb] at aa;exact Co aa ac
 let H:Measure Z:=V0.restrict (O f (π/2));let U:Measure Z:=V0.restrict (O C B);have:SigmaFinite H:=inferInstance;have:SigmaFinite U:=inferInstance
 let W:Z->Z->Z:=λe t=>if t< cos e then (2/π)*F' t*(cos e/√((cos e)^2-t^2)) else 0
 obtain ⟨M,hM⟩:=(Er (a:=(0:Z)) (b:=1)).b a0;have bf:0<=max M 0:=Ev _ _;have b0:AEStronglyMeasurable (Dd W) (H.prod U):=by
  let a5:Set (Z × Z):={p:Z × Z | p.1∈O f (π/2)/\p.2∈O C B/\p.2< cos p.1};have b1:IsOpen a5:=(Gi.preimage Ea).inter ((Gi.preimage E5).inter (isOpen_lt E5 (Cn.o Ea)));have bd:J (λp:Z × Z=>(2/π)*F' p.2*(cos p.1/√((cos p.1)^2-p.2^2))) a5:=by have aj:K0 (λp:Z × Z=>cos p.1):=Cn.o Ea;exact (X.m (a0.o Df λp Q=>⟨(D.t Q.2.1.1).l,(Q.2.1.2.t G).l⟩)).m (aj.c.v (((aj.c.k 2).s (Df.k 2)).q) λp Q=>(Sr (by nlinarith[D.t Q.2.1.1,Q.2.2])).z)
  have bj:Dd W =ᵐ[H.prod U] a5.indicator (λp=>(2/π)*F' p.2*(cos p.1/√((cos p.1)^2-p.2^2))):=by
   rw[C8];filter_upwards [Dz (D4.prod D4)] with p Q
   by_cases R:p.2< cos p.1
   ·have bn:p∈a5:=⟨Q.1,Q.2,R⟩;rw[S9 bn];simp[Function.uncurry,W,R]
   ·simp[Function.uncurry,W,R,S0 (λh:p∈a5=>R h.2.2)]
  exact (Hf b1 bd).ae.g bj.y
 have a3:∀t∈O C B,∀e∈O f (π/2),t< cos e ↔ e∈O f (arccos t):=λt j e N=>by
  have a4:0< t:=D.t j.1;have V:t<1:=j.2.t G
  refine ⟨λR=>⟨N.1,by by_contra hge;have hc:=Real.cos_le_cos_of_nonneg_of_le_pi (Cy t) (by linarith[N.2,L]) (F4 hge);rw[Dr (by linarith) V.l] at hc;linarith⟩,
    λA=>by have:=Ap (a1.t A.1).l (Cz t) A.2;rwa[Dr (by linarith) V.l] at this⟩
 have ah:∀t∈O C B,f< arccos t/\arccos t<π/2:=λt j =>
  ⟨ab.t (Ca (by linarith[D,j.1]) j.2 G.l),
   by rw[<-Dj];exact Ca (by linarith) (D.t j.1) (j.2.t G).l⟩
 have ba:Integrable (Dd W) (H.prod U):=by
  refine ⟨b0,?_⟩;rw[hasFiniteIntegral_iff_norm]
  let K:Z × Z->E0:=λp=>if p.2< cos p.1 then ENNReal.ofReal ((2/π)*max M 0*(cos p.1/√((cos p.1)^2-p.2^2))) else 0
  have ap:∀ᵐ p ∂(H.prod U),ENNReal.ofReal ‖Dd W p‖<=K p:=by
   rw[C8];filter_upwards [Dz (D4.prod D4)] with p Q
   by_cases R:p.2< cos p.1
   ·simp only[Function.uncurry,W,K,if_pos R];refine Bp ?_
    have b5:0<=cos p.1/√((cos p.1)^2-p.2^2):=Ge ((D.t Q.2.1).t R).l (D9 _);rw[norm_mul,norm_mul,Q3 (2/π),Eo (by positivity:(0:Z)<=2/π),Q3 (cos p.1/_),Eo b5];have bq:‖F' p.2‖<=max M 0:=(hM p.2 ⟨(D.t Q.2.1).l,(Q.2.2.t G).l⟩).t (Fn _ _);gcongr
   ·simp[Function.uncurry,W,K,R]
  refine E7 (D6 ap) ?_
  have az:Measurable K:=Measurable.ite (measurableSet_lt measurable_snd (Cn.measurable.o measurable_fst)) (Bn.o (D8.m ((Cn.measurable.o measurable_fst).v ((((Cn.measurable.o measurable_fst).pow_const 2).s (measurable_snd.pow_const 2)).q)))) D8;rw[Aq K az.aemeasurable];have as:∀t∈O C B,∫⁻ e:Z,K (e,t) ∂ H<=ENNReal.ofReal (max M 0):=λt j=>by
   have a4:0< t:=D.t j.1;have V:t<1:=j.2.t G;obtain ⟨P,a8⟩:=ah t j;have w:∫⁻ e:Z,K (e,t) ∂ H=∫⁻ e in O f (arccos t),ENNReal.ofReal ((2/π)*max M 0*(cos e/√((cos e)^2-t^2))):=by
    dsimp only[H];rw[<-lintegral_indicator D4,<-lintegral_indicator D4];congr 1;ext e
    by_cases w:e∈O f (π/2)
    ·by_cases A:e∈O f (arccos t)
     ·simp[K,w,A,(a3 t j e w).mpr A]
     ·simp[K,w,A,mt (a3 t j e w).mp A]
    ·simp[w,show e ∉ Ioo f (arccos t) from λh=>w ⟨h.1,h.2.trans a8⟩]
   rw[w,<-A6 ((I1 a4 V a1 P).cm _) (Bm D4 λe N=>G3 (by positivity) (Ge (a4.t ((a3 t j e ⟨N.1,N.2.t a8⟩).r N)).l (D9 _))),<-Ad,<-Av P.l,Al,ad t j];refine Bp ?_
   have aq:0<=arcsin (sin f/√(1-t^2)):=Real.arcsin_nonneg.r (Ge (An a1.l (by linarith[af,L])) (D9 _));have:(2/π)*(π/2)=1:=(by field_simp[L.z]);nlinarith[G3 (Ge Fx L.l) bf,aq]
  exact E7 ((D6 (Bm D4 as)).te (Dv _)) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp[Real.volume_Ioo]))
 have aa:∫ e:Z,(∫ t:Z,W e t ∂ U) ∂ H=∫ e in f..(π/2),Nc F' (cos e):=by
  rw[Av af.l,Ad];refine Ak D4 λe N=>?_
  have am:0< cos e:=Bs ⟨by linarith[a1,N.1,L],N.2⟩;have ak:cos e<=1:=Dw e;rw[Iv am (a0.u (E8 Ha ak)),Av am.l,Ad,<-At];dsimp only[U];rw[<-integral_indicator D4,<-integral_indicator D4];congr 1;ext t
  by_cases w:t∈O C B <;> by_cases A:t∈O 0 (cos e)
  ·simp only[S9 w,S9 A,W,if_pos A.2];ring
  ·simp[S9 w,W,show ¬ t< cos e from λR=>A ⟨D.trans w.1,R⟩]
  ·simp only[S0 w,S9 A];rw[bc t ⟨A.1.l,A.2.l.t ak⟩ w];ring
  ·simp[S0 w,S0 A]
 have ac:∫ t:Z,(∫ e:Z,W e t ∂ H) ∂ U=-(2/π)*∫ t in C..B,F' t*arcsin (sin f/√(1-t^2)):=by
  have b4:∫ t:Z,(∫ e:Z,W e t ∂ H) ∂ U=(2/π)*∫ t in C..B,F' t*(π/2-arcsin (sin f/√(1-t^2))):=by
   rw[Av a2.l,Ad,<-At];refine Ak D4 λt j=>?_
   obtain ⟨P,a8⟩:=ah t j;have w:∫ e:Z,W e t ∂ H=∫ e in O f (arccos t),(2/π)*F' t*(cos e/√((cos e)^2-t^2)):=by
    dsimp only[H];rw[<-integral_indicator D4,<-integral_indicator D4];congr 1;ext e
    by_cases w:e∈O f (π/2)
    ·by_cases A:e∈O f (arccos t)
     ·simp[W,w,A,(a3 t j e w).mpr A]
     ·simp[W,w,A,mt (a3 t j e w).mp A]
    ·simp[w,show e ∉ Ioo f (arccos t) from λh=>w ⟨h.1,h.2.trans a8⟩]
   rw[w,<-Ad,<-Av P.l,Al,ad t j];ring
  rw[b4];have bk:I0 (λt=>F' t*(π/2)) V0 C B:=((a0.u (E8 D.l G.l)).m X).i a2.l
  have bi:I0 (λt=>F' t*arcsin (sin f/√(1-t^2))) V0 C B:=
   ((a0.u (E8 D.l G.l)).m (C0.cc
     (X.v ((X.s (Dq.k 2)).q) λt j =>
       (Sr (by show 0<1-t^2;rw[show 1-t^2=(1-t)*(1+t) by ring];exact Gv (Sp (j.2.tt G)) (by linarith[D.tl j.1]))).z))).i a2.l
  have aw:∫ t in C..B,F' t*(π/2)=0:=by
   rw[Aj,A9
       (λt j=>au t (by rw[G7 a2.l] at j;exact ⟨D.l.t j.1,j.2.t G.l⟩))
       ((a0.u (E8 D.l G.l)).i a2.l),b9,b6];ring
  rw[show (λt=>F' t*(π/2-arcsin (sin f/√(1-t^2))))=(λt=>F' t*(π/2)-F' t*arcsin (sin f/√(1-t^2))) by ext t;ring,
    B3 bk bi,aw,Gn];ring
 rw[<-aa,<-ac];exact Ah ba
lemma Hh {v:Type*} [PseudoMetricSpace v] {S:Set v} {a b:Z} (g:a<=b) {F:v->Z->Z} (n:J (λp:v × Z=>F p.1 p.2) (S ×ˢ I a b)):J (λx=>∫ t in a..b,F x t) S:=by
 classical
 by_cases N:a=b
 ·rw[N];simp only[intervalIntegral.integral_same];exact X
 have u:a< b:=E6 g N;intro x q;rw[B5];intro d a8;have a4:∀t∈I a b,∃r>0,∀y∈S,∀s∈I a b,dist y x< r->dist s t< r->|F y s-F x t|< d/(2*(b-a)):=by intro t c;have hc:=B5.p (n (x,t) ⟨q,c⟩) (d/(2*(b-a))) (by positivity);obtain ⟨r,f,k⟩:=hc;refine ⟨r,f,λy j s l m a6=>?_⟩;have a5:dist (y,s) (x,t)< r:=(by rw[Ey];exact H8 m a6);have:=k ⟨j,l⟩ a5;rwa[Sg] at this
 choose r f k using a4
 have a3:∀t∈I a b,∃U∈𝓝 t,∃Q>0,∀y∈S,∀s∈U ∩ I a b,dist y x< Q->|F y s-F x s|< d/(b-a):=by
  intro t c;refine ⟨Metric.ball t (r t c),Metric.ball_mem_nhds t (f t c),r t c,f t c,λy j s l m=>?_⟩;have B:=k t c y j s l.2 m (Metric.mem_ball.p l.1);have C:=k t c x q s l.2 (by simp[f t c]) (Metric.mem_ball.p l.1)
  calc |F y s-F x s|=|(F y s-F x t)-(F x s-F x t)|:=by ring_nf
    _<=|F y s-F x t|+|F x s-F x t|:=H1 _ _
    _< d/(2*(b-a))+d/(2*(b-a)):=add_lt_add B C
    _=d/(b-a):=by field_simp[(Sp u).z];ring
 choose U hU Q hδ hδb using a3
 obtain ⟨G,D⟩:=(Er (a:=a) (b:=b)).elim_finite_subcover (λt:I a b=>Metric.ball t.1 (r t.1 t.2)) (λ_=>Metric.isOpen_ball) (λt c=>Set.mem_iUnion.r ⟨⟨t,c⟩,Metric.mem_ball_self (f t c)⟩)
 by_cases w:G.Nonempty
 ·let A:Z:=G.inf' w (λt:I a b=>r t.1 t.2);have R:0< A:=(by rw[Finset.lt_inf'_iff];intro t _;exact f t.1 t.2);refine ⟨A,R,λy j m=>?_⟩;rw[Sg];have K:I0 (λt=>F y t) V0 a b:=(n.o (X.p Dq) λt c=>⟨j,c⟩).i g;have H:I0 (λt=>F x t) V0 a b:=(n.o (X.p Dq) λt c=>⟨q,c⟩).i g;rw[<-B3 K H];have a7:∀t∈I a b,|F y t-F x t|< d/(b-a):=by
   intro t c;have P:=D c;rw[Set.mem_iUnion₂] at P;obtain ⟨e,W,M⟩:=P;have a2:A<=r e.1 e.2:=Finset.inf'_le (λs:I a b=>r s.1 s.2) W;have B:=k e.1 e.2 y j t c (m.tl a2) (Metric.mem_ball.p M);have C:=k e.1 e.2 x q t c (by simp[f e.1 e.2]) (Metric.mem_ball.p M)
   calc |F y t-F x t|=|(F y t-F x e.1)-(F x t-F x e.1)|:=by ring_nf
     _<=|F y t-F x e.1|+|F x t-F x e.1|:=H1 _ _
     _< d/(2*(b-a))+d/(2*(b-a)):=add_lt_add B C
     _=d/(b-a):=by field_simp[(Sp u).z];ring
  obtain ⟨h,T,V⟩:=(Er (a:=a) (b:=b)).exists_isMaxOn (Set.nonempty_Icc.r g) ((n.o (X.p Dq) λt c=>⟨j,c⟩).s (n.o (X.p Dq) λt c=>⟨q,c⟩)).abs;have a1:|F y h-F x h|< d/(b-a):=a7 h T
  calc |∫ t in a..b,(F y t-F x t)|
      <= ∫ t in a..b,|F y t-F x t|:=Ab g
    _<=∫ _ in a..b,|F y h-F x h|:=
        Ar g (K.s H).abs Bq
          λt c=>V c
    _=(b-a)*|F y h-F x h|:=by rw[Sa,S4]
    _<(b-a)*(d/(b-a)):=mul_lt_mul_of_pos_left a1 (Sp u)
    _=d:=mul_div_cancel₀ d (Sp u).z
 ·exfalso
  rw[Finset.not_nonempty_iff_eq_empty] at w;have a0:a∈I a b:=Li g;have:=D a0;simp[w] at this
lemma Hl {c d a b:Z} (g:a<=b) {F F':Z->Z->Z} (m:J (λp:Z × Z=>F p.1 p.2) (I c d ×ˢ I a b)) (k:J (λp:Z × Z=>F' p.1 p.2) (I c d ×ˢ I a b)) (n:∀x∈O c d,∀t∈I a b,Y (λy=>F y t) (F' x t) x):∀x∈O c d,Y (λy=>∫ t in a..b,F y t) (∫ t in a..b,F' x t) x:=by
 intro x f;obtain ⟨M,q⟩:=((Er (a:=c) (b:=d)).prod (Er (a:=a) (b:=b))).b k
 have h:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=V0) (F:=F) (F':=F') (x₀:=x) (a:=a) (b:=b) (s:=O c d) (bound:=λ_=>max M 0) (F8 f.1 f.2)
  (by
    filter_upwards [F8 f.1 f.2] with y j
    exact (m.o (X.p Dq) λt e=>by
      rw[Fz g] at e;exact ⟨o j,⟨e.1.l,e.2⟩⟩
      ).ae Ct)
  ((m.o (X.p Dq) λt e=>⟨o f,e⟩).i g)
  ((k.o (X.p Dq) λt e=>by
    rw[Fz g] at e;exact ⟨o f,⟨e.1.l,e.2⟩⟩
    ).ae Ct)
  (ae_of_all _ λt e y j=>by
    rw[Fz g] at e
    exact (q (y,t) ⟨o j,⟨e.1.l,e.2⟩⟩).t (Fn _ _))
  Bq
  (ae_of_all _ λt e y j=>by
    rw[Fz g] at e
    exact n y j t ⟨e.1.l,e.2⟩)
 exact h.2
lemma Hw {p p':Z->Z} (n:∀t:Z,Y p (p' t) t) (G:p 0=0) (C:p 1=0) (A:p' 0=0) (B:p' 1=0):∀t:Z,Y (λx=>if x∈U0 then p x else 0) (if t∈U0 then p' t else 0) t:=by
 let g:Z->Z:=λx=>if x∈U0 then p x else 0
 let g':Z->Z:=λx=>if x∈U0 then p' x else 0
 intro t
 by_cases D:t<0
 ·have f:g =ᶠ[𝓝 t] λ_=>(0:Z):=by
   filter_upwards [F9 D] with x j;have a:x ∉ U0:=λh=>(by linarith[Fo.p j,h.1]);simp only[g,if_neg a]
  have a:t ∉ U0:=λh=>(by linarith[h.1]);rw[H2 a];exact (Da t (0:Z)).e f
 by_cases F:1< t
 ·have f:g =ᶠ[𝓝 t] λ_=>(0:Z):=by
   filter_upwards [Eu F] with x j;have a:x ∉ U0:=λh=>(by linarith[Fu.p j,h.2]);simp only[g,if_neg a]
  have a:t ∉ U0:=λh=>(by linarith[h.2]);rw[H2 a];exact (Da t (0:Z)).e f
 have K:0<=t:=F4 D;have H:t<=1:=F4 F
 by_cases w:t=0
 ·rw[w];have u:(0:Z)∈U0:=⟨Ha,Fh⟩;have U:g 0=0:=(by simp[g,G]);have P:g' 0=0:=by simp[g',A]
  rw[show (if (0:Z)∈U0 then p' 0 else 0)=0 from P]
  dsimp only[Y];rw[B7];have b:=B7.p (n 0);rw[A] at b;rw[Metric.tendsto_nhds] at b ⊢;intro i d;have q:∀ᶠ y in 𝓝[≠] (0:Z),dist (slope p 0 y) 0< i:=b i d;have Q:∀ᶠ y in 𝓝[≠] (0:Z),y<1:=Cs (F9 Fl);filter_upwards [q,Q,Cr] with y S k R
  by_cases m:0<=y
  ·have s:y∈U0:=⟨m,k.l⟩;have c:slope g 0 y=slope p 0 y:=(by simp only[Sh,g,if_pos s,if_pos u]);rwa[c]
  ·have a:y ∉ U0:=λh=>m h.1;have c:slope g 0 y=0:=(by simp only[Sh,g,if_neg a,if_pos u,G,Sf,zero_div]);rw[c,dist_self];exact d
 by_cases z:t=1
 ·rw[z];have v:(1:Z)∈U0:=⟨Fh,Ha⟩;have T:g 1=0:=(by simp[g,C]);have M:g' 1=0:=by simp[g',B]
  rw[show (if (1:Z)∈U0 then p' 1 else 0)=0 from M]
  dsimp only[Y];rw[B7];have b:=B7.p (n 1);rw[B] at b;rw[Metric.tendsto_nhds] at b ⊢;intro i d;have q:∀ᶠ y in 𝓝[≠] (1:Z),dist (slope p 1 y) 0< i:=b i d;have N:∀ᶠ y in 𝓝[≠] (1:Z),0< y:=Cs (Eu Fl);filter_upwards [q,N,Cr] with y S m R
  by_cases k:y<=1
  ·have s:y∈U0:=⟨m.l,k⟩;have c:slope g 1 y=slope p 1 y:=(by simp only[Sh,g,if_pos s,if_pos v]);rwa[c]
  ·have a:y ∉ U0:=λh=>k h.2;have c:slope g 1 y=0:=(by simp only[Sh,g,if_neg a,if_pos v,C,Sf,zero_div]);rw[c,dist_self];exact d
 ·have r:t∈O (0:Z) 1:=⟨E6 K (Ne.y w),E6 H z⟩;have f:g =ᶠ[𝓝 t] p:=by
   filter_upwards [F8 r.1 r.2] with x j;simp only[g,if_pos (Ioo_subset_Icc_self j)]
  rw[H7 (o r)];exact (n t).e f
lemma Hx {p:Z->Z} (j:K0 p) (u:p 0=0) (n:p 1=0):K0 (λx=>if x∈U0 then p x else 0):=by
 dsimp only[K0];rw[B8];intro t
 by_cases q:t<0
 ·refine (show ContinuousAt (λ_=>(0:Z)) t from Cv).g ?_
  filter_upwards [F9 q] with x a;have d:x ∉ U0:=λh=>(by linarith[Fo.p a,h.1]);simp only[if_neg d]
 by_cases s:1< t
 ·refine (show ContinuousAt (λ_=>(0:Z)) t from Cv).g ?_
  filter_upwards [Eu s] with x a;have d:x ∉ U0:=λh=>(by linarith[Fu.p a,h.2]);simp only[if_neg d]
 have B:0<=t:=F4 q;have z:t<=1:=F4 s
 by_cases k:t=0
 ·rw[k,Br];intro f b;obtain ⟨i,e,c⟩:=Br.p j.ct f b;refine ⟨min i 1,H9 e Fl,λx a=>?_⟩;have w:(0:Z)∈U0:=⟨Ha,Fh⟩;simp only[if_pos w,u]
  by_cases v:x∈U0
  ·simp only[if_pos v];have:=c (Ec a (Fw _ _));rwa[u] at this
  ·rw[H2 v,dist_self];exact b
 by_cases l:t=1
 ·rw[l,Br];intro f b;obtain ⟨i,e,c⟩:=Br.p j.ct f b;refine ⟨min i 1,H9 e Fl,λx a=>?_⟩;have A:(1:Z)∈U0:=⟨Fh,Ha⟩;simp only[if_pos A,n]
  by_cases r:x∈U0
  ·simp only[if_pos r];have:=c (Ec a (Fw _ _));rwa[n] at this
  ·rw[H2 r,dist_self];exact b
 ·have m:t∈O (0:Z) 1:=⟨E6 B (Ne.y k),E6 z l⟩;refine j.ct.g ?_
  filter_upwards [F8 m.1 m.2] with x a;simp only[if_pos (Ioo_subset_Icc_self a)]
def O4 (t:Z):Z:=if t∈U0 then (t*(1-t))^4 else 0
def O5 (t:Z):Z:=if t∈U0 then 4*(t*(1-t))^3*(1-2*t) else 0
def O6 (t:Z):Z:=if t∈U0 then 4*(t*(1-t))^2*(3-14*t+14*t^2) else 0
def O7 (t:Z):Z:=if t∈U0 then 24*(t*(1-t))*(1-2*t)*(1-7*t+7*t^2) else 0
lemma Jw (t:Z):Y O4 (O5 t) t:=by
 unfold O4 O5;refine Hw (p:=λy=>(y*(1-y))^4) (p':=λy=>4*(y*(1-y))^3*(1-2*y)) (λx=>?_) (by norm_num) (by norm_num) (by norm_num) (by norm_num) t;have a:Y (λy:Z=>y*(1-y)) (1-2*x) x:=by
  refine ((El x).fm ((Da x (1:Z)).fs (El x))).d ?_
  simp only[id_eq];ring
 refine (a.pw 4).d ?_;simp only[Nat.cast_ofNat,Nat.reduceSub]
lemma Jx (t:Z):Y O5 (O6 t) t:=by
 unfold O5 O6;refine Hw (p:=λy=>4*(y*(1-y))^3*(1-2*y)) (p':=λy=>4*(y*(1-y))^2*(3-14*y+14*y^2)) (λx=>?_) (by norm_num) (by norm_num) (by norm_num) (by norm_num) t;have b:Y (λy:Z=>y*(1-y)) (1-2*x) x:=by
  refine ((El x).fm ((Da x (1:Z)).fs (El x))).d ?_
  simp only[id_eq];ring
 have a:Y (λy:Z=>4*(y*(1-y))^3) (12*(x*(1-x))^2*(1-2*x)) x:=(by refine ((b.pw 3).cm 4).d ?_;simp only[Nat.cast_ofNat,Nat.reduceSub];ring);have c:Y (λy:Z=>1-2*y) (-2) x:=(by refine ((Da x (1:Z)).fs ((El x).cm 2)).d ?_;ring);refine (a.fm c).d ?_;ring
lemma Jy (t:Z):Y O6 (O7 t) t:=by
 unfold O6 O7;refine Hw (p:=λy=>4*(y*(1-y))^2*(3-14*y+14*y^2)) (p':=λy=>24*(y*(1-y))*(1-2*y)*(1-7*y+7*y^2)) (λx=>?_) (by norm_num) (by norm_num) (by norm_num) (by norm_num) t;have b:Y (λy:Z=>y*(1-y)) (1-2*x) x:=by
  refine ((El x).fm ((Da x (1:Z)).fs (El x))).d ?_
  simp only[id_eq];ring
 have a:Y (λy:Z=>4*(y*(1-y))^2) (8*(x*(1-x))*(1-2*x)) x:=(by refine ((b.pw 2).cm 4).d ?_;simp only[Nat.cast_ofNat,Nat.reduceSub,S5];ring);have c:Y (λy:Z=>3-14*y+14*y^2) (-14+28*x) x:=by
  refine (((Da x (3:Z)).fs ((El x).cm 14)).fa (((El x).pw 2).cm 14)).d ?_
  simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];ring
 refine (a.fm c).d ?_;ring
lemma Jz:K0 O4:=(Jw · |>.ct) |> B8.r
lemma K1:K0 O5:=(Jx · |>.ct) |> B8.r
lemma K2:K0 O6:=(Jy · |>.ct) |> B8.r
lemma K3:K0 O7:= Hx (by fun_prop) (by norm_num) (by norm_num)
lemma Lr (t:Z):|O4 t|<=1:=by
 unfold O4;split_ifs with h
 ·have a:0<=t*(1-t):=G3 h.1 (Sn h.2);have b:t*(1-t)<=1:=(by nlinarith[h.1,h.2]);rw[Eo (G5 a 4)];exact pow_le_one₀ a b
 ·simp
lemma Ls (t:Z):|O5 t|<=1:=by
 unfold O5;split_ifs with h
 ·have a:0<=t*(1-t):=G3 h.1 (Sn h.2);have b:t*(1-t)<=1/4:=(by nlinarith[Gj (t-1/2)]);have d:|1-2*t|<=1:=Em ⟨by linarith[h.2],by linarith[h.1]⟩;rw[Gq,Gq,Eo (by norm_num:(0:Z)<=4),Eo (G5 a 3)];have c:(t*(1-t))^3<=(1/4:Z)^3:=Dg a b 3;nlinarith[G8 (1-2*t)]
 ·simp
lemma Lt (t:Z):|O6 t|<=1:=by
 unfold O6;split_ifs with h
 ·have a:0<=t*(1-t):=G3 h.1 (Sn h.2);have b:t*(1-t)<=1/4:=(by nlinarith[Gj (t-1/2)]);have d:|3-14*t+14*t^2|<=3:=Em ⟨by nlinarith[Gj (t-1/2)],by nlinarith[a]⟩;rw[Gq,Gq,Eo (by norm_num:(0:Z)<=4),Eo (G5 a 2)];have c:(t*(1-t))^2<=(1/4:Z)^2:=Dg a b 2;nlinarith[G8 (3-14*t+14*t^2)]
 ·simp
lemma Lu (t:Z):|O7 t|<=10:=by
 unfold O7;split_ifs with h
 ·have a:0<=t*(1-t):=G3 h.1 (Sn h.2);have c:t*(1-t)<=1/4:=(by nlinarith[Gj (t-1/2)]);have d:|1-2*t|<=1:=Em ⟨by linarith[h.2],by linarith[h.1]⟩;have e:|1-7*t+7*t^2|<=1:=Em ⟨by nlinarith[Gj (t-1/2)],by nlinarith[a]⟩;rw[Gq,Gq,Gq,Eo (by norm_num:(0:Z)<=24),Eo a];have b:|1-2*t| * |1-7*t+7*t^2|<=1:=(by nlinarith[G8 (1-2*t),G8 (1-7*t+7*t^2)]);nlinarith[G3 (G8 (1-2*t)) (G8 (1-7*t+7*t^2))]
 ·simp
def O8 (a b s:Z):Z:=b*O4 ((s-(1-2*a))/a)
def Np (a b s:Z):Z:=(b/a)*O5 ((s-(1-2*a))/a)
def Nq (a b s:Z):Z:=(b/a^2)*O6 ((s-(1-2*a))/a)
def Nr (a b s:Z):Z:=(b/a^3)*O7 ((s-(1-2*a))/a)
lemma K4 {a:Z} (_hδ:0< a) (b s:Z):Y (O8 a b) (Np a b s) s:=by
 have c:Y (λx=>(x-(1-2*a))/a) (1/a) s:=(by simpa using ((El s).sc (1-2*a)).dc a);refine (((Jw _).o s c).cm b).d ?_
 unfold Np;ring
lemma Jg {a:Z} (_hδ:0< a) (b s:Z):Y (Np a b) (Nq a b s) s:=by
 have c:Y (λx=>(x-(1-2*a))/a) (1/a) s:=(by simpa using ((El s).sc (1-2*a)).dc a);refine (((Jx _).o s c).cm (b/a)).d ?_
 unfold Nq;ring
lemma Jh {a:Z} (_hδ:0< a) (b s:Z):Y (Nq a b) (Nr a b s) s:=by
 have c:Y (λx=>(x-(1-2*a))/a) (1/a) s:=(by simpa using ((El s).sc (1-2*a)).dc a);refine (((Jy _).o s c).cm (b/a^2)).d ?_
 unfold Nr;ring
lemma K5 (a b:Z):K0 (O8 a b):= Dc.m (Jz.o ((Ef.s Dc).dc a))
lemma Ji (a b:Z):K0 (Np a b):= Dc.m (K1.o ((Ef.s Dc).dc a))
lemma Jj (a b:Z):K0 (Nq a b):= Dc.m (K2.o ((Ef.s Dc).dc a))
lemma Jk (a b:Z):K0 (Nr a b):= Dc.m (K3.o ((Ef.s Dc).dc a))
lemma Ib {a:Z} (c:0< a) (d s:Z) (j:s ∉ O (1-2*a) (1-a)):O8 a d s=0/\Np a d s=0/\Nq a d s=0/\Nr a d s=0:=by
 set t:=(s-(1-2*a))/a;have k:t<=0\/1<=t:=(by by_contra h;push Not at h;apply j;have m:0< s-(1-2*a):=(by have:=Gv h.1 c;rwa[Du _ c.z] at this);have l:s-(1-2*a)< a:=(by have:=mul_lt_mul_of_pos_right h.2 c;rwa[Du _ c.z,Sc] at this);exact ⟨by linarith,by linarith⟩);have e:O4 t=0/\O5 t=0/\O6 t=0/\O7 t=0:=by
  rcases k with i | ht1
  ·by_cases b:t=0
   ·rw[b];simp[O4,O5,O6,O7]
   ·have g:t ∉ U0:=λf=>b (Fg i f.1);simp[O4,O5,O6,O7,g]
  ·by_cases b:t=1
   ·rw[b];simp[O4,O5,O6,O7]
   ·have g:t ∉ U0:=λf=>b (Fg f.2 ht1);simp[O4,O5,O6,O7,g]
 simp[O8,Np,Nq,Nr,t,e.1,e.2.1,e.2.2.1,e.2.2.2]
lemma Lv {a b:Z} (d:0< a) (c:0<=b) (s:Z):|O8 a b s|<=b/\|Np a b s|<=b/a/\|Nq a b s|<=b/a^2/\|Nr a b s|<=10*b/a^3:=by
 refine ⟨?_,?_,?_,?_⟩
 ·unfold O8;rw[Gq,Eo c];exact Bz c (Lr _)
 ·unfold Np;rw[Gq,Eo (Ge c d.l)];exact Bz (Ge c d.l) (Ls _)
 ·unfold Nq;rw[Gq,Eo (Ge c (Gj a))];exact Bz (Ge c (Gj a)) (Lt _)
 ·unfold Nr;rw[Gq,Eo (Ge c (G5 d.l 3))]
  calc b/a^3*|O7 ((s-(1-2*a))/a)|
      <= b/a^3*10:=Bj (Lu _) (Ge c (G5 d.l 3))
    _=10*b/a^3:=by ring
lemma Km {a b:Z} (c:0< a) (f:a<=1) (j:0<=b) (d:10*b/a^3<=1/100) (s:Z):|O8 a b s|<=1/100/\|Np a b s|<=1/100/\|Nq a b s|<=1/100/\|Nr a b s|<=1/100:=by have e:=Lv c j s;have n:a^3<=1:=pow_le_one₀ c.l f;have m:a^3<=a^2:=(by nlinarith[Gj a]);have k:a^3<=a:=(by nlinarith[Gj a]);have g:b<=10*b/a^3:=(by rw[Ff (Gx c 3)];nlinarith);have i:b/a<=10*b/a^3:=(by rw[Dy c (Gx c 3)];nlinarith[Gj a]);have h:b/a^2<=10*b/a^3:=(by rw[Dy (Gx c 2) (Gx c 3)];nlinarith[G5 c.l 2]);exact ⟨e.1.t (g.t d),e.2.1.t (i.t d),e.2.2.1.t (h.t d),e.2.2.2.t d⟩
lemma L5 {b a₂ b₁ a c d:Z} (e:|b|<=c) (f:|a|<=d):|b*b₁-a₂*a|<=c*|b₁-a|+d*|b-a₂|:=by
 calc |b*b₁-a₂*a|
     = |b*(b₁-a)+(b-a₂)*a|:=by ring_nf
   _<=|b*(b₁-a)|+|(b-a₂)*a|:=Gb _ _
   _=|b| * |b₁-a|+|b-a₂| * |a|:=by rw[Gq,Gq]
   _<=c*|b₁-a|+d*|b-a₂|:=by nlinarith[G8 (b₁-a),G8 (b-a₂)]
lemma L6 {a b c:Z} (d:0< c) (h:c<=a) (i:c<=b):|1/a-1/b|<=|a-b| / c^2:=by
 have f:0< a:=d.tl h;have e:0< b:=d.tl i
 rw[show 1/a-1/b=(b-a)/(a*b) by field_simp[f.z,e.z],
   Gt,Fb,G2 (Gv f e)]
 have g:c^2<=a*b:=(by nlinarith);exact Bl (G8 _) (Ei d) g
lemma Kn {a b c:Z} (g:0< c) (h:c<=a) (i:c<=b):|√a-√b|<=|a-b| / (2*√c):=by have f:0< a:=g.tl h;have e:0< b:=g.tl i;have d:0<√a+√b:=add_pos (Sr f) (Sr e);have k:(√a-√b)*(√a+√b)=a-b:=(by nlinarith[Ew f.l,Ew e.l]);have m:√a-√b=(a-b)/(√a+√b):=(Gg d.z).r k;rw[m,Gt,G2 d];have j:2*√c<=√a+√b:=(by linarith[D5 h,D5 i]);exact Bl (G8 _) (by positivity) j
def Ns (c b u a:Z):Z:= ∫ d in (0:Z)..1,Np c b (u+d*(a-u))
def N5 (d c u b:Z):Z:= ∫ a in (0:Z)..1,(1-a)*Nq d c (u+a*(b-u))
def Mr (d c u b:Z):Z:= ∫ a in (0:Z)..1,(1-a)^2*Nr d c (u+a*(b-u))
lemma L7 {c:Z} (i:0< c) (b u a:Z):(a-u)*Ns c b u a=O8 c b a-O8 c b u:=by
 unfold Ns;rw[<-Al];have f:∀e∈uIcc (0:Z) 1,Y (λt=>O8 c b (u+t*(a-u))) ((a-u)*Np c b (u+e*(a-u))) e:=by intro e _;have g:Y (λt=>u+t*(a-u)) (a-u) e:=(by simpa using ((El e).mc (a-u)).ca u);refine ((K4 i b _).o e g).d ?_;ring
 have h:I0 (λe=>(a-u)*Np c b (u+e*(a-u))) V0 0 1:=(Dc.m ((Ji c b).o (by fun_prop))).ii 0 1;rw[A9 f h];simp
lemma M7 (b a s:Z):Ns b a s s=Np b a s:=by unfold Ns;simp
lemma Jl (b a:Z):K0 (λp:Z × Z=>Ns b a p.1 p.2):=by
 dsimp only[K0];rw[<-continuousOn_univ];refine Hh Fh ?_
 exact ((Ji b a).o (by fun_prop)).c
lemma Iw (b a:Z):K0 (λp:Z × Z=>N5 b a p.1 p.2):=by
 dsimp only[K0];rw[<-continuousOn_univ];refine Hh Fh ?_
 exact ((Dc.s E5).m
   ((Jj b a).o (by fun_prop))).c
lemma Ij (b a:Z):K0 (λp:Z × Z=>Mr b a p.1 p.2):=by
 dsimp only[K0];rw[<-continuousOn_univ];refine Hh Fh ?_
 exact (((Dc.s E5).k 2).m
   ((Jk b a).o (by fun_prop))).c
lemma Jm {f:Z} (j:0< f) (e u g:Z):Y (λx=>Ns f e x g) (N5 f e u g) u:=by
 have h:=Hl (c:=u-1) (d:=u+1) Fh (F:=λx b=>Np f e (x+b*(g-x))) (F':=λx b=>(1-b)*Nq f e (x+b*(g-x)))
  (((Ji f e).o (by fun_prop)).c)
  (((Dc.s E5).m ((Jj f e).o (by fun_prop))).c)
  (λx _ b _=>by
    have i:Y (λy=>y+b*(g-y)) (1-b) x:=by refine ((El x).a (((Da x g).s (El x)).cm b)).d ?_;ring
    refine ((Jg j e _).o x i).d ?_;ring)
  u ⟨by linarith,by linarith⟩
 exact h
lemma Ix {f:Z} (j:0< f) (e u g:Z):Y (λx=>N5 f e x g) (Mr f e u g) u:=by
 have h:=Hl (c:=u-1) (d:=u+1) Fh (F:=λx b=>(1-b)*Nq f e (x+b*(g-x))) (F':=λx b=>(1-b)^2*Nr f e (x+b*(g-x)))
  (((Dc.s E5).m ((Jj f e).o (by fun_prop))).c)
  ((((Dc.s E5).k 2).m ((Jk f e).o (by fun_prop))).c)
  (λx _ b _=>by
    have i:Y (λy=>y+b*(g-y)) (1-b) x:=by refine ((El x).a (((Da x g).s (El x)).cm b)).d ?_;ring
    refine (((Jh j e _).o x i).cm (1-b)).d ?_;ring)
  u ⟨by linarith,by linarith⟩
 exact h
lemma Lf {d e:Z} (k:0< d) (j:0<=e) (u g:Z):|Ns d e u g|<=e/d/\|N5 d e u g|<=e/d^2/\|Mr d e u g|<=10*e/d^3:=by
 refine ⟨?_,?_,?_⟩
 ·have h:=A5 (a:=(0:Z)) (b:=1)
   (C:=e/d) (f:=λc=>Np d e (u+c*(g-u))) λc _=>by rw[Q3];exact (Lv k j _).2.1
  simpa [Ns,Q3] using h
 ·have h:=A5 (a:=(0:Z)) (b:=1)
   (C:=e/d^2) (f:=λc=>(1-c)*Nq d e (u+c*(g-u))) λc i=>by rw[Fz Fh] at i;rw[Q3,Gq,Eo (Sn i.2)];have n:1-c<=1:=(by linarith[i.1]);have m:=(Lv k j (u+c*(g-u))).2.2.1;nlinarith[Ge j (Gj d),G8 (Nq d e (u+c*(g-u)))]
  simpa [N5,Q3] using h
 ·have h:=A5 (a:=(0:Z)) (b:=1)
   (C:=10*e/d^3) (f:=λc=>(1-c)^2*Nr d e (u+c*(g-u))) λc i=>by
    rw[Fz Fh] at i;rw[Q3,Gq,Eo (Gj (1-c))];have n:(1-c)^2<=1:=(by nlinarith[i.1,i.2]);have m:=(Lv k j (u+c*(g-u))).2.2.2
    nlinarith[Ge (G3 (by norm_num:(0:Z)<=10) j) (G5 k.l 3),
      G8 (Nr d e (u+c*(g-u)))]
  simpa [Mr,Q3] using h
lemma Jn {b:Z} (i:0< b) (e u d:Z) (k:1-b<=u) (j:1-b<=d):Ns b e u d=0/\N5 b e u d=0/\Mr b e u d=0:=by
 have g:∀a∈U0,u+a*(d-u) ∉ O (1-2*b) (1-b):=λa c h=>(by have:1-b<=u+a*(d-u):=(by have:u+a*(d-u)=(1-a)*u+a*d:=(by ring);nlinarith[c.1,c.2]);linarith[h.2]);refine ⟨?_,?_,?_⟩
 ·unfold Ns;have f:∀a∈uIcc (0:Z) 1,Np b e (u+a*(d-u))=0:=λa c=>(by rw[G7 Fh] at c;exact (Ib i e _ (g a c)).2.1);rw[Au f];simp
 ·unfold N5;have f:∀a∈uIcc (0:Z) 1,(1-a)*Nq b e (u+a*(d-u))=0:=λa c=>by
   rw[G7 Fh] at c;rw[(Ib i e _ (g a c)).2.2.1,Sd]
  rw[Au f];simp
 ·unfold Mr;have f:∀a∈uIcc (0:Z) 1,(1-a)^2*Nr b e (u+a*(d-u))=0:=λa c=>by
   rw[G7 Fh] at c;rw[(Ib i e _ (g a c)).2.2.2,Sd]
  rw[Au f];simp
def O9 (u d ξ c a b:Z):Z:= (ξ+b)*((d+u)*ξ+a+c)
def Nt (u g a f b c e d:Z):Z:= d*((g+u)*a+b+f)+(a+e)*(a+c)
def Nd (u i a h d e b g f c:Z):Z:= c*((i+u)*a+d+h)+2*f*(a+e)+(a+g)*b
def Nu (u d ξ a b c:Z):Z:= (u*ξ+a)/√(O9 u d ξ a b c)
def Nf (u f a b c d e g:Z):Z:=
 let Q:=O9 u f a b c e
 (a+d)/√Q-(u*a+b)*Nt u f a b c d e g/(2*Q*√Q)
def N6 (u f a b c d g e h j:Z):Z:=
 let Q:=O9 u f a b c e;let i:=Nt u f a b c d e h;let Quu:=Nd u f a b c d g e h j
 g/√Q-(a+d)*i/(Q*√Q)-(u*a+b)*Quu/(2*Q*√Q)+3*(u*a+b)*i^2/(4*Q^2*√Q)
lemma K6 {u d ξ b a c:Z} (h:u∈U1) (g:d∈U1) (f:3/5<=|ξ|) (m:|b|<=1/100) (l:|a|<=1/100) (k:|c|<=1/100):(1/4:Z)<=O9 u d ξ b a c:=by
 unfold O9;rw[H3] at m l k;rcases le_or_gt 0 ξ with e | e
 ·rw[Eo e] at f;have i:(1/2:Z)<=ξ+c:=(by linarith);have j:(1/2:Z)<=(d+u)*ξ+a+b:=(by nlinarith[h.1,g.1]);nlinarith
 ·rw[G9 e] at f;have i:(1/2:Z)<=-(ξ+c):=(by linarith);have j:(1/2:Z)<=-((d+u)*ξ+a+b):=(by nlinarith[h.1,g.1]);nlinarith
lemma Lg {u c a b d f e g:Z} (h:u∈U1) (k:c∈U1) (z:3/5<=|a|) (i:|a|<=1) (n:|b|<=1/100) (w:|d|<=1/100) (G:|f|<=1/100) (v:|e|<=1/100) (D:|g|<=1/100):|Nf u c a b d f e g|<=100:=by have p:(1/4:Z)<=O9 u c a b d e:=K6 h k z n w v;have r:0< O9 u c a b d e:=(by linarith);have s:(1/2:Z)<=√(O9 u c a b d e):=(by have:=D5 p;rwa[show √(1/4:Z)=1/2 by norm_num] at this);have t:|a+f|<=2:=(by linarith[i,G,Gb a f]);have C:|u*a+b|<=2:=(by have:|u*a|<=1:=(by rw[Gq,Eo (by linarith[h.1])];nlinarith only[h.2,i,G8 a]);linarith[this,n,Gb (u*a) b]);have B:|Nt u c a b d f e g|<=5:=(by unfold Nt;have H:|(c+u)*a+d+b|<=3:=(by have A:|(c+u)*a|<=2:=(by rw[Gq,Eo (by linarith[h.1,k.1])];nlinarith only[h.2,k.2,i,G8 a]);linarith[A,w,n,Gb ((c+u)*a) d,Gb ((c+u)*a+d) b]);have F:|a+e|<=2:=(by linarith[i,v,Gb a e]);have m:|g*((c+u)*a+d+b)|<=1:=(by rw[Gq];nlinarith only[D,H,G8 g,G8 ((c+u)*a+d+b)]);have l:|(a+e)*(a+f)|<=4:=(by rw[Gq];nlinarith only[F,t,G8 (a+e),G8 (a+f)]);linarith[m,l,Gb (g*((c+u)*a+d+b)) ((a+e)*(a+f))]);unfold Nf;dsimp only;have j:0<√(O9 u c a b d e):=Sr r;have m:|(a+f)/√(O9 u c a b d e)|<=4:=(by rw[Gt,G2 j,Fd j];linarith);have l:|(u*a+b)*Nt u c a b d f e g/(2*O9 u c a b d e*√(O9 u c a b d e))|<=40:=(by have q:0<2*O9 u c a b d e*√(O9 u c a b d e):=Gv (Gv Gz r) j;rw[Gt,Gq,G2 q,Fd q];have y:(1/4:Z)<=2*O9 u c a b d e*√(O9 u c a b d e):=(by nlinarith only[p,s]);have x:|u*a+b| * |Nt u c a b d f e g|<=10:=(by nlinarith only[C,B,G8 (u*a+b),G8 (Nt u c a b d f e g)]);linarith);linarith[m,l,H1 ((a+f)/√(O9 u c a b d e)) ((u*a+b)*Nt u c a b d f e g/(2*O9 u c a b d e*√(O9 u c a b d e)))]
lemma M8 {u c a b f i m s j k w v y x:Z} (C:u∈U1) (H:c∈U1) (ap:3/5<=|a|) (W:|a|<=1) (ao:3/5<=|b|) (aq:|b|<=1) (a4:|f|<=1/100) (az:|i|<=1/100) (b4:|m|<=1/100) (ax:|s|<=1/100) (b5:|j|<=1/100) (aw:|k|<=1/100) (b2:|w|<=1/100) (b6:|v|<=1/100) (a5:|y|<=1/100) (ay:|x|<=1/100):|Nf u c a f m j w y-Nf u c b i s k v x|<=30000*(|a-b|+|f-i|+|m-s|+|j-k|+|w-v|+|y-x|):=by
 set l:=|a-b|+|f-i|+|m-s|+|j-k|+|w-v|+|y-x|
 have N:0<=l:=(by positivity);set g:=O9 u c a f m w;set e:=O9 u c b i s v;set z:=Nt u c a f m j w y;set A:=Nt u c b i s k v x;have aa:∀ {d p n B q D:Z},3/5<=|d|->|d|<=1->|p|<=1/100->|n|<=1/100->|B|<=1/100->|q|<=1/100->|D|<=1/100->(1/4:Z)<=O9 u c d p n q/\(1/2:Z)<=√(O9 u c d p n q)/\O9 u c d p n q<=6/\√(O9 u c d p n q)<=3/\|d+q|<=2/\|(c+u)*d+n+p|<=3/\|d+B|<=2/\|Nt u c d p n B q D|<=5/\(1/4:Z)<=2*O9 u c d p n q*√(O9 u c d p n q):=λ{d p n B q D} hxl hxu F K h3 h4 h5=>by
   have S:(1/4:Z)<=O9 u c d p n q:=K6 C H hxl F K h4;have ab:(1/2:Z)<=√(O9 u c d p n q):=(by have:=D5 S;rwa[show √(1/4:Z)=1/2 by norm_num] at this);have R:|d+q|<=2:=(by linarith[hxu,h4,Gb d q]);have Q:|(c+u)*d+n+p|<=3:=(by have P:|(c+u)*d|<=2:=(by rw[Gq,Eo (by linarith[C.1,H.1])];nlinarith only[C.2,H.2,hxu,G8 d]);linarith[P,K,F,Gb ((c+u)*d) n,Gb ((c+u)*d+n) p]);have hC:|d+B|<=2:=(by linarith[hxu,h3,Gb d B]);have a6:O9 u c d p n q<=6:=(le_abs_self _).t (by unfold O9;rw[Gq];exact (Gf R Q (G8 _) (by norm_num)).te (by norm_num));have bb:|Nt u c d p n B q D|<=5:=by unfold Nt;have b8:|D*((c+u)*d+n+p)|<=1:=(by rw[Gq];nlinarith only[h5,Q,G8 D,G8 ((c+u)*d+n+p)]);have ba:|(d+q)*(d+B)|<=4:=(by rw[Gq];nlinarith only[R,hC,G8 (d+q),G8 (d+B)]);linarith[b8,ba,Gb (D*((c+u)*d+n+p)) ((d+q)*(d+B))]
   exact ⟨S,ab,a6,(D5 (a6.t (by norm_num:(6:Z)<=9))).te (by norm_num),
     R,Q,hC,bb,by nlinarith only[S,ab]⟩
 obtain ⟨a2,au,aj,_,T,_,am,ak,af⟩:=aa ap W a4 b4 b5 b2 a5;obtain ⟨b1,G,_,ai,_,V,an,al,M⟩:=aa ao aq az ax aw b6 ay;have a9:|((c+u)*a+m+f)-((c+u)*b+s+i)|<=2*l:=(by rw[show ((c+u)*a+m+f)-((c+u)*b+s+i)=(c+u)*(a-b)+(m-s)+(f-i) by ring];have P:|(c+u)*(a-b)|<=2*|a-b|:=(by rw[Gq,Eo (by linarith[C.1,H.1])];nlinarith only[C.2,H.2,G8 (a-b)]);dsimp only[l];linarith[P,Gb ((c+u)*(a-b)) (m-s),Gb ((c+u)*(a-b)+(m-s)) (f-i),G8 (a-b),G8 (f-i),G8 (m-s),G8 (j-k),G8 (w-v),G8 (y-x)]);have a0:|(a+w)-(b+v)|<=l:=(by rw[show (a+w)-(b+v)=(a-b)+(w-v) by ring];dsimp only[l];linarith[Gb (a-b) (w-v),G8 (f-i),G8 (m-s),G8 (j-k),G8 (y-x)]);have a3:|(a+j)-(b+k)|<=l:=(by rw[show (a+j)-(b+k)=(a-b)+(j-k) by ring];dsimp only[l];linarith[Gb (a-b) (j-k),G8 (f-i),G8 (m-s),G8 (w-v),G8 (y-x)]);have b7:|(u*a+f)-(u*b+i)|<=l:=(by rw[show (u*a+f)-(u*b+i)=u*(a-b)+(f-i) by ring];have F:|u*(a-b)|<=|a-b|:=(by rw[Gq,Eo (by linarith[C.1])];nlinarith only[C.2,G8 (a-b)]);dsimp only[l];linarith[F,Gb (u*(a-b)) (f-i),G8 (m-s),G8 (j-k),G8 (w-v),G8 (y-x)]);have U:|u*a+f|<=2:=(by have:|u*a|<=1:=(by rw[Gq,Eo (by linarith[C.1])];nlinarith only[C.2,W,G8 a]);linarith[this,a4,Gb (u*a) f]);have a8:|g-e|<=7*l:=(by have h:=L5 T V (b₁:=(c+u)*a+m+f) (a₂:=b+v);change |g-e|<=_ at h;linarith);have a1:|√g-√e|<=7*l:=(by have h:=Kn (by norm_num:(0:Z)<1/4) a2 b1;rw[show √(1/4:Z)=1/2 by norm_num] at h;linarith);have b0:|z-A|<=10*l:=(by have F:=L5 (a5.t (by norm_num:(1/100:Z)<=1)) V (b₁:=(c+u)*a+m+f) (a₂:=x);have K:=L5 T an (b₁:=a+j) (a₂:=b+v);have b9:|y-x|<=l:=(by dsimp only[l];linarith[G8 (a-b),G8 (f-i),G8 (m-s),G8 (j-k),G8 (w-v)]);rw[show z-A=(y*((c+u)*a+m+f)-x*((c+u)*b+s+i))+((a+w)*(a+j)-(b+v)*(b+k)) by unfold z A Nt;ring];linarith[F,K,a9,a0,a3,b9,N,Gb (y*((c+u)*a+m+f)-x*((c+u)*b+s+i)) ((a+w)*(a+j)-(b+v)*(b+k))]);have ag:|1/√g-1/√e|<=28*l:=(by have h:=L6 (by norm_num:(0:Z)<1/2) au G;rw[show (1/2:Z)^2=1/4 by norm_num] at h;linarith);have ad:|1/√e|<=2:=(by rw[G2 (Fr.r (by linarith)),Fd (by linarith)];linarith);have b3:|(a+j)/√g-(b+k)/√e|<=60*l:=(by have h:=L5 am ad (b₁:=1/√g) (a₂:=b+k);simp only[mul_one_div] at h;linarith);have ar:|(u*a+f)*z-(u*b+i)*A|<=25*l:=(by linarith[L5 U al (b₁:=z) (a₂:=u*b+i),b0,b7]);have ah:|(u*a+f)*z|<=10:=(by rw[Gq];nlinarith only[U,ak,G8 (u*a+f),G8 z]);have as:|2*g*√g-2*e*√e|<=126*l:=by
  have hm:=L5 (by rw[G2 (by linarith)];exact aj:|g|<=6)
   (by rw[G2 (by linarith)];exact ai:|√e|<=3) (b₁:=√g) (a₂:=e)
  rw[show 2*g*√g-2*e*√e=2*(g*√g-e*√e) by ring,Gq,Eo Fx];linarith
 have ae:|1/(2*g*√g)-1/(2*e*√e)|<=2016*l:=(by have h:=L6 (by norm_num:(0:Z)<1/4) af M;rw[show (1/4:Z)^2=1/16 by norm_num] at h;linarith);have ac:|1/(2*e*√e)|<=4:=(by have a7:0<2*e*√e:=(by linarith);rw[G2 (Fr.r a7),Fd a7];linarith);have av:|(u*a+f)*z/(2*g*√g)-(u*b+i)*A/(2*e*√e)|<=20260*l:=(by have h:=L5 ah ac (b₁:=1/(2*g*√g)) (a₂:=(u*b+i)*A);simp only[mul_one_div] at h;linarith);unfold Nf;dsimp only;change |((a+j)/√g-(u*a+f)*z/(2*g*√g))-((b+k)/√e-(u*b+i)*A/(2*e*√e))|<=30000*l;rw[show ((a+j)/√g-(u*a+f)*z/(2*g*√g))-((b+k)/√e-(u*b+i)*A/(2*e*√e))=((a+j)/√g-(b+k)/√e)-((u*a+f)*z/(2*g*√g)-(u*b+i)*A/(2*e*√e)) by ring];linarith[b3,av,N,H1 ((a+j)/√g-(b+k)/√e) ((u*a+f)*z/(2*g*√g)-(u*b+i)*A/(2*e*√e))]
def Oa (c b u a d:Z):Z:= Nu u a d (O8 c b u) (O8 c b a) (Ns c b u a)
def Nv (δ ε u a b:Z):Z:= Nf u a b (O8 δ ε u) (O8 δ ε a) (Np δ ε u) (Ns δ ε u a) (N5 δ ε u a)
def Ng (δ ε u a b:Z):Z:= N6 u a b (O8 δ ε u) (O8 δ ε a) (Np δ ε u) (Nq δ ε u) (Ns δ ε u a) (N5 δ ε u a) (Mr δ ε u a)
lemma K7 {b:Z} (i:0< b) (a u c e:Z) (f:0< O9 u c e (O8 b a u) (O8 b a c) (Ns b a u c)):Y (λx=>Oa b a x c e) (Nv b a u c e) u:=by
 have h:Y (O8 b a) (Np b a u) u:=K4 i a u;have p:Y (λx=>Ns b a x c) (N5 b a u c) u:=Jm i a u c;have r:Y (λx=>x*e+O8 b a x) (e+Np b a u) u:=(by refine (((El u).mc e).fa h).d ?_;ring);have s:Y (λx=>e+Ns b a x c) (N5 b a u c) u:=p.ca e;have k:Y (λx=>(c+x)*e+O8 b a c+O8 b a x) (e+Np b a u) u:=by have y:Y (λx=>(c+x)*e) e u:=(by refine (((El u).ca c).mc e).d ?_;ring);refine ((y.ac (O8 b a c)).fa h).d ?_;ring
 have t:Y (λx=>O9 x c e (O8 b a x) (O8 b a c) (Ns b a x c)) (Nt u c e (O8 b a u) (O8 b a c) (Np b a u) (Ns b a u c) (N5 b a u c)) u:=(by exact (s.m k).d (by unfold Nt;ring));have j:Y (λx=>√(O9 x c e (O8 b a x) (O8 b a c) (Ns b a x c))) (Nt u c e (O8 b a u) (O8 b a c) (Np b a u) (Ns b a u c) (N5 b a u c)/(2*√(O9 u c e (O8 b a u) (O8 b a c) (Ns b a u c)))) u:=t.q f.z;have g:0<√(O9 u c e (O8 b a u) (O8 b a c) (Ns b a u c)):=Sr f;have n:=r.v j g.z;refine n.d ?_
 unfold Nv Nf;dsimp only;set Q:=O9 u c e (O8 b a u) (O8 b a c) (Ns b a u c);set A:=Nt u c e (O8 b a u) (O8 b a c) (Np b a u) (Ns b a u c) (N5 b a u c);have w:√Q^2=Q:=Ew f.l;field_simp[g.z,f.z];rw[w];ring
lemma Jo {c:Z} (j:0< c) (b u e f:Z) (i:0< O9 u e f (O8 c b u) (O8 c b e) (Ns c b u e)):Y (λx=>Nv c b x e f) (Ng c b u e f) u:=by
 have w:Y (O8 c b) (Np c b u) u:=K4 j b u;have G:Y (Np c b) (Nq c b u) u:=Jg j b u;have N:Y (λx=>Ns c b x e) (N5 c b u e) u:=Jm j b u e;have K:Y (λx=>N5 c b x e) (Mr c b u e) u:=Ix j b u e;have R:Y (λx=>x*f+O8 c b x) (f+Np c b u) u:=(by refine (((El u).mc f).fa w).d ?_;ring);have t:Y (λx=>f+Np c b x) (Nq c b u) u:=G.ca f;have A:Y (λx=>f+Ns c b x e) (N5 c b u e) u:=N.ca f;have y:Y (λx=>(e+x)*f+O8 c b e+O8 c b x) (f+Np c b u) u:=by have p:Y (λx=>(e+x)*f) f u:=(by refine (((El u).ca e).mc f).d ?_;ring);refine ((p.ac (O8 c b e)).fa w).d ?_;ring
 have B:Y (λx=>O9 x e f (O8 c b x) (O8 c b e) (Ns c b x e)) (Nt u e f (O8 c b u) (O8 c b e) (Np c b u) (Ns c b u e) (N5 c b u e)) u:=by exact (A.m y).d (by unfold Nt;ring)
 have F:Y (λx=>Nt x e f (O8 c b x) (O8 c b e) (Np c b x) (Ns c b x e) (N5 c b x e))
   (Nd u e f (O8 c b u) (O8 c b e) (Np c b u) (Nq c b u)
     (Ns c b u e) (N5 c b u e) (Mr c b u e)) u:=by
  have p:=K.m y;have S:=A.m t;refine (p.a S).d ?_
  unfold Nd;ring
 set Q:=O9 u e f (O8 c b u) (O8 c b e) (Ns c b u e);set g:=Nt u e f (O8 c b u) (O8 c b e) (Np c b u) (Ns c b u e) (N5 c b u e);set Quu:=Nd u e f (O8 c b u) (O8 c b e) (Np c b u) (Nq c b u) (Ns c b u e) (N5 c b u e) (Mr c b u e);have k:0<√Q:=Sr i;have r:Y (λx=>√(O9 x e f (O8 c b x) (O8 c b e) (Ns c b x e))) (g/(2*√Q)) u:=B.q i.z;have M:=t.v r k.z;have C:=R.m F;have D:Y (λx=>2*O9 x e f (O8 c b x) (O8 c b e) (Ns c b x e)*√(O9 x e f (O8 c b x) (O8 c b e) (Ns c b x e))) (3*g*√Q) u:=by
  have h:=(B.cm 2).m r;refine h.d ?_
  change 2*g*√Q+2*Q*(g/(2*√Q))=3*g*√Q;have n:√Q^2=Q:=Ew i.l;field_simp[k.z];rw[n];ring
 have H:=C.v D (by positivity);have P:=M.s H;refine P.d ?_
 unfold Ng N6;dsimp only[S8];change (Nq c b u*√Q-(f+Np c b u)*(g/(2*√Q)))/√Q^2-(((f+Np c b u)*g+(u*f+O8 c b u)*Quu)*(2*Q*√Q)-(u*f+O8 c b u)*g*(3*g*√Q))/(2*Q*√Q)^2=Nq c b u/√Q-(f+Np c b u)*g/(Q*√Q)-(u*f+O8 c b u)*Quu/(2*Q*√Q)+3*(u*f+O8 c b u)*g^2/(4*Q^2*√Q);have n:√Q^2=Q:=Ew i.l;field_simp[k.z,i.z];rw[n];ring
def Ob (c b s a d:Z):Z:= 2*∫ e in (0:Z)..(π/2),Oa c b (s+(sin e)^2*(a-s)) a d
def Nw (d c s a e:Z):Z:= 2*∫ b in (0:Z)..(π/2),(cos b)^2*Nv d c (s+(sin b)^2*(a-s)) a e
def Nh (d c s a e:Z):Z:= 2*∫ b in (0:Z)..(π/2),(cos b)^4*Ng d c (s+(sin b)^2*(a-s)) a e
lemma Ik {a b s c φ:Z} (e:s∈I a b) (d:c∈I a b):s+(sin φ)^2*(c-s)∈I a b:=by have g:0<=(sin φ)^2:=Gj _;have h:(sin φ)^2<=1:=Real.sin_sq_le_one φ;have f:s+(sin φ)^2*(c-s)=(1-(sin φ)^2)*s+(sin φ)^2*c:=(by ring);rw[f];exact ⟨by nlinarith[e.1,d.1],by nlinarith[e.2,d.2]⟩
lemma I6 {b d:Z} (h:0< b) (w:b<=1) (l:0<=d) (r:10*d/b^3<=1/100) (j:Set Z) (C:∀M∈j,3/5<=|M|):J (λp:(Z × Z) × Z=>Oa b d p.1.1 p.1.2 p.2) ((U1 ×ˢ U1) ×ˢ j)/\J (λp:(Z × Z) × Z=>Nv b d p.1.1 p.1.2 p.2) ((U1 ×ˢ U1) ×ˢ j)/\J (λp:(Z × Z) × Z=>Ng b d p.1.1 p.1.2 p.2) ((U1 ×ˢ U1) ×ˢ j):=by
 have f:∀p∈((U1 ×ˢ U1) ×ˢ j),0< O9 p.1.1 p.1.2 p.2 (O8 b d p.1.1) (O8 b d p.1.2) (Ns b d p.1.1 p.1.2):=(by intro p e;have G:=Km h w l r p.1.1;have H:=Km h w l r p.1.2;have F:=(Lf h l p.1.1 p.1.2).1;have B:|Ns b d p.1.1 p.1.2|<=1/100:=(by have K:d/b<=10*d/b^3:=(by rw[Dy h (Gx h 3)];have D:b^3<=b:=(by nlinarith only[h,w,Gj b]);nlinarith only[l,h,D]);exact F.t (K.t r));have U:=K6 e.1.1 e.1.2 (C p.2 e.2) G.1 H.1 B;linarith);have Q:K0 (λp:(Z × Z) × Z=>O8 b d p.1.1):=(K5 b d).o (Ea.o Ea);have S:K0 (λp:(Z × Z) × Z=>O8 b d p.1.2):=(K5 b d).o (E5.o Ea);have R:K0 (λp:(Z × Z) × Z=>Np b d p.1.1):=(Ji b d).o (Ea.o Ea);have y:K0 (λp:(Z × Z) × Z=>Nq b d p.1.1):=(Jj b d).o (Ea.o Ea);have T:K0 (λp:(Z × Z) × Z=>Ns b d p.1.1 p.1.2):=(Jl b d).o Ea;have P:K0 (λp:(Z × Z) × Z=>N5 b d p.1.1 p.1.2):=(Iw b d).o Ea;have N:K0 (λp:(Z × Z) × Z=>Mr b d p.1.1 p.1.2):=(Ij b d).o Ea;have i:K0 (λp:(Z × Z) × Z=>O9 p.1.1 p.1.2 p.2 (O8 b d p.1.1) (O8 b d p.1.2) (Ns b d p.1.1 p.1.2)):=(by unfold O9;fun_prop);have u:K0 (λp:(Z × Z) × Z=>Nt p.1.1 p.1.2 p.2 (O8 b d p.1.1) (O8 b d p.1.2) (Np b d p.1.1) (Ns b d p.1.1 p.1.2) (N5 b d p.1.1 p.1.2)):=(by unfold Nt;fun_prop);have A:K0 (λp:(Z × Z) × Z=>Nd p.1.1 p.1.2 p.2 (O8 b d p.1.1) (O8 b d p.1.2) (Np b d p.1.1) (Nq b d p.1.1) (Ns b d p.1.1 p.1.2) (N5 b d p.1.1 p.1.2) (Mr b d p.1.1 p.1.2)):=(by unfold Nd;fun_prop);have g:K0 (λp:(Z × Z) × Z=>√(O9 p.1.1 p.1.2 p.2 (O8 b d p.1.1) (O8 b d p.1.2) (Ns b d p.1.1 p.1.2))):=i.q;have n:K0 (λp:(Z × Z) × Z=>p.1.1*p.2+O8 b d p.1.1):=(by fun_prop);have x:K0 (λp:(Z × Z) × Z=>p.2+Np b d p.1.1):=(by fun_prop);refine ⟨?_,?_,?_⟩
 ·exact n.c.v g.c λp e=>(Sr (f p e)).z
 ·refine (x.c.v g.c λp e=>(Sr (f p e)).z).s ?_
  exact (n.m u).c.v ((Dc.m i).m g).c λp e=>by have:=f p e;positivity
 ·refine (((y.c.v g.c λp e=>(Sr (f p e)).z).s ((x.m u).c.v (i.m g).c λp e=>Fk (f p e).z (Sr (f p e)).z)).s ((n.m A).c.v ((Dc.m i).m g).c λp e=>Fk (Fk Fy (f p e).z) (Sr (f p e)).z)).a
   (((Dc.m n).m (u.k 2)).c.v ((Dc.m (i.k 2)).m g).c λp e=>Fk (Fk (by norm_num) (Fe 2 (f p e).z)) (Sr (f p e)).z)
lemma K8 {e f:Z} (g:0< e) (r:e<=1) (i:0<=f) (q:10*f/e^3<=1/100) {s b ξ:Z} (C:s∈O (1/2:Z) 1) (u:b∈U1) (K:3/5<=|ξ|):Y (λx=>Ob e f x b ξ) (Nw e f s b ξ) s/\Y (λx=>Nw e f x b ξ) (Nh e f s b ξ) s:=by
 have v:=I6 g r i q {ξ} (λz D=>by rw[Set.mem_singleton_iff] at D;rwa[D]);have l:J (λp:Z × Z=>((p.1+(sin p.2)^2*(b-p.1),b),ξ)) (U1 ×ˢ U2):=((Ea.a (((Cj.o E5).k 2).m (Dc.s Ea))).p Dc).p Dc |>.c;have n:∀p∈U1 ×ˢ U2,((p.1+(sin p.2)^2*(b-p.1),b),ξ)∈(U1 ×ˢ U1) ×ˢ {ξ}:=λp T=>⟨⟨Ik T.1 u,u⟩,Set.mem_singleton ξ⟩;have A:∀x∈O (1/2:Z) 1,∀φ∈U2,0< O9 (x+(sin φ)^2*(b-x)) b ξ (O8 e f (x+(sin φ)^2*(b-x))) (O8 e f b) (Ns e f (x+(sin φ)^2*(b-x)) b):=(by intro x j φ _;have P:=Ik (φ:=φ) (o j) u;have M:=Km g r i q (x+(sin φ)^2*(b-x));have N:=Km g r i q b;have G:|Ns e f (x+(sin φ)^2*(b-x)) b|<=1/100:=(by have R:f/e<=10*f/e^3:=(by rw[Dy g (Gx g 3)];have H:e^3<=e:=(by nlinarith only[g,r,Gj e]);nlinarith only[i,g,H]);exact (Lf g i _ _).1.t (R.t q));linarith[K6 P u K M.1 N.1 G]);have B:∀x φ:Z,Y (λy=>y+(sin φ)^2*(b-y)) ((cos φ)^2) x:=λx φ=>by
  have h:=(El x).a (((Da x b).s (El x)).cm ((sin φ)^2));refine h.d ?_
  have:=C6 φ;linarith
 refine ⟨?_,?_⟩
 ·have Q:=Hl (c:=1/2) (d:=1) (by positivity:(0:Z)<=π/2)
   (F:=λx φ=>Oa e f (x+(sin φ)^2*(b-x)) b ξ)
   (F':=λx φ=>(cos φ)^2*Nv e f (x+(sin φ)^2*(b-x)) b ξ)
   (v.1.o l n)
   (((Cn.o E5).k 2).c.m (v.2.1.o l n))
   (λx j φ w=>by
     have h:=(K7 g f _ b ξ (A x j φ w)).o x (B x φ)
     refine h.d ?_;ring)
   s C
  simpa [Ob,Nw] using Q.cm 2
 ·have S:=Hl (c:=1/2) (d:=1) (by positivity:(0:Z)<=π/2)
   (F:=λx φ=>(cos φ)^2*Nv e f (x+(sin φ)^2*(b-x)) b ξ)
   (F':=λx φ=>(cos φ)^4*Ng e f (x+(sin φ)^2*(b-x)) b ξ)
   (((Cn.o E5).k 2).c.m (v.2.1.o l n))
   (((Cn.o E5).k 4).c.m (v.2.2.o l n))
   (λx j φ w=>by
     have h:=((Jo g f _ b ξ (A x j φ w)).o x (B x φ)).cm ((cos φ)^2)
     refine h.d ?_;ring)
   s C
  simpa [Nw,Nh] using S.cm 2
lemma Ic {δ ε:Z} (w:0< δ) (u:δ<=1) (v:0<=ε) (n:10*ε/δ^3<=1/100) (d:Set Z) (t:∀A∈d,3/5<=|A|):J (λp:(Z × Z) × Z=>Ob δ ε p.1.1 p.1.2 p.2) ((U1 ×ˢ U1) ×ˢ d)/\J (λp:(Z × Z) × Z=>Nw δ ε p.1.1 p.1.2 p.2) ((U1 ×ˢ U1) ×ˢ d)/\J (λp:(Z × Z) × Z=>Nh δ ε p.1.1 p.1.2 p.2) ((U1 ×ˢ U1) ×ˢ d):=by have i:=I6 w u v n d t;let S:Set ((Z × Z) × Z):=(U1 ×ˢ U1) ×ˢ d;let b:((Z × Z) × Z) × Z->(Z × Z) × Z:=λq=>((q.1.1.1+(sin q.2)^2*(q.1.1.2-q.1.1.1),q.1.1.2),q.1.2);have l:K0 (λq:((Z × Z) × Z) × Z=>q.1.1.1):=Ea.o (Ea.o Ea);have j:K0 (λq:((Z × Z) × Z) × Z=>q.1.1.2):=E5.o (Ea.o Ea);have r:K0 (λq:((Z × Z) × Z) × Z=>q.1.2):=E5.o Ea;have f:K0 b:=((l.a (((Cj.o E5).k 2).m (j.s l))).p j).p r;have g:∀q∈S ×ˢ U2,b q∈S:=λq e=>⟨⟨Ik e.1.1.1 e.1.1.2,e.1.1.2⟩,e.1.2⟩;have x:J (λq=>Oa δ ε (b q).1.1 (b q).1.2 (b q).2) (S ×ˢ U2):=i.1.o f.c g;have z:J (λq=>(cos q.2)^2*Nv δ ε (b q).1.1 (b q).1.2 (b q).2) (S ×ˢ U2):=(((Cn.o E5).k 2).c).m (i.2.1.o f.c g);have y:J (λq=>(cos q.2)^4*Ng δ ε (b q).1.1 (b q).1.2 (b q).2) (S ×ˢ U2):=(((Cn.o E5).k 4).c).m (i.2.2.o f.c g);have h:(0:Z)<=π/2:=(by positivity);refine ⟨X.m (Hh h x),X.m (Hh h z),X.m (Hh h y)⟩
lemma Ko {b s h a:Z} (r:0< b) (p:b<=1/4) (u:1/2<=s) (g:s<=1-b/2) (i:|h|<=b/8) (d:a∈I (-(1/√2)) (1/√2)):b/10<=1-a^2-(s*a+h)^2:=by
 have q:a^2<=1/2:=(by have f:|a|<=1/√2:=Em d;have c:|a|^2<=(1/√2)^2:=Dg (G8 _) f 2;rw[sq_abs,Gy,Gw,Ew (by norm_num:(0:Z)<=2)] at c;exact c);have k:|a|<=1:=by
  have:(1/√2:Z)<=1:=by
   rw[G6 (Sr (by norm_num))]
   calc (1:Z)=√1:=Es.y
     _<=√2:=D5 (by norm_num)
  exact (Em d).t this
 have l:s<=1:=(by linarith);have m:s^2<=(1-b/2)^2:=Dg (by linarith) g 2;have n:(1+s^2)*a^2<=(1+(1-b/2)^2)/2:=(by nlinarith[Gj a]);have e:|2*s*a*h|<=b/4:=(by rw[Gq,Gq,Gq,Eo (by norm_num:(0:Z)<=2),Eo (by linarith)];have w:s*|a|<=1:=(by nlinarith[G8 a]);nlinarith[G8 h]);have v:h^2<=(b/8)^2:=(by rw[<-sq_abs];exact Dg (G8 _) i 2);have j:2*s*a*h<=b/4:=(le_abs_self _).t e;nlinarith
def Ni (k:ℕ) (s h a:Z):Z:=
 (if k=1 then a else 1)*(s*a+h)/√(1-a^2-(s*a+h)^2)
def Ol (k:ℕ) (s h a:Z):Z:=
 (if k=1 then a else 1)*(1-a^2)/((1-a^2-(s*a+h)^2)*√(1-a^2-(s*a+h)^2))
def Om (k:ℕ) (s h a:Z):Z:= a*Ol k s h a
def Oc (k:ℕ) (s h a:Z):Z:=
 3*(if k=1 then a else 1)*(1-a^2)*(s*a+h)/((1-a^2-(s*a+h)^2)^2*√(1-a^2-(s*a+h)^2))
lemma J4 (k:ℕ) {s h a:Z} (b:0<1-a^2-(s*a+h)^2):Y (λx=>Ni k x h a) (Om k s h a) s/\Y (λy=>Ni k s y a) (Ol k s h a) h:=by
 set c:=if k=1 then a else (1:Z)
 set D:=1-a^2-(s*a+h)^2;have e:0<√D:=Sr b;have m:√D^2=D:=Ew b.l;refine ⟨?_,?_⟩
 ·have i:Y (λx=>c*(x*a+h)) (c*a) s:=by
   refine ((((El s).mc a).ac h).cm c).d ?_;ring
  have g:Y (λx=>1-a^2-(x*a+h)^2) (-(2*(s*a+h)*a)) s:=by
   have j:Y (λx=>(x*a+h)^2) (2*(s*a+h)*a) s:=by
    refine ((((El s).mc a).ac h).pw 2).d ?_
    simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];ring
   simpa using j.cs (1-a^2)
  have f:=i.v (g.q b.z) e.z;refine f.d ?_
  unfold Om Ol;change (c*a*√D-c*(s*a+h)*(-(2*(s*a+h)*a)/(2*√D)))/√D^2=a*(c*(1-a^2)/(D*√D));field_simp[e.z,b.z];rw[m];dsimp only[D];ring
 ·have i:Y (λy=>c*(s*a+y)) c h:=by
   refine (((El h).ca (s*a)).cm c).d ?_;ring
  have g:Y (λy=>1-a^2-(s*a+y)^2) (-(2*(s*a+h))) h:=by
   have j:Y (λy=>(s*a+y)^2) (2*(s*a+h)) h:=by
    refine (((El h).ca (s*a)).pw 2).d ?_
    simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];ring
   simpa using j.cs (1-a^2)
  have f:=i.v (g.q b.z) e.z;refine f.d ?_
  unfold Ol;change (c*√D-c*(s*a+h)*(-(2*(s*a+h))/(2*√D)))/√D^2=c*(1-a^2)/(D*√D);field_simp[e.z,b.z];rw[m];dsimp only[D];ring
lemma Kp (k:ℕ) {s h a:Z} (b:0<1-a^2-(s*a+h)^2):Y (λx=>Ol k x h a) (a*Oc k s h a) s/\Y (λy=>Ol k s y a) (Oc k s h a) h:=by
 set c:=if k=1 then a else (1:Z)
 set D:=1-a^2-(s*a+h)^2;have f:0<√D:=Sr b;have p:√D^2=D:=Ew b.l;refine ⟨?_,?_⟩
 ·have e:Y (λx=>1-a^2-(x*a+h)^2) (-(2*(s*a+h)*a)) s:=by
   have n:Y (λx=>(x*a+h)^2) (2*(s*a+h)*a) s:=by
    refine ((((El s).mc a).ac h).pw 2).d ?_
    simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];ring
   simpa using n.cs (1-a^2)
  have i:Y (λx=>(1-a^2-(x*a+h)^2)*√(1-a^2-(x*a+h)^2)) (-(3*(s*a+h)*a*√D)) s:=by
   have j:=e.m (e.q b.z);refine j.d ?_
   change -(2*(s*a+h)*a)*√D+D*(-(2*(s*a+h)*a)/(2*√D))=-(3*(s*a+h)*a*√D);field_simp[f.z];rw[p];ring
  have g:=(Da s (c*(1-a^2))).v i (by positivity);refine g.d ?_
  unfold Oc;change (0*(D*√D)-c*(1-a^2)*-(3*(s*a+h)*a*√D))/(D*√D)^2=a*(3*c*(1-a^2)*(s*a+h)/(D^2*√D));field_simp[f.z,b.z];ring
 ·have e:Y (λy=>1-a^2-(s*a+y)^2) (-(2*(s*a+h))) h:=by
   have n:Y (λy=>(s*a+y)^2) (2*(s*a+h)) h:=by
    refine (((El h).ca (s*a)).pw 2).d ?_
    simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];ring
   simpa using n.cs (1-a^2)
  have i:Y (λy=>(1-a^2-(s*a+y)^2)*√(1-a^2-(s*a+y)^2)) (-(3*(s*a+h)*√D)) h:=by
   have j:=e.m (e.q b.z);refine j.d ?_
   change -(2*(s*a+h))*√D+D*(-(2*(s*a+h))/(2*√D))=-(3*(s*a+h)*√D);field_simp[f.z];rw[p];ring
  have g:=(Da h (c*(1-a^2))).v i (by positivity);refine g.d ?_
  unfold Oc;change (0*(D*√D)-c*(1-a^2)*-(3*(s*a+h)*√D))/(D*√D)^2=3*c*(1-a^2)*(s*a+h)/(D^2*√D);field_simp[f.z,b.z];ring
def N7 (k:ℕ) (b c s:Z):Z:=
 if s<=1-b then -(∫ a in (-(1/√2))..(1/√2),(Ni k s (O8 b c s) a-Ni k s 0 a)) else 0
def Ms (k:ℕ) (a b s:Z):Z:=
 if s<=1-a then
  -(∫ c in (-(1/√2))..(1/√2),((Om k s (O8 a b s) c+Ol k s (O8 a b s) c*Np a b s)-Om k s 0 c))
 else 0
def Mt (k:ℕ) (a c s:Z):Z:=
 if s<=1-a then
  -(∫ b in (-(1/√2))..(1/√2),((b*(b+Np a c s)*Oc k s (O8 a c s) b+(b+Np a c s)*Oc k s (O8 a c s) b*Np a c s+Ol k s (O8 a c s) b*Nq a c s)-b^2*Oc k s 0 b))
 else 0
def Lh (k:ℕ) (b a s:Z):Z:= 2*∫ v in (0:Z)..1,Ms k b a (s+v^2)
def L8 (k:ℕ) (b a s:Z):Z:= 2*∫ v in (0:Z)..1,Mt k b a (s+v^2)
lemma I3 (k:ℕ) {a:Z} (d:0< a) (b s:Z) (e:s ∉ O (1-2*a) (1-a)):N7 k a b s=0/\Ms k a b s=0/\Mt k a b s=0:=by
 have c:=Ib d b s e;unfold N7 Ms Mt
 refine ⟨?_,?_,?_⟩ <;> split_ifs <;> simp[c.1,c.2.1,c.2.2.1,Om,Ol,Oc,sq]
lemma Kq (k:ℕ) {e g:Z} (m:0< e) (M:e<=1/4) (q:0<=g) (ac:g<=e/8) {s:Z} (hs:s∈I (1/2:Z) 2):|Ms k e g s|<=1000*(10/e)^6*g/\|Mt k e g s|<=1000*(10/e)^6*g:=by
 by_cases V:s∈O (1-2*e) (1-e)
 ·have S:s∈I (1/2:Z) (1-e/2):=⟨hs.1,by linarith[V.2,m]⟩;have ae:-(1/√2:Z)<=1/√2:=(by linarith[show (0:Z)<1/√2 by positivity]);have ah:(1/√2:Z)<=1:=(by rw[G6 (Sr Gz),<-Es];exact D5 (by norm_num));set h:=O8 e g s;set p:=Np e g s;set Q:=Nq e g s;have H:=Lv m q s;have G:|h|<=e/8:=H.1.t ac;have a1:(1:Z)<=10/e:=(by rw[Ff m];linarith);have a0:∀ {x:Z},e/10<=x->e/10<=√x/\1/√x<=10/e:=λ{x} hx=>by
   have an:e/10<=√x:=(by rw[<-F5 (by positivity:(0:Z)<=e/10)];exact D5 ((by nlinarith only[m,M]:(e/10)^2<=e/10).t hx));exact ⟨an,(Dy (Sr (by linarith[hx,m])) m).r (by linarith)⟩
  have R:∀y,|y|<=e/8->∀d∈I (-(1/√2)) (1/√2),e/10<=1-d^2-(s*d+y)^2:=λy u d n=>Ko m M S.1 S.2 u n
  have v:∀d∈I (-(1/√2)) (1/√2),|d|<=1/\0<=1-d^2/\1-d^2<=1/\|if k=1 then d else (1:Z)| * (1-d^2)<=1:=λd n=>by
   have a2:|d|<=1:=(Em n).t ah;have al:d^2<=1:=by nlinarith only[sq_abs d,a2,G8 d]
   have hc:|if k=1 then d else (1:Z)|<=1:=by split_ifs;exact a2;norm_num
   exact ⟨a2,by linarith,by linarith[Gj d],by nlinarith only[hc,al,Gj d,G8 (if k=1 then d else (1:Z))]⟩
  have ad:∀ {y},|y|<=e/8->∀d∈I (-(1/√2)) (1/√2),|s*d+y|<=2:=λ{y} u d n=>(by have:|s*d|<=1:=(by rw[Gq,Eo (by linarith[hs.1])];nlinarith only[S.2,m,(v d n).1,G8 d]);linarith[this,u,M,Gb (s*d) y]);have T:∀y,|y|<=e/8->∀d∈I (-(1/√2)) (1/√2),|Ol k s y d|<=(10/e)^2/\|Oc k s y d|<=6*(10/e)^3:=λy u d n=>by
   set D:=1-d^2-(s*d+y)^2;have N:e/10<=D:=R y u d n;have A:0< D:=(by linarith);have K:0<√D:=Sr A;have ak:1/D<=10/e:=(Dy A m).r (by linarith);have ab:=(a0 N).2;have P:=v d n;refine ⟨?_,?_⟩
   ·unfold Ol;rw[Gt,Gq,Eo P.2.1,G2 (Gv A K)]
    exact ((Bc P.2.2.2 (Gv A K).l).te (by field_simp[A.z,K.z])).t
     ((Gf ak ab (by positivity) (by positivity)).te (by ring))
   ·unfold Oc;rw[Gt,Gq,Gq,Gq,Eo (by norm_num:(0:Z)<=3),Eo P.2.1,G2 (Gv (Ei A) K)]
    have b0:3*|if k=1 then d else (1:Z)| * (1-d^2)*|s*d+y|<=6:=by
     nlinarith only[P.2.2.2,ad u d n,G8 (s*d+y),G3 (G8 (if k=1 then d else (1:Z))) P.2.1]
    exact ((Bc b0 (Gv (Ei A) K).l).te (by field_simp[A.z,K.z])).t
     ((Bj (Gf (Dg (by positivity) ak 2) ab (by positivity) (by positivity)) (by norm_num)).te (by ring))
  have aq:∀d∈I (-(1/√2)) (1/√2),|Om k s h d-Om k s 0 d|<=6*(10/e)^3*g:=λd n=>by
   have b4:|Ol k s h d-Ol k s 0 d|<=6*(10/e)^3*|h|:=by
    simpa [Q3] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=λy=>Ol k s y d) (f':=λy=>Oc k s y d) (s:=I (-(e/8)) (e/8)) (C:=6*(10/e)^3) (x:=(0:Z)) (y:=h) (λy u=>((Kp k (by linarith[m,R y (Em u) d n])).2).hasDerivWithinAt)
     (λy u=>by rw[Q3];exact (T y (Em u) d n).2)
     (G1 _ _) ⟨by linarith,by linarith⟩ (Ep G)
   unfold Om;rw[<-mul_sub,Gq];exact (Gf (v d n).1 b4 (G8 _) Fh).t (by nlinarith only[H.1,G5 (by positivity:(0:Z)<=10/e) 3])
  have ao:∀d∈I (-(1/√2)) (1/√2),|Oc k s h d-Oc k s 0 d|<=200*(10/e)^6*g:=λd n=>by
   set j:=1-d^2-(s*d+h)^2;set i:=1-d^2-(s*d+0)^2;have U:e/10<=j:=R h G d n;have B:e/10<=i:=R 0 (by simp;linarith) d n;have a5:j<=1:=(by linarith[Gj d,Gj (s*d+h)]);have a6:i<=1:=(by linarith[Gj d,Gj (s*d+0)]);have ai:|j-i|<=3*g:=(by rw[show j-i=-(2*s*d+h)*h by dsimp only[j,i];ring,Gq,H0];have a3:|2*s*d+h|<=3:=(by have:|2*s*d|<=2:=(by rw[Gq,Gq,Eo Fx,Eo (by linarith[hs.1])];nlinarith only[S.2,m,(v d n).1,G8 d]);linarith[this,G,M,Gb (2*s*d) h]);nlinarith only[a3,H.1,G8 h,G8 (2*s*d+h)]);have a7:∀ {D},e/10<=D->(e/10)^2*√(e/10)<=D^2*√D:=λ{D} N=>Gf (Dg (by positivity) N 2) (D5 N) (D9 _) (Gj _);have ap:|j^2*√j-i^2*√i|<=8*g/√(e/10):=by
    have au:|√j-√i|<=3*g/(2*√(e/10)):=(Kn (by positivity:0< e/10) U B).t (Bc ai (by positivity));have ax:|j^2-i^2|<=6*g:=by rw[show j^2-i^2=(j+i)*(j-i) by ring,Gq,G2 (by linarith)];nlinarith only[a5,a6,ai,G8 (j-i)]
    have hm:=L5 (show |j^2|<=1 by rw[Eo (Gj j)];nlinarith only[U,a5,m])
     (show |√i|<=1 by rw[Eo (D9 _)];exact (D5 a6).te Es) (b₁:=√j) (a₂:=i^2)
    have h6:6*g<=6*g/√(e/10):=(Ff (Sr (by positivity))).r (by nlinarith only[q,(D5 (by linarith:e/10<=1)).te Es]);have b3:3*g/(2*√(e/10))<=2*g/√(e/10):=(Dy (by positivity) (Sr (by positivity))).r (by nlinarith only[q,D9 (e/10)]);linarith[hm,au,ax,h6,b3,show 2*g/√(e/10)+6*g/√(e/10)=8*g/√(e/10) by ring]
   have ar:|1/(j^2*√j)-1/(i^2*√i)|<=8*(10/e)^6*g:=(by have p:=L6 (by positivity:(0:Z)<(e/10)^2*√(e/10)) (a7 U) (a7 B);rw[show ((e/10)^2*√(e/10))^2=(e/10)^5 by rw[mul_pow,Ew (by positivity)];ring] at p;refine p.t ((Bc ap (by positivity)).t ?_);rw[show (8*g/√(e/10))/(e/10)^5=8*g*(1/√(e/10))*(10/e)^5 by field_simp[m.z,(Sr (by positivity:(0:Z)< e/10)).z]];exact (Bb (Bj (a0 Ha).2 (by positivity)) (by positivity)).te (by ring));have aw:|1/(i^2*√i)|<=(10/e)^3:=(by have am:0< i^2*√i:=Gv (Ei (by linarith)) (Sr (by linarith));rw[G2 (Fr.r am),Fd am];have b1:(e/10)^3<=i^2*√i:=(show (e/10)^3=(e/10)^2*(e/10) by ring).l.t (Gf (Dg (by positivity) B 2) (a0 B).1 (by positivity) (Gj i));nlinarith only[b1,show (10/e)^3*(e/10)^3=1 by field_simp[m.z],G5 (by positivity:(0:Z)<=10/e) 3]);have af:=L5 (ad G d n) aw (b₁:=1/(j^2*√j)) (a₂:=s*d+0);simp only[show (s*d+h)-(s*d+0)=h by ring] at af
   set c:=3*(if k=1 then d else (1:Z))*(1-d^2)
   have ay:|c|<=3:=by rw[show c=3*((if k=1 then d else (1:Z))*(1-d^2)) by ring,Gq,Eo (by norm_num:(0:Z)<=3),Gq,Eo (v d n).2.1];linarith[(v d n).2.2.2]
   unfold Oc
   rw[show 3*(if k=1 then d else (1:Z))*(1-d^2)*(s*d+h)/(j^2*√j)-3*(if k=1 then d else (1:Z))*(1-d^2)*(s*d+0)/(i^2*√i) =
       c*((s*d+h)*(1/(j^2*√j))-(s*d+0)*(1/(i^2*√i))) by dsimp only[c];ring,Gq]
   have av:|(s*d+h)*(1/(j^2*√j))-(s*d+0)*(1/(i^2*√i))|<=17*(10/e)^6*g:=(by linarith[af,ar,Gf (D1 a1 (by norm_num:3<=6)) H.1 (G8 h) (by positivity)]);nlinarith only[ay,av,G8 c,G8 ((s*d+h)*(1/(j^2*√j))-(s*d+0)*(1/(i^2*√i))),G3 (G5 (by positivity:(0:Z)<=10/e) 6) q]
  have a9:(10/e)^3<=(10/e)^6:=D1 a1 (by norm_num);have aa:(10/e)^4<=(10/e)^6:=D1 a1 (by norm_num);have W:0<=(10/e)^6*g:=G3 (G5 (by positivity) 6) q;have ag:|p|<=(10/e)*g:=H.2.1.t (by rw[show g/e=(1/e)*g by ring];exact Bb (by gcongr;norm_num) q);have az:|Q|<=(10/e)^2*g:=H.2.2.1.t (by rw[show g/e^2=(1/e^2)*g by ring];exact Bb (by rw[Gy];gcongr;norm_num) q);have a8:∀ {F:Z->Z},(∀d∈I (-(1/√2)) (1/√2),|F d|<=500*(10/e)^6*g)->|∫ d in (-(1/√2))..(1/√2),F d|<=1000*(10/e)^6*g:=λ{F} hF=>by have aj:=A5 (a:=-(1/√2)) (b:=1/√2) (C:=500*(10/e)^6*g) (f:=F) λd n=>(by rw[Fz ae] at n;rw[Q3];exact hF d ⟨n.1.l,n.2⟩);rw[Q3,Eo (Sn ae)] at aj;nlinarith only[aj,ah,W]
  refine ⟨?_,?_⟩
  ·unfold Ms;rw[H7 V.2.l,H0];refine a8 λd w=>?_
   rw[show (Om k s h d+Ol k s h d*p)-Om k s 0 d=(Om k s h d-Om k s 0 d)+Ol k s h d*p by ring];have a4:|Ol k s h d*p|<=(10/e)^6*g:=(by rw[Gq];nlinarith only[Gf (T h G d w).1 ag (G8 _) (by positivity),show (10/e)^2*((10/e)*g)=(10/e)^3*g by ring,a9,q]);nlinarith only[aq d w,a9,q,a4,W,Gb (Om k s h d-Om k s 0 d) (Ol k s h d*p)]
  ·unfold Mt;rw[H7 V.2.l,H0];refine a8 λd w=>?_
   rw[show (d*(d+p)*Oc k s h d+(d+p)*Oc k s h d*p+Ol k s h d*Q)-d^2*Oc k s 0 d=d^2*(Oc k s h d-Oc k s 0 d)+(2*d+p)*Oc k s h d*p+Ol k s h d*Q by ring];have as:|p|<=1:=H.2.1.t ((Fd m).r (by linarith):g/e<=1);have b2:|d^2*(Oc k s h d-Oc k s 0 d)|<=200*(10/e)^6*g:=(by rw[Gq,Eo (Gj d)];nlinarith only[show d^2<=1 by nlinarith only[sq_abs d,(v d w).1,G8 d],ao d w,G8 (Oc k s h d-Oc k s 0 d)]);have a4:|(2*d+p)*Oc k s h d*p|<=18*(10/e)^6*g:=(by rw[Gq,Gq];have a3:|2*d+p|<=3:=(by have:|2*d|<=2:=(by rw[Gq,Eo Fx];linarith[(v d w).1]);linarith[this,as,Gb (2*d) p]);have b5:|2*d+p| * |Oc k s h d|<=18*(10/e)^3:=(by linarith[Gf a3 (T h G d w).2 (G8 _) (by norm_num)]);nlinarith only[Gf b5 ag (G8 _) (by positivity),show 18*(10/e)^3*((10/e)*g)=18*(10/e)^4*g by ring,aa,q]);have b6:|Ol k s h d*Q|<=(10/e)^6*g:=(by rw[Gq];nlinarith only[Gf (T h G d w).1 az (G8 _) (by positivity),show (10/e)^2*((10/e)^2*g)=(10/e)^4*g by ring,aa,q]);linarith[b2,a4,b6,W,Gb (d^2*(Oc k s h d-Oc k s 0 d)+(2*d+p)*Oc k s h d*p) (Ol k s h d*Q),Gb (d^2*(Oc k s h d-Oc k s 0 d)) ((2*d+p)*Oc k s h d*p)]
 ·have hz:=I3 k m g s V;rw[hz.2.1,hz.2.2,abs_zero];exact ⟨by positivity,by positivity⟩
lemma L9 (k:ℕ) {b:Z} (u:0< b) (ag:b<=1/4):∃ (a3:Z),0<=a3/\∀f,0<=f->f<=b/8->J (N7 k b f) (I (1/2:Z) 2)/\J (Ms k b f) (I (1/2:Z) 2)/\J (Mt k b f) (I (1/2:Z) 2)/\(∀s∈O (1/2:Z) 2,Y (N7 k b f) (Ms k b f s) s)/\(∀s∈O (1/2:Z) 2,Y (Ms k b f) (Mt k b f s) s)/\(∀s∈I (1/2:Z) 2,|Ms k b f s|<=a3*f/\|Mt k b f s|<=a3*f):=by
 have a0:∀s∈I (1/2:Z) (1-b/2),∀h,|h|<=b/8->∀i∈I (-(1/√2)) (1/√2),b/10<=1-i^2-(s*i+h)^2:=λs j h hh i S=>Ko u ag j.1 j.2 hh S;refine ⟨1000*(10/b)^6,by positivity,λf ah a8=>?_⟩;have N:-(1/√2:Z)<=1/√2:=(by linarith[show (0:Z)<1/√2 by positivity]);have ac:∀s:Z,|O8 b f s|<=b/8:=λs=>(Lv u ah s).1.t a8;let Box:Set (Z × Z):=I (1/2:Z) (1-b/2) ×ˢ I (-(1/√2)) (1/√2);have a7:∀p∈Box,0<1-p.2^2-(p.1*p.2+O8 b f p.1)^2/\0<1-p.2^2-(p.1*p.2+0)^2:=λp r=>⟨by linarith[u,a0 p.1 r.1 _ (ac p.1) p.2 r.2],by linarith[u,a0 p.1 r.1 0 (by simp;linarith) p.2 r.2]⟩;have a5:∀ (y:Z->Z),K0 y->(∀s,|y s|<=b/8)->J (λp:Z × Z=>Ni k p.1 (y p.1) p.2) Box/\J (λp:Z × Z=>Ol k p.1 (y p.1) p.2) Box/\J (λp:Z × Z=>Om k p.1 (y p.1) p.2) Box/\J (λp:Z × Z=>Oc k p.1 (y p.1) p.2) Box:=λy ae am=>by
  have P:K0 (λp:Z × Z=>1-p.2^2-(p.1*p.2+y p.1)^2):=(Dc.s (E5.k 2)).s (((Ea.m E5).a (ae.o Ea)).k 2);have w:∀p∈Box,0<1-p.2^2-(p.1*p.2+y p.1)^2:=λp r=>by linarith[u,a0 p.1 r.1 (y p.1) (am p.1) p.2 r.2]
  have W:K0 (λp:Z × Z=>if k=1 then p.2 else (1:Z)):=by by_cases hk:k=1 <;> simp[hk] <;> fun_prop
  have a9:K0 (λp:Z × Z=>y p.1):=ae.o Ea;have af:J (λp:Z × Z=>Ol k p.1 (y p.1) p.2) Box:=by unfold Ol;exact (W.m (Dc.s (E5.k 2))).c.v (P.m P.q).c λp r=>Fk (w p r).z (Sr (w p r)).z
  refine ⟨?_,af,Df.m af,?_⟩
  ·unfold Ni;exact (W.m ((Ea.m E5).a a9)).c.v P.q.c λp r=>(Sr (w p r)).z
  ·unfold Oc;exact ((((Dc.m W).m (Dc.s (E5.k 2))).m ((Ea.m E5).a a9))).c.v ((P.k 2).m P.q).c λp r=>Fk (Fe 2 (w p r).z) (Sr (w p r)).z
 have H:=a5 (O8 b f) (K5 b f) ac;have a2:=a5 (λ_=>0) Dc (λ_=>by simp;linarith);let M:Z->Z:=λs=>-(∫ i in (-(1/√2))..(1/√2),(Ni k s (O8 b f s) i-Ni k s 0 i));let C:Z->Z:=λs=>-(∫ i in (-(1/√2))..(1/√2),((Om k s (O8 b f s) i+Ol k s (O8 b f s) i*Np b f s)-Om k s 0 i));let K:Z->Z:=λs=>-(∫ i in (-(1/√2))..(1/√2),((i*(i+Np b f s)*Oc k s (O8 b f s) i+(i+Np b f s)*Oc k s (O8 b f s) i*Np b f s+Ol k s (O8 b f s) i*Nq b f s)-i^2*Oc k s 0 i));have D:∀s ≤ 1-b/2,N7 k b f s=M s/\Ms k b f s=C s/\Mt k b f s=K s:=λs j=>by
  by_cases a4:s<=1-b
  ·simp[N7,Ms,Mt,M,C,K,a4]
  ·have hz:=Ib u f s λh=>a4 h.2.l;simp[N7,Ms,Mt,M,C,K,a4,hz.1,hz.2.1,hz.2.2.1,Om,Ol,Oc,sq]
 have U:J (λp:Z × Z=>Np b f p.1) Box:=((Ji b f).o Ea).c;have an:J (λp:Z × Z=>Nq b f p.1) Box:=((Jj b f).o Ea).c;have ab:J (λp:Z × Z=>Ni k p.1 (O8 b f p.1) p.2-Ni k p.1 0 p.2) Box:=H.1.s a2.1;have a1:J (λp:Z × Z=>(Om k p.1 (O8 b f p.1) p.2+Ol k p.1 (O8 b f p.1) p.2*Np b f p.1)-Om k p.1 0 p.2) Box:=(H.2.2.1.a (H.2.1.m U)).s a2.2.2.1;have ad:J (λp:Z × Z=>(p.2*(p.2+Np b f p.1)*Oc k p.1 (O8 b f p.1) p.2+(p.2+Np b f p.1)*Oc k p.1 (O8 b f p.1) p.2*Np b f p.1+Ol k p.1 (O8 b f p.1) p.2*Nq b f p.1)-p.2^2*Oc k p.1 0 p.2) Box:=((((Df.m (Df.a U)).m H.2.2.2).a (((Df.a U).m H.2.2.2).m U)).a (H.2.1.m an)).s ((Df.k 2).m a2.2.2.2);have V:∀ (g F:Z->Z),J F (I (1/2:Z) (1-b/2))->(∀s ≤ 1-b/2,g s=F s)->(∀s,1-b< s->g s=0)->J g (I (1/2:Z) 2):=λg F ap Q R s j=>by
  by_cases B:s<1-b/2
  ·have ao:I (1/2:Z) (1-b/2)∈𝓝[I (1/2:Z) 2] s:=by
    filter_upwards [Cr,Cs (F9 B)] with x hx1 hx2 using ⟨hx1.1,(Fo.p hx2).l⟩
   exact ((ap s ⟨j.1,B.l⟩).mn ao).e (by filter_upwards [Cs (F9 B)] with x A;exact Q x (Fo.p A).l) (Q s B.l)
  ·have T:1-b< s:=(by linarith);exact Bo.e (by filter_upwards [Cs (Eu T)] with x A;exact R x (Fu.p A)) (R s T)
 have ai:∀x i:Z,Y (λt=>t*i+O8 b f t) (i+Np b f x) x:=λx i=>(((El x).mc i).fa (K4 u f x)).d (by ring)
 have ak:∀s∈O (1/2:Z) (1-b/2),Y M (C s) s:=λs j =>
  (Hl (c:=1/2) (d:=1-b/2) N ab a1 (λx A i S=>by
    have w:=a7 (x,i) ⟨o A,S⟩;dsimp only at w;have aj:Y (λt=>Ni k t (O8 b f t) i) (Om k x (O8 b f x) i+Ol k x (O8 b f x) i*Np b f x) x:=by rw[show (λt=>Ni k t (O8 b f t) i)=(λt=>Ni k 0 (t*i+O8 b f t) i) by ext t;unfold Ni;ring_nf];exact (((J4 k (by simpa using w.1)).2).o x (ai x i)).d (by unfold Om Ol;ring_nf)
    exact aj.s (J4 k w.2).1) s j).fun_neg
 have al:∀s∈O (1/2:Z) (1-b/2),Y C (K s) s:=λs j =>
  (Hl (c:=1/2) (d:=1-b/2) N a1 ad (λx A i S=>by
    have w:=a7 (x,i) ⟨o A,S⟩;dsimp only at w;have aa:Y (λt=>Ol k t (O8 b f t) i) ((i+Np b f x)*Oc k x (O8 b f x) i) x:=by rw[show (λt=>Ol k t (O8 b f t) i)=(λt=>Ol k 0 (t*i+O8 b f t) i) by ext t;unfold Ol;ring_nf];exact (((Kp k (by simpa using w.1)).2).o x (ai x i)).d (by unfold Oc;ring_nf)
    exact (by
      unfold Om;exact (((aa.cm i).fa (aa.fm (Jg u f x))).fs (((Kp k w.2).1).cm i)).d (by ring) :
      Y (λt=>(Om k t (O8 b f t) i+Ol k t (O8 b f t) i*Np b f t)-Om k t 0 i)
        ((i*(i+Np b f x)*Oc k x (O8 b f x) i +
          (i+Np b f x)*Oc k x (O8 b f x) i*Np b f x +
          Ol k x (O8 b f x) i*Nq b f x)-i^2*Oc k x 0 i) x)) s j).fun_neg
 have a6:∀ (g g' F F':Z->Z),(∀s∈O (1/2:Z) (1-b/2),Y F (F' s) s)->(∀s ≤ 1-b/2,g s=F s/\g' s=F' s)->(∀s,1-b< s->g s=0/\g' s=0)->∀s∈O (1/2:Z) 2,Y g (g' s) s:=λg g' F F' aq Q R s j=>by
  by_cases B:s<1-b/2
  ·rw[(Q s B.l).2];exact (aq s ⟨j.1,B⟩).e (by filter_upwards [F9 B] with x A;exact (Q x (Fo.p A).l).1)
  ·have T:1-b< s:=(by linarith);rw[(R s T).2];exact (Da s (0:Z)).e (by filter_upwards [Eu T] with x A;exact (R x (Fu.p A)).1)
 have G:=λs (j:1-b< s)=>I3 k u f s λh=>(by linarith[j,h.2]);exact ⟨V _ M (Hh N ab).n (λs j=>(D s j).1) (λs j=>(G s j).1),V _ C (Hh N a1).n (λs j=>(D s j).2.1) (λs j=>(G s j).2.1),V _ K (Hh N ad).n (λs j=>(D s j).2.2) (λs j=>(G s j).2.2),a6 _ _ M C ak (λs j=>⟨(D s j).1,(D s j).2.1⟩) (λs j=>⟨(G s j).1,(G s j).2.1⟩),a6 _ _ C K al (λs j=>⟨(D s j).2.1,(D s j).2.2⟩) (λs j=>⟨(G s j).2.1,(G s j).2.2⟩),λs j=>Kq k u ag ah a8 j⟩
lemma K9 (k:ℕ) {j e:Z} (S:0< j) (al:j<=1/4) (ao:0<=e) (ad:e<=j/8) {s:Z} (C:s∈U1):∫ c in s..1,N7 k j e c/√(c-s)=2*∫ v in (0:Z)..1,N7 k j e (s+v^2):=by
 obtain ⟨_,_,ag⟩:=L9 k S al;have N:=(ag e ao ad).1
 by_cases a7:s=1
 ·rw[a7,Aw];have hz:∀v∈uIcc (0:Z) 1,N7 k j e (1+v^2)=0:=λv _=>(I3 k S e _ λh=>by nlinarith[h.2,Gj v]).1;rw[Au hz];simp
 have r:s<1:=E6 C.2 a7;have A:0<√(1-s):=Sr (Sp r);have K:√(1-s)<=1:=by
  calc √(1-s)<=√1:=D5 (by linarith[C.1])
    _=1:=Es
 have ah:∫ v in √(1-s)..(1:Z),N7 k j e (s+v^2)=0:=by
  have hz:∀v∈uIcc (√(1-s)) (1:Z),N7 k j e (s+v^2)=0:=λv p=>by rw[G7 K] at p;have aq:1<=s+v^2:=(by have h1:1-s<=v^2:=(by have:=Dg A.l p.1 2;rwa[Ew (Sp r).l] at this);linarith);exact (I3 k S e _ λh=>by linarith[h.2]).1
  rw[Au hz];simp
 have P:J (λv:Z=>N7 k j e (s+v^2)) U0:=N.o (X.a (Dq.k 2)) λv p=>⟨by linarith[C.1,Gj v],by nlinarith[C.2,p.1,p.2]⟩;have ac:∫ v in (0:Z)..1,N7 k j e (s+v^2)=∫ v in (0:Z)..√(1-s),N7 k j e (s+v^2):=(by rw[<-A8 ((P.u (Cg K)).i A.l) ((P.u (Cp A.l)).i K),ah,S6]);rw[ac];have am:∀F,0< F->F<√(1-s)->∫ c in (s+F^2)..1,N7 k j e c/√(c-s)=2*∫ v in F..√(1-s),N7 k j e (s+v^2):=by
  intro F W a4;let D:Z->Z:=λv=>s+v^2;let a1:Z->Z:=λv=>2*v;have af:∀v:Z,Y D (a1 v) v:=λv=>(by have h:=((El v).pw 2).ca s;refine h.d ?_;simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];ring);have aj:J (λc=>N7 k j e c/√(c-s)) (D '' uIcc F √(1-s)):=by
   refine ContinuousOn.u (s:={x:Z | x∈U1/\s< x}) ?_ (λx w=>by
     obtain ⟨v,p,rfl⟩:=w;rw[G7 a4.l] at p
     exact ⟨⟨by nlinarith[C.1,Gj v],by
       have:v^2<=1-s:=by have:=Dg (W.l.t p.1) p.2 2;rwa[Ew (Sp r).l] at this
       linarith⟩,by dsimp only[D];nlinarith[W,p.1]⟩)
   refine (N.u λx w=>⟨w.1.1,by linarith[w.1.2]⟩).v ((Dq.s X).q) λx w=>(Sr (Sp w.2)).z
  have a5:=Ae (f:=D) (f':=a1) (g:=λc=>N7 k j e c/√(c-s)) (a:=F) (b:=√(1-s)) (λv _=>af v) (by fun_prop) aj;have ab:D (√(1-s))=1:=(by dsimp only[D];rw[Ew (Sp r).l];ring);rw[ab] at a5;rw[<-a5,<-Al];refine Au λv p=>?_
  rw[G7 a4.l] at p;have a3:0< v:=W.tl p.1;dsimp only[S1,D,a1];rw[show s+v^2-s=v^2 by ring,F5 a3.l];field_simp[a3.z]
 have R:I0 (λc=>N7 k j e c/√(c-s)) V0 s 1:=by
  obtain ⟨M,hM⟩:=(Er (a:=(1/2:Z)) (b:=2)).b N;have ai:0<=max M 0:=Ev _ _;refine ((He r.l).cm (max M 0)).mf ?_ ?_
  ·have hc:J (λc=>N7 k j e c/√(c-s)) (O s 1):=
    (N.u λx w=>⟨C.1.t w.1.l,by linarith[w.2]⟩).v ((Dq.s X).q) λx w=>(Sr (Sp w.1)).z
   have ap:V0.restrict (uIoc s 1)=V0.restrict (O s 1):=(by rw[Fz r.l];exact Bh Ej.y);rw[ap];exact hc.ae D4
  ·filter_upwards [Dz Ct] with c a0;rw[Fz r.l] at a0;have ar:|N7 k j e c|<=max M 0:=by
    have:=hM c ⟨C.1.t a0.1.l,by linarith[a0.2]⟩;rw[Q3] at this;exact this.t (Fn _ _)
   simp only[Q3];rw[Gt,Eo (D9 _),Eo (G3 ai (by positivity))]
   calc |N7 k j e c| / √(c-s)<=max M 0/√(c-s):=by gcongr
     _=max M 0*(1/√(c-s)):=by ring
 let m:ℕ->Z:=λn=>√(1-s)/(n+2:Z);have G:∀n,0< m n:=λn=>(by dsimp only[m];positivity);have H:∀n,m n<√(1-s):=λn=>(by dsimp only[m];have h1:(1:Z)<(n+2:Z):=(by exact_mod_cast Db (Ex n));exact div_lt_self A h1);have a2:T0 m Hb (𝓝 0):=Cu.div_atTop (B9.atTop_add Cu);have aa:J (λz=>∫ c in s..z,N7 k j e c/√(c-s)) (I s 1):=(by have h:=A7 R Ek;rwa[G7 r.l] at h);have Q:I0 (λv=>N7 k j e (s+v^2)) V0 0 (√(1-s)):=(P.u (Cg K)).i A.l;have a8:J (λz=>∫ v in (0:Z)..z,N7 k j e (s+v^2)) (I 0 (√(1-s))):=(by have h:=A7 Q Ek;rwa[G7 A.l] at h);have a6:T0 (λn=>∫ c in (s+(m n)^2)..1,N7 k j e c/√(c-s)) Hb (𝓝 (∫ c in s..1,N7 k j e c/√(c-s))):=by
  have ak:T0 (λn=>s+(m n)^2) Hb (𝓝 s):=by simpa using Cu.a (a2.k 2)
  have B:∀n,s+(m n)^2∈I s 1:=λn =>
   ⟨by linarith[Gj (m n)],by
     have:(m n)^2<=1-s:=by have:=Dg (G n).l (H n).l 2;rwa[Ew (Sp r).l] at this
     linarith⟩
  have h0:T0 (λn=>∫ c in s..(s+(m n)^2),N7 k j e c/√(c-s)) Hb (𝓝 0):=(by have h:=(aa s (Li r.l)).td.o (A0 _ ak (Cd B));simpa [S1] using h);have U:∀n,∫ c in (s+(m n)^2)..1,N7 k j e c/√(c-s)=(∫ c in s..1,N7 k j e c/√(c-s))-∫ c in s..(s+(m n)^2),N7 k j e c/√(c-s):=λn=>(by have V:=R.ms (by rw[G7 (B n).1,G7 r.l];exact Cg (B n).2);have T:=R.ms (by rw[G7 (B n).2,G7 r.l];exact Cp (B n).1);linarith[A8 V T]);simpa [U] using Cu.s h0
 have an:T0 (λn=>2*∫ v in m n..√(1-s),N7 k j e (s+v^2)) Hb (𝓝 (2*∫ v in (0:Z)..√(1-s),N7 k j e (s+v^2))):=by have B:∀n,m n∈I (0:Z) (√(1-s)):=λn=>⟨(G n).l,(H n).l⟩;have h0:T0 (λn=>∫ v in (0:Z)..m n,N7 k j e (s+v^2)) Hb (𝓝 0):=(by have h:=(a8 0 (Li A.l)).td.o (A0 _ a2 (Cd B));simpa [S1] using h);have U:∀n,∫ v in m n..√(1-s),N7 k j e (s+v^2)=(∫ v in (0:Z)..√(1-s),N7 k j e (s+v^2))-∫ v in (0:Z)..m n,N7 k j e (s+v^2):=λn=>(by have V:=Q.ms (by rw[G7 (G n).l,G7 A.l];exact Cg (H n).l);have T:=Q.ms (by rw[G7 (H n).l,G7 A.l];exact Cp (G n).l);linarith[A8 V T]);simpa [U] using (Cu.s h0).cm 2
 have a9:(λn=>∫ c in (s+(m n)^2)..1,N7 k j e c/√(c-s))=(λn=>2*∫ v in m n..√(1-s),N7 k j e (s+v^2)):=funext λn=>am (m n) (G n) (H n);rw[a9] at a6;exact Co a6 an
lemma Iy (k:ℕ) {i:Z} (t:0< i) (B:i<=1/4):∃ (C_Rt:Z),0<=C_Rt/\∀g,0<=g->g<=i/8->J (Lh k i g) U1/\J (L8 k i g) U1/\(∀s∈O (1/2:Z) 1,Y (λx=>∫ H in x..1,N7 k i g H/√(H-x)) (Lh k i g s) s)/\(∀s∈O (1/2:Z) 1,Y (Lh k i g) (L8 k i g s) s)/\(∀s∈I (1-i) 1,Lh k i g s=0/\L8 k i g s=0)/\(∀s∈U1,|Lh k i g s|<=C_Rt*g/\|L8 k i g s|<=C_Rt*g):=by
 obtain ⟨w,W,K⟩:=L9 k t B;refine ⟨2*w,by positivity,λg F A=>?_⟩;obtain ⟨P,Q,M,R,N,D⟩:=K g F A;have r:∀p∈U1 ×ˢ U0,p.1+p.2^2∈I (1/2:Z) 2:=λp u=>⟨by linarith[u.1.1,Gj p.2],by nlinarith[u.1.2,u.2.1,u.2.2]⟩;have z:∀x∈O (1/2:Z) 1,∀v∈U0,x+v^2∈O (1/2:Z) 2:=λx q v j=>⟨by linarith[q.1,Gj v],by nlinarith[q.2,j.1,j.2]⟩;have T:J (λp:Z × Z=>N7 k i g (p.1+p.2^2)) (U1 ×ˢ U0):=P.o (D7.a (Df.k 2)) r;have y:J (λp:Z × Z=>Ms k i g (p.1+p.2^2)) (U1 ×ˢ U0):=Q.o (D7.a (Df.k 2)) r;have G:J (λp:Z × Z=>Mt k i g (p.1+p.2^2)) (U1 ×ˢ U0):=M.o (D7.a (Df.k 2)) r;refine ⟨X.m (Hh Fh y),X.m (Hh Fh G),?_,?_,?_,?_⟩
 ·intro s n
  have V:=(Hl (c:=1/2) (d:=1) Fh T y
    (λx q v j=>by
      simpa using (R (x+v^2) (z x q v j)).o x ((El x).ac (v^2)))
    s n).cm 2
  refine V.e ?_
  filter_upwards [F8 n.1 n.2] with x q;exact K9 k t B F A (o q)
 ·intro s n
  exact (Hl (c:=1/2) (d:=1) Fh y G
    (λx q v j=>by
      simpa using (N (x+v^2) (z x q v j)).o x ((El x).ac (v^2)))
    s n).cm 2
 ·intro s n;have S:∀v∈uIcc (0:Z) 1,Ms k i g (s+v^2)=0:=λv _=>(I3 k t g _ λh=>by linarith[n.1,h.2,Gj v]).2.1;have U:∀v∈uIcc (0:Z) 1,Mt k i g (s+v^2)=0:=λv _=>(I3 k t g _ λh=>by linarith[n.1,h.2,Gj v]).2.2;unfold Lh L8;rw[Au S,Au U];simp
 ·intro s n;refine ⟨?_,?_⟩
  ·unfold Lh;rw[Gq,Eo (by norm_num:(0:Z)<=2)];have h:=A5 (a:=(0:Z)) (b:=1) (C:=w*g) (f:=λv=>Ms k i g (s+v^2)) λv j=>by
     rw[Fz Fh] at j;rw[Q3];exact (D (s+v^2) (r (s,v) ⟨n,⟨j.1.l,j.2⟩⟩)).1
   simp only[Q3,S7,abs_one,mul_one] at h;linarith
  ·unfold L8;rw[Gq,Eo (by norm_num:(0:Z)<=2)];have h:=A5 (a:=(0:Z)) (b:=1) (C:=w*g) (f:=λv=>Mt k i g (s+v^2)) λv j=>by
     rw[Fz Fh] at j;rw[Q3];exact (D (s+v^2) (r (s,v) ⟨n,⟨j.1.l,j.2⟩⟩)).2
   simp only[Q3,S7,abs_one,mul_one] at h;linarith
def x0 (s:Z):Z:=1/√(1+s^2)
def w0 (s:Z):Z:=-s/((1+s^2)*√(1+s^2))
def Ox (s:Z):Z:=(2*s^2-1)/((1+s^2)^2*√(1+s^2))
lemma Nx:x0 1=1/√2:=by unfold x0;norm_num
lemma Lj (s:Z):Y x0 (w0 s) s:=by
 have a:0<1+s^2:=(by positivity);have f:√(1+s^2)^2=1+s^2:=Ew a.l;have b:0<√(1+s^2):=Sr a;have c:Y (λx:Z=>1+x^2) (2*s) s:=by
  refine ((El s).pw 2).ca 1 |>.d ?_
  simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];ring
 have e:=(Da s (1:Z)).v (c.q a.z) b.z;refine e.d ?_
 unfold w0;field_simp[b.z,a.z];rw[f];ring
lemma Lk (s:Z):Y w0 (Ox s) s:=by
 have a:0<1+s^2:=(by positivity);have g:√(1+s^2)^2=1+s^2:=Ew a.l;have b:0<√(1+s^2):=Sr a;have c:Y (λx:Z=>1+x^2) (2*s) s:=by
  refine ((El s).pw 2).ca 1 |>.d ?_
  simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];ring
 have e:Y (λx:Z=>(1+x^2)*√(1+x^2)) (3*s*√(1+s^2)) s:=by
  refine (c.m (c.q a.z)).d ?_
  field_simp[b.z];rw[g];ring
 have f:=(El s).n.v e (Gv a b).z;refine f.d ?_
 unfold Ox;simp only[Sb,id_eq];field_simp[b.z,a.z];ring
lemma Mu {s:Z} (a:s∈U1):7/10<=x0 s/\x0 s<=9/10/\-1<=w0 s/\w0 s<=-1/8:=by
 have d:5/4<=1+s^2/\1+s^2<=2:=⟨by nlinarith[a.1],by nlinarith[a.1,a.2]⟩;have c:0<1+s^2:=(by linarith[d.1]);have b:0<√(1+s^2):=Sr c;have g:√(1+s^2)<=10/7:=(by rw[show (10/7:Z)=√((10/7:Z)^2) from (F5 (by norm_num)).y];exact D5 (by linarith[d.2]));have f:10/9<=√(1+s^2):=(by rw[show (10/9:Z)=√((10/9:Z)^2) from (F5 (by norm_num)).y];exact D5 (by linarith[d.1]));refine ⟨?_,?_,?_,?_⟩
 ·unfold x0;rw[Ff b];linarith
 ·unfold x0;rw[Fd b];linarith
 ·unfold w0;have e:1<=(1+s^2)*√(1+s^2):=(by nlinarith);rw[Ff (Gv c b)];nlinarith[a.2]
 ·unfold w0;have e:(1+s^2)*√(1+s^2)<=4:=(by nlinarith);rw[Fd (Gv c b)];nlinarith[a.1]
lemma Hp {a:Z} (a3:0<=a) (aa:a<=1):∫ u in (-a)..a,u^2/√(1-u^2)=arcsin a-a*√(1-a^2):=by
 by_cases w:a=0
 ·rw[w];simp
 have P:0< a:=E6 a3 (Ne.y w);let H:Z->Z:=λu=>(arcsin u-u*√(1-u^2))/2;have S:∀u∈O (-1:Z) 1,Y H (u^2/√(1-u^2)) u:=by
  intro u e;have t:0<1-u^2:=(by nlinarith[e.1,e.2]);have a4:√(1-u^2)^2=1-u^2:=Ew t.l;have hs:0<√(1-u^2):=Sr t;have a1:u≠1:=e.2.ne;have U:u≠-1:=e.1.z;have a0:Y arcsin (1/√(1-u^2)) u:=By U a1;have T:Y (λx:Z=>1-x^2) (-2*u) u:=by
   refine ((El u).pw 2).cs 1 |>.d ?_
   simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];ring
  have K:=(El u).m (T.q t.z);refine ((a0.s K).dc 2).d ?_
  simp only[id_eq];field_simp[hs.z];rw[a4];ring
 have C:∀b,0< b->b<1->∫ u in (-b)..b,u^2/√(1-u^2)=arcsin b-b*√(1-b^2):=by
  intro b ad a7;have g:J (λu:Z=>u^2/√(1-u^2)) (I (-b) b):=(Dq.k 2).v ((X.s (Dq.k 2)).q) λu e=>(Sr (by nlinarith[e.1,e.2,a7])).z
  rw[A9
    (λu e=>S u (by rw[G7 (by linarith)] at e;exact ⟨by linarith[e.1],by linarith[e.2]⟩))
    (g.i (by linarith))]
  dsimp only[H];rw[Real.arcsin_neg,neg_sq];ring
 by_cases B:a<1
 ·exact C a P B
 have N:a=1:=Fg aa (F4 B);rw[N,show (1:Z)-1^2=0 by ring,Eb,Sd,S7,Real.arcsin_one];have r:I0 (λu:Z=>u^2/√(1-u^2)) V0 (-1) 1:=by
  have V:=Ho (a:=(-1:Z)) (b:=1) (by norm_num) (F:=λ_=>(1:Z)) X;refine V.mf ?_ ?_
  ·have g:J (λu:Z=>u^2/√(1-u^2)) (O (-1) 1):=
    (Dq.k 2).v ((X.s (Dq.k 2)).q) λu e=>(Sr (by nlinarith[e.1,e.2])).z
   have a8:V0.restrict (uIoc (-1:Z) 1)=V0.restrict (O (-1:Z) 1):=(by rw[Fz (by norm_num)];exact Bh Ej.y);rw[a8];exact g.ae D4
  ·filter_upwards [Dz Ct] with u e;rw[Fz (by norm_num)] at e
   by_cases G:u=1
   ·rw[G];simp[Real.sqrt_zero]
   ·have ab:u<1:=E6 e.2 G;have W:1-u^2=(u - -1)*(1-u):=(by ring);have p:0<√(u - -1)*√(1-u):=Gv (Sr (by linarith[e.1])) (Sr (by linarith));rw[W,Et (by linarith[e.1])];simp only[Q3];rw[Eo (Ge (Gj u) p.l),Eo (Ge Fh p.l)];exact Bc (by nlinarith[e.1,e.2]) p.l
 let c:ℕ->Z:=λn=>1-1/(n+2:Z);have f:∀n,0< c n/\c n<1:=λn=>(by have h2:(2:Z)<=(n+2:Z):=(by exact_mod_cast Nat.le_add_left 2 n);have h1:0<1/(n+2:Z):=(by positivity);have ac:1/(n+2:Z)<=1/2:=Bl Fh (by norm_num) h2;dsimp only[c];exact ⟨by linarith,by linarith⟩);have j:T0 c Hb (𝓝 1):=by have h0:T0 (λn:ℕ=>(1:Z)/(n+2:Z)) Hb (𝓝 0):=Cu.div_atTop (B9.atTop_add Cu);simpa [c] using Cu.s h0
 have A:J (λz=>∫ u in (-1:Z)..z,u^2/√(1-u^2)) (I (-1) 1):=(by have h:=A7 r Ek;rwa[G7 (by norm_num:(-1:Z)<=1)] at h);have D:T0 (λn=>∫ u in (-c n)..c n,u^2/√(1-u^2)) Hb (𝓝 (∫ u in (-1:Z)..1,u^2/√(1-u^2))):=by
  have M:T0 (λn=>∫ u in (-1:Z)..c n,u^2/√(1-u^2)) Hb (𝓝 (∫ u in (-1:Z)..1,u^2/√(1-u^2))):=by have h:=(A 1 (Ri (by norm_num))).td.o (A0 _ j (Cd λn=>⟨by linarith[(f n).1],(f n).2.l⟩));simpa [S1] using h
  have Q:T0 (λn=>∫ u in (-1:Z)..(-c n),u^2/√(1-u^2)) Hb (𝓝 0):=by have h:=(A (-1) (Li (by norm_num))).td.o (A0 _ j.n (Cd λn=>⟨by linarith[(f n).2],by linarith[(f n).1]⟩));simpa [S1] using h
  have a6:∀n,∫ u in (-c n)..c n,u^2/√(1-u^2)=(∫ u in (-1:Z)..c n,u^2/√(1-u^2))-∫ u in (-1:Z)..(-c n),u^2/√(1-u^2):=λn=>by have a9:I0 (λu:Z=>u^2/√(1-u^2)) V0 (-1) (-c n):=r.ms (by rw[G7 (by linarith[(f n).2]),G7 (by norm_num)];exact Cg (by linarith[(f n).1]));have a5:I0 (λu:Z=>u^2/√(1-u^2)) V0 (-c n) (c n):=r.ms (by rw[G7 (by linarith[(f n).1]),G7 (by norm_num)];exact E8 (by linarith[(f n).2]) (f n).2.l);linarith[A8 a9 a5]
  simpa [a6] using M.s Q
 have a2:T0 (λn=>arcsin (c n)-c n*√(1-(c n)^2)) Hb (𝓝 (π/2)):=by have g:K0 (λz:Z=>arcsin z-z*√(1-z^2)):=C0.s (Ef.m (Dc.s (Ef.k 2)).q);have h:=(g.td 1).o j;simpa [S1,Real.arcsin_one] using h
 have R:(λn=>∫ u in (-c n)..c n,u^2/√(1-u^2))=(λn=>arcsin (c n)-c n*√(1-(c n)^2)):=funext λn=>C (c n) (f n).1 (f n).2;rw[R] at D;exact Co D a2
def On (k:ℕ) (s:Z):Z:=
 if k=1 then
  (s/((1+s^2)*√(1+s^2)))*(π/2-arcsin √((1+s^2)/2)+√((1+s^2)/2)*√((1-s^2)/2))
 else 0
lemma Jp (k:ℕ):J (On k) U1:=by
 unfold On
 split_ifs
 ·have c:∀s∈U1,(1+s^2)*√(1+s^2)≠0:=λs _=>(by positivity);refine (Dq.v ((X.a (Dq.k 2)).m ((X.a (Dq.k 2)).q)) c).m ?_
  have b:J (λs:Z=>√((1+s^2)/2)) U1:=(by fun_prop);have d:J (λs:Z=>√((1-s^2)/2)) U1:=(by fun_prop);exact (X.s (C0.cc b)).a (b.m d)
 ·exact X
lemma Ka (k:ℕ) {s a:Z} (A:0< s) (x:0<=a) (n:a<=x0 s):∫ d in (-a)..a,Ni k s 0 d=if k=1 then (s/((1+s^2)*√(1+s^2)))*(arcsin (a*√(1+s^2))-(a*√(1+s^2))*√(1-a^2*(1+s^2))) else 0:=by
 split_ifs with m
 ·have e:0<1+s^2:=(by positivity);have g:0<√(1+s^2):=Sr e;have p:a*√(1+s^2)<=1:=(by unfold x0 at n;rwa[Ff g] at n);have q:0<=a*√(1+s^2):=G3 x g.l;have r:∀d:Z,Ni k s 0 d=(s/((1+s^2)*√(1+s^2)))*((√(1+s^2)*d)^2/√(1-(√(1+s^2)*d)^2))*√(1+s^2):=by
   intro d;unfold Ni;rw[H7 m];have h:√(1+s^2)^2=1+s^2:=Ew e.l;have w:1-(√(1+s^2)*d)^2=1-d^2-(s*d+0)^2:=(by rw[mul_pow,h];ring);rw[w,mul_pow,h];field_simp[e.z,g.z];ring
  have j:=(intervalIntegral.integral_comp_mul_left (a:=-a) (b:=a) (f:=λu=>u^2/√(1-u^2)) (c:=√(1+s^2))) g.z;rw[show √(1+s^2)*(-a)=-(a*√(1+s^2)) by ring,show √(1+s^2)*a=a*√(1+s^2) by ring,Hp q p,S4] at j;have v:∫ d in (-a)..a,Ni k s 0 d=(s/(1+s^2))*∫ d in (-a)..a,(√(1+s^2)*d)^2/√(1-(√(1+s^2)*d)^2):=by
   rw[<-Al];refine Au λd _=>?_
   rw[r d];field_simp[e.z,g.z]
  rw[v,j];have h:(a*√(1+s^2))^2=a^2*(1+s^2):=(by rw[mul_pow,Ew e.l]);rw[h];field_simp[e.z,g.z]
 ·have t:∀d:Z,Ni k s 0 (-d)=-Ni k s 0 d:=λd=>by
   unfold Ni;simp only[if_neg m,Sc,S6,mul_neg,neg_sq];ring
  have i:=Ao (a:=-a) (b:=a) (f:=λd=>Ni k s 0 d);simp only[neg_neg] at i;have y:∫ d in (-a)..a,Ni k s 0 (-d)=-(∫ d in (-a)..a,Ni k s 0 d):=by rw[<-B4];exact Au λd _=>t d
  linarith[i,y]
def Od (k:ℕ) (δ ε s a x y b c:Z):Z:=
 -((if k=1 then -x else 1)*Oa δ ε s a (-x)*b+(if k=1 then y else 1)*Oa δ ε s a y*c)
def Oe (k:ℕ) (c b s a x y d e:Z):Z:=
 -((if k=1 then -x else 1)*Ob c b s a (-x)*d+(if k=1 then y else 1)*Ob c b s a y*e)
def Ny (k:ℕ) (c b s a x y wp1 wp2:Z):Z:=
 -((if k=1 then -x else 1)*Nw c b s a (-x)*wp1+(if k=1 then y else 1)*Nw c b s a y*wp2)
def Nj (k:ℕ) (c b s a x y d e:Z):Z:=
 -((if k=1 then -x else 1)*Nh c b s a (-x)*d+(if k=1 then y else 1)*Nh c b s a y*e)
lemma Iz (k:ℕ) {s:Z} (i:s∈Ico (1/2:Z) 1):∫ e in s..1,Od k 1 0 s e (x0 e) (x0 e) (w0 e) (w0 e)/√(e-s)=On k s:=by
 have V:0< s:=(by linarith[i.1]);have C:0<1+s^2:=(by positivity);have a3:0<1/√2:=(by positivity);have W:∀t:Z,x0 t^2*(1+t^2)=1:=λt=>(by unfold x0;rw[Gy,Gw,Ew (by positivity)];field_simp[(by positivity:1+t^2≠0)]);have a2:∀t∈I s 1,1/√2<=x0 t:=λt ht=>(by unfold x0;rw[Dy (Sr (by norm_num)) (Sr (by positivity))];simp only[Sc];exact D5 (by nlinarith[i.1,ht.1,ht.2]));have a4:1/√2<=x0 s:=a2 s ⟨Ha,i.2.l⟩
 have h1:∫ d in (-x0 s)..(x0 s),Ni k s 0 d=if k=1 then π*s/(2*(1+s^2)*√(1+s^2)) else 0:=by
  rw[Ka k V (by linarith) Ha];split_ifs
  ·have ao:x0 s*√(1+s^2)=1:=(by unfold x0;field_simp[(Sr C).z]);rw[ao,W s,Sf,Eb,Sd,S7,Real.arcsin_one];field_simp[C.z,(Sr C).z]
  ·rfl
 have G:∫ d in (-(1/√2))..(1/√2),Ni k s 0 d=if k=1 then (s/((1+s^2)*√(1+s^2)))*(arcsin √((1+s^2)/2)-√((1+s^2)/2)*√((1-s^2)/2)) else 0:=by
  rw[Ka k V a3.l a4];split_ifs
  ·rw[show 1/√2*√(1+s^2)=√((1+s^2)/2) by rw[Eh C.l];ring,
      show 1-(1/√2)^2*(1+s^2)=(1-s^2)/2 by rw[Gy,Gw,Ew (by norm_num:(0:Z)<=2)];ring]
  ·rfl
 have a5:J (λd=>Ni k s 0 d) (O (-x0 s) (x0 s)):=by
  unfold Ni
  have b4:K0 (λd:Z=>if k=1 then d else (1:Z)):=by split_ifs <;> fun_prop
  refine (b4.m ((Dc.m Ef).a Dc)).c.v ((X.s (Dq.k 2)).s (((X.m Dq).a X).k 2)).q
   λd D=>(Sr (by
     have G:=sq_lt_sq' (by linarith[D.1]) D.2
     unfold x0 at G;rw[Gy,Gw,Ew C.l] at G;linarith[(lt_div_iff₀' C).p G])).z
 have a0:I0 (λd=>Ni k s 0 d) V0 (-x0 s) (x0 s):=by
  refine (Ho (a:=-x0 s) (b:=x0 s) (by linarith) (F:=λ_=>(2:Z)) X).mf ?_ ?_
  ·rw[show V0.restrict (uIoc (-x0 s) (x0 s))=V0.restrict (O (-x0 s) (x0 s)) by
      rw[Fz (by linarith)];exact Bh Ej.y]
   exact a5.ae D4
  ·filter_upwards [Dz Ct] with d D;rw[Fz (by linarith)] at D
   by_cases he:d=x0 s
   ·subst he;unfold Ni;rw[show 1-x0 s^2-(s*x0 s+0)^2=0 by nlinarith[W s],Eb];simp
   ·have b6:d< x0 s:=E6 D.2 he;have au:1-d^2-(s*d+0)^2=(1+s^2)*((d - -x0 s)*(x0 s-d)):=(by nlinarith[W s]);have R:0<√(d - -x0 s)*√(x0 s-d):=Gv (Sr (by linarith[D.1])) (Sr (by linarith));have aq:1<=√(1+s^2):=Real.le_sqrt_of_sq_le (by nlinarith[Gj s]);have ah:|d|<=1:=Em ⟨by linarith[D.1,(Mu ⟨i.1,i.2.l⟩).2.1],by linarith[D.2,(Mu ⟨i.1,i.2.l⟩).2.1]⟩
    have as:|(if k=1 then d else (1:Z))*(s*d+0)|<=2:=by
     rw[S6,Gq,Gq,G2 V]
     have hc:|if k=1 then d else (1:Z)|<=1:=by split_ifs;exact ah;norm_num
     nlinarith only[hc,show s*|d|<=1 by nlinarith only[i.1,i.2,ah,G8 d],G8 (if k=1 then d else (1:Z)),G3 V.l (G8 d)]
    unfold Ni;rw[au,Et C.l,Et (by linarith[D.1])];simp only[Q3];rw[Gt,G2 (Gv (Sr C) R),G2 (Gr Gz R),Dy (Gv (Sr C) R) R];nlinarith[as,aq,R]
 let B:Z->Z:=λe=>Od k 1 0 s e (x0 e) (x0 e) (w0 e) (w0 e)/√(e-s);have Q:∀ {u v:Z},-x0 s<=u->u<=v->v<=x0 s->∫ d in u..v,Ni k s 0 d=(∫ d in (-x0 s)..v,Ni k s 0 d)-∫ d in (-x0 s)..u,Ni k s 0 d:=λ{u v} h1 G h3=>by
  linarith[A8 (a:=-x0 s) (b:=u) (c:=v)
    (a0.ms (by rw[G7 h1,G7 (by linarith)];exact Cg (G.t h3)))
    (a0.ms (by rw[G7 G,G7 (by linarith)];exact E8 h1 h3))]
 have H:K0 x0:=B8.r λt=>(Lj t).ct;have N:K0 w0:=B8.r λt=>(Lk t).ct;have am:∀A,0< A->A<1-s->(∫ d in (-x0 (s+A))..(-(1/√2)),Ni k s 0 d)+(∫ d in (1/√2)..(x0 (s+A)),Ni k s 0 d)=∫ e in (s+A)..1,B e:=λA al b5=>by
  have a7:s+A<=1:=(by linarith);have af:∀e∈I (s+A) 1,x0 e< x0 s:=λe j=>(by unfold x0;exact Bx Gp (Sr (by positivity)) (D0 (by positivity) (by nlinarith[i.1,j.1,al])));have a9:J (λd=>Ni k s 0 d) (x0 '' uIcc (s+A) 1):=a5.u λd ⟨e,j,hEq⟩=>(by subst hEq;rw[G7 a7] at j;exact ⟨by linarith[(Mu ⟨by linarith[i.1,j.1],j.2⟩).1,a3],af e j⟩);have a8:J (λd=>Ni k s 0 d) ((λe=>-x0 e) '' uIcc (s+A) 1):=a5.u λd ⟨e,j,hEq⟩=>(by subst hEq;rw[G7 a7] at j;exact ⟨neg_lt_neg (af e j),by linarith[(Mu ⟨by linarith[i.1,j.1],j.2⟩).1,a3]⟩);have hR:=Ae (f:=x0) (f':=w0) (g:=λd=>Ni k s 0 d) (a:=s+A) (b:=1) (λe _=>Lj e) N.c a9;rw[Nx,Ax (1/√2) (x0 (s+A))] at hR;have hL:=Ae (f:=λe=>-x0 e) (f':=λe=>-w0 e) (g:=λd=>Ni k s 0 d) (a:=s+A) (b:=1) (λe _=>(Lj e).n) N.n.c a8;rw[Nx] at hL;dsimp only[S1] at hR hL;have ax:I0 (λe=>Ni k s 0 (-x0 e)*-w0 e) V0 (s+A) 1:=((a8.o H.n.c λe j=>Set.mem_image_of_mem _ j).m N.n.c).ii;have az:I0 (λe=>-(Ni k s 0 (x0 e)*w0 e)) V0 (s+A) 1:=((a9.o H.c λe j=>Set.mem_image_of_mem _ j).m N.c).n.ii
  rw[<-hL,show ∫ d in (1/√2)..(x0 (s+A)),Ni k s 0 d=∫ e in (s+A)..1,-(Ni k s 0 (x0 e)*w0 e) by rw[B4];linarith[hR],
    <-B0 ax az]
  refine Au λe j=>?_
  rw[G7 a7] at j;have a6:O8 1 0 s=0/\O8 1 0 e=0/\Ns 1 0 s e=0:=⟨by simp[O8],by simp[O8],by unfold Ns Np;simp⟩
  have ag:∀d:Z,d^2=x0 e^2->Ni k s 0 d=(if k=1 then d else 1)*Oa 1 0 s e d/√(e-s):=λd ap=>by unfold Ni Oa Nu;rw[a6.1,a6.2.1,a6.2.2,show 1-d^2-(s*d+0)^2=(e-s)*O9 s e d 0 0 0 by unfold O9;nlinarith[W e,ap],Et (by linarith[j.1,al])];ring
  rw[ag (-x0 e) (neg_sq _),ag (x0 e) rfl];dsimp only[B];unfold Od;ring
 let w:ℕ->Z:=λn=>(1-s)/(n+2:Z);have K:∀n,0< w n:=λn=>Gr (Sp i.2) (by positivity);have P:∀n,w n<1-s:=λn=>div_lt_self (Sp i.2) (by exact_mod_cast Db (Ex n));have ad:T0 (λn=>s+w n) Hb (𝓝 s):=by simpa using Cu.a (Cu.div_atTop (B9.atTop_add Cu:T0 (λn:ℕ=>(n:Z)+2) Hb Hb))
 have ab:J (λp:Z × Z=>Od k 1 0 p.1 p.2 (x0 p.2) (x0 p.2) (w0 p.2) (w0 p.2)) (U1 ×ˢ U1):=by
  have ai:=(I6 Gp Ha Ha (by simp) {d:Z | 3/5<=|d|} (λ_ h=>h)).1
  have b1:=ai.o (Dq.p (H.n.o E5).c) λp S =>
   ⟨S,by show 3/5<=|-x0 p.2|;have hb:=(Mu S.2).1;rw[H0,G2 (by linarith)];linarith⟩
  have b2:=ai.o (Dq.p (H.o E5).c) λp S =>
   ⟨S,by show 3/5<=|x0 p.2|;have hb:=(Mu S.2).1;rw[G2 (by linarith)];linarith⟩
  have av:J (λp:Z × Z=>if k=1 then -x0 p.2 else (1:Z)) (U1 ×ˢ U1):=by
   split_ifs;exact (H.n.o E5).c;exact X
  have ay:J (λp:Z × Z=>if k=1 then x0 p.2 else (1:Z)) (U1 ×ˢ U1):=by
   split_ifs;exact (H.o E5).c;exact X
  unfold Od;exact (((av.m b1).m (N.o E5).c).a ((ay.m b2).m (N.o E5).c)).n
 have a1:I0 B V0 s 1:=by
  obtain ⟨M,hM⟩:=((Er (a:=(1/2:Z)) (b:=1)).prod (Er (a:=(1/2:Z)) (b:=1))).b ab;refine ((He i.2.l).cm (max M 0)).mf ?_ ?_
  ·rw[show V0.restrict (uIoc s 1)=V0.restrict (O s 1) by rw[Fz i.2.l];exact Bh Ej.y];exact ((ab.o (X.p Dq) λe j=>⟨⟨i.1,i.2.l⟩,⟨i.1.t j.1.l,j.2.l⟩⟩).v ((Dq.s X).q) λe j=>(Sr (Sp j.1)).z).ae D4
  ·filter_upwards [Dz Ct] with e j;rw[Fz i.2.l] at j;have hb:|Od k 1 0 s e (x0 e) (x0 e) (w0 e) (w0 e)|<=max M 0:=(by have:=hM (s,e) ⟨⟨i.1,i.2.l⟩,⟨i.1.t j.1.l,j.2⟩⟩;rw[Q3] at this;exact this.t (Fn _ _));dsimp only[B];simp only[Q3];rw[Gt,Eo (D9 _),Eo (G3 (Ev M 0) (by positivity)),mul_one_div];exact Bc hb (D9 _)
 have ac:J (λz=>∫ d in (-x0 s)..z,Ni k s 0 d) (I (-x0 s) (x0 s)):=(by have h:=A7 a0 Ek;rwa[G7 (by linarith)] at h);have an:J (λz=>∫ e in s..z,B e) (I s 1):=(by have h:=A7 a1 Ek;rwa[G7 i.2.l] at h);have aa:T0 (λn=>x0 (s+w n)) Hb (𝓝 (x0 s)):=(H.td s).o ad;have ak:T0 (λn=>(∫ d in (-x0 (s+w n))..(-(1/√2)),Ni k s 0 d)+(∫ d in (1/√2)..(x0 (s+w n)),Ni k s 0 d)) Hb (𝓝 ((∫ d in (-x0 s)..(-(1/√2)),Ni k s 0 d)+(∫ d in (1/√2)..(x0 s),Ni k s 0 d))):=by
  have U:∀n,x0 (s+w n)<=x0 s:=λn=>(by unfold x0;exact Bl Fh (Sr (by positivity)) (D5 (by nlinarith[i.1,K n])));have T:∀n,1/√2<=x0 (s+w n):=λn=>a2 _ ⟨by linarith[K n],by linarith[P n]⟩;have aw:T0 (λn=>∫ d in (-x0 s)..(-x0 (s+w n)),Ni k s 0 d) Hb (𝓝 0):=by simpa [S1] using (ac (-x0 s) (Li (by linarith))).td.o (A0 _ aa.n (Cd λn=>⟨neg_le_neg (U n),by linarith[T n]⟩))
  have b3:T0 (λn=>∫ d in (-x0 s)..(x0 (s+w n)),Ni k s 0 d) Hb (𝓝 (∫ d in (-x0 s)..(x0 s),Ni k s 0 d)):=by simpa [S1] using (ac (x0 s) (Ri (by linarith))).td.o (A0 _ aa (Cd λn=>⟨by linarith[T n],U n⟩))
  rw[Q (by linarith) a4 Ha];have aj:=((Cu (x:=∫ d in (-x0 s)..(-(1/√2)),Ni k s 0 d)).s aw).a (b3.s (Cu (x:=∫ d in (-x0 s)..(1/√2),Ni k s 0 d)));rw[S7] at aj;simpa only[λn=>Q (neg_le_neg (U n)) (neg_le_neg (T n)) (by linarith),λn=>Q (by linarith) (T n) (U n)] using aj
 have ar:T0 (λn=>∫ e in (s+w n)..1,B e) Hb (𝓝 (∫ e in s..1,B e)):=by
  have h0:T0 (λn=>∫ e in s..(s+w n),B e) Hb (𝓝 0):=by simpa [S1] using (an s (Li i.2.l)).td.o (A0 _ ad (Cd λn=>⟨by linarith[K n],by linarith[P n]⟩))
  have b0:∀n,∫ e in (s+w n)..1,B e=(∫ e in s..1,B e)-∫ e in s..(s+w n),B e:=λn=>by
   linarith[A8 (a:=s) (b:=s+w n) (c:=1)
     (a1.ms (by rw[G7 (by linarith[K n]),G7 i.2.l];exact Cg (by linarith[P n])))
     (a1.ms (by rw[G7 (by linarith[P n]),G7 i.2.l];exact Cp (by linarith[K n])))]
  simpa [b0] using Cu.s h0
 rw[show (λn=>(∫ d in (-x0 (s+w n))..(-(1/√2)),Ni k s 0 d)+(∫ d in (1/√2)..(x0 (s+w n)),Ni k s 0 d))=λn=>∫ e in (s+w n)..1,B e from funext λn=>am (w n) (K n) (P n)] at ak;change ∫ e in s..1,B e=On k s;have b7:=a2 s ⟨Ha,i.2.l⟩;rw[Co ar ak,Q (by linarith) a4 Ha,show (∫ d in (-x0 s)..(-(1/√2)),Ni k s 0 d)+((∫ d in (-x0 s)..(x0 s),Ni k s 0 d)-∫ d in (-x0 s)..(1/√2),Ni k s 0 d)=(∫ d in (-x0 s)..(x0 s),Ni k s 0 d)-∫ d in (-(1/√2))..(1/√2),Ni k s 0 d by linarith[Q (u:=-(1/√2)) (v:=1/√2) (by linarith) (by linarith) (by linarith)],h1,G]
 unfold On;split_ifs
 ·field_simp[(by positivity:(1+s^2)*√(1+s^2)≠0)];ring
 ·ring
def Oy (k:ℕ) (s:Z):Z:= -(π*Od k 1 0 s s (x0 s) (x0 s) (w0 s) (w0 s))+∫ a in s..1,Ny k 1 0 s a (x0 a) (x0 a) (w0 a) (w0 a)
lemma J5 (b c:Z):(∀u a f,Oa b 0 u a f=Oa c 0 u a f)/\(∀u a f,Nv b 0 u a f=Nv c 0 u a f)/\(∀u a f,Ng b 0 u a f=Ng c 0 u a f):=by
 have d:∀g s,O8 g 0 s=0/\Np g 0 s=0/\Nq g 0 s=0/\Nr g 0 s=0:=λg s=>(by simp[O8,Np,Nq,Nr]);have e:∀g u a,Ns g 0 u a=0/\N5 g 0 u a=0/\Mr g 0 u a=0:=λg u a=>by
  refine ⟨?_,?_,?_⟩
  ·unfold Ns;simp[Np]
  ·unfold N5;simp[Nq]
  ·unfold Mr;simp[Nr]
 refine ⟨λu a f=>?_,λu a f=>?_,λu a f=>?_⟩
 ·unfold Oa;simp[(d b _).1,(d c _).1,(e b _ _).1,(e c _ _).1]
 ·unfold Nv;simp[(d b _).1,(d c _).1,(d b _).2.1,(d c _).2.1,(e b _ _).1,(e c _ _).1,(e b _ _).2.1,(e c _ _).2.1]
 ·unfold Ng;simp[(d b _).1,(d c _).1,(d b _).2.1,(d c _).2.1,(d b _).2.2.1,(d c _).2.2.1,(e b _ _).1,(e c _ _).1,(e b _ _).2.1,(e c _ _).2.1,(e b _ _).2.2,(e c _ _).2.2]
lemma Il (k:ℕ):∀s∈O (1/2:Z) 1,Y (λx=>∫ j in x..1,On k j/√(j-x)) (Oy k s) s:=by
 have H:=Ic (δ:=1) (ε:=0) Gp Ha Ha (by simp)
  {ξ:Z | 3/5<=|ξ|} (λ_ h=>h)
 have q:J x0 U1:=λt _=>(Lj t).ct.w;have B:J w0 U1:=λt _=>(Lk t).ct.w;have V:J (λp:Z × Z=>Oe k 1 0 p.1 p.2 (x0 p.2) (x0 p.2) (w0 p.2) (w0 p.2)) (U1 ×ˢ U1):=by
  have z:=H.1.o (Dq.p (q.n.o Df λ_ h=>h.2)) λp g =>
   ⟨g,by show 3/5<=|-x0 p.2|;have f:=Mu g.2;rw[H0,G2 (by linarith[f.1])];linarith[f.1]⟩
  have g:=H.1.o (Dq.p (q.o Df λ_ h=>h.2)) λp g =>
   ⟨g,by show 3/5<=|x0 p.2|;have f:=Mu g.2;rw[G2 (by linarith[f.1])];linarith[f.1]⟩
  unfold Oe
  have F:J (λp:Z × Z=>if k=1 then -x0 p.2 else (1:Z)) (U1 ×ˢ U1):=by
   split_ifs;exact q.n.o Df λ_ h=>h.2;exact X
  have G:J (λp:Z × Z=>if k=1 then x0 p.2 else (1:Z)) (U1 ×ˢ U1):=by
   split_ifs;exact q.o Df λ_ h=>h.2;exact X
  exact (((F.m z).m (B.o Df λ_ h=>h.2)).a ((G.m g).m (B.o Df λ_ h=>h.2))).n
 have S:J (λp:Z × Z=>Ny k 1 0 p.1 p.2 (x0 p.2) (x0 p.2) (w0 p.2) (w0 p.2)) (U1 ×ˢ U1):=by
  have z:=H.2.1.o (Dq.p (q.n.o Df λ_ h=>h.2)) λp g =>
   ⟨g,by show 3/5<=|-x0 p.2|;have f:=Mu g.2;rw[H0,G2 (by linarith[f.1])];linarith[f.1]⟩
  have g:=H.2.1.o (Dq.p (q.o Df λ_ h=>h.2)) λp g =>
   ⟨g,by show 3/5<=|x0 p.2|;have f:=Mu g.2;rw[G2 (by linarith[f.1])];linarith[f.1]⟩
  unfold Ny
  have F:J (λp:Z × Z=>if k=1 then -x0 p.2 else (1:Z)) (U1 ×ˢ U1):=by
   split_ifs;exact q.n.o Df λ_ h=>h.2;exact X
  have G:J (λp:Z × Z=>if k=1 then x0 p.2 else (1:Z)) (U1 ×ˢ U1):=by
   split_ifs;exact q.o Df λ_ h=>h.2;exact X
  exact (((F.m z).m (B.o Df λ_ h=>h.2)).a ((G.m g).m (B.o Df λ_ h=>h.2))).n
 have W:∀s∈O (1/2:Z) 1,∀b∈U1,Y (λx=>Oe k 1 0 x b (x0 b) (x0 b) (w0 b) (w0 b)) (Ny k 1 0 s b (x0 b) (x0 b) (w0 b) (w0 b)) s:=by
  intro s C b y;have f:=Mu y
  have z:=(K8 (ξ:=-x0 b) Gp Ha Ha (by simp) C y
    (by rw[H0,G2 (by linarith[f.1])];linarith[f.1])).1
  have g:=(K8 (ξ:=x0 b) Gp Ha Ha (by simp) C y
    (by rw[G2 (by linarith[f.1])];linarith[f.1])).1
  unfold Oe Ny;exact ((((z.cm _).mc _).fa ((g.cm _).mc _)).n).d (by ring)
 have a0:J (λp:Z × Z=>Od k 1 0 p.1 p.2 (x0 p.2) (x0 p.2) (w0 p.2) (w0 p.2)) (U1 ×ˢ U1):=by
  have D:=(I6 Gp Ha Ha (by simp) {ξ:Z | 3/5<=|ξ|} (λ_ h=>h)).1
  have z:=D.o (Dq.p (q.n.o Df λ_ h=>h.2)) λp g =>
   ⟨g,by show 3/5<=|-x0 p.2|;have f:=Mu g.2;rw[H0,G2 (by linarith[f.1])];linarith[f.1]⟩
  have g:=D.o (Dq.p (q.o Df λ_ h=>h.2)) λp g =>
   ⟨g,by show 3/5<=|x0 p.2|;have f:=Mu g.2;rw[G2 (by linarith[f.1])];linarith[f.1]⟩
  unfold Od
  have F:J (λp:Z × Z=>if k=1 then -x0 p.2 else (1:Z)) (U1 ×ˢ U1):=by
   split_ifs;exact q.n.o Df λ_ h=>h.2;exact X
  have G:J (λp:Z × Z=>if k=1 then x0 p.2 else (1:Z)) (U1 ×ˢ U1):=by
   split_ifs;exact q.o Df λ_ h=>h.2;exact X
  exact (((F.m z).m (B.o Df λ_ h=>h.2)).a ((G.m g).m (B.o Df λ_ h=>h.2))).n
 have P:∀x∈O (1/2:Z) 1,∫ j in x..1,On k j/√(j-x)=∫ b in x..1,Oe k 1 0 x b (x0 b) (x0 b) (w0 b) (w0 b):=by
  intro x r;have R:=Le (U:=λs b=>Od k 1 0 s b (x0 b) (x0 b) (w0 b) (w0 b)) r.2 (a0.u (Set.prod_mono (Cp r.1.l) (Cp r.1.l)));have hL:∫ j in x..1,On k j/√(j-x)=∫ j in x..1,(1/√(j-x))*(∫ b in j..1,Od k 1 0 j b (x0 b) (x0 b) (w0 b) (w0 b)/√(b-j)):=by
   rw[Av r.2.l,Av r.2.l,Ad,Ad];refine Ak D4 λj K=>?_
   rw[Iz k ⟨r.1.l.t K.1.l,K.2⟩];ring
  rw[hL,R];refine Au λb y=>?_
  rw[G7 r.2.l] at y;have A:b∈U1:=⟨r.1.l.t y.1,y.2⟩;have D:=(I6 Gp Ha Ha (by simp) {ξ:Z | 3/5<=|ξ|} (λ_ h=>h)).1;have Q:K0 (λv:Z=>((x+(sin v)^2*(b-x),b),-x0 b)):=((Dc.a (((Cj).k 2).m Dc)).p Dc).p Dc;have N:K0 (λv:Z=>((x+(sin v)^2*(b-x),b),x0 b)):=((Dc.a (((Cj).k 2).m Dc)).p Dc).p Dc
  have a2:I0 (λv=>Oa 1 0 (x+(sin v)^2*(b-x)) b (-x0 b)) V0 0 (π/2):=
   (D.o Q.c λv _=>⟨⟨Ik (o r) A,A⟩,by
     show 3/5<=|-x0 b|;have f:=Mu A;rw[H0,G2 (by linarith[f.1])];linarith[f.1]⟩).i (by positivity)
  have a1:I0 (λv=>Oa 1 0 (x+(sin v)^2*(b-x)) b (x0 b)) V0 0 (π/2):=
   (D.o N.c λv _=>⟨⟨Ik (o r) A,A⟩,by
     show 3/5<=|x0 b|;have f:=Mu A;rw[G2 (by linarith[f.1])];linarith[f.1]⟩).i (by positivity)
  unfold Oe Ob Od;rw[B4,B0 ((a2.cm _).mc _) ((a1.cm _).mc _),Aj,Al,Aj,Al];ring
 intro s C;have T:Oe k 1 0 s s (x0 s) (x0 s) (w0 s) (w0 s)=π*Od k 1 0 s s (x0 s) (x0 s) (w0 s) (w0 s):=by
  by_cases hk:k=1 <;> simp[hk,Oe,Od,Ob] <;> ring
 have M:=Hm (by norm_num:(1/2:Z)<1) V S W s C;rw[T] at M
 exact M.e (by
   filter_upwards [F8 C.1 C.2] with x r;exact P x r)
def Nk (s x y a b c d:Z):Z:= (c-y*d)*√(O9 s s (-x) a a b)/(π*(x+y)*(s*x-a))
def Nl (s x y a b c d:Z):Z:= (c+x*d)*√(O9 s s y a a b)/(π*(x+y)*(s*y+a))
lemma Mk {s x y a b r1 r2 wp1 wp2:Z} (d:s∈U1) (f:x∈I (3/5:Z) 1) (e:y∈I (3/5:Z) 1) (c:|a|<=1/100) (p:|b|<=1/100):(π*((-x)*Nu s s (-x) a a b*wp1+y*Nu s s y a a b*wp2)=r1/\π*(Nu s s (-x) a a b*wp1+Nu s s y a a b*wp2)=r2) ↔ (wp1=Nk s x y a b r1 r2/\wp2=Nl s x y a b r1 r2):=by
 have u:0< O9 s s (-x) a a b:=(by linarith[K6 (ξ:=-x) d d (by rw[H0,G2 (by linarith[f.1])];exact f.1) c c p]);have t:0< O9 s s y a a b:=(by linarith[K6 (ξ:=y) d d (by rw[G2 (by linarith[e.1])];exact e.1) c c p]);have j:0<√(O9 s s (-x) a a b):=Sr u;have l:0<√(O9 s s y a a b):=Sr t;rw[H3] at c;have m:0< s*x-a:=(by nlinarith[d.1,f.1,c.2]);have n:0< s*y+a:=(by nlinarith[d.1,e.1,c.1]);have i:x*s-a≠0:=(by linarith);have k:y*s+a≠0:=(by linarith);have g:0< x+y:=(by linarith[f.1,e.1]);have h:0<π:=L;unfold Nu Nk Nl;constructor
 ·rintro ⟨q,r⟩;have v:π*((x+y)*(s*x-a)/√(O9 s s (-x) a a b))*wp1=r1-y*r2:=by
   have:r1-y*r2=π*((-x-y)*((s*(-x)+a)/√(O9 s s (-x) a a b))*wp1):=(by rw[<-q,<-r];ring);rw[this];ring
  have w:π*((x+y)*(s*y+a)/√(O9 s s y a a b))*wp2=r1+x*r2:=(by have:r1+x*r2=π*((x+y)*((s*y+a)/√(O9 s s y a a b))*wp2):=(by rw[<-q,<-r];ring);rw[this];ring);constructor
  ·field_simp[h.z,g.z,m.z,i,j.z] at v ⊢;linarith
  ·field_simp[h.z,g.z,n.z,k,l.z] at w ⊢;linarith
 ·rintro ⟨rfl,rfl⟩;constructor <;> field_simp[h.z,g.z,m.z,i,n.z,k,j.z,l.z] <;> ring
lemma Ml {k:Z} (a2:1<=k):∃a4:Z,0<=a4/\∀s y z B A f e j i p u m q:Z,s∈U1->y∈I (3/5:Z) 1->z∈I (3/5:Z) 1->B∈I (3/5:Z) 1->A∈I (3/5:Z) 1->|f|<=1/100->|e|<=1/100->|j|<=1/100->|i|<=1/100->|p|<=k->|u|<=k->|m|<=k->|q|<=k->|Nk s y B f j p m-Nk s z A e i u q|<=a4*(|y-z|+|B-A|+|f-e|+|j-i|+|p-u|+|m-q|)/\|Nl s y B f j p m-Nl s z A e i u q|<=a4*(|y-z|+|B-A|+|f-e|+|j-i|+|p-u|+|m-q|):=by
 have b3:∀ (s d a₂ b₁ g f e j i x w:Z) (c:Z),(c=1\/c=-1)->s∈U1->d∈I (3/5:Z) 1->a₂∈I (3/5:Z) 1->b₁∈I (3/5:Z) 1->g∈I (3/5:Z) 1->|f|<=1/100->|e|<=1/100->|j|<=1/100->|i|<=1/100->|x|<=2*k->|w|<=2*k->|x*√(O9 s s (c*d) f f j)/(π*(d+b₁)*(s*d+c*f))-w*√(O9 s s (c*a₂) e e i)/(π*(a₂+g)*(s*a₂+c*e))|<=2000*k*(|d-a₂|+|b₁-g|+|f-e|+|j-i|+|x-w|):=by
  intro s d a₂ b₁ g f e j i x w c a1 n K G H a0 Q N V W ad bd;set D:=|d-a₂|+|b₁-g|+|f-e|+|j-i|+|x-w|
  have T:0<=D:=(by positivity);have F:|c|=1:=(by rcases a1 with rfl | rfl <;> norm_num);set M:=O9 s s (c*d) f f j;set R:=O9 s s (c*a₂) e e i;have b1:(1/4:Z)<=M:=K6 n n (by rw[Gq,F,Sc,G2 (by linarith[K.1])];exact K.1) Q Q V;have b0:(1/4:Z)<=R:=K6 n n (by rw[Gq,F,Sc,G2 (by linarith[G.1])];exact G.1) N N W;have ae:∀ {a h P:Z},a∈I (3/5:Z) 1->|h|<=1/100->|P|<=1/100->|c*a+P|<=2/\|(s+s)*(c*a)+h+h|<=3/\|√(O9 s s (c*a) h h P)|<=3:=λ{a h P} ha hh hhp=>(by have hA:|c*a+P|<=2:=(by have:|c*a|<=1:=(by rw[Gq,F,Sc,G2 (by linarith[ha.1])];exact ha.2);linarith[this,hhp,Gb (c*a) P]);have hB:|(s+s)*(c*a)+h+h|<=3:=(by have v:|(s+s)*(c*a)|<=2:=(by rw[Gq,Gq,F,Sc,G2 (by linarith[n.1]),G2 (by linarith[ha.1])];nlinarith only[n.1,n.2,ha.1,ha.2]);linarith[v,hh,Gb ((s+s)*(c*a)) h,Gb ((s+s)*(c*a)+h) h]);have bc:O9 s s (c*a) h h P<=6:=(le_abs_self _).t (by unfold O9;rw[Gq];exact (Gf hA hB (G8 _) (by norm_num)).te (by norm_num));exact ⟨hA,hB,by rw[Eo (D9 _)];exact (D5 (bc.t (by norm_num:(6:Z)<=9))).te (by norm_num)⟩);have af:=ae K Q V;have ag:=ae G N W;have az:|√M-√R|<=10*D:=(by have b6:|(c*d+j)-(c*a₂+i)|<=D:=(by rw[show (c*d+j)-(c*a₂+i)=c*(d-a₂)+(j-i) by ring];have v:|c*(d-a₂)|=|d-a₂|:=(by rw[Gq,F,Sc]);dsimp only[D];linarith[v,Gb (c*(d-a₂)) (j-i),G8 (b₁-g),G8 (f-e),G8 (x-w)]);have b7:|((s+s)*(c*d)+f+f)-((s+s)*(c*a₂)+e+e)|<=2*D:=(by rw[show ((s+s)*(c*d)+f+f)-((s+s)*(c*a₂)+e+e)=(s+s)*c*(d-a₂)+2*(f-e) by ring];have v:|(s+s)*c*(d-a₂)|<=2*|d-a₂|:=(by rw[Gq,Gq,F,Go,G2 (by linarith[n.1])];nlinarith only[n.2,G8 (d-a₂)]);have U:|2*(f-e)|=2*|f-e|:=(by rw[Gq,G2 Gz]);dsimp only[D];linarith[v,U,Gb ((s+s)*c*(d-a₂)) (2*(f-e)),G8 (b₁-g),G8 (j-i),G8 (x-w)]);have b5:|M-R|<=7*D:=(by have C:=L5 af.1 ag.2.1 (b₁:=(s+s)*(c*d)+f+f) (a₂:=c*a₂+i);change |M-R|<=_ at C;linarith);have aj:=Kn (by norm_num:(0:Z)<1/4) b1 b0;rw[show √(1/4:Z)=1/2 by norm_num] at aj;linarith);have av:|x*√M-w*√R|<=23*k*D:=(by have C:=L5 ad ag.2.2 (b₁:=√M) (a₂:=w);have ba:|x-w|<=D:=(by dsimp only[D];linarith[G8 (d-a₂),G8 (b₁-g),G8 (f-e),G8 (j-i)]);nlinarith only[C,az,ba,a2,T]);have am:|x*√M|<=6*k:=(by rw[Gq];nlinarith only[ad,af.2.2,G8 x,G8 (√M)]);have a5:∀ {a b h:Z},a∈I (3/5:Z) 1->b∈I (3/5:Z) 1->|h|<=1/100->(3/4:Z)<=π*(a+b)*(s*a+c*h):=λ{a b h} ha hb hh=>(by have bb:|c*h|<=1/100:=(by rw[Gq,F,Sc];exact hh);have hL:(1/4:Z)<=s*a+c*h:=(by nlinarith only[n.1,ha.1,(Ep bb).1]);have v:(3:Z)<=π*(a+b):=(by nlinarith only[Real.pi_gt_three,ha.1,hb.1]);nlinarith only[v,hL]);have ak:=a5 K H Q;have a3:=a5 G a0 N;have ax:|π*(d+b₁)*(s*d+c*f)-π*(a₂+g)*(s*a₂+c*e)|<=32*D:=(by have ao:π<=4:=Dx.l;have ap:|d+b₁|<=2:=(by rw[G2 (by linarith[K.1,H.1])];linarith[K.2,H.2]);have al:|s*a₂+c*e|<=2:=(by have v:|s*a₂|<=1:=(by rw[Gq,G2 (by linarith[n.1]),G2 (by linarith[G.1])];nlinarith only[n.1,n.2,G.1,G.2]);have U:|c*e|<=1/100:=(by rw[Gq,F,Sc];exact N);linarith[v,U,Gb (s*a₂) (c*e)]);have b2:|(d+b₁)-(a₂+g)|<=D:=(by rw[show (d+b₁)-(a₂+g)=(d-a₂)+(b₁-g) by ring];dsimp only[D];linarith[Gb (d-a₂) (b₁-g),G8 (f-e),G8 (j-i),G8 (x-w)]);have b8:|(s*d+c*f)-(s*a₂+c*e)|<=D:=(by rw[show (s*d+c*f)-(s*a₂+c*e)=s*(d-a₂)+c*(f-e) by ring];have v:|s*(d-a₂)|<=|d-a₂|:=(by rw[Gq,G2 (by linarith[n.1])];nlinarith only[n.2,G8 (d-a₂)]);have U:|c*(f-e)|=|f-e|:=(by rw[Gq,F,Sc]);dsimp only[D];linarith[v,U,Gb (s*(d-a₂)) (c*(f-e)),G8 (b₁-g),G8 (j-i),G8 (x-w)]);have C:=L5 ap al (b₁:=s*d+c*f) (a₂:=a₂+g);rw[show π*(d+b₁)*(s*d+c*f)-π*(a₂+g)*(s*a₂+c*e)=π*((d+b₁)*(s*d+c*f)-(a₂+g)*(s*a₂+c*e)) by ring,Gq,G2 L];nlinarith only[C,b2,b8,ao,T,G8 ((d+b₁)*(s*d+c*f)-(a₂+g)*(s*a₂+c*e))]);have as:|1/(π*(d+b₁)*(s*d+c*f))-1/(π*(a₂+g)*(s*a₂+c*e))|<=64*D:=(by have h:=L6 (by norm_num:(0:Z)<3/4) ak a3;rw[show (3/4:Z)^2=9/16 by norm_num] at h;linarith);have an:|1/(π*(a₂+g)*(s*a₂+c*e))|<=2:=(by have ah:0<π*(a₂+g)*(s*a₂+c*e):=(by linarith);rw[G2 (Fr.r ah),Fd ah];linarith);have C:=L5 am an (b₁:=1/(π*(d+b₁)*(s*d+c*f))) (a₂:=w*√R);simp only[mul_one_div] at C;nlinarith only[C,as,av,a2,T]
 refine ⟨6000*k^2,by positivity,λs y z B A f e j i p u m q n ab aa a9 a8 Q N V W ar aq aw a7=>?_⟩;set Δ:=|y-z|+|B-A|+|f-e|+|j-i|+|p-u|+|m-q|
 have ay:0<=Δ:=(by positivity);have ac:∀ (d a₂ b₁ g c:Z),(c=1\/c=-1)->d∈I (3/5:Z) 1->a₂∈I (3/5:Z) 1->b₁∈I (3/5:Z) 1->g∈I (3/5:Z) 1->|d-a₂|+|b₁-g|=|y-z|+|B-A|->|(p+c*b₁*m)*√(O9 s s (c*d) f f j)/(π*(d+b₁)*(s*d+c*f))-(u+c*g*q)*√(O9 s s (c*a₂) e e i)/(π*(a₂+g)*(s*a₂+c*e))|<=6000*k^2*Δ:=λd a₂ b₁ g c a1 K G H a0 au=>by have a6:|c|=1:=(by rcases a1 with rfl | rfl <;> norm_num);have ai:∀ {b r1 S:Z},b∈I (3/5:Z) 1->|r1|<=k->|S|<=k->|r1+c*b*S|<=2*k:=λ{b r1 S} hb hr1 hr2=>(by have:|c*b*S|<=k:=(by rw[Gq,Gq,a6,Sc,G2 (by linarith[hb.1])];nlinarith only[hb.2,hr2,G8 S]);linarith[hr1,this,Gb r1 (c*b*S)]);have b9:|(p+c*b₁*m)-(u+c*g*q)|<=k*|b₁-g|+|p-u|+|m-q|:=(by have C:=L5 (by rw[G2 (by linarith[H.1])];exact H.2:|b₁|<=1) a7 (b₁:=m) (a₂:=g);rw[show (p+c*b₁*m)-(u+c*g*q)=(p-u)+c*(b₁*m-g*q) by ring];have v:=Gb (p-u) (c*(b₁*m-g*q));rw[Gq,a6,Sc] at v;linarith);have hc:=b3 s d a₂ b₁ g f e j i (p+c*b₁*m) (u+c*g*q) c a1 n K G H a0 Q N V W (ai H ar aw) (ai a0 aq a7);have b4:|d-a₂|+|b₁-g|+|f-e|+|j-i|+|(p+c*b₁*m)-(u+c*g*q)|<=2*k*Δ:=(by dsimp only[Δ];nlinarith only[b9,au,a2,G8 (d-a₂),G8 (y-z),G8 (B-A),G8 (b₁-g),G8 (f-e),G8 (j-i),G8 (p-u),G8 (m-q)]);exact hc.t (by nlinarith only[b4,a2,ay])
 refine ⟨?_,?_⟩
 ·unfold Nk;simpa only[neg_one_mul,neg_mul,Sc,<-sub_eq_add_neg] using ac y z B A (-1) (H6 rfl) ab aa a9 a8 rfl
 ·unfold Nl;simpa only[Sc,add_comm B y,add_comm A z] using ac B A y z 1 (H5 rfl) a9 a8 ab aa (add_comm _ _)
lemma Im {j d k:Type*} [PseudoMetricSpace d] [PseudoMetricSpace k] {K:Set d} (x:IsCompact K) {G:d->k} (z:J G K) {g:Z} (q:0< g) {p:Z->j->d} {h:j->d} {S:Set j} (n:∀b∈I (0:Z) g,∀a∈S,p b a∈K) (l:∀a∈S,h a∈K) (s:∀e>0,∃c>0,∀b∈I (0:Z) c,∀a∈S,dist (p b a) (h a)< e):∀e>0,∃c>0,∀b∈I (0:Z) c,∀a∈S,dist (G (p b a)) (G (h a))< e:=by intro e v;obtain ⟨r,y,u⟩:=Ay.p (x.uc z) e v;obtain ⟨c,m,w⟩:=s r y;exact ⟨min c g,H9 m q,λb f a i=>u _ (n b ⟨f.1,f.2.t (F6 _ _)⟩ a i) _ (l a i) (w b ⟨f.1,f.2.t (Fw _ _)⟩ a i)⟩
lemma Hj {a b:Z} (m:a<=b) {V:Z->Z->Z} (j:J (λp:Z × Z=>V p.1 p.2) (I a b ×ˢ I a b)):J (λs=>∫ c in s..b,V s c) (I a b):=by
 by_cases u:a=b
 ·subst u;simp only[Icc_self];exact continuousOn_singleton _ _
 have D:a< b:=E6 m u;obtain ⟨M,H⟩:=(Er.prod Er).b j;have B:=Ay.p ((Er.prod Er).uc j);intro s g;rw[B5];intro h N;obtain ⟨r,y,x⟩:=B (h/(2*(b-a))) (by positivity);set k:=h/(2*(max M 0+1));refine ⟨min r k,H9 y (by positivity),λd i q=>?_⟩;rw[Sg] at q ⊢;have G:I0 (λc=>V d c) V0 d s:=(j.o (X.p Dq) λc e=>⟨i,Ds i g e⟩).ii;have n:I0 (λc=>V d c) V0 s b:=(j.o (X.p Dq) λc e=>⟨i,Ds g (Ri m) e⟩).ii;have v:I0 (λc=>V s c) V0 s b:=(j.o (X.p Dq) λc e=>⟨g,Ds g (Ri m) e⟩).ii;have A:(∫ c in d..b,V d c)-(∫ c in s..b,V s c)=(∫ c in d..s,V d c)+∫ c in s..b,(V d c-V s c):=(by rw[<-A8 G n,B3 n v];ring);have P:|∫ c in d..s,V d c|< h/2:=by
  have w:=A5 (f:=λc=>V d c) (a:=d) (b:=s) (C:=max M 0) λc e=>(H (d,c) ⟨i,Ds i g (Ioc_subset_Icc_self e)⟩).t (Fn _ _);rw[Q3,Fb] at w;have K:|d-s|< k:=Ec q (F6 _ _)
  calc |∫ c in d..s,V d c|<=max M 0*|d-s|:=w
    _<=(max M 0+1)*|d-s|:=by nlinarith[G8 (d-s)]
    _<(max M 0+1)*k:=by nlinarith[Ev M 0]
    _=h/2:=by dsimp only[k];field_simp[(by linarith[Ev M 0]:max M 0+1≠0)]
 have Q:|∫ c in s..b,(V d c-V s c)|<=h/2:=by
  calc |∫ c in s..b,(V d c-V s c)|
      <= ∫ c in s..b,|V d c-V s c|:=Ab g.2
    _<=∫ _ in s..b,(h/(2*(b-a))):=by
        refine Ar g.2 (n.s v).abs Bq λc e=>?_
        have F:dist (d,c) (s,c)< r:=(by rw[Ey,Sg,dist_self,max_eq_left (G8 _)];exact Ec q (Fw _ _));have:=x (d,c) ⟨i,⟨g.1.t e.1,e.2⟩⟩ (s,c) ⟨g,⟨g.1.t e.1,e.2⟩⟩ F;rw[Sg] at this;exact this.l
    _=(b-s)*(h/(2*(b-a))):=by rw[Sa,S4]
    _<=(b-a)*(h/(2*(b-a))):=by gcongr;exact g.1
    _=h/2:=by field_simp[(Sp D).z]
 rw[A];linarith[Gb (∫ c in d..s,V d c) (∫ c in s..b,(V d c-V s c))]
def Oo (k:ℕ) (s:Z):Z:=
 (if k=1 then π*(x0 s*w0 s/(2*√(s/2))+2*√(s/2)*(w0 s^2+x0 s*Ox s)) else 0)-Ny k 1 0 s s (x0 s) (x0 s) (w0 s) (w0 s)+∫ a in s..1,Nj k 1 0 s a (x0 a) (x0 a) (w0 a) (w0 a)
lemma Kr (k:ℕ) {s:Z} (n:0< s):-(π*Od k 1 0 s s (x0 s) (x0 s) (w0 s) (w0 s))=if k=1 then 2*π*√(s/2)*x0 s*w0 s else 0:=by
 have b:0< x0 s:=(by unfold x0;positivity);have g:O8 1 0 s=0/\Ns 1 0 s s=0:=⟨by simp[O8],by unfold Ns Np;simp⟩
 have e:∀a:Z,a≠0->Oa 1 0 s s a=(if 0< a then √(s/2) else -√(s/2)):=by
  intro a j;unfold Oa Nu O9;rw[g.1,g.2];have m:(a+0)*((s+s)*a+0+0)=(2*s)*a^2:=(by ring);rw[m,Et (by positivity:0<=2*s),Real.sqrt_sq_eq_abs,S6];have c:0<√(2*s):=Sr (by positivity);have i:√(s/2)*√(2*s)=s:=(by rw[<-Et (by positivity),show s/2*(2*s)=s^2 by ring,F5 n.l]);have f:s/√(2*s)=√(s/2):=(G4 c.z).r i.y
  split_ifs with d
  ·rw[G2 d,show s*a/(√(2*s)*a)=s/√(2*s) by field_simp[d.z,c.z],f]
  ·have h:a<0:=E6 (F4 d) j;rw[G9 h,show s*a/(√(2*s)*-a)=-(s/√(2*s)) by field_simp[h.z,c.z],f]
 unfold Od;rw[e (-x0 s) (neg_ne_zero.r b.z),e (x0 s) b.z,H2 (show ¬ (0< -x0 s) by linarith),H7 b]
 split_ifs <;> ring
lemma Mv (k:ℕ):J (Oy k) U1/\J (Oo k) U1/\(∀s∈O (1/2:Z) 1,Y (Oy k) (Oo k s) s):=by
 have C:=Ic (δ:=1) (ε:=0) Gp Ha Ha (by simp)
  {ξ:Z | 3/5<=|ξ|} (λ_ h=>h)
 have j:J x0 U1:=λt _=>(Lj t).ct.w;have l:J w0 U1:=λt _=>(Lk t).ct.w;have Q:J Ox U1:=by
  unfold Ox
  exact ((X.m (Dq.k 2)).s X).v
   (((X.a (Dq.k 2)).k 2).m
     ((X.a (Dq.k 2)).q)) λt _=>by positivity
 have D:∀ (G:Z->Z->Z->Z),J (λp:(Z × Z) × Z=>G p.1.1 p.1.2 p.2) ((U1 ×ˢ U1) ×ˢ {ξ:Z | 3/5<=|ξ|})->J (λp:Z × Z=>-((if k=1 then -x0 p.2 else (1:Z))*G p.1 p.2 (-x0 p.2)*w0 p.2+(if k=1 then x0 p.2 else (1:Z))*G p.1 p.2 (x0 p.2)*w0 p.2)) (U1 ×ˢ U1):=by
  intro G F
  have A:=F.o (Dq.p (j.n.o Df λ_ h=>h.2)) λp i =>
   ⟨i,by show 3/5<=|-x0 p.2|;have f:=Mu i.2;rw[H0,G2 (by linarith[f.1])];linarith[f.1]⟩
  have i:=F.o (Dq.p (j.o Df λ_ h=>h.2)) λp i =>
   ⟨i,by show 3/5<=|x0 p.2|;have f:=Mu i.2;rw[G2 (by linarith[f.1])];linarith[f.1]⟩
  have R:J (λp:Z × Z=>if k=1 then -x0 p.2 else (1:Z)) (U1 ×ˢ U1):=by
   split_ifs;exact j.n.o Df λ_ h=>h.2;exact X
  have T:J (λp:Z × Z=>if k=1 then x0 p.2 else (1:Z)) (U1 ×ˢ U1):=by
   split_ifs;exact j.o Df λ_ h=>h.2;exact X
  exact (((R.m A).m (l.o Df λ_ h=>h.2)).a ((T.m i).m (l.o Df λ_ h=>h.2))).n
 have u:J (λp:Z × Z=>Ny k 1 0 p.1 p.2 (x0 p.2) (x0 p.2) (w0 p.2) (w0 p.2)) (U1 ×ˢ U1):=D _ C.2.1;have B:J (λp:Z × Z=>Nj k 1 0 p.1 p.2 (x0 p.2) (x0 p.2) (w0 p.2) (w0 p.2)) (U1 ×ˢ U1):=D _ C.2.2;have P:∀s∈O (1/2:Z) 1,∀c∈U1,Y (λx=>Ny k 1 0 x c (x0 c) (x0 c) (w0 c) (w0 c)) (Nj k 1 0 s c (x0 c) (x0 c) (w0 c) (w0 c)) s:=by
  intro s b c y;have f:=Mu y
  have A:=(K8 (ξ:=-x0 c) Gp Ha Ha (by simp) b y
    (by rw[H0,G2 (by linarith[f.1])];linarith[f.1])).2
  have i:=(K8 (ξ:=x0 c) Gp Ha Ha (by simp) b y
    (by rw[G2 (by linarith[f.1])];linarith[f.1])).2
  unfold Ny Nj;exact ((((A.cm _).mc _).fa ((i.cm _).mc _)).n).d (by ring)
 have M:J (λs=>-(π*Od k 1 0 s s (x0 s) (x0 s) (w0 s) (w0 s))) U1:=by
  have W:J (λs=>if k=1 then 2*π*√(s/2)*x0 s*w0 s else 0) U1:=by
   split_ifs
   ·exact (((X.m ((Dq.dc 2).q)).m j).m l)
   ·exact X
  exact W.g λs b=>Kr k (by linarith[b.1])
 have K:J (λs=>if k=1 then
     π*(x0 s*w0 s/(2*√(s/2))+2*√(s/2)*(w0 s^2+x0 s*Ox s)) else 0) U1:=by
  split_ifs
  ·refine X.m ?_
   have r:J (λs:Z=>√(s/2)) U1:=(Dq.dc 2).q;exact ((j.m l).v (X.m r) λs b=>Fk Fy (Sr (by linarith[b.1])).z).a ((X.m r).m ((l.k 2).a (j.m Q)))
  ·exact X
 refine ⟨?_,?_,?_⟩
 ·exact M.a (Hj (by norm_num) u)
 ·exact (K.s (u.o (Dq.p Dq) λs b=>⟨b,b⟩)).a
   (Hj (by norm_num) B)
 ·intro s b
  have U:Y (λx=>-(π*Od k 1 0 x x (x0 x) (x0 x) (w0 x) (w0 x))) (if k=1 then π*(x0 s*w0 s/(2*√(s/2))+2*√(s/2)*(w0 s^2+x0 s*Ox s)) else 0) s:=by
   have N:Y (λx=>if k=1 then 2*π*√(x/2)*x0 x*w0 x else 0) (if k=1 then π*(x0 s*w0 s/(2*√(s/2))+2*√(s/2)*(w0 s^2+x0 s*Ox s)) else 0) s:=by
    split_ifs
    ·have H:0< s/2:=(by linarith[b.1]);have r:Y (λx=>√(x/2)) ((1/2)/(2*√(s/2))) s:=(by refine (((El s).dc 2).q H.z).d ?_;simp only[id_eq]);have V:=((r.cm (2*π)).fm (Lj s)).fm (Lk s);refine V.d ?_
     field_simp[(Sr H).z];ring
    ·exact Da s 0
   exact N.e (by
     filter_upwards [Eu (by linarith[b.1]:(0:Z)< s)] with x hx
     exact Kr k hx)
  have S:=Hm (by norm_num:(1/2:Z)<1) u B P s b;exact (U.a S).d (by unfold Oo;ring)
def Oz (a:Z):Z:=1-4*a
abbrev P0 (a:Z):=I (Oz a) 1
abbrev Nz (a:Z):=BoundedContinuousFunction (P0 a) (Z × Z)
def O1 {b:Z} (_hδ:0< b):Nz b:=
 have a:K0 w0:=B8.r λt=>(Lk t).ct
 BoundedContinuousFunction.mkOfCompact ⟨λs=>(w0 s.1,w0 s.1),(a.o continuous_subtype_val).p (a.o continuous_subtype_val)⟩
def Op (a:Z):Set (Nz a):= {w | (∀s:P0 a,|(w s).1-w0 s.1|<=1/20/\|(w s).2-w0 s.1|<=1/20)/\(∀s:P0 a,1-a<=s.1->w s=(w0 s.1,w0 s.1))}
lemma Ll (a:Z):IsClosed (Op a):=by have b:∀s:P0 a,K0 (λw:Nz a=>w s):=λs=>Metric.continuous_iff.r λ_ i d=>⟨i,d,λ_ h=>(BoundedContinuousFunction.dist_coe_le_dist s).tt h⟩;have f:∀s:P0 a,IsClosed {w:Nz a | |(w s).1-w0 s.1|<=1/20}:=λs=>isClosed_le (((Ea.o (b s)).s Dc).abs) Dc;have c:∀s:P0 a,IsClosed {w:Nz a | |(w s).2-w0 s.1|<=1/20}:=λs=>isClosed_le (((E5.o (b s)).s Dc).abs) Dc;have e:∀s:P0 a,IsClosed {w:Nz a | w s=(w0 s.1,w0 s.1)}:=λs=>isClosed_eq (b s) Dc;have g:Op a=(⋂ s:P0 a,{w | |(w s).1-w0 s.1|<=1/20} ∩ {w | |(w s).2-w0 s.1|<=1/20}) ∩ ⋂ (s:P0 a) (_:1-a<=s.1),{w | w s=(w0 s.1,w0 s.1)}:=(by ext w;simp[Op]);rw[g];exact (isClosed_iInter λs=>(f s).inter (c s)).inter (isClosed_iInter λs=>isClosed_iInter λ_=>e s)
lemma M9 {a:Z} (b:0< a):O1 b∈Op a:=by refine ⟨λs=>by simp[O1],λs _=>rfl⟩
def Oq {a:Z} (b:0< a) (w:Nz a) (t:Z):Z × Z:= w (Set.projIcc (Oz a) 1 (by unfold Oz;linarith) t)
lemma Ks {a:Z} (b:0< a) (w:Nz a):K0 (Oq b w):= w.continuous.o continuous_projIcc
lemma Mc {a:Z} (c:0< a) (w:Nz a) {t:Z} (b:t∈P0 a):Oq c w t=w ⟨t,b⟩:=by unfold Oq;rw[Set.projIcc_of_mem _ b]
lemma Lw {d:Z} (c:0< d) (b a:Nz d) (t:Z):|(Oq c b t).1-(Oq c a t).1|<=dist b a/\|(Oq c b t).2-(Oq c a t).2|<=dist b a:=by have e:=BoundedContinuousFunction.dist_coe_le_dist (f:=b) (g:=a) (Set.projIcc (Oz d) 1 (by unfold Oz;linarith) t);rw[Ey,Sg,Sg,max_le_iff] at e;exact e
def Os {a:Z} (b:0< a) (w:Nz a) (s:Z):Z:= 1/√2-∫ c in s..1,(Oq b w c).1
def Ot {a:Z} (b:0< a) (w:Nz a) (s:Z):Z:= 1/√2-∫ c in s..1,(Oq b w c).2
lemma Kb {f:Z} (a:0< f) (w:Nz f) (s:Z):Y (Os a w) (Oq a w s).1 s/\Y (Ot a w) (Oq a w s).2 s:=by have c:K0 (λe=>(Oq a w e).1):=Ea.o (Ks a w);have b:K0 (λe=>(Oq a w e).2):=E5.o (Ks a w);have h:=(Af (c.ii s 1) (c.stronglyMeasurableAtFilter _ _) c.ct).cs (1/√2);have g:=(Af (b.ii s 1) (b.stronglyMeasurableAtFilter _ _) b.ct).cs (1/√2);exact ⟨h.d (Gs _),g.d (Gs _)⟩
lemma Kc {b:Z} (a:0< b) (w:Nz b):K0 (Os a w)/\K0 (Ot a w):= ⟨B8.r λt=>(Kb a w t).1.ct,B8.r λt=>(Kb a w t).2.ct⟩
lemma Lx {b:Z} (c:b<=1/12) {s:Z} (a:s∈P0 b):s∈U1:=by dsimp only[P0,Oz] at a;exact ⟨by linarith[a.1],a.2⟩
lemma J0 {b s:Z} (a:s∈P0 b):1-s<=4*b:=by dsimp only[P0,Oz] at a;linarith[a.1]
lemma Lm (s:Z):x0 s=1/√2-∫ d in s..1,w0 d:=by have c:K0 w0:=B8.r λt=>(Lk t).ct;have h:=A9 (a:=s) (b:=1) (λt _=>Lj t) (c.ii s 1);rw[Nx] at h;linarith
lemma Md {i:Z} (d:0< i) (v:i<=1/12) {w:Nz i} (k:w∈Op i) {s:Z} (g:s∈P0 i):s∈U1/\Os d w s∈I (3/5:Z) 1/\Ot d w s∈I (3/5:Z) 1/\|(Oq d w s).1|<=2/\|(Oq d w s).2|<=2/\(1-i<=s->Os d w s=x0 s/\Ot d w s=x0 s):=by
 have n:s∈U1:=Lx v g;have m:=Mu n;have B:=J0 g;have p:|Os d w s-x0 s|<=4*i/20/\|Ot d w s-x0 s|<=4*i/20:=by
  have A:K0 (λc=>(Oq d w c).1):=Ea.o (Ks d w);have z:K0 (λc=>(Oq d w c).2):=E5.o (Ks d w);have q:K0 w0:=B8.r λt=>(Lk t).ct;refine ⟨?_,?_⟩
  ·rw[Os,Lm s,show (1/√2-∫ c in s..1,(Oq d w c).1)-(1/√2-∫ c in s..1,w0 c) =
      -(∫ c in s..1,((Oq d w c).1-w0 c)) by rw[B3 (A.ii s 1) (q.ii s 1)];ring,
      H0]
   have h:=A5 (a:=s) (b:=1) (C:=1/20) (f:=λc=>(Oq d w c).1-w0 c) λc e=>(by rw[Fz g.2] at e;have j:c∈P0 i:=⟨g.1.t e.1.l,e.2⟩;rw[Q3,Mc d w j];exact (k.1 ⟨c,j⟩).1);rw[Q3,Eo (Sn g.2)] at h;nlinarith
  ·rw[Ot,Lm s,show (1/√2-∫ c in s..1,(Oq d w c).2)-(1/√2-∫ c in s..1,w0 c) =
      -(∫ c in s..1,((Oq d w c).2-w0 c)) by rw[B3 (z.ii s 1) (q.ii s 1)];ring,
      H0]
   have h:=A5 (a:=s) (b:=1) (C:=1/20) (f:=λc=>(Oq d w c).2-w0 c) λc e=>(by rw[Fz g.2] at e;have j:c∈P0 i:=⟨g.1.t e.1.l,e.2⟩;rw[Q3,Mc d w j];exact (k.1 ⟨c,j⟩).2);rw[Q3,Eo (Sn g.2)] at h;nlinarith
 have H:=Ep p.1;have F:=Ep p.2;have D:-(1/20:Z)<=(Oq d w s).1-w0 s/\(Oq d w s).1-w0 s<=1/20:=Ep (by rw[Mc d w g];exact (k.1 ⟨s,g⟩).1);have G:-(1/20:Z)<=(Oq d w s).2-w0 s/\(Oq d w s).2-w0 s<=1/20:=Ep (by rw[Mc d w g];exact (k.1 ⟨s,g⟩).2);refine ⟨n,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,Em ⟨by linarith[m.2.2.1],by linarith[m.2.2.2]⟩,Em ⟨by linarith[m.2.2.1],by linarith[m.2.2.2]⟩,λu=>?_⟩;have y:∫ c in s..1,(Oq d w c).1=∫ c in s..1,w0 c:=Au λc e=>(by rw[G7 g.2] at e;have j:c∈P0 i:=⟨g.1.t e.1,e.2⟩;rw[Mc d w j,k.2 ⟨c,j⟩ (u.t e.1)]);have x:∫ c in s..1,(Oq d w c).2=∫ c in s..1,w0 c:=Au λc e=>(by rw[G7 g.2] at e;have j:c∈P0 i:=⟨g.1.t e.1,e.2⟩;rw[Mc d w j,k.2 ⟨c,j⟩ (u.t e.1)]);exact ⟨by rw[Os,y,<-Lm],by rw[Ot,x,<-Lm]⟩
lemma Mw {i:Z} (d:0< i) (e g:Nz i) {s:Z} (j:s∈P0 i):|Os d e s-Os d g s|<=4*i*dist e g/\|Ot d e s-Ot d g s|<=4*i*dist e g:=by
 have n:K0 (λc=>(Oq d e c).1):=Ea.o (Ks d e);have m:K0 (λc=>(Oq d g c).1):=Ea.o (Ks d g);have k:K0 (λc=>(Oq d e c).2):=E5.o (Ks d e);have l:K0 (λc=>(Oq d g c).2):=E5.o (Ks d g);have p:=J0 j;refine ⟨?_,?_⟩
 ·rw[Os,Os,show (1/√2-∫ c in s..1,(Oq d e c).1)-(1/√2-∫ c in s..1,(Oq d g c).1) =
     -(∫ c in s..1,((Oq d e c).1-(Oq d g c).1)) by
       rw[B3 (n.ii s 1) (m.ii s 1)];ring,H0]
  have h:=A5 (a:=s) (b:=1) (C:=dist e g) (f:=λc=>(Oq d e c).1-(Oq d g c).1) λc _=>(by rw[Q3];exact (Lw d e g c).1);rw[Q3,Eo (Sn j.2)] at h;nlinarith[Fq (x:=e) (y:=g)]
 ·rw[Ot,Ot,show (1/√2-∫ c in s..1,(Oq d e c).2)-(1/√2-∫ c in s..1,(Oq d g c).2) =
     -(∫ c in s..1,((Oq d e c).2-(Oq d g c).2)) by
       rw[B3 (k.ii s 1) (l.ii s 1)];ring,H0]
  have h:=A5 (a:=s) (b:=1) (C:=dist e g) (f:=λc=>(Oq d e c).2-(Oq d g c).2) λc _=>(by rw[Q3];exact (Lw d e g c).2);rw[Q3,Eo (Sn j.2)] at h;nlinarith[Fq (x:=e) (y:=g)]
lemma Kd {b:Z} (a:0< b) (m:b<=1/12) {w:Nz b} (k:w∈Op b):(∀t∈P0 b,(Oq a w t).1<=-(3/40)/\(Oq a w t).2<=-(3/40))/\StrictAntiOn (Os a w) (P0 b)/\StrictAntiOn (Ot a w) (P0 b):=by
 have g:=Kc a w;have e:∀t∈P0 b,(Oq a w t).1<=-(3/40)/\(Oq a w t).2<=-(3/40):=λt d=>(by have i:=Mu (Lx m d);have q:=Ep (by rw[Mc a w d];exact (k.1 ⟨t,d⟩).1:|(Oq a w t).1-w0 t|<=1/20);have r:=Ep (by rw[Mc a w d];exact (k.1 ⟨t,d⟩).2:|(Oq a w t).2-w0 t|<=1/20);exact ⟨by linarith[q.2,i.2.2.2],by linarith[r.2,i.2.2.2]⟩);have h:∀ {f f':Z->Z},K0 f->(∀t,Y f (f' t) t)->(∀t∈P0 b,f' t<=-(3/40))->StrictAntiOn f (P0 b):=λ{f f'} hfc hfd hfn t₁ ht₁ t₂ ht₂ hlt=>by obtain ⟨c,j,n⟩:=Ba f f' hlt hfc.c λt _=>hfd t;have s:f t₂-f t₁=f' c*(t₂-t₁):=(G4 (Sp hlt).z).p n.y;nlinarith[hfn c ⟨ht₁.1.t j.1.l,j.2.l.t ht₂.2⟩,Sp hlt]
 exact ⟨e,h g.1 (λt=>(Kb a w t).1) (λt d=>(e t d).1),h g.2 (λt=>(Kb a w t).2) (λt d=>(e t d).2)⟩
def Ou (k:ℕ) {c:Z} (b:0< c) (d:Z) (w:Nz c) (s:Z):Z:= Oy k s+Lh k c d s-∫ a in s..1,Ny k c d s a (Os b w a) (Ot b w a) (Oq b w a).1 (Oq b w a).2
def Ov {c:Z} (a:0< c) (b:Z) (w:Nz c) (s:Z):Z:= Nk s (Os a w s) (Ot a w s) (O8 c b s) (Np c b s) (Ou 1 a b w s) (Ou 2 a b w s)
def Ow {c:Z} (a:0< c) (b:Z) (w:Nz c) (s:Z):Z:= Nl s (Os a w s) (Ot a w s) (O8 c b s) (Np c b s) (Ou 1 a b w s) (Ou 2 a b w s)
lemma Ke {a c:Z} (b:0< a) (i:a<=1) (f:0<=c) (e:10*c/a^3<=1/100) (u d:Z):|Ns a c u d|<=1/100/\|N5 a c u d|<=1/100/\|Mr a c u d|<=1/100:=by have h:=Lf b f u d;have l:c/a<=10*c/a^3:=(by rw[Dy b (Gx b 3)];have j:a^2<=1:=(by nlinarith only[b,i]);have g:a^3<=a:=(by nlinarith only[b,j]);nlinarith only[f,b,g]);have k:c/a^2<=10*c/a^3:=(by rw[Dy (Gx b 2) (Gx b 3)];have g:a^3<=a^2:=(by nlinarith only[b,i,Gj a]);nlinarith only[f,b,Gj a,g]);exact ⟨h.1.t (l.t e),h.2.1.t (k.t e),h.2.2.t e⟩
lemma Ly {d e s c ξ:Z} (k:0< d) (j:d<=1) (m:0<=e) (i:10*e/d^3<=1/100) (y:s∈U1) (n:c∈U1) (t:3/5<=|ξ|) (r:|ξ|<=1):|Nw d e s c ξ|<=400:=by unfold Nw;rw[Gq,Eo (by norm_num:(0:Z)<=2)];have h:=A5 (a:=(0:Z)) (b:=π/2) (C:=100) (f:=λg=>(cos g)^2*Nv d e (s+(sin g)^2*(c-s)) c ξ) λg _=>(by set u:=s+(sin g)^2*(c-s);have x:u∈U1:=Ik y n;have p:=Km k j m i u;have v:=Km k j m i c;have q:=Ke k j m i u c;have w:=Lg x n t r p.1 v.1 p.2.1 q.1 q.2.1;rw[Q3,Gq,Eo (Gj _)];have A:(cos g)^2<=1:=Cw g;unfold Nv;nlinarith[Gj (cos g),G8 (Nf u c ξ (O8 d e u) (O8 d e c) (Np d e u) (Ns d e u c) (N5 d e u c)),w]);rw[Q3,S7,G2 (by positivity:0<π/2)] at h;have z:π<=4:=Dx.l;linarith[h]
lemma Ln {e g s d q n:Z} (x:0< e) (v:e<=1) (y:0<=g) (t:10*g/e^3<=1/100) (K:s∈U1) (w:d∈U1) (D:3/5<=|q|) (M:|q|<=1) (B:3/5<=|n|) (N:|n|<=1):|Nw e g s d q-Nw e g s d n|<=120000*|q-n|:=by
 have R:=(I6 x v y t {r | 3/5<=|r|} (λ_ h=>h)).2.1;have F:∀r,3/5<=|r|->I0 (λj=>(cos j)^2*Nv e g (s+(sin j)^2*(d-s)) d r) V0 0 (π/2):=λr P=>by refine (((Cn.k 2).c).m (R.o ((((Dc.a (((Cj).k 2).m Dc)).p Dc).p Dc).c) λj _=>⟨⟨Ik K w,w⟩,P⟩)).i (by positivity)
 unfold Nw
 rw[<-mul_sub,Gq,Eo (by norm_num:(0:Z)<=2),
   <-B3 (F q D) (F n B)]
 have h:=A5 (a:=(0:Z)) (b:=π/2) (C:=30000*|q-n|)
  (f:=λj=>(cos j)^2*Nv e g (s+(sin j)^2*(d-s)) d q -
    (cos j)^2*Nv e g (s+(sin j)^2*(d-s)) d n) λj _=>by
   set u:=s+(sin j)^2*(d-s);have Q:u∈U1:=Ik K w;have z:=Km x v y t u;have H:=Km x v y t d;have A:=Ke x v y t u d;have G:=M8 Q w D M B N z.1 z.1 H.1 H.1 z.2.1 z.2.1 A.1 A.1 A.2.1 A.2.1;simp only[Sf,abs_zero,S6] at G;rw[Q3,<-mul_sub,Gq,Eo (Gj _)];have T:(cos j)^2<=1:=Cw j;unfold Nv;nlinarith[Gj (cos j),G8 (Nf u d q (O8 e g u) (O8 e g d) (Np e g u) (Ns e g u d) (N5 e g u d)-Nf u d n (O8 e g u) (O8 e g d) (Np e g u) (Ns e g u d) (N5 e g u d)),G]
 rw[Q3,S7,G2 (by positivity:0<π/2)] at h;have S:π<=4:=Dx.l;nlinarith[h,G8 (q-n)]
lemma Kt {d j s g ξ:Z} (q:0< d) (t:d<=1) (r:0<=j) (w:10*j/d^3<=1/100) (N:s∈U1) (x:g∈U1) (D:3/5<=|ξ|) (A:|ξ|<=1):|Nw d j s g ξ-Nw d 0 s g ξ|<=600000/d^2*j:=by
 have M:=(I6 q t r w {ξ} (λ_ h=>by rwa[Set.mem_singleton_iff.p h])).2.1;have U:=(I6 q t Ha (by simp) {ξ} (λ_ h=>by rwa[Set.mem_singleton_iff.p h])).2.1;have B:∀ (e:Z),J (λp:(Z × Z) × Z=>Nv d e p.1.1 p.1.2 p.2) ((U1 ×ˢ U1) ×ˢ {ξ})->I0 (λn=>(cos n)^2*Nv d e (s+(sin n)^2*(g-s)) g ξ) V0 0 (π/2):=λe S=>(((Cn.k 2).c).m (S.o ((((Dc.a (((Cj).k 2).m Dc)).p Dc).p Dc).c) λn _=>⟨⟨Ik N x,x⟩,Set.mem_singleton ξ⟩)).i (by positivity);unfold Nw
 rw[<-mul_sub,Gq,Eo (by norm_num:(0:Z)<=2),
   <-B3 (B j M) (B 0 U)]
 have h:=A5 (a:=(0:Z)) (b:=π/2) (C:=150000/d^2*j)
  (f:=λn=>(cos n)^2*Nv d j (s+(sin n)^2*(g-s)) g ξ -
    (cos n)^2*Nv d 0 (s+(sin n)^2*(g-s)) g ξ) λn _=>by
   set u:=s+(sin n)^2*(g-s);have hu:u∈U1:=Ik N x;have K:=Km q t r w u;have a2:=Km q t r w g;have P:=Ke q t r w u g;have y:O8 d 0 u=0/\Np d 0 u=0/\Ns d 0 u g=0/\N5 d 0 u g=0:=⟨by simp[O8],by simp[Np],by unfold Ns Np;simp,by unfold N5 Nq;simp⟩;have V:O8 d 0 g=0:=(by simp[O8]);have v:|(0:Z)|<=1/100:=(by norm_num);have F:=M8 hu x D A D A K.1 v a2.1 v K.2.1 v P.1 v P.2.1 v;simp only[Sf,abs_zero,zero_add,S7] at F;have G:=Lv q r u;have a0:=Lv q r g;have H:=Lf q r u g;have a1:j<=j/d^2:=(by rw[Ff (Gx q 2)];have z:d^2<=1:=(by nlinarith only[q,t]);nlinarith only[r,z]);have T:j/d<=j/d^2:=(by rw[Dy q (Gx q 2)];have z:d^2<=d:=(by nlinarith only[q,t]);nlinarith only[r,q,z]);have Q:|O8 d j u|+|O8 d j g|+|Np d j u|+|Ns d j u g|+|N5 d j u g|<=5*(j/d^2):=(by linarith[G.1,a0.1,G.2.1,H.1,H.2.1,a1,T]);rw[Q3,<-mul_sub,Gq,Eo (Gj _)];have M:(cos n)^2<=1:=Cw n;have R:|Nv d j u g ξ-Nv d 0 u g ξ|<=150000/d^2*j:=(by have h':30000*(5*(j/d^2))=150000/d^2*j:=(by ring);unfold Nv;rw[y.1,V,y.2.1,y.2.2.1,y.2.2.2];nlinarith only[F,Q,h']);nlinarith[Gj (cos n),G8 (Nv d j u g ξ-Nv d 0 u g ξ),R]
 rw[Q3,S7,G2 (by positivity:0<π/2)] at h;have W:π<=4:=Dx.l
 calc 2*|∫ n in (0:Z)..(π/2),((cos n)^2*Nv d j (s+(sin n)^2*(g-s)) g ξ -
         (cos n)^2*Nv d 0 (s+(sin n)^2*(g-s)) g ξ)|
     <= 2*(150000/d^2*j*(π/2)):=by linarith
   _=(150000/d^2*j)*π:=by ring
   _<=(150000/d^2*j)*4:=Bj W (by positivity)
   _=600000/d^2*j:=by ring
lemma Lz (k:ℕ) {a b s c x y f g:Z} (m:0< a) (j:a<=1) (n:0<=b) (i:10*b/a^3<=1/100) (p:s∈U1) (l:c∈U1) (e:x∈I (3/5:Z) 1) (d:y∈I (3/5:Z) 1) (q:|f|<=2) (r:|g|<=2):|Ny k a b s c x y f g|<=1600:=by
 have v:=Ly (ξ:=-x) m j n i p l
  (by rw[H0,G2 (by linarith[e.1])];exact e.1)
  (by rw[H0,G2 (by linarith[e.1])];exact e.2)
 have w:=Ly (ξ:=y) m j n i p l
  (by rw[G2 (by linarith[d.1])];exact d.1)
  (by rw[G2 (by linarith[d.1])];exact d.2)
 have u:|if k=1 then -x else (1:Z)|<=1:=by
  split_ifs;rw[H0,G2 (by linarith[e.1])];exact e.2;norm_num
 have t:|if k=1 then y else (1:Z)|<=1:=by
  split_ifs;rw[G2 (by linarith[d.1])];exact d.2;norm_num
 unfold Ny;rw[H0]
 have A:|(if k=1 then -x else (1:Z))*Nw a b s c (-x)*f|<=800:=by
  rw[Gq,Gq]
  have h:|if k=1 then -x else (1:Z)| * |Nw a b s c (-x)|<=400:=Gf u v (G8 _) Fh |>.te (by ring)
  exact (Gf h q (G8 _) (by norm_num)).te (by ring)
 have z:|(if k=1 then y else (1:Z))*Nw a b s c y*g|<=800:=by
  rw[Gq,Gq]
  have h:|if k=1 then y else (1:Z)| * |Nw a b s c y|<=400:=Gf t w (G8 _) Fh |>.te (by ring)
  exact (Gf h r (G8 _) (by norm_num)).te (by ring)
 linarith[Gb ((if k=1 then -x else (1:Z))*Nw a b s c (-x)*f) ((if k=1 then y else (1:Z))*Nw a b s c y*g)]
lemma Mm (k:ℕ) {a b s c g f h i j n m l:Z} (z:0< a) (x:a<=1) (A:0<=b) (w:10*b/a^3<=1/100) (C:s∈U1) (y:c∈U1) (t:g∈I (3/5:Z) 1) (v:f∈I (3/5:Z) 1) (u:h∈I (3/5:Z) 1) (r:i∈I (3/5:Z) 1) (Q:|j|<=2) (S:|n|<=2) (N:|m|<=2) (P:|l|<=2):|Ny k a b s c g h j m-Ny k a b s c f i n l|<=250000*(|g-f|+|h-i|+|j-n|+|m-l|):=by
 have D:∀ (d e p q:Z),3/5<=|d|->|d|<=1->3/5<=|e|->|e|<=1->|p|<=2->|q|<=2->|(if k=1 then d else (1:Z))*Nw a b s c d*p-(if k=1 then e else (1:Z))*Nw a b s c e*q|<=250000*(|d-e|+|p-q|):=by
  intro d e p q G B M F a5 a1;have a4:=Ly z x A w C y G B;have a0:=Ly z x A w C y M F;have T:=Ln z x A w C y G B M F
  have H:|if k=1 then d else (1:Z)|<=1:=by split_ifs;exact B;norm_num
  have W:|(if k=1 then d else (1:Z))-(if k=1 then e else (1:Z))|<=|d-e|:=by
   split_ifs;exact Ha;simp
  have a3:|(if k=1 then d else (1:Z))*Nw a b s c d-(if k=1 then e else (1:Z))*Nw a b s c e|<=120400*|d-e|:=by
   have hm:=L5 H a0 (b₁:=Nw a b s c d) (a₂:=if k=1 then e else (1:Z))
   linarith
  have R:|(if k=1 then d else (1:Z))*Nw a b s c d|<=400:=by rw[Gq];exact (Gf H a4 (G8 _) Fh).te (by ring)
  have V:=L5 R a1 (b₁:=p) (a₂:=(if k=1 then e else (1:Z))*Nw a b s c e)
  linarith[V,a3,G8 (d-e),G8 (p-q)]
 have K:=D (-g) (-f) j n
  (by rw[H0,G2 (by linarith[t.1])];exact t.1)
  (by rw[H0,G2 (by linarith[t.1])];exact t.2)
  (by rw[H0,G2 (by linarith[v.1])];exact v.1)
  (by rw[H0,G2 (by linarith[v.1])];exact v.2) Q S
 have a2:=D h i m l
  (by rw[G2 (by linarith[u.1])];exact u.1)
  (by rw[G2 (by linarith[u.1])];exact u.2)
  (by rw[G2 (by linarith[r.1])];exact r.1)
  (by rw[G2 (by linarith[r.1])];exact r.2) N P
 have U:|-g - -f|=|g-f|:=(by rw[show -g - -f=-(g-f) by ring,H0]);rw[U] at K;unfold Ny
 rw[show -((if k=1 then -g else 1)*Nw a b s c (-g)*j+(if k=1 then h else 1)*Nw a b s c h*m) - -((if k=1 then -f else 1)*Nw a b s c (-f)*n+(if k=1 then i else 1)*Nw a b s c i*l)=-(((if k=1 then -g else 1)*Nw a b s c (-g)*j-(if k=1 then -f else 1)*Nw a b s c (-f)*n)+((if k=1 then h else 1)*Nw a b s c h*m-(if k=1 then i else 1)*Nw a b s c i*l)) by ring,H0]
 linarith[K,a2,Gb ((if k=1 then -g else 1)*Nw a b s c (-g)*j-(if k=1 then -f else 1)*Nw a b s c (-f)*n) ((if k=1 then h else 1)*Nw a b s c h*m-(if k=1 then i else 1)*Nw a b s c i*l)]
lemma Id (k:ℕ) {d j:Z} (b:0< d) (f:d<=1/12) (A:0<=j) (r:10*j/d^3<=1/100) {w:Nz d} (q:w∈Op d):J (λp:Z × Z=>Ny k d j p.1 p.2 (Os b w p.2) (Ot b w p.2) (Oq b w p.2).1 (Oq b w p.2).2) (P0 d ×ˢ P0 d):=by
 have l:=(Ic b (by linarith) A r {C | 3/5<=|C|} (λ_ h=>h)).2.1;have i:=Kc b w;have t:K0 (λs=>(Oq b w s).1):=Ea.o (Ks b w);have v:K0 (λs=>(Oq b w s).2):=E5.o (Ks b w);have x:J (λp:Z × Z=>(p,-Os b w p.2)) (P0 d ×ˢ P0 d):=(Ef.p (i.1.n.o E5)).c;have u:J (λp:Z × Z=>(p,Ot b w p.2)) (P0 d ×ˢ P0 d):=(Ef.p (i.2.o E5)).c
 have B:=l.o x λp e =>
  ⟨⟨Lx f e.1,Lx f e.2⟩,by
    show 3/5<=|-Os b w p.2|
    have g:=(Md b f q e.2).2.1
    rw[H0,G2 (by linarith[g.1])];exact g.1⟩
 have e:=l.o u λp e =>
  ⟨⟨Lx f e.1,Lx f e.2⟩,by
    show 3/5<=|Ot b w p.2|
    have g:=(Md b f q e.2).2.2.1
    rw[G2 (by linarith[g.1])];exact g.1⟩
 have y:J (λp:Z × Z=>if k=1 then -Os b w p.2 else (1:Z)) (P0 d ×ˢ P0 d):=by
  split_ifs;exact (i.1.n.o E5).c;exact X
 have z:J (λp:Z × Z=>if k=1 then Ot b w p.2 else (1:Z)) (P0 d ×ˢ P0 d):=by
  split_ifs;exact (i.2.o E5).c;exact X
 unfold Ny;exact (((y.m B).m (t.o E5).c).a ((z.m e).m (v.o E5).c)).n
lemma Hr (k:ℕ) {a e:Z} (b:0< a) (j:a<=1/12) (l:0<=e) (h:10*e/a^3<=1/100) {w:Nz a} (m:w∈Op a) {s:Z} (f:s∈P0 a):I0 (λd=>Ny k a e s d (Os b w d) (Ot b w d) (Oq b w d).1 (Oq b w d).2) V0 s 1:= ((Id k b j l h m).o (Dc.p Ef).c λ_ g=>⟨f,⟨f.1.t g.1,g.2⟩⟩).i f.2
lemma Kf {b d:Z} (e:0< b) (l:b<=1/12) (r:0<=d) (t:10*d/b^3<=1/100) (K:d<=b/8) {w:Nz b} (D:w∈Op b):J (Ou 1 e d w) (P0 b)/\J (Ou 2 e d w) (P0 b)/\J (λs=>(Ov e d w s,Ow e d w s)) (P0 b):=by
 have H:P0 b ⊆ U1:=λ_ i=>Lx l i;have f:=Kc e w;have G:∀k:ℕ,J (Ou k e d w) (P0 b):=λk=>(by have M:=((Iy k e (by linarith)).choose_spec.2 d r K).1;exact (((Mv k).1.u H).a (M.u H)).s (Hj (by unfold Oz;linarith) (Id k e l r t D)));have y:=G 1;have A:=G 2;refine ⟨y,A,ContinuousOn.p ?_ ?_⟩
 ·unfold Ov Nk;have x:J (λs=>√(O9 s s (-Os e w s) (O8 b d s) (O8 b d s) (Np b d s))) (P0 b):=by
   unfold O9;have h:K0 (O8 b d):=K5 b d;have B:K0 (Np b d):=Ji b d;exact ((((f.1.n.a B).m (((Ef.a Ef).m f.1.n).a h |>.a h))).q).c
  refine ((y.s (f.2.c.m A)).m x).v ((X.m (f.1.c.a f.2.c)).m ((Dq.m f.1.c).s (K5 b d).c)) λs i=>?_
  have g:=Md e l D i;have j:=(Km e (by linarith) r t s).1;rw[H3] at j;have C:0< Os e w s+Ot e w s:=(by linarith[g.2.1.1,g.2.2.1.1]);have F:0< s*Os e w s-O8 b d s:=(by nlinarith[g.1.1,g.2.1.1,j.2]);exact Fk (Fk L.z C.z) F.z
 ·unfold Ow Nl;have x:J (λs=>√(O9 s s (Ot e w s) (O8 b d s) (O8 b d s) (Np b d s))) (P0 b):=by
   unfold O9;have h:K0 (O8 b d):=K5 b d;have B:K0 (Np b d):=Ji b d;exact ((((f.2.a B).m (((Ef.a Ef).m f.2).a h |>.a h))).q).c
  refine ((y.a (f.1.c.m A)).m x).v ((X.m (f.1.c.a f.2.c)).m ((Dq.m f.2.c).a (K5 b d).c)) λs i=>?_
  have g:=Md e l D i;have j:=(Km e (by linarith) r t s).1;rw[H3] at j;have C:0< Os e w s+Ot e w s:=(by linarith[g.2.1.1,g.2.2.1.1]);have F:0< s*Ot e w s+O8 b d s:=(by nlinarith[g.1.1,g.2.2.1.1,j.1]);exact Fk (Fk L.z C.z) F.z
lemma Ku {d c:Z} (b:0< d) (n:d<=1/12) (T:0<=c) (_hε_sm:10*c/d^3<=1/100) (N:c<=d/8) {w:Nz d} (r:w∈Op d) {s:Z} (i:s∈P0 d) (m:1-d<=s):Ov b c w s=w0 s/\Ow b c w s=w0 s:=by
 have F:=(Md b n r i).2.2.2.2.2 m;have D:=Ib b c s (λh=>by linarith[h.2]);have z:∀k:ℕ,Ou k b c w s=-(π*Od k 1 0 s s (x0 s) (x0 s) (w0 s) (w0 s)):=λk=>by
  have P:=((Iy k b (by linarith)).choose_spec.2 c T N).2.2.2.2.1 s ⟨m,i.2⟩;have M:∫ a in s..1,Ny k d c s a (Os b w a) (Ot b w a) (Oq b w a).1 (Oq b w a).2=∫ a in s..1,Ny k 1 0 s a (x0 a) (x0 a) (w0 a) (w0 a):=by
   refine Au λa j=>?_
   rw[G7 i.2] at j;have q:a∈P0 d:=⟨i.1.t j.1,j.2⟩;have g:1-d<=a:=m.t j.1;have B:=(Md b n r q).2.2.2.2.2 g;have Q:Oq b w a=(w0 a,w0 a):=(by rw[Mc b w q,r.2 ⟨a,q⟩ g]);have A:∀u,Nw d c s a u=Nw 1 0 s a u:=λu=>by
    unfold Nw;congr 1;refine Au λe _=>?_
    have G:1-d<=s+(sin e)^2*(a-s):=(by have:s+(sin e)^2*(a-s)=(1-(sin e)^2)*s+(sin e)^2*a:=(by ring);nlinarith[Gj (sin e),Real.sin_sq_le_one e,m,g]);have H:=Ib b c (s+(sin e)^2*(a-s)) (λh=>by linarith[h.2,G]);have U:=Ib b c a (λh=>by linarith[h.2,g]);have K:=Jn b c (s+(sin e)^2*(a-s)) a G g
    have f:O8 1 0 (s+(sin e)^2*(a-s))=0/\O8 1 0 a=0/\Np 1 0 (s+(sin e)^2*(a-s))=0/\Ns 1 0 (s+(sin e)^2*(a-s)) a=0/\N5 1 0 (s+(sin e)^2*(a-s)) a=0:=
     ⟨by simp[O8],by simp[O8],by simp[Np],
      by unfold Ns Np;simp,by unfold N5 Nq;simp⟩
    unfold Nv;rw[H.1,U.1,H.2.1,K.1,K.2.1,f.1,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2]
   unfold Ny;rw[B.1,B.2,Q,A,A]
  unfold Ou Oy;rw[P.1,M];ring
 have v:=Lx n i;have l:=Mu v
 have R:=Mk (x:=x0 s) (y:=x0 s) v ⟨by linarith[l.1],by linarith[l.2.1]⟩ ⟨by linarith[l.1],by linarith[l.2.1]⟩
  (by norm_num:|(0:Z)|<=1/100) (by norm_num:|(0:Z)|<=1/100)
  (r1:=Ou 1 b c w s) (r2:=Ou 2 b c w s) (wp1:=w0 s) (wp2:=w0 s)
 have S:π*((-x0 s)*Nu s s (-x0 s) 0 0 0*w0 s+x0 s*Nu s s (x0 s) 0 0 0*w0 s)=Ou 1 b c w s/\π*(Nu s s (-x0 s) 0 0 0*w0 s+Nu s s (x0 s) 0 0 0*w0 s)=Ou 2 b c w s:=(by have f:O8 1 0 s=0/\Ns 1 0 s s=0:=⟨by simp[O8],by unfold Ns Np;simp⟩;rw[z 1,z 2];unfold Od Oa;rw[f.1,f.2];simp;constructor <;> ring);have C:=R.p S;unfold Ov Ow;rw[F.1,F.2,D.1,D.2.1];exact ⟨C.1.y,C.2.y⟩
lemma Me {d:Z} (a:0< d) (A:d<=1/12) {s:Z} (g:s∈P0 d):Ov a 0 (O1 a) s=w0 s/\Ow a 0 (O1 a) s=w0 s:=by
 have u:Os a (O1 a) s=x0 s/\Ot a (O1 a) s=x0 s:=by
  have f:∀b∈uIcc s (1:Z),(Oq a (O1 a) b).1=w0 b/\(Oq a (O1 a) b).2=w0 b:=λb c=>by rw[G7 g.2] at c;rw[Mc a _ ⟨g.1.t c.1,c.2⟩];simp[O1]
  exact ⟨by rw[Os,Au λb c=>(f b c).1,<-Lm],
         by rw[Ot,Au λb c=>(f b c).2,<-Lm]⟩
 have i:=Lx A g;have m:∀k:ℕ,Ou k a 0 (O1 a) s=-(π*Od k 1 0 s s (x0 s) (x0 s) (w0 s) (w0 s)):=λk=>by
  have B:Lh k d 0 s=0:=(by have v:=((Iy k a (by linarith)).choose_spec.2 0 Ha (by linarith)).2.2.2.2.2 s i;simp at v;exact v.1);have z:∫ b in s..1,Ny k d 0 s b (Os a (O1 a) b) (Ot a (O1 a) b) (Oq a (O1 a) b).1 (Oq a (O1 a) b).2=∫ b in s..1,Ny k 1 0 s b (x0 b) (x0 b) (w0 b) (w0 b):=by
   refine Au λb c=>?_
   rw[G7 g.2] at c;have j:b∈P0 d:=⟨g.1.t c.1,c.2⟩;have q:Os a (O1 a) b=x0 b/\Ot a (O1 a) b=x0 b:=by
    have f:∀t∈uIcc b (1:Z),(Oq a (O1 a) t).1=w0 t/\(Oq a (O1 a) t).2=w0 t:=λt e=>by rw[G7 j.2] at e;rw[Mc a _ ⟨j.1.t e.1,e.2⟩];simp[O1]
    exact ⟨by rw[Os,Au λt e=>(f t e).1,<-Lm],
           by rw[Ot,Au λt e=>(f t e).2,<-Lm]⟩
   have C:Oq a (O1 a) b=(w0 b,w0 b):=(by rw[Mc a _ j];rfl);have n:∀l,Nw d 0 s b l=Nw 1 0 s b l:=λl=>by unfold Nw;congr 1;exact Au λG _=>by rw[(J5 d 1).2.1]
   unfold Ny;rw[q.1,q.2,C,n,n]
  unfold Ou Oy;rw[B,z];ring
 have h:=Mu i
 have D:=Mk (x:=x0 s) (y:=x0 s) i ⟨by linarith[h.1],by linarith[h.2.1]⟩ ⟨by linarith[h.1],by linarith[h.2.1]⟩
  (by norm_num:|(0:Z)|<=1/100) (by norm_num:|(0:Z)|<=1/100)
  (r1:=Ou 1 a 0 (O1 a) s) (r2:=Ou 2 a 0 (O1 a) s) (wp1:=w0 s) (wp2:=w0 s)
 have F:π*((-x0 s)*Nu s s (-x0 s) 0 0 0*w0 s+x0 s*Nu s s (x0 s) 0 0 0*w0 s)=Ou 1 a 0 (O1 a) s/\π*(Nu s s (-x0 s) 0 0 0*w0 s+Nu s s (x0 s) 0 0 0*w0 s)=Ou 2 a 0 (O1 a) s:=(by have w:O8 1 0 s=0/\Ns 1 0 s s=0:=⟨by simp[O8],by unfold Ns Np;simp⟩;rw[m 1,m 2];unfold Od Oa;rw[w.1,w.2];simp;constructor <;> ring);have r:=D.p F;unfold Ov Ow;rw[u.1,u.2,show O8 d 0 s=0 by simp[O8],show Np d 0 s=0 by simp[Np]];exact ⟨r.1.y,r.2.y⟩
lemma Mn (k:ℕ) {i j:Z} (d:0< i) (m:i<=1/12) (w:0<=j) (r:10*j/i^3<=1/100) {e g:Nz i} (z:e∈Op i) (B:g∈Op i) {s:Z} (n:s∈P0 i):|Ou k d j e s-Ou k d j g s|<=3000000*i*dist e g:=by
 have G:i<=1:=m.t (by norm_num);have F:=Lx m n;have H:=J0 n;have P:=Hr k d m w r z n;have M:=Hr k d m w r B n;unfold Ou
 rw[show (Oy k s+Lh k i j s-∫ c in s..1,Ny k i j s c (Os d e c) (Ot d e c) (Oq d e c).1 (Oq d e c).2) -
   (Oy k s+Lh k i j s-∫ c in s..1,Ny k i j s c (Os d g c) (Ot d g c) (Oq d g c).1 (Oq d g c).2) =
   -(∫ c in s..1,(Ny k i j s c (Os d e c) (Ot d e c) (Oq d e c).1 (Oq d e c).2 -
     Ny k i j s c (Os d g c) (Ot d g c) (Oq d g c).1 (Oq d g c).2)) by
       rw[B3 P M];ring,H0]
 have h:=A5 (a:=s) (b:=1) (C:=750000*dist e g)
  (f:=λc=>Ny k i j s c (Os d e c) (Ot d e c) (Oq d e c).1 (Oq d e c).2 -
    Ny k i j s c (Os d g c) (Ot d g c) (Oq d g c).1 (Oq d g c).2) λc v=>by
   rw[Fz n.2] at v;have u:c∈P0 i:=⟨n.1.t v.1.l,v.2⟩;have p:=Md d m z u;have q:=Md d m B u;have A:=Mw d e g u;have D:=Lw d e g c;have N:=Mm k d G w r F p.1 p.2.1 q.2.1 p.2.2.1 q.2.2.1 p.2.2.2.1 q.2.2.2.1 p.2.2.2.2.1 q.2.2.2.2.1;rw[Q3];have K:|Os d e c-Os d g c|+|Ot d e c-Ot d g c|+|(Oq d e c).1-(Oq d g c).1|+|(Oq d e c).2-(Oq d g c).2|<=3*dist e g:=(by nlinarith only[A.1,A.2,D.1,D.2,m,Fq (x:=e) (y:=g)]);nlinarith only[N,K]
 rw[Q3,Eo (Sn n.2)] at h;nlinarith only[h,H,Fq (x:=e) (y:=g)]
lemma La (k:ℕ) {e g C_Rt:Z} (c:0< e) (j:e<=1/12) (v:0<=g) (q:10*g/e^3<=1/100) {s:Z} (i:s∈P0 e) (A:|Lh k e g s|<=C_Rt*g) (B:Lh k e 0 s=0):|Ou k c g (O1 c) s-Ou k c 0 (O1 c) s|<=(C_Rt+2400000/e^2)*g:=by
 have z:e<=1:=j.t (by norm_num);have p:=Lx j i;have T:=Hr k c j v q (M9 c) i;have M:=Hr k c j Ha (by simp) (M9 c) i;unfold Ou;rw[B,S6]
 rw[show (Oy k s+Lh k e g s -
     ∫ d in s..1,Ny k e g s d (Os c (O1 c) d) (Ot c (O1 c) d) (Oq c (O1 c) d).1 (Oq c (O1 c) d).2) -
     (Oy k s-∫ d in s..1,Ny k e 0 s d (Os c (O1 c) d) (Ot c (O1 c) d) (Oq c (O1 c) d).1 (Oq c (O1 c) d).2) =
     Lh k e g s-∫ d in s..1,
       (Ny k e g s d (Os c (O1 c) d) (Ot c (O1 c) d) (Oq c (O1 c) d).1 (Oq c (O1 c) d).2 -
        Ny k e 0 s d (Os c (O1 c) d) (Ot c (O1 c) d) (Oq c (O1 c) d).1 (Oq c (O1 c) d).2) by
   rw[B3 T M];ring]
 have y:=A5 (a:=s) (b:=1) (C:=2400000/e^2*g)
  (f:=λd=>Ny k e g s d (Os c (O1 c) d) (Ot c (O1 c) d) (Oq c (O1 c) d).1 (Oq c (O1 c) d).2 -
    Ny k e 0 s d (Os c (O1 c) d) (Ot c (O1 c) d) (Oq c (O1 c) d).1 (Oq c (O1 c) d).2) λd u=>by
   rw[Fz i.2] at u;have h:=Md c j (M9 c) ⟨i.1.t u.1.l,u.2⟩
   have P:=Kt (ξ:=-Os c (O1 c) d) c z v q p h.1
    (by rw[H0,G2 (by linarith[h.2.1.1])];exact h.2.1.1)
    (by rw[H0,G2 (by linarith[h.2.1.1])];exact h.2.1.2)
   have H:=Kt (ξ:=Ot c (O1 c) d) c z v q p h.1
    (by rw[G2 (by linarith[h.2.2.1.1])];exact h.2.2.1.1)
    (by rw[G2 (by linarith[h.2.2.1.1])];exact h.2.2.1.2)
   have Q:|if k=1 then -Os c (O1 c) d else (1:Z)|<=1:=by
    split_ifs;rw[H0,G2 (by linarith[h.2.1.1])];exact h.2.1.2;norm_num
   have N:|if k=1 then Ot c (O1 c) d else (1:Z)|<=1:=by
    split_ifs;rw[G2 (by linarith[h.2.2.1.1])];exact h.2.2.1.2;norm_num
   rw[Q3];unfold Ny
   set n:=(if k=1 then -Os c (O1 c) d else (1:Z))*(Nw e g s d (-Os c (O1 c) d)-Nw e 0 s d (-Os c (O1 c) d))*(Oq c (O1 c) d).1
   set m:=(if k=1 then Ot c (O1 c) d else (1:Z))*(Nw e g s d (Ot c (O1 c) d)-Nw e 0 s d (Ot c (O1 c) d))*(Oq c (O1 c) d).2
   have D:-((if k=1 then -Os c (O1 c) d else 1)*Nw e g s d (-Os c (O1 c) d)*(Oq c (O1 c) d).1+(if k=1 then Ot c (O1 c) d else 1)*Nw e g s d (Ot c (O1 c) d)*(Oq c (O1 c) d).2) -
    -((if k=1 then -Os c (O1 c) d else 1)*Nw e 0 s d (-Os c (O1 c) d)*(Oq c (O1 c) d).1 +
      (if k=1 then Ot c (O1 c) d else 1)*Nw e 0 s d (Ot c (O1 c) d)*(Oq c (O1 c) d).2)=-(n+m):=by
    dsimp only[n,m];ring
   rw[D,H0];have S:|n|<=1200000/e^2*g:=(by dsimp only[n];rw[Gq,Gq];have w:=Gf Q P (G8 _) Fh;have x:=Gf w h.2.2.2.1 (G8 _) (by positivity);exact x.te (by ring));have R:|m|<=1200000/e^2*g:=(by dsimp only[m];rw[Gq,Gq];have w:=Gf N H (G8 _) Fh;have x:=Gf w h.2.2.2.2.1 (G8 _) (by positivity);exact x.te (by ring));have r:=Gb n m;have G:1200000/e^2*g+1200000/e^2*g=2400000/e^2*g:=(by ring);linarith
 rw[Q3,Eo (Sn i.2)] at y;have F:1-s<=1:=(by linarith[p.1]);have K:0<=2400000/e^2*g:=(by positivity);have r:=H1 (Lh k e g s) (∫ d in s..1,(Ny k e g s d (Os c (O1 c) d) (Ot c (O1 c) d) (Oq c (O1 c) d).1 (Oq c (O1 c) d).2-Ny k e 0 s d (Os c (O1 c) d) (Ot c (O1 c) d) (Oq c (O1 c) d).1 (Oq c (O1 c) d).2));nlinarith only[r,A,y,F,K]
lemma Jq:∃ (d:Z) (c:0< d),d<=1/12/\∃ (n:Z) (_hε₁:0< n),10*n/d^3<=1/100/\n<=d/8/\∃ (ax:Z),0<=ax/\∀f∈I (0:Z) n,∃w:Nz d,w∈Op d/\(∀s:P0 d,(w s).1=Ov c f w s.1/\(w s).2=Ow c f w s.1)/\dist w (O1 c)<=ax*f:=by
 obtain ⟨M1,bc⟩:=Er.b (Mv 1).1;obtain ⟨M2,bg⟩:=Er.b (Mv 2).1;set ab:=max (max M1 M2) 0;set a2:=ab+1601;have bd:1<=a2:=(by dsimp only[a2,ab];linarith[Ev (max M1 M2) 0]);obtain ⟨U,a6,ai⟩:=Ml bd;set N:Z:=U*(8+6000000);have bj:0<=N:=(by positivity);set d:Z:=min (1/12) (1/(2*(N+1)));have c:0< d:=H9 (by norm_num) (by positivity);have r:d<=1/12:=Fw _ _;have aa:d<=1:=r.t (by norm_num);have b5:N*d<=1/2:=(by have A:d*(2*(N+1))<=1:=(Ff (by linarith)).p (F6 _ _);nlinarith only[A,c]);obtain ⟨a7,b3,ac⟩:=Iy 1 c (by linarith);obtain ⟨a8,bh,a9⟩:=Iy 2 c (by linarith);set C_Rt:=max a7 a8;have al:0<=C_Rt:=le_trans b3 (Fn _ _);set u:Z:=U*(1+1/d+2*(C_Rt+2400000/d^2));have an:0<=u:=(by positivity);set n:Z:=min (min (d^3/1000) (d/8)) (min (1/(C_Rt+1)) (1/(40*(u+1))));have Q:0< n:=H9 (H9 (by positivity) (by positivity)) (H9 (by positivity) (by positivity));have a4:10*n/d^3<=1/100:=(by have A:n<=d^3/1000:=(Fw _ _).t (Fw _ _);rw[Fd (Gx c 3)];linarith);have a3:n<=d/8:=(Fw _ _).t (F6 _ _);have aj:C_Rt*n<=1:=(by have H:n*(C_Rt+1)<=1:=(Ff (by linarith)).p ((F6 _ _).t (Fw _ _));nlinarith only[H,Q]);have b2:u*n<=1/40:=(by have H:n*(40*(u+1))<=1:=(Ff (by linarith)).p ((F6 _ _).t (F6 _ _));nlinarith only[H,Q]);refine ⟨d,c,r,n,Q,a4,a3,2*u,by positivity,λf g=>?_⟩;have D:10*f/d^3<=1/100:=(Bc (by linarith[g.2]) (G5 c.l 3)).t a4;have a0:f<=d/8:=g.2.t a3;have bi:C_Rt*f<=1:=(Bj g.2 al).t aj;have B:∀e,0<=e->e<=n->∀k,(k=1\/k=2)->∀w∈Op d,∀s∈P0 d,|Ou k c e w s|<=a2:=by
  intro e V ag k hk w hw s m;have b7:10*e/d^3<=1/100:=(Bc (by linarith) (G5 c.l 3)).t a4;have ap:e<=d/8:=ag.t a3;have ar:C_Rt*e<=1:=(Bj ag al).t aj;have K:=Lx r m;have bb:|Oy k s|<=ab:=by
   rcases hk with rfl | rfl
   ·have:=bc s K;rw[Q3] at this;exact this.t ((Fn _ _).t (Fn _ _))
   ·have:=bg s K;rw[Q3] at this;exact this.t ((Ev _ _).t (Fn _ _))
  have bf:|Lh k d e s|<=1:=by
   rcases hk with rfl | rfl
   ·exact ((ac e V ap).2.2.2.2.2 s K).1.t ((Bb (Fn _ _) V).t ar)
   ·exact ((a9 e V ap).2.2.2.2.2 s K).1.t ((Bb (Ev _ _) V).t ar)
  have ba:|∫ v in s..1,Ny k d e s v (Os c w v) (Ot c w v) (Oq c w v).1 (Oq c w v).2|<=1600:=by have h:=A5 (a:=s) (b:=1) (C:=1600) λv ae=>(by rw[Fz m.2] at ae;have q:=Md c r hw ⟨m.1.t ae.1.l,ae.2⟩;rw[Q3];exact Lz k c aa V b7 K q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1);rw[Q3,Eo (Sn m.2)] at h;nlinarith only[h,K.1]
  unfold Ou;have A:=H1 (Oy k s+Lh k d e s) (∫ v in s..1,Ny k d e s v (Os c w v) (Ot c w v) (Oq c w v).1 (Oq c w v).2);have H:=Gb (Oy k s) (Lh k d e s);dsimp only[a2];linarith
 have am:∀i∈Op d,∀j∈Op d,∀s∈P0 d,|Ov c f i s-Ov c f j s|<=(1/2:Z)*dist i j/\|Ow c f i s-Ow c f j s|<=(1/2:Z)*dist i j:=(by intro i R j S s m;have ad:=Md c r R m;have b0:=Md c r S m;have G:=Km c aa g.1 D s;have ay:=Mw c i j m;have af:=Mn 1 c r g.1 D R S m;have ah:=Mn 2 c r g.1 D R S m;have F:=ai s (Os c i s) (Os c j s) (Ot c i s) (Ot c j s) (O8 d f s) (O8 d f s) (Np d f s) (Np d f s) (Ou 1 c f i s) (Ou 1 c f j s) (Ou 2 c f i s) (Ou 2 c f j s) ad.1 ad.2.1 b0.2.1 ad.2.2.1 b0.2.2.1 G.1 G.1 G.2.1 G.2.1 (B f g.1 g.2 1 (H5 rfl) i R s m) (B f g.1 g.2 1 (H5 rfl) j S s m) (B f g.1 g.2 2 (H6 rfl) i R s m) (B f g.1 g.2 2 (H6 rfl) j S s m);simp only[Sf,abs_zero,S6] at F;have as:|Os c i s-Os c j s|+|Ot c i s-Ot c j s|+|Ou 1 c f i s-Ou 1 c f j s|+|Ou 2 c f i s-Ou 2 c f j s|<=(8+6000000)*d*dist i j:=(by linarith[ay.1,ay.2,af,ah]);have aw:U*((8+6000000)*d*dist i j)<=(1/2:Z)*dist i j:=(by have:U*((8+6000000)*d*dist i j)=(N*d)*dist i j:=(by dsimp only[N];ring);rw[this];nlinarith only[b5,Fq (x:=i) (y:=j)]);unfold Ov Ow;exact ⟨F.1.t ((Bj as a6).t aw),F.2.t ((Bj as a6).t aw)⟩);have ak:∀s∈P0 d,|Ov c f (O1 c) s-w0 s|<=u*f/\|Ow c f (O1 c) s-w0 s|<=u*f:=by
  intro s m;have W:=Me c r m
  suffices h:|Ov c f (O1 c) s-Ov c 0 (O1 c) s|<=u*f /\
    |Ow c f (O1 c) s-Ow c 0 (O1 c) s|<=u*f by
   rwa[W.1,W.2] at h
  have q:=Md c r (M9 c) m;have G:=Km c aa g.1 D s;have aq:=Lv c g.1 s;have M:O8 d 0 s=0/\Np d 0 s=0:=⟨by simp[O8],by simp[Np]⟩;have af:=La 1 (C_Rt:=C_Rt) c r g.1 D m (((ac f g.1 a0).2.2.2.2.2 s q.1).1.t (Bb (Fn a7 a8) g.1)) (by have:=((ac 0 Ha (by linarith)).2.2.2.2.2 s q.1).1;simp at this;exact this);have ah:=La 2 (C_Rt:=C_Rt) c r g.1 D m (((a9 f g.1 a0).2.2.2.2.2 s q.1).1.t (Bb (Ev a7 a8) g.1)) (by have:=((a9 0 Ha (by linarith)).2.2.2.2.2 s q.1).1;simp at this;exact this)
  have F:=ai s (Os c (O1 c) s) (Os c (O1 c) s) (Ot c (O1 c) s) (Ot c (O1 c) s) (O8 d f s) (O8 d 0 s) (Np d f s) (Np d 0 s) (Ou 1 c f (O1 c) s) (Ou 1 c 0 (O1 c) s) (Ou 2 c f (O1 c) s) (Ou 2 c 0 (O1 c) s)
   q.1 q.2.1 q.2.1 q.2.2.1 q.2.2.1 G.1 (by simp[M.1]) G.2.1 (by simp[M.2])
   (B f g.1 g.2 1 (H5 rfl) _ (M9 c) s m) (B 0 Ha Q.l 1 (H5 rfl) _ (M9 c) s m)
   (B f g.1 g.2 2 (H6 rfl) _ (M9 c) s m) (B 0 Ha Q.l 2 (H6 rfl) _ (M9 c) s m)
  rw[M.1,M.2] at F;simp only[Sf,abs_zero,zero_add,S7] at F;have b9:|O8 d f s|+|Np d f s|+|Ou 1 c f (O1 c) s-Ou 1 c 0 (O1 c) s|+|Ou 2 c f (O1 c) s-Ou 2 c 0 (O1 c) s|<=(1+1/d+2*(C_Rt+2400000/d^2))*f:=(by have A:f/d=(1/d)*f:=(by ring);linarith[aq.1,aq.2.1,af,ah,A]);unfold Ov Ow;rw[M.1,M.2];have av:U*(|O8 d f s|+|Np d f s|+|Ou 1 c f (O1 c) s-Ou 1 c 0 (O1 c) s|+|Ou 2 c f (O1 c) s-Ou 2 c 0 (O1 c) s|)<=u*f:=(Bj b9 a6).te (by dsimp only[u];ring);exact ⟨F.1.t av,F.2.t av⟩
 let a1:Op d->Nz d:=λw=>BoundedContinuousFunction.mkOfCompact ⟨λs:P0 d=>(Ov c f w.1 s.1,Ow c f w.1 s.1),(Kf c r g.1 D a0 w.2).2.2.comp_continuous continuous_subtype_val λs=>s.2⟩
 have b4:∀w:Op d,a1 w∈Op d:=λw=>⟨λs=>by
   have hl:=am w.1 w.2 (O1 c) (M9 c) s.1 s.2;have W:=ak s.1 s.2;have b1:dist w.1 (O1 c)<=1/20:=(by rw[BoundedContinuousFunction.dist_le (by norm_num)];intro t;rw[Ey,Sg,Sg,max_le_iff];exact w.2.1 t);have ao:u*f<=1/40:=(Bj g.2 an).t b2;simp only[a1,BoundedContinuousFunction.mkOfCompact_apply,ContinuousMap.coe_mk];exact ⟨by linarith[Gh (Ov c f w.1 s.1) (Ov c f (O1 c) s.1) (w0 s.1),hl.1,W.1,b1,ao],by linarith[Gh (Ow c f w.1 s.1) (Ow c f (O1 c) s.1) (w0 s.1),hl.2,W.2,b1,ao]⟩,
   λs be=>by
     simp only[a1,BoundedContinuousFunction.mkOfCompact_apply,ContinuousMap.coe_mk,Prod.mk.injEq]
     exact Ku c r g.1 D a0 w.2 s.2 be⟩
 let T:Op d->Op d:=λw=>⟨a1 w,b4 w⟩;have a5:ContractingWith (1/2:N0) T:=by refine ⟨by norm_num,LipschitzWith.of_dist_le_mul λi j=>?_⟩;change dist (T i).1 (T j).1<=(1/2:Z)*dist i.1 j.1;rw[BoundedContinuousFunction.dist_le (by positivity)];intro s;rw[Ey,Sg,Sg,max_le_iff];exact am i.1 i.2 j.1 j.2 s.1 s.2
 have:CompleteSpace (Op d):=(Ll d).completeSpace_coe;have:Nonempty (Op d):=⟨⟨O1 c,M9 c⟩⟩;let z:Op d:=a5.fixedPoint T;have au:T z=z:=a5.fixedPoint_isFixedPt;have b6:dist z.1 (O1 c)<=2*u*f:=(by let P:Op d:=⟨O1 c,M9 c⟩;have A:dist z.1 (T P).1<=(1/2:Z)*dist z.1 P.1:=(by have h:=a5.2.dist_le_mul z P;rw[au] at h;simpa [Subtype.dist_eq] using h);have H:dist (T P).1 (O1 c)<=u*f:=(by rw[BoundedContinuousFunction.dist_le (G3 an g.1)];intro s;rw[Ey,Sg,Sg,max_le_iff];exact ak s.1 s.2);have b8:=dist_triangle z.1 (T P).1 (O1 c);linarith);refine ⟨z.1,z.2,λs=>?_,b6⟩;have az:(T z).1 s=z.1 s:=congrArg (λx:Op d=>x.1 s) au;exact ⟨(congrArg Prod.fst az).y,(congrArg Prod.snd az).y⟩
lemma Jr {a b:Z} (j:a< b) {g g':Z->Z} (w:J g (I a b)) (M:∀s∈O a b,Y g (g' s) s) (F:∀s∈O a b,g' s<0):g b< g a/\∃e:Z->Z,(∀d∈I (g b) (g a),e d∈I a b/\g (e d)=d)/\(∀s∈I a b,e (g s)=s)/\J e (I (g b) (g a))/\(∀d∈O (g b) (g a),e d∈O a b/\Y e (1/g' (e d)) d):=by
 have m:StrictAntiOn g (I a b):=by intro x B y h q;obtain ⟨c,N,a1⟩:=Ba g g' q (w.u (E8 B.1 h.2)) (λt P=>M t ⟨B.1.tt P.1,P.2.tl h.2⟩);have U:c∈O a b:=⟨B.1.tt N.1,N.2.tl h.2⟩;have a7:g y-g x=g' c*(y-x):=(G4 (Sp q).z).p a1.y;have a6:g' c*(y-x)<0:=C7 (F c U) (Sp q);linarith
 have a3:g b< g a:=m (Li j.l) (Ri j.l) j;let e:Z->Z:=Function.invFunOn g (I a b);have G:I (g b) (g a) ⊆ g '' I a b:=intermediate_value_Icc' j.l w;have i:∀d∈I (g b) (g a),e d∈I a b/\g (e d)=d:=λd f=>⟨Function.invFunOn_mem (G f),Function.invFunOn_eq (G f)⟩;have D:∀s∈I a b,e (g s)=s:=λs k=>(by have H:g s∈I (g b) (g a):=⟨m.an k (Ri j.l) k.2,m.an (Li j.l) k k.1⟩;exact m.injOn (i _ H).1 k (i _ H).2);have C:J e (I (g b) (g a)):=by dsimp only[J];rw[Bt];intro d f r hr;let K:Set Z:=I a b \ Metric.ball (e d) r;have Q:IsClosed (g '' K):=((Er.diff Metric.isOpen_ball).image_of_continuousOn (w.u sdiff_subset)).isClosed;have R:d ∉ g '' K:=(by rintro ⟨s,⟨V,S⟩,rfl⟩;apply S;rw[D s V];exact Metric.mem_ball_self hr);obtain ⟨η,a5,T⟩:=Metric.isOpen_iff.p Q.isOpen_compl d R;refine ⟨η,a5,λy h a4=>?_⟩;by_contra hnot;have W:e y∈K:=⟨(i y h).1,hnot⟩;have:y∈g '' K:=⟨e y,W,(i y h).2⟩;exact T a4 this
 refine ⟨a3,e,i,D,C,λd f=>?_⟩;have n:=i d (o f);have v:e d∈O a b:=by
  refine ⟨E6 n.1.1 λA=>?_,E6 n.1.2 λA=>?_⟩
  ·have:g a=d:=(by rw[A,n.2]);linarith[f.2]
  ·have:g b=d:=(by rw[<-A,n.2]);linarith[f.1]
 have a0:ContinuousAt e d:=C.ct (Ez f.1 f.2);have a2:∀ᶠ y in 𝓝 d,g (e y)=y:=(by filter_upwards [Ez f.1 f.2] with y h;exact (i y h).2);have hd:=HasDerivAt.of_local_left_inverse a0 (M (e d) v) (F (e d) v).ne a2;exact ⟨v,by rwa[<-one_div] at hd⟩
lemma Js {a b:Z} (m:a< b) {g g':Z->Z} (t:J g (I a b)) (q:∀s∈O a b,Y g (g' s) s) (j:∀s∈O a b,0< g' s):g a< g b/\∃e:Z->Z,(∀c∈I (g a) (g b),e c∈I a b/\g (e c)=c)/\(∀s∈I a b,e (g s)=s)/\J e (I (g a) (g b))/\(∀c∈O (g a) (g b),e c∈O a b/\Y e (1/g' (e c)) c):=by
 obtain ⟨y,e,w,x,u,v⟩:=Jr m (g:=λs=>-g s) (g':=λs=>-g' s) t.n (λs i=>(q s i).n) (λs i=>Fj.r (j s i))
 refine ⟨by linarith,λc=>e (-c),
   λc f=>by have h:=w (-c) ⟨by linarith[f.2],by linarith[f.1]⟩;exact ⟨h.1,by linarith[h.2]⟩,
   λs i=>x s i,
   u.o De λc f=>⟨by linarith[f.2],by linarith[f.1]⟩,
   λc f=>?_⟩
 obtain ⟨p,l⟩:=v (-c) ⟨by linarith[f.2],by linarith[f.1]⟩;refine ⟨p,?_⟩;have k:=l.o c (El c).n;refine k.d ?_;ring
lemma I7 (k:ℕ) {d j:Z} (b:0< d) (f:d<=1/12) (A:0<=j) (r:10*j/d^3<=1/100) {w:Nz d} (q:w∈Op d):J (λp:Z × Z=>Nj k d j p.1 p.2 (Os b w p.2) (Ot b w p.2) (Oq b w p.2).1 (Oq b w p.2).2) (P0 d ×ˢ P0 d):=by
 have l:=(Ic b (by linarith) A r {C | 3/5<=|C|} (λ_ h=>h)).2.2;have i:=Kc b w;have t:K0 (λs=>(Oq b w s).1):=Ea.o (Ks b w);have v:K0 (λs=>(Oq b w s).2):=E5.o (Ks b w);have x:J (λp:Z × Z=>(p,-Os b w p.2)) (P0 d ×ˢ P0 d):=(Ef.p (i.1.n.o E5)).c;have u:J (λp:Z × Z=>(p,Ot b w p.2)) (P0 d ×ˢ P0 d):=(Ef.p (i.2.o E5)).c
 have B:=l.o x λp e =>
  ⟨⟨Lx f e.1,Lx f e.2⟩,by
    show 3/5<=|-Os b w p.2|
    have g:=(Md b f q e.2).2.1
    rw[H0,G2 (by linarith[g.1])];exact g.1⟩
 have e:=l.o u λp e =>
  ⟨⟨Lx f e.1,Lx f e.2⟩,by
    show 3/5<=|Ot b w p.2|
    have g:=(Md b f q e.2).2.2.1
    rw[G2 (by linarith[g.1])];exact g.1⟩
 have y:J (λp:Z × Z=>if k=1 then -Os b w p.2 else (1:Z)) (P0 d ×ˢ P0 d):=by
  split_ifs;exact (i.1.n.o E5).c;exact X
 have z:J (λp:Z × Z=>if k=1 then Ot b w p.2 else (1:Z)) (P0 d ×ˢ P0 d):=by
  split_ifs;exact (i.2.o E5).c;exact X
 unfold Nj;exact (((y.m B).m (t.o E5).c).a ((z.m e).m (v.o E5).c)).n
def Of (k:ℕ) {c:Z} (a:0< c) (d:Z) (w:Nz c) (s:Z):Z:= Oo k s+L8 k c d s+Ny k c d s s (Os a w s) (Ot a w s) (Oq a w s).1 (Oq a w s).2-∫ b in s..1,Nj k c d s b (Os a w b) (Ot a w b) (Oq a w b).1 (Oq a w b).2
lemma Kv (k:ℕ) {e g:Z} (b:0< e) (m:e<=1/12) (j:0<=g) (l:10*g/e^3<=1/100) (D:g<=e/8) {w:Nz e} (q:w∈Op e):J (Of k b g w) (P0 e)/\∀s∈O (Oz e) 1,Y (Ou k b g w) (Of k b g w s) s:=by
 have B:P0 e ⊆ U1:=λ_ h=>Lx m h;have z:=Id k b m j l q;have v:=I7 k b m j l q;have C:=(Iy k b (by linarith)).choose_spec.2 g j D;refine ⟨?_,?_⟩
 ·exact ((((Mv k).2.1.u B).a (C.2.1.u B)).a (z.o (Ef.p Ef).c λs h=>⟨h,h⟩)).s
   (Hj (by unfold Oz;linarith) v)
 ·intro s h;have A:s∈O (1/2:Z) 1:=⟨by unfold Oz at h;linarith[h.1],h.2⟩;have M:=(Mv k).2.2 s A;have G:=C.2.2.2.1 s A;have F:∀x∈O (Oz e) 1,∀f∈P0 e,Y (λt=>Ny k e g t f (Os b w f) (Ot b w f) (Oq b w f).1 (Oq b w f).2) (Nj k e g x f (Os b w f) (Ot b w f) (Oq b w f).1 (Oq b w f).2) x:=by
   intro x r f H;have y:x∈O (1/2:Z) 1:=⟨by unfold Oz at r;linarith[r.1],r.2⟩;have i:=Md b m q H
   have N:=(K8 (ξ:=-Os b w f) b (by linarith) j l y i.1
     (by rw[H0,G2 (by linarith[i.2.1.1])];exact i.2.1.1)).2
   have P:=(K8 (ξ:=Ot b w f) b (by linarith) j l y i.1
     (by rw[G2 (by linarith[i.2.2.1.1])];exact i.2.2.1.1)).2
   unfold Ny Nj;exact ((((N.cm _).mc _).fa ((P.cm _).mc _)).n).d (by ring)
  have K:=Hm (by unfold Oz;linarith:Oz e<1) z v F s h;exact ((M.fa G).fs K).d (by unfold Of;ring)
def Mx (c s a b h d n:Z):Z:= n*√(O9 s s (c*a) h h d)/(π*(a+b)*(s*a+c*h))
def Mf (c s a d b k h e f n g:Z):Z:=
 let Q:=O9 s s (c*a) h h e;let j:=(c*d+f)*((s+s)*(c*a)+h+h)+(c*a+e)*(2*(c*a)+(s+s)*(c*d)+2*e);let D:=π*(a+b)*(s*a+c*h);let i:=π*(d+k)*(s*a+c*h)+π*(a+b)*(a+s*d+c*e)
 ((g*√Q+n*(j/(2*√Q)))*D-n*√Q*i)/D^2
lemma In {sgn s:Z} {a f b c h:Z->Z} {e k g n:Z} (i:Y a e s) (A:Y f k s) (m:Y b (c s) s) (w:Y c g s) (y:Y h n s) (C:0< O9 s s (sgn*a s) (b s) (b s) (c s)) (B:π*(a s+f s)*(s*a s+sgn*b s)≠0):Y (λx=>Mx sgn x (a x) (f x) (b x) (c x) (h x)) (Mf sgn s (a s) e (f s) k (b s) (c s) g (h s) n) s:=by
 have r:Y (λx=>O9 x x (sgn*a x) (b x) (b x) (c x))
   ((sgn*e+g)*((s+s)*(sgn*a s)+b s+b s) +
     (sgn*a s+c s)*(2*(sgn*a s)+(s+s)*(sgn*e)+2*c s)) s:=by
  have j:Y (λx=>sgn*a x+c x) (sgn*e+g) s:=(i.cm sgn).fa w;have l:Y (λx=>(x+x)*(sgn*a x)+b x+b x) (2*(sgn*a s)+(s+s)*(sgn*e)+2*c s) s:=by have u:Y (λx:Z=>x+x) 2 s:=(by refine ((El s).fa (El s)).d ?_;norm_num);refine (((u.fm (i.cm sgn)).fa m).fa m).d ?_;ring
  unfold O9;exact (j.fm l).d (by ring)
 have p:Y (λx=>h x*√(O9 x x (sgn*a x) (b x) (b x) (c x))) (n*√(O9 s s (sgn*a s) (b s) (b s) (c s))+h s*(((sgn*e+g)*((s+s)*(sgn*a s)+b s+b s)+(sgn*a s+c s)*(2*(sgn*a s)+(s+s)*(sgn*e)+2*c s))/(2*√(O9 s s (sgn*a s) (b s) (b s) (c s))))) s:=(y.fm (r.q C.z)).d (by ring);have t:Y (λx=>π*(a x+f x)*(x*a x+sgn*b x)) (π*(e+k)*(s*a s+sgn*b s)+π*(a s+f s)*(a s+s*e+sgn*c s)) s:=(by have j:=(i.fa A).cm π;have l:=((El s).fm i).fa (m.cm sgn);refine (j.fm l).d ?_;simp only[id_eq];ring);unfold Mx;exact (p.v t B).d (by unfold Mf;ring)
def N8 {c:Z} (a:0< c) (b:Z) (w:Nz c) (s:Z):Z:= Mf (-1) s (Os a w s) (Oq a w s).1 (Ot a w s) (Oq a w s).2 (O8 c b s) (Np c b s) (Nq c b s) (Ou 1 a b w s-Ot a w s*Ou 2 a b w s) (Of 1 a b w s-((Oq a w s).2*Ou 2 a b w s+Ot a w s*Of 2 a b w s))
def N9 {c:Z} (a:0< c) (b:Z) (w:Nz c) (s:Z):Z:= Mf 1 s (Ot a w s) (Oq a w s).2 (Os a w s) (Oq a w s).1 (O8 c b s) (Np c b s) (Nq c b s) (Ou 1 a b w s+Os a w s*Ou 2 a b w s) (Of 1 a b w s+((Oq a w s).1*Ou 2 a b w s+Os a w s*Of 2 a b w s))
lemma J6 {c b:Z} (a:0< c) (k:c<=1/12) (l:0<=b) (j:10*b/c^3<=1/100) (q:b<=c/8) {w:Nz c} (n:w∈Op c) (r:∀s:P0 c,(w s).1=Ov a b w s.1/\(w s).2=Ow a b w s.1):∀s∈O (Oz c) 1,Y (λx=>(Oq a w x).1) (N8 a b w s) s/\Y (λx=>(Oq a w x).2) (N9 a b w s) s:=by
 intro s g;have D:s∈P0 c:=o g;have d:=Md a k n D;have f:=Km a (by linarith) l j s;have h:=Kb a w s;have t:=(Kv 1 a k l j q n).2 s g;have u:=(Kv 2 a k l j q n).2 s g;have A:=K4 a b s;have y:=Jg a b s;have v:=Ep f.1;have B:0< O9 s s (-1*Os a w s) (O8 c b s) (O8 c b s) (Np c b s):=(by rw[neg_one_mul];linarith[K6 (ξ:=-Os a w s) d.1 d.1 (by rw[H0,G2 (by linarith[d.2.1.1])];exact d.2.1.1) f.1 f.1 f.2.1]);have K:0< O9 s s (1*Ot a w s) (O8 c b s) (O8 c b s) (Np c b s):=(by rw[Sc];linarith[K6 (ξ:=Ot a w s) d.1 d.1 (by rw[G2 (by linarith[d.2.2.1.1])];exact d.2.2.1.1) f.1 f.1 f.2.1]);have F:π*(Os a w s+Ot a w s)*(s*Os a w s+-1*O8 c b s)≠0:=(by have m:0< Os a w s+Ot a w s:=(by linarith[d.2.1.1,d.2.2.1.1]);have p:0< s*Os a w s+-1*O8 c b s:=(by nlinarith[d.1.1,d.2.1.1,v.2]);exact Fk (Fk L.z m.z) p.z);have H:π*(Ot a w s+Os a w s)*(s*Ot a w s+1*O8 c b s)≠0:=(by have m:0< Ot a w s+Os a w s:=(by linarith[d.2.1.1,d.2.2.1.1]);have p:0< s*Ot a w s+1*O8 c b s:=(by nlinarith[d.1.1,d.2.2.1.1,v.1]);exact Fk (Fk L.z m.z) p.z);have G:=In (sgn:=-1) h.1 h.2 A y (t.fs (h.2.fm u)) B F;have C:=In (sgn:=1) h.2 h.1 A y (t.fa (h.1.fm u)) K H;refine ⟨G.e ?_,C.e ?_⟩
 ·filter_upwards [Ez g.1 g.2] with x i;rw[Mc a w i,(r ⟨x,i⟩).1];unfold Ov Nk Mx;simp only[neg_one_mul,<-sub_eq_add_neg]
 ·filter_upwards [Ez g.1 g.2] with x i;rw[Mc a w i,(r ⟨x,i⟩).2];unfold Ow Nl Mx;simp only[Sc,add_comm (Ot a w x)]
lemma M3 {g D W:Z} (w:0< g) (G:g<=1/12) (P:0< D) (ae:10*D/g^3<=1/100) {y:Z->Nz g} (ah:∀d∈I (0:Z) D,y d∈Op g) (af:∀d∈I (0:Z) D,dist (y d) (O1 w)<=W*d) (a4:Z):∀M>0,∃a2>0,∀d∈I (0:Z) a2,∀s∈P0 g,∀j∈P0 g,|Nw g d s j (if a4=-1 then -Os w (y d) j else Ot w (y d) j)-Nw g 0 s j (if a4=-1 then -Os w (y 0) j else Ot w (y 0) j)|< M/\|Nh g d s j (if a4=-1 then -Os w (y d) j else Ot w (y d) j)-Nh g 0 s j (if a4=-1 then -Os w (y 0) j else Ot w (y 0) j)|< M:=by
 have a3:g<=1:=G.t (by norm_num);have b1:y 0=O1 w:=dist_le_zero.p (by simpa using af 0 ⟨Ha,P.l⟩);let Q:Set Z:=I (-(1/100:Z)) (1/100);let am:Set Z:=I (-1:Z) (-(3/5)) ∪ I (3/5:Z) 1;let ac:Set Z:=U1;let Q10:=((((Z × Z) × Z) × (Z × Z)) × ((Z × Z) × (Z × (Z × Z))));let K10:Set Q10:=((((ac ×ˢ ac) ×ˢ am) ×ˢ (Q ×ˢ Q)) ×ˢ ((Q ×ˢ Q) ×ˢ (Q ×ˢ (Q ×ˢ Q))));have b2:IsCompact K10:=((((Er.prod Er).prod (Er.union Er)).prod (Er.prod Er)).prod ((Er.prod Er).prod (Er.prod (Er.prod Er))))
 have aq:J
   (λq:Q10 =>
     (Nf q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1.1 q.2.2.1 q.2.2.2.1,
      N6 q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) K10:=by
  have a1:∀q∈K10,0< O9 q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2.2.1:=λq A=>(by have b6:3/5<=|q.1.1.2|:=(by rcases A.1.1.2 with h | h;rw[G9 (by linarith[h.2])];linarith[h.2];rw[G2 (by linarith[h.1])];exact h.1);linarith[K6 A.1.1.1.1 A.1.1.1.2 b6 (Em A.1.2.1) (Em A.1.2.2) (Em A.2.2.1)]);have F:K0 (λq:Q10=>O9 q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2.2.1):=(by unfold O9;fun_prop);have aa:K0 (λq:Q10=>Nt q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1.1 q.2.2.1 q.2.2.2.1):=(by unfold Nt;fun_prop);have au:K0 (λq:Q10=>Nd q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2.1 q.2.2.2.2):=(by unfold Nd;fun_prop);have hL:K0 (λq:Q10=>q.1.1.1.1*q.1.1.2+q.1.2.1):=(by fun_prop);have ap:K0 (λq:Q10=>q.1.1.2+q.2.1.1):=(by fun_prop);have av:K0 (λq:Q10=>q.2.1.2):=(by fun_prop);have a0:∀q∈K10,√(O9 q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2.2.1)≠0:=λq A=>(Sr (a1 q A)).z;refine ContinuousOn.p ?_ ?_
  ·unfold Nf;exact (ap.c.v F.q.c a0).s ((hL.m aa).c.v ((Dc.m F).m F.q).c λq A=>Fk (Fk Fy (a1 q A).z) (a0 q A))
  ·unfold N6;exact (((av.c.v F.q.c a0).s ((ap.m aa).c.v (F.m F.q).c λq A=>Fk (a1 q A).z (a0 q A))).s ((hL.m au).c.v ((Dc.m F).m F.q).c λq A=>Fk (Fk Fy (a1 q A).z) (a0 q A))).a (((Dc.m hL).m (aa.k 2)).c.v ((Dc.m (F.k 2)).m F.q).c λq A=>Fk (Fk (by norm_num) (Fe 2 (a1 q A).z)) (a0 q A))
 let B:Z->Z->Z:=λd j=>if a4=-1 then -Os w (y d) j else Ot w (y d) j
 let S3:Set ((Z × Z) × Z):=(P0 g ×ˢ P0 g) ×ˢ U2
 let pf:=λ(d:Z) (a:(Z × Z) × Z) =>
  let u:=a.1.1+(sin a.2)^2*(a.1.2-a.1.1);let j:=a.1.2
  ((((u,j),B d j),(O8 g d u,O8 g d j)),((Np g d u,Nq g d u),(Ns g d u j,(N5 g d u j,Mr g d u j))))
 have aj:∀d∈I (0:Z) D,∀a∈S3,pf d a∈K10:=λd x a ha=>by
  have a9:10*d/g^3<=1/100:=(Bc (by linarith[x.2]) (G5 w.l 3)).t ae;have hu:a.1.1+(sin a.2)^2*(a.1.2-a.1.1)∈ac:=Ik (Lx G ha.1.1) (Lx G ha.1.2);have N:=Md w G (ah d x) ha.1.2
  have b0:B d a.1.2∈am:=by dsimp only[B];split_ifs;exact H5 ⟨by linarith[N.2.1.2],by linarith[N.2.1.1]⟩;exact H6 N.2.2.1
  have ab:=Km w a3 x.1 a9 (a.1.1+(sin a.2)^2*(a.1.2-a.1.1));have b3:=Km w a3 x.1 a9 a.1.2;have S:=Ke w a3 x.1 a9 (a.1.1+(sin a.2)^2*(a.1.2-a.1.1)) a.1.2;exact ⟨⟨⟨⟨hu,Lx G ha.1.2⟩,b0⟩,⟨Ep ab.1,Ep b3.1⟩⟩,⟨⟨Ep ab.2.1,Ep ab.2.2.1⟩,⟨Ep S.1,⟨Ep S.2.1,Ep S.2.2⟩⟩⟩⟩
 have ar:∀r>0,∃a2>0,∀d∈I (0:Z) a2,∀a∈S3,dist (pf d a) (pf 0 a)< r:=λr hr=>by
  set R:=max (4*g*max W 0) (10/g^3)+1;refine ⟨min D (r/(2*R)),H9 P (by positivity),λd x a ha=>?_⟩;have a6:d∈I (0:Z) D:=⟨x.1,x.2.t (Fw _ _)⟩;have a8:R*d< r:=(by nlinarith only[(Ff (by positivity)).p (x.2.t (F6 _ _)),x.1,show (0:Z)< R by positivity,hr]);have b9:dist (y d) (y 0)<=max W 0*d:=(by rw[b1];exact (af d a6).t (Bb (Fn _ _) x.1));have ax:|B d a.1.2-B 0 a.1.2|< r:=by
   have al:=Mw w (y d) (y 0) ha.1.2;have h1:|B d a.1.2-B 0 a.1.2|<=4*g*dist (y d) (y 0):=by
    dsimp only[B];split_ifs
    ·rw[show -Os w (y d) a.1.2 - -Os w (y 0) a.1.2=-(Os w (y d) a.1.2-Os w (y 0) a.1.2) by ring,H0];exact al.1
    ·exact al.2
   have h3:4*g*max W 0<=R:=(by dsimp only[R];linarith[Fn (4*g*max W 0) (10/g^3)]);exact (h1.t (by linarith[Bj b9 (by positivity:(0:Z)<=4*g)])).tt ((Bb h3 x.1).tt a8)
  have ai:10/g^3<=R:=(by dsimp only[R];linarith[Ev (4*g*max W 0) (10/g^3)]);have b8:10*d/g^3< r:=(by rw[show 10*d/g^3=(10/g^3)*d by ring];exact (Bb ai x.1).tt a8);have U:∀k:ℕ,k<=3->d/g^k< r:=λk hk=>(by have h1:1/g^k<=10/g^3:=(Dy (Gx w k) (Gx w 3)).r (by nlinarith only[show g^3<=g^k by interval_cases k <;> nlinarith only[w,a3,Gj g],Gx w k]);exact (by linarith[Bb h1 x.1,show 1/g^k*d=d/g^k by ring]:d/g^k<=(10/g^3)*d).tt ((Bb ai x.1).tt a8));have ad:=Lv w x.1 (a.1.1+(sin a.2)^2*(a.1.2-a.1.1));have b5:=Lv w x.1 a.1.2;have S:=Lf w x.1 (a.1.1+(sin a.2)^2*(a.1.2-a.1.1)) a.1.2
  simp only[pf,Prod.dist_eq,dist_self,max_lt_iff,Sg,
    show ∀t,O8 g 0 t=0 from λ_=>by simp[O8],show ∀t,Np g 0 t=0 from λ_=>by simp[Np],
    show ∀t,Nq g 0 t=0 from λ_=>by simp[Nq],show ∀u j,Ns g 0 u j=0 from λ_ _=>by unfold Ns Np;simp,
    show ∀u j,N5 g 0 u j=0 from λ_ _=>by unfold N5 Nq;simp,show ∀u j,Mr g 0 u j=0 from λ_ _=>by unfold Mr Nr;simp,S7]
  exact ⟨⟨⟨hr,ax⟩,⟨ad.1.tt (by simpa using U 0 (by norm_num)),b5.1.tt (by simpa using U 0 (by norm_num))⟩⟩,
    ⟨⟨ad.2.1.tt (by simpa using U 1 (by norm_num)),ad.2.2.1.tt (by simpa using U 2 (by norm_num))⟩,
     ⟨S.1.tt (by simpa using U 1 (by norm_num)),⟨S.2.1.tt (by simpa using U 2 (by norm_num)),S.2.2.tt b8⟩⟩⟩⟩
 have b4:=Im b2 aq P aj (aj 0 ⟨Ha,P.l⟩) ar;intro M b7;obtain ⟨a2,as,ay⟩:=b4 (M/5) (by positivity);refine ⟨min a2 D,H9 as P,λd x s hs j a7=>?_⟩;have a6:d∈I (0:Z) D:=⟨x.1,x.2.t (F6 _ _)⟩;have ao:∀n∈U2,|Nv g d (s+(sin n)^2*(j-s)) j (B d j)-Nv g 0 (s+(sin n)^2*(j-s)) j (B 0 j)|< M/5/\|Ng g d (s+(sin n)^2*(j-s)) j (B d j)-Ng g 0 (s+(sin n)^2*(j-s)) j (B 0 j)|< M/5:=λn H=>(by have hd:=ay d ⟨x.1,x.2.t (Fw _ _)⟩ ((s,j),n) ⟨⟨hs,a7⟩,H⟩;rwa[Ey,Sg,Sg,max_lt_iff] at hd);have a5:∀e∈I (0:Z) D,I0 (λn=>(cos n)^2*Nv g e (s+(sin n)^2*(j-s)) j (B e j)) V0 0 (π/2)/\I0 (λn=>(cos n)^4*Ng g e (s+(sin n)^2*(j-s)) j (B e j)) V0 0 (π/2):=λe he=>by
  have hc:=I6 w a3 he.1 ((Bc (by linarith[he.2]) (G5 w.l 3)).t ae) {ξ | 3/5<=|ξ|} (λ_ h=>h);have ak:J (λn:Z=>((s+(sin n)^2*(j-s),j),B e j)) U2:=(((Dc.a (((Cj).k 2).m Dc)).p Dc).p Dc).c;have az:3/5<=|B e j|:=by
   have N:=Md w G (ah e he) a7;dsimp only[B];split_ifs
   ·rw[H0,G2 (by linarith[N.2.1.1])];exact N.2.1.1
   ·rw[G2 (by linarith[N.2.2.1.1])];exact N.2.2.1.1
  have an:∀n∈U2,((s+(sin n)^2*(j-s),j),B e j)∈(U1 ×ˢ U1) ×ˢ {ξ | 3/5<=|ξ|}:=λ_ _=>⟨⟨Ik (Lx G hs) (Lx G a7),Lx G a7⟩,az⟩;exact ⟨(((Cn.k 2).c).m (hc.2.1.o ak an)).i (by positivity),(((Cn.k 4).c).m (hc.2.2.o ak an)).i (by positivity)⟩
 have aw:π<=4:=Dx.l;have ag:∀ {K T V:Z->Z},(∀n,0<=K n/\K n<=1)->I0 (λn=>K n*T n) V0 0 (π/2)->I0 (λn=>K n*V n) V0 0 (π/2)->(∀n∈U2,|T n-V n|< M/5)->|2*(∫ n in (0:Z)..(π/2),K n*T n)-2*(∫ n in (0:Z)..(π/2),K n*V n)|< M:=λ{K T V} hw hi1 hi2 hd=>by rw[<-mul_sub,Gq,Eo Fx,<-B3 hi1 hi2];have h:=A5 (a:=(0:Z)) (b:=π/2) (C:=M/5) (f:=λn=>K n*T n-K n*V n) λn H=>(by rw[Fz (by positivity)] at H;rw[Q3,<-mul_sub,Gq,Eo (hw n).1];nlinarith only[(hw n).1,(hw n).2,hd n ⟨H.1.l,H.2⟩,G8 (T n-V n)]);rw[Q3,S7,G2 (by positivity:0<π/2)] at h;nlinarith only[h,aw,b7]
 exact ⟨by unfold Nw;exact ag (λn=>⟨Gj _,Cw n⟩) (a5 d a6).1 (a5 0 ⟨Ha,P.l⟩).1 (λn H=>(ao n H).1),
   by unfold Nh;exact ag (λn=>⟨by positivity,by have:=Cw n;nlinarith only[this,Gj (cos n)]⟩) (a5 d a6).2 (a5 0 ⟨Ha,P.l⟩).2 (λn H=>(ao n H).2)⟩
lemma Lb {q G a6:Z} (m:0< q) (A:q<=1/12) (K:0< G) (ab:10*G/q^3<=1/100) (b5:G<=q/8) {j:Z->Nz q} (H:∀d∈I (0:Z) G,j d∈Op q) (a9:∀d∈I (0:Z) G,dist (j d) (O1 m)<=a6*d) (k:ℕ):∀n>0,∃ad>0,∀d∈I (0:Z) ad,∀s∈P0 q,|Ou k m d (j d) s-Ou k m 0 (j 0) s|< n/\|Of k m d (j d) s-Of k m 0 (j 0) s|< n:=by
 have bp:q<=1:=A.t (by norm_num);have br:j 0=O1 m:=dist_le_zero.p (by simpa using a9 0 ⟨Ha,K.l⟩);let av:Set Z:=I (-1:Z) (-(3/5)) ∪ I (3/5:Z) 1;have ar:=Ic m bp Ha (by simp) av λξ ah=>(by rcases ah with h | h;rw[G9 (by linarith[h.2])];linarith[h.2];rw[G2 (by linarith[h.1])];exact h.1);obtain ⟨bs,bt⟩:=((Er.prod Er).prod (Er (a:=(-1:Z)) (b:=-(3/5)) |>.union Er)).b (ar.2.1.p ar.2.2);let VsW:Z->Z->Z->Z:=λe s g=>Ny k q e s g (Os m (j e) g) (Ot m (j e) g) (Oq m (j e) g).1 (Oq m (j e) g).2;let VssW:Z->Z->Z->Z:=λe s g=>Nj k q e s g (Os m (j e) g) (Ot m (j e) g) (Oq m (j e) g).1 (Oq m (j e) g).2;have b8:∀n>0,∃ad>0,∀d∈I (0:Z) ad,∀s∈P0 q,∀g∈P0 q,|VsW d s g-VsW 0 s g|< n/\|VssW d s g-VssW 0 s g|< n:=by
  intro n N;set u:=max bs 1;have bv:1<=u:=Ev _ _;obtain ⟨bx,bi,bk⟩:=M3 m A K ab H a9 (-1) (n/(10*u)) (by positivity);obtain ⟨bu,bj,bq⟩:=M3 m A K ab H a9 1 (n/(10*u)) (by positivity);set az:=n/(20*u*(max a6 0+1));refine ⟨min (min G az) (min bx bu),H9 (H9 K (by positivity)) (H9 bi bj),λd z s v g w=>?_⟩;have S:d∈I (0:Z) G:=⟨z.1,z.2.t ((Fw _ _).t (Fw _ _))⟩;have bm:d<=az:=z.2.t ((Fw _ _).t (F6 _ _));have bz:dist (j d) (j 0)<=max a6 0*d:=(by rw[br];exact (a9 d S).t (Bb (Fn _ _) z.1));have bb:dist (j d) (j 0)< n/(20*u):=by
   have h1:d*(20*u*(max a6 0+1))<=n:=(Ff (by positivity)).p bm;have ai:0<20*u:=(by linarith);have bg:dist (j d) (j 0)*(20*u)<=d*(20*u*max a6 0):=(by linarith[Bb bz ai.l]);have b7:d*(20*u*max a6 0)< n:=by
    by_cases aw:d=0;· rw[aw,Se];exact N
    ·have bl:=Gv (E6 z.1 (Ne.y aw)) ai;linarith
   exact (Fi ai).r (bg.tt b7)
  have b1:=Mw m (j d) (j 0) w;have aa:=Lw m (j d) (j 0) g;have M:=Md m A (H d S) w;have a0:=Md m A (H 0 ⟨Ha,K.l⟩) w;have ag:=bk d ⟨z.1,z.2.t ((F6 _ _).t (Fw _ _))⟩ s v g w;have af:=bq d ⟨z.1,z.2.t ((F6 _ _).t (F6 _ _))⟩ s v g w;simp only[if_true,show (1:Z)≠-1 by norm_num,if_false] at ag af;have au:∀ξ∈av,|Nw q 0 s g ξ|<=u/\|Nh q 0 s g ξ|<=u:=λξ ah=>(by have h:=bt ((s,g),ξ) ⟨⟨Lx A v,Lx A w⟩,ah⟩;rw[Prod.norm_def,Q3,Q3,max_le_iff] at h;exact ⟨h.1.t (Fn _ _),h.2.t (Fn _ _)⟩);have aq:∀ {W a₂ b₁ T P a4 V U a3 R Q a5:Z},|W|<=1->|a₂|<=1->|W-a₂|<=dist (j d) (j 0)->|T|<=u->|b₁-T|< n/(10*u)->|P|<=2->|P-a4|<=dist (j d) (j 0)->|V|<=1->|U|<=1->|V-U|<=dist (j d) (j 0)->|R|<=u->|a3-R|< n/(10*u)->|Q|<=2->|Q-a5|<=dist (j d) (j 0)->|-(W*b₁*P+V*a3*Q) - -(a₂*T*a4+U*R*a5)|< n:=λ{W a₂ b₁ T P a4 V U a3 R Q a5} ha1 ha2 had hb2 hbd hc1 hcd hd1 hd2 hdd he2 hed hf1 hfd=>by have am:∀ {u₁ u₂ D B a1 a2:Z},|u₁|<=1->|u₂|<=1->|u₁-u₂|<=dist (j d) (j 0)->|B|<=u->|D-B|< n/(10*u)->|a1|<=2->|a1-a2|<=dist (j d) (j 0)->|u₁*D*a1-u₂*B*a2|< n/2:=λ{u₁ u₂ D B a1 a2} hu1 hu2 hud hm2 hmd hw1 hwd=>(by have bw:|u₁*D-u₂*B|<=|D-B|+u*|u₁-u₂|:=(by linarith[L5 hu1 hm2 (b₁:=D) (a₂:=u₂)]);have be:|u₂*B|<=u:=(by rw[Gq];exact (Gf hu2 hm2 (G8 _) Fh).te (Sc _));have ap:=L5 hw1 be (b₁:=u₁*D) (a₂:=a2);rw[show a1*(u₁*D)-a2*(u₂*B)=u₁*D*a1-u₂*B*a2 by ring] at ap;have h1:u*dist (j d) (j 0)< n/20:=(by linarith[(Fi (by positivity:(0:Z)<20*u)).p bb]);have h2:|D-B|< n/10:=hmd.tl (Bl N.l (by norm_num) (by linarith));nlinarith only[ap,bw,h1,h2,hud,hwd,bv,N]);rw[show -(W*b₁*P+V*a3*Q) - -(a₂*T*a4+U*R*a5)=-((W*b₁*P-a₂*T*a4)+(V*a3*Q-U*R*a5)) by ring,H0];linarith[am ha1 ha2 had hb2 hbd hc1 hcd,am hd1 hd2 hdd he2 hed hf1 hfd,Gb (W*b₁*P-a₂*T*a4) (V*a3*Q-U*R*a5)]
  have aj:∀ {u₁ u₂:Z},|u₁|<=1->|u₂|<=1->|u₁-u₂|<=dist (j d) (j 0)->|if k=1 then u₁ else (1:Z)|<=1/\|if k=1 then u₂ else (1:Z)|<=1/\|(if k=1 then u₁ else (1:Z))-(if k=1 then u₂ else (1:Z))|<=dist (j d) (j 0):=λh1 h2 hd=>by
   split_ifs;exact ⟨h1,h2,hd⟩;simp[dist_nonneg]
  have a8:=aj (u₁:=-Os m (j d) g) (u₂:=-Os m (j 0) g)
   (by rw[H0,G2 (by linarith[M.2.1.1])];exact M.2.1.2)
   (by rw[H0,G2 (by linarith[a0.2.1.1])];exact a0.2.1.2)
   (by rw[show -Os m (j d) g - -Os m (j 0) g=-(Os m (j d) g-Os m (j 0) g) by ring,H0];exact b1.1.t (by nlinarith only[A,Fq (x:=j d) (y:=j 0)]))
  have a7:=aj (u₁:=Ot m (j d) g) (u₂:=Ot m (j 0) g)
   (by rw[G2 (by linarith[M.2.2.1.1])];exact M.2.2.1.2)
   (by rw[G2 (by linarith[a0.2.2.1.1])];exact a0.2.2.1.2)
   (b1.2.t (by nlinarith only[A,Fq (x:=j d) (y:=j 0)]))
  have b2:=au (-Os m (j 0) g) (H5 ⟨by linarith[a0.2.1.2],by linarith[a0.2.1.1]⟩);have ay:=au (Ot m (j 0) g) (H6 a0.2.2.1);exact ⟨aq a8.1 a8.2.1 a8.2.2 b2.1 ag.1 M.2.2.2.1 aa.1 a7.1 a7.2.1 a7.2.2 ay.1 af.1 M.2.2.2.2.1 aa.2,aq a8.1 a8.2.1 a8.2.2 b2.2 ag.2 M.2.2.2.1 aa.1 a7.1 a7.2.1 a7.2.2 ay.2 af.2 M.2.2.2.2.1 aa.2⟩
 intro n N;obtain ⟨C_Rt,ba,b3⟩:=Iy k m (by linarith);obtain ⟨b4,bn,ae⟩:=b8 (n/4) (by positivity);set b0:=n/(4*(C_Rt+1));refine ⟨min (min G b0) b4,H9 (H9 K (by positivity)) bn,λd z s v=>?_⟩;have S:d∈I (0:Z) G:=⟨z.1,z.2.t ((Fw _ _).t (Fw _ _))⟩;have bo:d<=b0:=z.2.t ((Fw _ _).t (F6 _ _));have ac:d∈I (0:Z) b4:=⟨z.1,z.2.t (F6 _ _)⟩;have as:10*d/q^3<=1/100:=(Bc (by linarith[S.2]) (G5 m.l 3)).t ab;have ao:=(b3 d z.1 (S.2.t b5)).2.2.2.2.2 s (Lx A v);have ax:=(b3 0 Ha (by linarith)).2.2.2.2.2 s (Lx A v);have ak:Lh k q 0 s=0/\L8 k q 0 s=0:=(by simp at ax;exact ax);have an:|Lh k q d s|< n/4/\|L8 k q d s|< n/4:=(by have h1:d*(4*(C_Rt+1))<=n:=(Ff (by positivity)).p bo;have h2:C_Rt*d< n/4:=(by nlinarith only[h1,z.1,ba,N]);exact ⟨ao.1.tt h2,ao.2.tt h2⟩);have bf:I0 (VsW d s) V0 s 1:=Hr k m A z.1 as (H d S) v;have bh:I0 (VsW 0 s) V0 s 1:=Hr k m A Ha (by simp) (H 0 ⟨Ha,K.l⟩) v;have bc:I0 (VssW d s) V0 s 1:=((I7 k m A z.1 as (H d S)).o (Dc.p Ef).c λ_ w=>⟨v,⟨v.1.t w.1,w.2⟩⟩).i v.2;have bd:I0 (VssW 0 s) V0 s 1:=((I7 k m A Ha (by simp) (H 0 ⟨Ha,K.l⟩)).o (Dc.p Ef).c λ_ w=>⟨v,⟨v.1.t w.1,w.2⟩⟩).i v.2;have al:∀ {F:Z->Z},(∀g∈P0 q,|F g|<=n/4)->|∫ g in s..1,F g|<=n/4:=λ{F} hF=>by have h:=A5 (a:=s) (b:=1) (C:=n/4) (f:=F) λg w=>(by rw[Fz v.2] at w;rw[Q3];exact hF g ⟨v.1.t w.1.l,w.2⟩);rw[Q3,Eo (Sn v.2)] at h;nlinarith only[h,(Lx A v).1,N]
 have b9:=al (F:=λg=>VsW d s g-VsW 0 s g) λg w=>(ae d ac s v g w).1.l;have b6:=al (F:=λg=>VssW d s g-VssW 0 s g) λg w=>(ae d ac s v g w).2.l;refine ⟨?_,?_⟩
 ·unfold Ou;rw[ak.1,S6];change |(Oy k s+Lh k q d s-∫ g in s..1,VsW d s g)-(Oy k s-∫ g in s..1,VsW 0 s g)|< n
  rw[show (Oy k s+Lh k q d s-∫ g in s..1,VsW d s g)-(Oy k s-∫ g in s..1,VsW 0 s g) =
    Lh k q d s-∫ g in s..1,(VsW d s g-VsW 0 s g) by rw[B3 bf bh];ring]
  linarith[an.1,b9,N,H1 (Lh k q d s) (∫ g in s..1,(VsW d s g-VsW 0 s g))]
 ·unfold Of;rw[ak.2,S6];change |(Oo k s+L8 k q d s+VsW d s s-∫ g in s..1,VssW d s g)-(Oo k s+VsW 0 s s-∫ g in s..1,VssW 0 s g)|< n
  rw[show (Oo k s+L8 k q d s+VsW d s s-∫ g in s..1,VssW d s g)-(Oo k s+VsW 0 s s-∫ g in s..1,VssW 0 s g) =
    L8 k q d s+(VsW d s s-VsW 0 s s)-∫ g in s..1,(VssW d s g-VssW 0 s g) by rw[B3 bc bd];ring]
  linarith[an.2,(ae d ac s v s v).1,b6,N,H1 (L8 k q d s+(VsW d s s-VsW 0 s s)) (∫ g in s..1,(VssW d s g-VssW 0 s g)),Gb (L8 k q d s) (VsW d s s-VsW 0 s s)]
lemma Lc {d:Z} (b:0< d) (i:d<=1/12):∀s∈P0 d,N8 b 0 (O1 b) s=Ox s/\N9 b 0 (O1 b) s=Ox s:=by
 have R:∀B:Z,(B=-1\/B=1)->J (λs=>if B=-1 then N8 b 0 (O1 b) s else N9 b 0 (O1 b) s) (P0 d):=by
  intro B _;have a1:=(Kf b i Ha (by simp) (by linarith) (M9 b)).1;have A:=(Kf b i Ha (by simp) (by linarith) (M9 b)).2.1;have W:=(Kv 1 b i Ha (by simp) (by linarith) (M9 b)).1;have a0:=(Kv 2 b i Ha (by simp) (by linarith) (M9 b)).1;have n:=Kc b (O1 b);have G:K0 (λs=>(Oq b (O1 b) s).1):=Ea.o (Ks b (O1 b));have H:K0 (λs=>(Oq b (O1 b) s).2):=E5.o (Ks b (O1 b));have T:∀ (h:Z) (g p j D N M:Z->Z),J g (P0 d)->J p (P0 d)->J j (P0 d)->J D (P0 d)->J N (P0 d)->J M (P0 d)->(∀s∈P0 d,0< O9 s s (h*g s) (O8 d 0 s) (O8 d 0 s) (Np d 0 s))->(∀s∈P0 d,π*(g s+j s)*(s*g s+h*O8 d 0 s)≠0)->J (λs=>Mf h s (g s) (p s) (j s) (D s) (O8 d 0 s) (Np d 0 s) (Nq d 0 s) (N s) (M s)) (P0 d):=by intro h g p j D N M l w a5 ag a3 a9 am ai;unfold Mf O9;have r:J (O8 d 0) (P0 d):=(K5 d 0).c;have F:J (Np d 0) (P0 d):=(Ji d 0).c;have al:J (Nq d 0) (P0 d):=(Jj d 0).c;have K:J (λs=>(h*g s+Np d 0 s)*((s+s)*(h*g s)+O8 d 0 s+O8 d 0 s)) (P0 d):=((X.m l).a F).m ((((Dq.a Dq).m (X.m l)).a r).a r);have ac:J (λs=>(h*p s+Nq d 0 s)*((s+s)*(h*g s)+O8 d 0 s+O8 d 0 s)+(h*g s+Np d 0 s)*(2*(h*g s)+(s+s)*(h*p s)+2*Np d 0 s)) (P0 d):=(((X.m w).a al).m ((((Dq.a Dq).m (X.m l)).a r).a r)).a (((X.m l).a F).m (((X.m (X.m l)).a ((Dq.a Dq).m (X.m w))).a (X.m F)));have a2:J (λs=>π*(g s+j s)*(s*g s+h*O8 d 0 s)) (P0 d):=(X.m (l.a a5)).m ((Dq.m l).a (X.m r));have ab:J (λs=>π*(p s+D s)*(s*g s+h*O8 d 0 s)+π*(g s+j s)*(g s+s*p s+h*Np d 0 s)) (P0 d):=((X.m (w.a ag)).m ((Dq.m l).a (X.m r))).a ((X.m (l.a a5)).m ((l.a (Dq.m w)).a (X.m F)));exact (((a9.m K.q).a (a3.m (ac.v (X.m K.q) λs f=>Fk Fy (Sr (am s f)).z))).m a2 |>.s ((a3.m K.q).m ab)).v (a2.k 2) λs f=>Fe 2 (ai s f)
  have S:∀ (h:Z) (g j:Z->Z),h=-1\/h=1->(∀s∈P0 d,3/5<=g s/\3/5<=j s)->(∀s∈P0 d,0< O9 s s (h*g s) (O8 d 0 s) (O8 d 0 s) (Np d 0 s))/\(∀s∈P0 d,π*(g s+j s)*(s*g s+h*O8 d 0 s)≠0):=λh g j ah C =>
   ⟨λs f=>by
     have Q:|O8 d 0 s|<=1/100/\|Np d 0 s|<=1/100:=(by simp[O8,Np]);have ha:=(C s f).1;have a7:|h*g s|=g s:=(by rcases ah with rfl | rfl;rw[neg_one_mul,H0,G2 (by linarith)];rw[Sc,G2 (by linarith)]);linarith[K6 (ξ:=h*g s) (Lx i f) (Lx i f) (by rw[a7];exact ha) Q.1 Q.1 Q.2],
    λs f=>by
     simp only[O8,Se,Sd,S6];have h1:0< g s+j s:=(by linarith[(C s f).1,(C s f).2]);have h2:0< s*g s:=Gv (by linarith[(Lx i f).1]) (by linarith[(C s f).1])
     exact Fk (Fk L.z h1.z) h2.z⟩
  split_ifs
  ·have u:=S (-1) (Os b (O1 b)) (Ot b (O1 b)) (H5 rfl) (λs f=>⟨(Md b i (M9 b) f).2.1.1,(Md b i (M9 b) f).2.2.1.1⟩);exact T (-1) _ _ _ _ _ _ n.1.c G.c n.2.c H.c (a1.s (n.2.c.m A)) (W.s ((H.c.m A).a (n.2.c.m a0))) u.1 u.2
  ·have u:=S 1 (Ot b (O1 b)) (Os b (O1 b)) (H6 rfl) (λs f=>⟨(Md b i (M9 b) f).2.2.1.1,(Md b i (M9 b) f).2.1.1⟩);exact T 1 _ _ _ _ _ _ n.2.c H.c n.1.c G.c (a1.a (n.1.c.m A)) (W.a ((G.c.m A).a (n.1.c.m a0))) u.1 u.2
 have U:∀s∈O (Oz d) 1,N8 b 0 (O1 b) s=Ox s/\N9 b 0 (O1 b) s=Ox s:=by intro s f;have a6:∀t:P0 d,(O1 b t).1=Ov b 0 (O1 b) t.1/\(O1 b t).2=Ow b 0 (O1 b) t.1:=λt=>⟨(Me b i t.2).1.y,(Me b i t.2).2.y⟩;have hd:=J6 b i Ha (by simp) (by linarith) (M9 b) a6 s f;have ae:(λx=>(Oq b (O1 b) x).1) =ᶠ[𝓝 s] w0:=(by filter_upwards [Ez f.1 f.2] with x P;rw[Mc b _ P];rfl);have a8:(λx=>(Oq b (O1 b) x).2) =ᶠ[𝓝 s] w0:=(by filter_upwards [Ez f.1 f.2] with x P;rw[Mc b _ P];rfl);exact ⟨(hd.1.e ae.y).unique (Lk s),(hd.2.e a8.y).unique (Lk s)⟩
 have V:J Ox (P0 d):=by
  unfold Ox
  exact ((X.m (Dq.k 2)).s X).v
   (((X.a (Dq.k 2)).k 2).m
     ((X.a (Dq.k 2)).q)) λ_ _=>by positivity
 have a4:P0 d ⊆ closure (O (Oz d) 1):=(by rw[closure_Ioo (by unfold Oz;linarith:Oz d≠1)]);have ak:J (N8 b 0 (O1 b)) (P0 d):=(by simpa using R (-1) (H5 rfl));have aj:J (N9 b 0 (O1 b)) (P0 d):=(by have:=R 1 (H6 rfl);simpa [show (1:Z)≠-1 by norm_num] using this);have ad:=Be (λs f=>(U s f).1) ak V o a4;have aa:=Be (λs f=>(U s f).2) aj V o a4;exact λs f=>⟨ad f,aa f⟩
lemma Lo {i P ai:Z} (g:0< i) (N:i<=1/12) (V:0< P) (b5:10*P/i^3<=1/100) (bq:P<=i/8) {h:Z->Nz i} (a9:∀d∈I (0:Z) P,h d∈Op i) (au:∀d∈I (0:Z) P,dist (h d) (O1 g)<=ai*d):∀U>0,∃S>0,S<=P/\∀d∈I (0:Z) S,∀s∈P0 i,|N8 g d (h d) s-Ox s|< U/\|N9 g d (h d) s-Ox s|< U:=by
 have ay:i<=1:=N.t (by norm_num);have bj:h 0=O1 g:=dist_le_zero.p (by simpa using au 0 ⟨Ha,V.l⟩);have b6:∀s∈P0 i,N8 g 0 (h 0) s=Ox s/\N9 g 0 (h 0) s=Ox s:=(by rw[bj];exact Lc g N);obtain ⟨a6,bg⟩:=Er.b (Kf g N Ha (by simp) (by linarith) (a9 0 ⟨Ha,V.l⟩)).1;obtain ⟨a5,bd⟩:=Er.b (Kf g N Ha (by simp) (by linarith) (a9 0 ⟨Ha,V.l⟩)).2.1;obtain ⟨aa,bx⟩:=Er.b (Kv 1 g N Ha (by simp) (by linarith) (a9 0 ⟨Ha,V.l⟩)).1;obtain ⟨ab,b8⟩:=Er.b (Kv 2 g N Ha (by simp) (by linarith) (a9 0 ⟨Ha,V.l⟩)).1;have ak:=λk=>Lb g N V b5 bq a9 au k;let az:Set Z:=I (-(1/100:Z)) (1/100);let cs:Set Z:=U1;obtain ⟨c0,ba,cq⟩:=ak 1 1 Gp;obtain ⟨c2,bz,cn⟩:=ak 2 1 Gp;set ap:=min P (min c0 c2);have av:0< ap:=H9 V (H9 ba bz);set A:=max (max a6 a5) (max aa ab)+2;have al:0< A:=(by have R:=bg (Oz i) (Li (by unfold Oz;linarith));have H:=Fv (Ou 1 g 0 (h 0) (Oz i));dsimp only[A];linarith[R,H,Fn a6 a5,Fn (max a6 a5) (max aa ab)]);set ae:=4*A+1;let aq:Set Z:=I (3/5:Z) 1;let as:Set Z:=I (-2:Z) 2;let bm:Set Z:=I (-ae) ae;let Q:=(((Z × (Z × Z)) × (Z × Z)) × ((Z × (Z × Z)) × (Z × Z)));let ah:Set Q:=(((cs ×ˢ (aq ×ˢ as)) ×ˢ (aq ×ˢ as)) ×ˢ ((az ×ˢ (az ×ˢ az)) ×ˢ (bm ×ˢ bm)));have c7:IsCompact ah:=(((Er.prod (Er.prod Er)).prod (Er.prod Er)).prod ((Er.prod (Er.prod Er)).prod (Er.prod Er)));have br:∀f:Z,(f=-1\/f=1)->J (λq:Q=>Mf f q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1 q.1.2.2 q.2.1.1 q.2.1.2.1 q.2.1.2.2 q.2.2.1 q.2.2.2) ah:=by
  intro f a3;have cv:∀q∈ah,0< O9 q.1.1.1 q.1.1.1 (f*q.1.1.2.1) q.2.1.1 q.2.1.1 q.2.1.2.1:=λq D=>by
   have a2:|f|=1:=by rcases a3 with rfl | rfl <;> norm_num
   linarith[K6 (ξ:=f*q.1.1.2.1) D.1.1.1 D.1.1.1
     (by rw[Gq,a2,Sc,G2 (by linarith[D.1.1.2.1.1])];exact D.1.1.2.1.1)
     (Em D.2.1.1) (Em D.2.1.1) (Em D.2.1.2.1)]
  have cu:∀q∈ah,π*(q.1.1.2.1+q.1.2.1)*(q.1.1.1*q.1.1.2.1+f*q.2.1.1)≠0:=λq D=>(by have H:0< q.1.1.2.1+q.1.2.1:=(by linarith[D.1.1.2.1.1,D.1.2.1.1]);have h2:0< q.1.1.1*q.1.1.2.1+f*q.2.1.1:=(by rcases a3 with rfl | rfl <;> nlinarith[D.1.1.1.1,D.1.1.2.1.1,D.2.1.1.1,D.2.1.1.2]);exact Fk (Fk L.z H.z) h2.z);unfold Mf O9;have b2:K0 (λq:Q=>(f*q.1.1.2.1+q.2.1.2.1)*((q.1.1.1+q.1.1.1)*(f*q.1.1.2.1)+q.2.1.1+q.2.1.1)):=by fun_prop
  have cb:K0 (λq:Q=>(f*q.1.1.2.2+q.2.1.2.2)*((q.1.1.1+q.1.1.1)*(f*q.1.1.2.1)+q.2.1.1+q.2.1.1) +
      (f*q.1.1.2.1+q.2.1.2.1)*(2*(f*q.1.1.2.1)+(q.1.1.1+q.1.1.1)*(f*q.1.1.2.2)+2*q.2.1.2.1)):=by fun_prop
  have bp:K0 (λq:Q=>π*(q.1.1.2.1+q.1.2.1)*(q.1.1.1*q.1.1.2.1+f*q.2.1.1)):=by fun_prop
  have ca:K0 (λq:Q=>π*(q.1.1.2.2+q.1.2.2)*(q.1.1.1*q.1.1.2.1+f*q.2.1.1) +
      π*(q.1.1.2.1+q.1.2.1)*(q.1.1.2.1+q.1.1.1*q.1.1.2.2+f*q.2.1.2.1)):=by fun_prop
  have bl:K0 (λq:Q=>q.2.2.1):=(by fun_prop);have cj:K0 (λq:Q=>q.2.2.2):=(by fun_prop);exact (((cj.c.m b2.q.c).a (bl.c.m (cb.c.v (Dc.m b2.q).c λq D=>Fk Fy (Sr (cv q D)).z))).m bp.c |>.s ((bl.c.m b2.q.c).m ca.c)).v (bp.k 2).c λq D=>Fe 2 (cu q D)
 have b4:∀f:Z,(f=-1\/f=1)->∀U>0,∃S>0,S<=P/\∀d∈I (0:Z) S,∀s∈P0 i,|(if f=-1 then N8 g d (h d) s else N9 g d (h d) s)-Ox s|< U:=by
  intro f a3
  let af:Z->Z->Z:=λd s=>if f=-1 then Os g (h d) s else Ot g (h d) s
  let a0:Z->Z->Z:=λd s=>if f=-1 then (Oq g (h d) s).1 else (Oq g (h d) s).2
  let j:Z->Z->Z:=λd s=>if f=-1 then Ot g (h d) s else Os g (h d) s
  let w:Z->Z->Z:=λd s=>if f=-1 then (Oq g (h d) s).2 else (Oq g (h d) s).1
  let M:Z->Z->Z:=λd s=>Ou 1 g d (h d) s;let u:Z->Z->Z:=λd s=>Ou 2 g d (h d) s;let K:Z->Z->Z:=λd s=>Of 1 g d (h d) s;let C:Z->Z->Z:=λd s=>Of 2 g d (h d) s;let nf:Z->Z->Z:=λd s=>M d s+f*j d s*u d s;let a1:Z->Z->Z:=λd s=>K d s+f*(w d s*u d s+j d s*C d s);let G:=λ(d s:Z)=>(((s,(af d s,a0 d s)),(j d s,w d s)),((O8 i d s,(Np i d s,Nq i d s)),(nf d s,a1 d s)));have aw:∀d∈I (0:Z) ap,∀s∈P0 i,G d s∈ah:=λd n s B=>by
   have bi:d∈I (0:Z) P:=⟨n.1,n.2.t (Fw _ _)⟩;have T:=Md g N (a9 d bi) B;have a8:=Km g ay n.1 ((Bc (by linarith[bi.2]) (G5 g.l 3)).t b5) s;have bc:=cq d ⟨n.1,n.2.t ((F6 _ _).t (Fw _ _))⟩ s B;have bb:=cn d ⟨n.1,n.2.t ((F6 _ _).t (F6 _ _))⟩ s B;have am:∀ {x y m:Z},‖y‖<=m->|x-y|<1->m<=max (max a6 a5) (max aa ab)->|x|<=A:=λ{x y m} R hd hm=>(by rw[Q3] at R;have W:=Gh x y 0;simp only[S7] at W;dsimp only[A];linarith);have cd:|M d s|<=A:=am (bg s B) bc.1 ((Fn _ _).t (Fn _ _));have be:|u d s|<=A:=am (bd s B) bb.1 ((Ev _ _).t (Fn _ _));have c3:|K d s|<=A:=am (bx s B) bc.2 ((Fn _ _).t (Ev _ _));have bv:|C d s|<=A:=am (b8 s B) bb.2 ((Ev _ _).t (Ev _ _))
   have cm:af d s∈aq/\a0 d s∈as:=by dsimp only[af,a0];split_ifs;exact ⟨T.2.1,Ep T.2.2.2.1⟩;exact ⟨T.2.2.1,Ep T.2.2.2.2.1⟩
   have ad:j d s∈aq/\w d s∈as:=by dsimp only[j,w];split_ifs;exact ⟨T.2.2.1,Ep T.2.2.2.2.1⟩;exact ⟨T.2.1,Ep T.2.2.2.1⟩
   have a2:|f|=1:=(by rcases a3 with rfl | rfl <;> norm_num);have cp:|nf d s|<=ae:=(by dsimp only[nf,ae];have H:|f*j d s*u d s|<=A:=(by rw[Gq,Gq,a2,Sc,G2 (by linarith[ad.1.1])];nlinarith only[ad.1.2,be,G8 (u d s)]);linarith[cd,H,Gb (M d s) (f*j d s*u d s),al]);have ci:|a1 d s|<=ae:=(by dsimp only[a1,ae];have H:|w d s*u d s|<=2*A:=(by rw[Gq];exact Gf (Em ad.2) be (G8 _) (by norm_num));have h2:|j d s*C d s|<=A:=(by rw[Gq,G2 (by linarith[ad.1.1])];nlinarith only[ad.1.2,bv,G8 (C d s)]);have h3:|f*(w d s*u d s+j d s*C d s)|<=3*A:=(by rw[Gq,a2,Sc];linarith[H,h2,Gb (w d s*u d s) (j d s*C d s)]);linarith[c3,h3,Gb (K d s) (f*(w d s*u d s+j d s*C d s)),al]);exact ⟨⟨⟨T.1,cm⟩,ad⟩,⟨⟨Ep a8.1,⟨Ep a8.2.1,Ep a8.2.2.1⟩⟩,⟨Ep cp,Ep ci⟩⟩⟩
  have bs:∀r>0,∃S>0,∀d∈I (0:Z) S,∀s∈P0 i,dist (G d s) (G 0 s)< r:=λr hr=>by
   set F:=min r (r/(10*A+10));have aj:0< F:=H9 hr (by positivity);obtain ⟨c9,c1,ce⟩:=ak 1 F aj;obtain ⟨cc,c4,c5⟩:=ak 2 F aj;set ac:=max (max ai 0+1) (1/i^2+1);refine ⟨min (min ap (F/(2*ac))) (min c9 cc),H9 (H9 av (by positivity)) (H9 c1 c4),λd n s B=>?_⟩;have ax:d∈I (0:Z) ap:=⟨n.1,n.2.t ((Fw _ _).t (Fw _ _))⟩;have ao:ac*d< F:=(by nlinarith only[(Ff (by positivity)).p (n.2.t ((Fw _ _).t (F6 _ _))),n.1,show (0:Z)< ac by positivity,aj]);have ag:dist (h d) (h 0)< F:=(by rw[bj];have H:=(au d ⟨ax.1,ax.2.t (Fw _ _)⟩).t (Bb (Fn ai 0) n.1);exact H.tt ((Bb (by dsimp only[ac];linarith[Fn (max ai 0+1) (1/i^2+1)]) n.1).tt ao));have bo:=Mw g (h d) (h 0) B;have an:=Lw g (h d) (h 0) s;have a7:|af d s-af 0 s|< F/\|a0 d s-a0 0 s|< F/\|j d s-j 0 s|< F/\|w d s-w 0 s|< F:=by
    have hx:|Os g (h d) s-Os g (h 0) s|< F:=bo.1.tt (by nlinarith only[N,ag,Fq (x:=h d) (y:=h 0)]);have hy:|Ot g (h d) s-Ot g (h 0) s|< F:=bo.2.tt (by nlinarith only[N,ag,Fq (x:=h d) (y:=h 0)])
    dsimp only[af,a0,j,w];split_ifs;exact ⟨hx,an.1.tt ag,hy,an.2.tt ag⟩;exact ⟨hy,an.2.tt ag,hx,an.1.tt ag⟩
   have a8:=Lv g n.1 s;have b1:|O8 i d s|< F/\|Np i d s|< F/\|Nq i d s|< F:=by
    have H:1<=1/i^2:=(Ff (Gx g 2)).r (by nlinarith only[g,ay]);have h2:1/i<=1/i^2:=(Dy g (Gx g 2)).r (by nlinarith only[g,ay]);have h3:1/i^2<=ac:=by dsimp only[ac];linarith[Ev (max ai 0+1) (1/i^2+1)]
    exact ⟨a8.1.tt (by nlinarith only[H,h3,ao,n.1]),
      a8.2.1.tt (by rw[show d/i=(1/i)*d by ring];nlinarith only[h2,h3,ao,n.1]),
      a8.2.2.1.tt (by rw[show d/i^2=(1/i^2)*d by ring];nlinarith only[h3,ao,n.1])⟩
   have bn:=ce d ⟨n.1,n.2.t ((F6 _ _).t (Fw _ _))⟩ s B;have b3:=c5 d ⟨n.1,n.2.t ((F6 _ _).t (F6 _ _))⟩ s B;have b0:=aw d ax s B;have b9:|u 0 s|<=A:=(by have R:=bd s B;rw[Q3] at R;dsimp only[A];linarith[R,Ev a6 a5,Fn (max a6 a5) (max aa ab)]);have bt:|C 0 s|<=A:=(by have R:=b8 s B;rw[Q3] at R;dsimp only[A];linarith[R,Ev aa ab,Ev (max a6 a5) (max aa ab)]);have b7:(10*A+10)*F<=r:=(by linarith[(Ff (by positivity:0<10*A+10)).p (F6 r (r/(10*A+10)))]);have a2:|f|=1:=(by rcases a3 with rfl | rfl <;> norm_num);have bk:|j d s|<=1:=(by rw[G2 (by linarith[b0.1.2.1.1])];exact b0.1.2.1.2);have cl:|nf d s-nf 0 s|< r:=(by dsimp only[nf];have hm:=L5 bk b9 (b₁:=u d s) (a₂:=j 0 s);rw[show (M d s+f*j d s*u d s)-(M 0 s+f*j 0 s*u 0 s)=(M d s-M 0 s)+f*(j d s*u d s-j 0 s*u 0 s) by ring];have W:=Gb (M d s-M 0 s) (f*(j d s*u d s-j 0 s*u 0 s));rw[Gq,a2,Sc] at W;nlinarith only[W,bn.1,b3.1,hm,a7.2.2.1,b7,aj,al]);have c6:|a1 d s-a1 0 s|< r:=(by dsimp only[a1];have ct:=L5 (Em b0.1.2.2) b9 (b₁:=u d s) (a₂:=w 0 s);have co:=L5 bk bt (b₁:=C d s) (a₂:=j 0 s);rw[show (K d s+f*(w d s*u d s+j d s*C d s))-(K 0 s+f*(w 0 s*u 0 s+j 0 s*C 0 s))=(K d s-K 0 s)+f*((w d s*u d s-w 0 s*u 0 s)+(j d s*C d s-j 0 s*C 0 s)) by ring];have W:=Gb (K d s-K 0 s) (f*((w d s*u d s-w 0 s*u 0 s)+(j d s*C d s-j 0 s*C 0 s)));rw[Gq,a2,Sc] at W;nlinarith only[W,Gb (w d s*u d s-w 0 s*u 0 s) (j d s*C d s-j 0 s*C 0 s),bn.2,b3.1,b3.2,ct,co,a7.2.2.1,a7.2.2.2,b7,aj,al]);have a4:F<=r:=Fw _ _
   simp only[G,Prod.dist_eq,dist_self,max_lt_iff,Sg,
     show O8 i 0 s=0 by simp[O8],show Np i 0 s=0 by simp[Np],show Nq i 0 s=0 by simp[Nq],S7]
   exact ⟨⟨⟨hr,⟨a7.1.tl a4,a7.2.1.tl a4⟩⟩,⟨a7.2.2.1.tl a4,a7.2.2.2.tl a4⟩⟩,⟨⟨b1.1.tl a4,⟨b1.2.1.tl a4,b1.2.2.tl a4⟩⟩,⟨cl,c6⟩⟩⟩
  have cf:=Im c7 (br f a3) av aw (aw 0 ⟨Ha,av.l⟩) bs;intro U ar;obtain ⟨S,bu,hc⟩:=cf U ar;refine ⟨min S P,H9 bu V,F6 _ _,λd n s B=>?_⟩;have hd:=hc d ⟨n.1,n.2.t (Fw _ _)⟩ s B;rw[Sg] at hd
  have bh:∀e:Z,Mf f (G e s).1.1.1 (G e s).1.1.2.1 (G e s).1.1.2.2 (G e s).1.2.1 (G e s).1.2.2 (G e s).2.1.1 (G e s).2.1.2.1 (G e s).2.1.2.2 (G e s).2.2.1 (G e s).2.2.2=if f=-1 then N8 g e (h e) s else N9 g e (h e) s:=λe=>by
   rcases a3 with rfl | rfl
   ·simp only[G,af,a0,j,w,nf,a1,M,u,K,C,if_true,N8];congr 1 <;> ring
   ·simp only[G,af,a0,j,w,nf,a1,M,u,K,C,show (1:Z)≠-1 by norm_num,if_false,N9];congr 1 <;> ring
  rw[bh d,bh 0] at hd
  have c8:(if f=-1 then N8 g 0 (h 0) s else N9 g 0 (h 0) s)=Ox s:=by split_ifs;exact (b6 s B).1;exact (b6 s B).2
  rwa[c8] at hd
 intro U ar;obtain ⟨cr,ch,bw,ha⟩:=b4 (-1) (H5 rfl) U ar;obtain ⟨ck,cg,ba,hb⟩:=b4 1 (H6 rfl) U ar;refine ⟨min cr ck,H9 ch cg,(Fw _ _).t bw,λd n s B=>?_⟩;have H:=ha d ⟨n.1,n.2.t (Fw _ _)⟩ s B;have h2:=hb d ⟨n.1,n.2.t (F6 _ _)⟩ s B;simp only[if_true,show (1:Z)≠-1 by norm_num,if_false] at H h2;exact ⟨H,h2⟩
lemma Lp (k:ℕ) (hk:k=1\/k=2) {j C:Z} (f:0< j) (H:j<=1/12) (N:0<=C) (Q:10*C/j^3<=1/100) (a6:C<=j/8) {w:Nz j} (T:w∈Op j) (ao:∀s:P0 j,(w s).1=Ov f C w s.1/\(w s).2=Ow f C w s.1):∀s∈Ico (Oz j) 1,∫ A in s..1,Od k j C s A (Os f w A) (Ot f w A) (Oq f w A).1 (Oq f w A).2/√(A-s)=On k s+N7 k j C s:=by
 have an:J (λp:Z × Z =>
     Od k j C p.1 p.2 (Os f w p.2) (Ot f w p.2) (Oq f w p.2).1 (Oq f w p.2).2) (P0 j ×ˢ P0 j):=by
  have V:=(I6 f (by linarith) N Q {ξ | 3/5<=|ξ|} (λ_ h=>h)).1;have U:=Kc f w;have af:K0 (λs=>(Oq f w s).1):=Ea.o (Ks f w);have ai:K0 (λs=>(Oq f w s).2):=E5.o (Ks f w);have aj:J (λp:Z × Z=>(p,-Os f w p.2)) (P0 j ×ˢ P0 j):=(Ef.p (U.1.n.o E5)).c;have ah:J (λp:Z × Z=>(p,Ot f w p.2)) (P0 j ×ˢ P0 j):=(Ef.p (U.2.o E5)).c
  have hm:=V.o aj λp F =>
   ⟨⟨Lx H F.1,Lx H F.2⟩,by
     show 3/5<=|-Os f w p.2|
     have R:=(Md f H T F.2).2.1
     rw[H0,G2 (by linarith[R.1])];exact R.1⟩
  have F:=V.o ah λp F =>
   ⟨⟨Lx H F.1,Lx H F.2⟩,by
     show 3/5<=|Ot f w p.2|
     have R:=(Md f H T F.2).2.2.1
     rw[G2 (by linarith[R.1])];exact R.1⟩
  have ap:J (λp:Z × Z=>if k=1 then -Os f w p.2 else (1:Z)) (P0 j ×ˢ P0 j):=by
   split_ifs;exact (U.1.n.o E5).c;exact X
  have aq:J (λp:Z × Z=>if k=1 then Ot f w p.2 else (1:Z)) (P0 j ×ˢ P0 j):=by
   split_ifs;exact (U.2.o E5).c;exact X
  unfold Od;exact (((ap.m hm).m (af.o E5).c).a ((aq.m F).m (ai.o E5).c)).n
 have ag:=Id k f H N Q T;have ac:∀s∈O (Oz j) 1,∀A∈P0 j,Y (λx=>2*∫ W in (0:Z)..(π/2),Od k j C (x+(sin W)^2*(A-x)) A (Os f w A) (Ot f w A) (Oq f w A).1 (Oq f w A).2) (Ny k j C s A (Os f w A) (Ot f w A) (Oq f w A).1 (Oq f w A).2) s:=by
  intro s D A as;have S:s∈O (1/2:Z) 1:=⟨by unfold Oz at D;linarith[D.1],D.2⟩;have G:=Md f H T as
  have hm:=(K8 (ξ:=-Os f w A) f (by linarith) N Q S G.1
    (by rw[H0,G2 (by linarith[G.2.1.1])];exact G.2.1.1)).1
  have F:=(K8 (ξ:=Ot f w A) f (by linarith) N Q S G.1
    (by rw[G2 (by linarith[G.2.2.1.1])];exact G.2.2.1.1)).1
  have am:Y (λx=>Oe k j C x A (Os f w A) (Ot f w A) (Oq f w A).1 (Oq f w A).2) (Ny k j C s A (Os f w A) (Ot f w A) (Oq f w A).1 (Oq f w A).2) s:=(by unfold Oe Ny;exact ((((hm.cm _).mc _).fa ((F.cm _).mc _)).n).d (by ring));refine am.e ?_
  filter_upwards [F8 D.1 D.2] with x K;have ad:x∈U1:=⟨by unfold Oz at K;linarith[K.1],K.2.l⟩;have V:=(I6 f (by linarith) N Q {ξ | 3/5<=|ξ|} (λ_ h=>h)).1;have hi:∀ξ,3/5<=|ξ|->I0 (λW=>Oa j C (x+(sin W)^2*(A-x)) A ξ) V0 0 (π/2):=λξ au=>(V.o ((((Dc.a (((Cj).k 2).m Dc)).p Dc).p Dc).c) λW _=>⟨⟨Ik ad G.1,G.1⟩,au⟩).i (by positivity);have a3:=hi (-Os f w A) (by rw[H0,G2 (by linarith[G.2.1.1])];exact G.2.1.1);have a2:=hi (Ot f w A) (by rw[G2 (by linarith[G.2.2.1.1])];exact G.2.2.1.1);unfold Od Oe Ob;rw[B4,B0 ((a3.cm _).mc _) ((a2.cm _).mc _),Aj,Al,Aj,Al];ring
 have ar:=(Iy k f (by linarith)).choose_spec.2 C N a6;have aa:=(L9 k f (by linarith)).choose_spec.2 C N a6;have a0:P0 j ⊆ U1:=λ_ D=>Lx H D;have al:J (λs=>On k s+N7 k j C s) (P0 j):=((Jp k).u a0).a (aa.1.u λs D=>⟨(a0 D).1,by linarith[(a0 D).2]⟩);have ak:∀s∈O (Oz j) 1,Y (λx=>∫ B in x..1,(On k B+N7 k j C B)/√(B-x)) (Oy k s+Lh k j C s) s:=by
  intro s D;have S:s∈O (1/2:Z) 1:=⟨by unfold Oz at D;linarith[D.1],D.2⟩;have hd:=(Il k s S).fa (ar.2.2.1 s S);refine hd.e ?_
  filter_upwards [F8 D.1 D.2] with x K;have a7:x∈O (1/2:Z) 1:=⟨by unfold Oz at K;linarith[K.1],K.2⟩;have a4:∀ (g:Z->Z),J g (I x 1)->I0 (λB=>g B/√(B-x)) V0 x 1:=λg ab=>by
   obtain ⟨M,hM⟩:=Er.b ab;refine ((He K.2.l).cm (max M 0)).mf ?_ ?_
   ·have av:J (λB=>g B/√(B-x)) (O x 1):=
     (ab.u o).v ((Dq.s X).q) λB P=>(Sr (Sp P.1)).z
    rw[show V0.restrict (uIoc x 1)=V0.restrict (O x 1) by
      rw[Fz K.2.l];exact Bh Ej.y]
    exact av.ae D4
   ·filter_upwards [Dz Ct] with B P;rw[Fz K.2.l] at P;have R:|g B|<=max M 0:=(by have:=hM B ⟨P.1.l,P.2⟩;rw[Q3] at this;exact this.t (Fn _ _));simp only[Q3];rw[Gt,Eo (D9 _),Eo (G3 (Ev M 0) (by positivity))]
    calc |g B| / √(B-x)<=max M 0/√(B-x):=by gcongr
      _=max M 0*(1/√(B-x)):=by ring
  have a3:=a4 (On k) ((Jp k).u (Cp a7.1.l));have a2:=a4 (N7 k j C) (aa.1.u λB P=>⟨a7.1.l.t P.1,by linarith[P.2]⟩)
  rw[show (λB=>(On k B+N7 k j C B)/√(B-x)) =
    (λB=>On k B/√(B-x)+N7 k j C B/√(B-x)) by ext B;ring,
    B0 a3 a2]
 refine (L3 (by unfold Oz;linarith:Oz j<1) an ag ac al ak).r ?_
 intro s D;have a1:s∈P0 j:=o D;have F:=Md f H T a1;have a9:=Km f (by linarith) N Q s
 have a8:=(Mk (x:=Os f w s) (y:=Ot f w s) F.1 F.2.1 F.2.2.1 a9.1 a9.2.1
   (r1:=Ou 1 f C w s) (r2:=Ou 2 f C w s)
   (wp1:=(Oq f w s).1) (wp2:=(Oq f w s).2)).r (by
     rw[Mc f w a1];exact ao ⟨s,a1⟩)
 have a5:Ns j C s s=Np j C s:=M7 j C s;rcases hk with rfl | rfl
 ·have h1:=a8.1;unfold Od Oa;rw[a5];simp only[if_true];unfold Ou at h1;linarith
 ·have h2:=a8.2;unfold Od Oa;rw[a5];simp only[show (2:ℕ)≠1 by norm_num,if_false,Sc];unfold Ou at h2;linarith
lemma Hg {a b:Z} (k:a< b) {F g:Z->Z} (B:J F (I a b)) (z:J g (O a b)) (C:∀t∈O a b,Y F (g t) t) (r:∀t∈O a b,0<=g t):IntegrableOn g (O a b) V0/\∫ t in O a b,g t=F b-F a:=by
 let d:ℕ->Z:=λn=>a+(b-a)/(n+3:Z);let c:ℕ->Z:=λn=>b-(b-a)/(n+3:Z);have f:∀n,a< d n/\d n< c n/\c n< b:=λn=>(by have h3:(3:Z)<=(n+3:Z):=(by exact_mod_cast Nat.le_add_left 3 n);have ab:0<(b-a)/(n+3:Z):=Gr (Sp k) (by linarith);have aa:(b-a)/(n+3:Z)<=(b-a)/3:=Bl (Sp k).l (by norm_num) h3;dsimp only[d,c];exact ⟨by linarith,by linarith,by linarith⟩);have j:∀n,I (d n) (c n) ⊆ O a b:=λn t e=>⟨(f n).1.tl e.1,e.2.tt (f n).2.2⟩;have M:Monotone (λn=>O (d n) (c n)):=λm n v=>(by have aa:(b-a)/(n+3:Z)<=(b-a)/(m+3:Z):=(by gcongr);exact Ed (by dsimp only[d];linarith) (by dsimp only[c];linarith));have V:O a b=⋃ n,O (d n) (c n):=by
  ext t;simp only[Set.mem_iUnion,Set.mem_Ioo];constructor
  ·intro e;obtain ⟨N,G⟩:=exists_nat_gt ((b-a)/min (t-a) (b-t));have q:0< min (t-a) (b-t):=H9 (Sp e.1) (Sp e.2);have ac:(b-a)/(N+3:Z)< min (t-a) (b-t):=by
    rw[Fm (by positivity:(0:Z)< N+3)];have D:=(Fm q).p G;have K:(N:Z)< N+3:=(by linarith);nlinarith[q,D,K]
   exact ⟨N,by dsimp only[d];linarith[Fw (t-a) (b-t)],
     by dsimp only[c];linarith[F6 (t-a) (b-t)]⟩
  ·rintro ⟨n,D,K⟩;exact j n ⟨D.l,K.l⟩
 have A:∀n,∫⁻ t in O (d n) (c n),ENNReal.ofReal (g t)=ENNReal.ofReal (F (c n)-F (d n)):=λn=>by have a8:I0 g V0 (d n) (c n):=(z.u (j n)).i (f n).2.1.l;have a3:∫ t in (d n)..(c n),g t=F (c n)-F (d n):=A9 (λt e=>C t (j n (by rwa[G7 (f n).2.1.l] at e))) a8;have a6:IntegrableOn g (O (d n) (c n)) V0:=((z.u (j n)).integrableOn_Icc).ms o;rw[<-A6 a6 ((Dz D4).u λt e=>r t (j n (o e)))];rw[<-Ad,<-Av (f n).2.1.l,a3]
 have S:∀n,Measurable (λt=>(O (d n) (c n)).indicator (λx=>ENNReal.ofReal (g x)) t):=λn=>by
  have w:(λt=>(O (d n) (c n)).indicator (λx=>ENNReal.ofReal (g x)) t)=λt=>ENNReal.ofReal ((O (d n) (c n)).indicator g t):=by
   ext t;by_cases h:t∈O (d n) (c n) <;> simp[h]
  rw[w];exact Bn.o (Hf Gi (z.u (o.t (j n))))
 have P:∫⁻ t in O a b,ENNReal.ofReal (g t)=ENNReal.ofReal (F b-F a):=by
  have U:∀t,(O a b).indicator (λx=>ENNReal.ofReal (g x)) t=⨆ n,(O (d n) (c n)).indicator (λx=>ENNReal.ofReal (g x)) t:=λt=>by
   by_cases e:t∈O a b
   ·rw[S9 e];rw[V,Set.mem_iUnion] at e;obtain ⟨N,G⟩:=e
    exact Fg (le_iSup_of_le N (by rw[S9 G]))
     (iSup_le λn=>by by_cases h:t∈O (d n) (c n) <;> simp[h])
   ·rw[S0 e];exact (Fg (iSup_le λn=>by rw[S0 λh=>e (j n (o h))];exact Ha) bot_le).y
  rw[<-lintegral_indicator D4];simp_rw[U]
  rw[lintegral_iSup S (λm n v t=>by
      by_cases q:t∈O (d m) (c m)
      · rw[S9 q,S9 (M v q)]
      · rw[S0 q];exact bot_le)]
  have a4:(λn=>∫⁻ t,(O (d n) (c n)).indicator (λx=>ENNReal.ofReal (g x)) t)=λn=>ENNReal.ofReal (F (c n)-F (d n)):=funext λn=>(by rw[lintegral_indicator D4,A n]);rw[a4];have a1:T0 d Hb (𝓝 a):=by have H:T0 (λn:ℕ=>(b-a)/(n+3:Z)) Hb (𝓝 0):=Cu.div_atTop (B9.atTop_add Cu);simpa [d] using Cu.a H
  have a0:T0 c Hb (𝓝 b):=by have H:T0 (λn:ℕ=>(b-a)/(n+3:Z)) Hb (𝓝 0):=Cu.div_atTop (B9.atTop_add Cu);simpa [c] using Cu.s H
  have a5:T0 (λn=>F (d n)) Hb (𝓝 (F a)):=(B a (Li k.l)).td.o (A0 _ a1 (Cd λn=>⟨(f n).1.l,((f n).2.1.t (f n).2.2).l⟩));have a7:T0 (λn=>F (c n)) Hb (𝓝 (F b)):=(B b (Ri k.l)).td.o (A0 _ a0 (Cd λn=>⟨((f n).1.t (f n).2.1).l,(f n).2.2.l⟩));have R:Monotone (λn=>ENNReal.ofReal (F (c n)-F (d n))):=λm n v=>(by dsimp only;rw[<-A m,<-A n];exact lintegral_mono_set (M v));exact Co (tendsto_atTop_iSup R) (ENNReal.continuous_ofReal.ct.td.o (a7.s a5))
 have Q:IntegrableOn g (O a b) V0:=by refine ⟨z.ae D4,?_⟩;rw[hasFiniteIntegral_iff_norm];have a9:(λt=>ENNReal.ofReal ‖g t‖) =ᵐ[V0.restrict (O a b)] λt=>ENNReal.ofReal (g t):=(by filter_upwards [Dz D4] with t e;rw[Q3,Eo (r t e)]);rw[lintegral_congr_ae a9,P];exact ENNReal.ofReal_lt_top
 refine ⟨Q,?_⟩;have w:=A6 Q ((Dz D4).u λt e=>r t e);rw[P] at w;have T:0<=∫ t in O a b,g t:=setIntegral_nonneg D4 λt e=>r t e;have W:0<=F b-F a:=by
  have a2:MonotoneOn F (I a b):=monotoneOn_of_deriv_nonneg (G1 a b) B
   (λt e=>(C t (by rwa[Fc] at e)).differentiableAt.differentiableWithinAt)
   (λt e=>by rw[Fc] at e;rw[(C t e).deriv];exact r t e)
  linarith[a2 (Li k.l) (Ri k.l) k.l]
 exact (ENNReal.ofReal_eq_ofReal_iff T W).p w
def Og (a ξ b h:Z):Z:=a*(b*ξ+h)
def O2 (a c b w d:Z):Z:=a*b+(c+d)/w
def O3 (a d _σ w c e b:Z):Z:= (2*w^2+a*b*w-a*(d+e)*c)/w^3
lemma Kg {g e c a:Z} (m:0< g) (l:c=1\/c=-1) {b f j:Z->Z} (h:Y b (c/f (b a)) a) (p:Y f (j (b a)) (b a)) (i:f (b a)≠0):Y (λx=>Og c x (b x) (O8 g e (b x))) (O2 c a (b a) (f (b a)) (Np g e (b a))) a/\Y (λx=>O2 c x (b x) (f (b x)) (Np g e (b x))) (O3 c a (b a) (f (b a)) (j (b a)) (Np g e (b a)) (Nq g e (b a))) a:=by
 have r:Y (λx=>O8 g e (b x)) (Np g e (b a)*(c/f (b a))) a:=(K4 m e (b a)).o a h;have q:Y (λx=>Np g e (b x)) (Nq g e (b a)*(c/f (b a))) a:=(Jg m e (b a)).o a h;have n:Y (λx=>f (b x)) (j (b a)*(c/f (b a))) a:=p.o a h;refine ⟨?_,?_⟩
 ·unfold Og O2;have k:=(((h.fm (El a)).fa r).cm c);refine k.d ?_
  simp only[id_eq];field_simp[i];rcases l with rfl | rfl <;> ring
 ·unfold O2 O3;have k:=(h.cm c).fa (((El a).fa q).v n i);refine k.d ?_
  simp only[id_eq];field_simp[i];rcases l with rfl | rfl <;> ring
lemma Kw {sgn ξ:Z} (c:sgn=1\/sgn=-1) (b:0< sgn*ξ) (q:sgn*ξ<1):let a:=√(1-ξ^2)/(sgn*ξ)
  Og sgn ξ a 0=√(1-ξ^2) /\
  O2 sgn ξ a (w0 a) 0=-ξ/√(1-ξ^2) /\
  O3 sgn ξ a (w0 a) (Ox a) 0 0=-1/((1-ξ^2)*√(1-ξ^2)):=by
 intro a;have p:sgn^2=1:=(by rcases c with rfl | rfl <;> norm_num);have f:ξ^2=(sgn*ξ)^2:=(by nlinarith[p]);have g:0<1-ξ^2:=(by nlinarith[f,b,q]);have m:0<√(1-ξ^2):=Sr g;have e:√(1-ξ^2)^2=1-ξ^2:=Ew g.l;have d:ξ≠0:=(by intro h;rw[h,Sd] at b;linarith);have i:1+a^2=1/ξ^2:=(by dsimp only[a];rw[Gy,e,<-f];field_simp[d];ring);have k:√(1+a^2)=1/(sgn*ξ):=(by rw[i,f,Eh Fh,Es,F5 b.l]);have j:w0 a=-ξ^2*√(1-ξ^2):=(by unfold w0;rw[k,i];dsimp only[a];field_simp[b.z,d];rcases c with rfl | rfl <;> ring);have n:Ox a=(sgn*ξ)^3*(2-3*ξ^2):=(by unfold Ox;rw[k,i];dsimp only[a];rw[Gy,e];field_simp[b.z,d];rcases c with rfl | rfl <;> ring);refine ⟨?_,?_,?_⟩
 ·unfold Og;dsimp only[a];rw[S6];field_simp[b.z];rcases c with rfl | rfl <;> ring
 ·unfold O2;rw[j,S6];dsimp only[a];field_simp[b.z,d,m.z];rw[e];rcases c with rfl | rfl <;> ring
 ·unfold O3;rw[j,n];simp only[S6,Sd,Se];field_simp[d,m.z,g.z];rw[e];rcases c with rfl | rfl <;> ring
lemma Kx {a b:Z} (e:0< a) (f:a<=1/12) (j:0<=b) (k:10*b/a^3<=1/100) (a4:b<=a/8) {w:Nz a} (hw:w∈Op a) {d c q:Z->Z} (a2:∀ξ∈I (-Os e w (Oz a)) (-(1/√2)),d ξ∈P0 a/\-Os e w (d ξ)=ξ) (a3:∀ξ∈I (1/√2) (Ot e w (Oz a)),c ξ∈P0 a/\Ot e w (c ξ)=ξ) (a0:∀ξ∈I (-x0 (1-a)) (x0 (1-a)),q ξ=√(1-ξ^2)) (a7:∀ξ∈I (-Os e w (Oz a)) (-(1/√2)),q ξ=Og (-1) ξ (d ξ) (O8 a b (d ξ))) (a9:∀ξ∈I (1/√2) (Ot e w (Oz a)),q ξ=Og 1 ξ (c ξ) (O8 a b (c ξ))):∀s∈Ico (Oz a) 1,∀ξ∈O (-Os e w s) (Ot e w s),0< q ξ^2-(s*ξ+O8 a b s)^2:=by
 let x:=Os e w;let y:=Ot e w;obtain ⟨_,W,a1⟩:=Kd e f hw;have M:∀n∈P0 a,∀m∈P0 a,n<=m->x m<=x n:=λ_ F _ G h=>W.an F G h;have N:∀n∈P0 a,∀m∈P0 a,n<=m->y m<=y n:=λ_ F _ G h=>a1.an F G h;have Q:(0:Z)<1/√2:=(by positivity);have V:(3/5:Z)<=1/√2:=(by rw[Ff (Sr (by norm_num))];have:(3/5*√2)^2<=1^2:=(by rw[mul_pow,Ew (by norm_num)];norm_num);nlinarith[D9 2]);have K:1/√2< x0 (1-a):=(by rw[<-Nx];unfold x0;exact Bx Gp (Sr (by positivity)) (D0 (by positivity) (by nlinarith only[e,f])));have p:a<=1:=f.t (by norm_num);have R:Oz a∈P0 a:=Li (by unfold Oz;linarith);intro s z ξ u;have g:s∈P0 a:=Cq z;have P:=Km e p j k s;have a6:x s<=x (Oz a):=M (Oz a) R s g z.1;have a5:y s<=y (Oz a):=N (Oz a) R s g z.1
 by_cases v:ξ< -(1/√2)
 ·have S:ξ∈I (-x (Oz a)) (-(1/√2)):=⟨by linarith[u.1,a6],v.l⟩;have i:=a2 ξ S;have B:s< d ξ:=by
   by_contra hle;push Not at hle;linarith[M (d ξ) i.1 s g hle,i.2,u.1]
  rw[a7 ξ S];unfold Og;have C:(-1*(d ξ*ξ+O8 a b (d ξ)))^2-(s*ξ+O8 a b s)^2=(d ξ-s)*O9 s (d ξ) ξ (O8 a b s) (O8 a b (d ξ)) (Ns a b s (d ξ)):=by
   have D:=L7 e b s (d ξ);unfold O9
   calc (-1*(d ξ*ξ+O8 a b (d ξ)))^2-(s*ξ+O8 a b s)^2
       = ((d ξ-s)*ξ+(O8 a b (d ξ)-O8 a b s))*((d ξ+s)*ξ+O8 a b (d ξ)+O8 a b s):=by ring
     _=((d ξ-s)*ξ+(d ξ-s)*Ns a b s (d ξ))*((d ξ+s)*ξ+O8 a b (d ξ)+O8 a b s):=by rw[<-D]
     _=_:=by ring
  rw[C]
  have H:=K6 (ξ:=ξ) (Lx f g) (Lx f i.1)
   (by rw[G9 (by linarith)];linarith)
   P.1 (Km e p j k (d ξ)).1 (Ke e p j k s (d ξ)).1
  exact Gv (Sp B) (by linarith)
 ·by_cases A:1/√2< ξ
  ·have U:ξ∈I (1/√2) (y (Oz a)):=⟨A.l,by linarith[u.2,a5]⟩;have i:=a3 ξ U;have B:s< c ξ:=by
    by_contra hle;push Not at hle;linarith[N (c ξ) i.1 s g hle,i.2,u.2]
   rw[a9 ξ U];unfold Og;have C:(1*(c ξ*ξ+O8 a b (c ξ)))^2-(s*ξ+O8 a b s)^2=(c ξ-s)*O9 s (c ξ) ξ (O8 a b s) (O8 a b (c ξ)) (Ns a b s (c ξ)):=by
    have D:=L7 e b s (c ξ);unfold O9
    calc (1*(c ξ*ξ+O8 a b (c ξ)))^2-(s*ξ+O8 a b s)^2
        = ((c ξ-s)*ξ+(O8 a b (c ξ)-O8 a b s))*((c ξ+s)*ξ+O8 a b (c ξ)+O8 a b s):=by ring
      _=((c ξ-s)*ξ+(c ξ-s)*Ns a b s (c ξ))*((c ξ+s)*ξ+O8 a b (c ξ)+O8 a b s):=by rw[<-D]
      _=_:=by ring
   rw[C]
   have H:=K6 (ξ:=ξ) (Lx f g) (Lx f i.1)
    (by rw[G2 (by linarith)];linarith)
    P.1 (Km e p j k (c ξ)).1 (Ke e p j k s (c ξ)).1
   exact Gv (Sp B) (by linarith)
  ·have r:ξ∈I (-(1/√2)) (1/√2):=⟨F4 v,F4 A⟩;have T:ξ^2<=1/2:=by
    have a8:=Em r;have ab:=Dg (G8 ξ) a8 2;rwa[sq_abs,Gy,Gw,Ew (by norm_num:(0:Z)<=2)] at ab
   rw[a0 ξ ⟨by linarith[r.1,K],by linarith[r.2,K]⟩,Ew (by linarith)]
   by_cases aa:s<=1-a/2
   ·linarith[e,Ko e (by linarith) (Lx f g).1 aa ((Lv e j s).1.t a4) r]
   ·have hz:=(Ib e b s (λh=>by linarith[h.2])).1;rw[hz,S6];have ac:s^2<1:=(by nlinarith only[(Lx f g).1,z.2]);nlinarith only[T,Gj ξ,ac]
lemma Jt {i r:Z} (u:0< i) (Q:i<=1/12) (am:0<=r) (ad:10*r/i^3<=1/100) (ae:r<=i/8) {w:Nz i} (hw:w∈Op i) (aw:∀s:P0 i,(w s).1=Ov u r w s.1/\(w s).2=Ow u r w s.1):let x:=Os u w
  let y:=Ot u w
  1/√2< x (Oz i)/\1/√2< y (Oz i) /\
  ∃k p A D F:Z->Z,(∀ξ∈I (-x (Oz i)) (-(1/√2)),k ξ∈P0 i/\-x (k ξ)=ξ)/\(∀s∈P0 i,k (-x s)=s)/\J k (I (-x (Oz i)) (-(1/√2)))/\(∀ξ∈I (1/√2) (y (Oz i)),p ξ∈P0 i/\y (p ξ)=ξ)/\(∀s∈P0 i,p (y s)=s)/\J p (I (1/√2) (y (Oz i)))/\(∀ξ∈I (-x0 (1-i)) (x0 (1-i)),A ξ=√(1-ξ^2))/\(∀ξ∈I (-x (Oz i)) (-(1/√2)),A ξ=Og (-1) ξ (k ξ) (O8 i r (k ξ)))/\(∀ξ∈I (1/√2) (y (Oz i)),A ξ=Og 1 ξ (p ξ) (O8 i r (p ξ)))/\(∀ξ∈O (-x (Oz i)) (-(1/√2)),D ξ=O2 (-1) ξ (k ξ) (Oq u w (k ξ)).1 (Np i r (k ξ))/\F ξ=O3 (-1) ξ (k ξ) (Oq u w (k ξ)).1 (N8 u r w (k ξ)) (Np i r (k ξ)) (Nq i r (k ξ)))/\(∀ξ∈O (1/√2) (y (Oz i)),D ξ=O2 1 ξ (p ξ) (Oq u w (p ξ)).2 (Np i r (p ξ))/\F ξ=O3 1 ξ (p ξ) (Oq u w (p ξ)).2 (N9 u r w (p ξ)) (Np i r (p ξ)) (Nq i r (p ξ)))/\J A (I (-x (Oz i)) (y (Oz i)))/\(∀ξ∈O (-x (Oz i)) (y (Oz i)),Y A (D ξ) ξ/\Y D (F ξ) ξ)/\(∀s∈P0 i,A (-x s)=-(s*(-x s)+O8 i r s)/\A (y s)=s*y s+O8 i r s)/\(∀s∈Ico (Oz i) 1,∀ξ∈O (-x s) (y s),0< A ξ^2-(s*ξ+O8 i r s)^2):=by
 intro x y;have as:=Kc u w;obtain ⟨a8,R⟩:=Kd u Q hw;have al:x 1=1/√2:=(by simp[x,Os]);have ao:y 1=1/√2:=(by simp[y,Ot]);have K:Oz i<1:=(by unfold Oz;linarith);obtain ⟨af,p,a6,a5,a0,ab⟩:=Jr K as.2.c (λs _=>(Kb u w s).2) (λs B=>by linarith[(a8 s (o B)).2]);obtain ⟨ax,k,a9,U,W,aa⟩:=Js K as.1.n.c (λs _=>(Kb u w s).1.n) (λs B=>by linarith[(a8 s (o B)).1]);change y 1< y (Oz i) at af;change -x (Oz i)< -x 1 at ax;change ∀ξ∈I (y 1) (y (Oz i)),p ξ∈P0 i/\y (p ξ)=ξ at a6;change J p (I (y 1) (y (Oz i))) at a0;change ∀ξ∈O (y 1) (y (Oz i)),p ξ∈O (Oz i) 1/\Y p (1/(Oq u w (p ξ)).2) ξ at ab;change ∀ξ∈I (-x (Oz i)) (-x 1),k ξ∈P0 i/\-x (k ξ)=ξ at a9;change ∀s∈P0 i,k (-x s)=s at U;change J k (I (-x (Oz i)) (-x 1)) at W;change ∀ξ∈O (-x (Oz i)) (-x 1),k ξ∈O (Oz i) 1/\Y k (1 / -(Oq u w (k ξ)).1) ξ at aa;rw[ao] at af a6 a0 ab;rw[al] at ax a9 W aa;refine ⟨by linarith,af,?_⟩
 let A:Z->Z:=λξ=>if ξ< -(1/√2) then Og (-1) ξ (k ξ) (O8 i r (k ξ)) else if ξ<=1/√2 then √(1-ξ^2) else Og 1 ξ (p ξ) (O8 i r (p ξ))
 let D:Z->Z:=λξ=>if ξ< -(1/√2) then O2 (-1) ξ (k ξ) (Oq u w (k ξ)).1 (Np i r (k ξ)) else if ξ<=1/√2 then -ξ/√(1-ξ^2) else O2 1 ξ (p ξ) (Oq u w (p ξ)).2 (Np i r (p ξ))
 let F:Z->Z:=λξ=>if ξ< -(1/√2) then O3 (-1) ξ (k ξ) (Oq u w (k ξ)).1 (N8 u r w (k ξ)) (Np i r (k ξ)) (Nq i r (k ξ)) else if ξ<=1/√2 then -1/((1-ξ^2)*√(1-ξ^2)) else O3 1 ξ (p ξ) (Oq u w (p ξ)).2 (N9 u r w (p ξ)) (Np i r (p ξ)) (Nq i r (p ξ))
 have a7:∀s∈I (1-i) 1,x s=x0 s/\y s=x0 s:=λs B=>(Md u Q hw ⟨by unfold Oz;linarith[B.1],B.2⟩).2.2.2.2.2 B.1;have P:1/√2< x0 (1-i):=(by rw[<-Nx];unfold x0;exact Bx Gp (Sr (by positivity)) (D0 (by positivity) (by nlinarith[u,Q])));have aq:1-i∈P0 i:=⟨by unfold Oz;linarith,by linarith⟩;have b5:x0 (1-i)< x (Oz i):=(by rw[<-(a7 (1-i) ⟨Ha,by linarith⟩).1];exact R.1 (Li K.l) aq (by unfold Oz;linarith));have b4:x0 (1-i)< y (Oz i):=(by rw[<-(a7 (1-i) ⟨Ha,by linarith⟩).2];exact R.2 (Li K.l) aq (by unfold Oz;linarith));have G:(0:Z)<1/√2:=(by positivity);have a2:=(Mu (s:=1-i) ⟨by linarith[Q],by linarith⟩).2.1
 have ap:∀ {ξ:Z},1/√2< ξ->ξ<=x0 (1-i) ->
   let s:=√(1-ξ^2)/ξ
   s∈I (1-i) 1/\x0 s=ξ:=λ{ξ} T hle=>by
  intro s;have N:0< ξ:=(by linarith);have S:0<1-ξ^2:=(by nlinarith only[N,hle,a2]);have b3:1+s^2=1/ξ^2:=(by dsimp only[s];rw[Gy,Ew S.l];field_simp[N.z];ring);have bf:1-i<=s:=(by have bc:x0 (1-i)^2*(1+(1-i)^2)=1:=(by unfold x0;rw[Gy,Gw,Ew (by positivity)];field_simp[(by positivity:1+(1-i)^2≠0)]);have be:ξ^2*(1+s^2)=1:=(by rw[b3];field_simp[N.z]);have bh:ξ^2<=x0 (1-i)^2:=(by nlinarith only[hle,N]);have bk:(1-i)^2<=s^2:=(by nlinarith only[bc,be,bh,Ei N,show (0:Z)<1+(1-i)^2 by positivity]);nlinarith only[bk,show 0<=s by dsimp only[s];positivity,show 0<=1-i by linarith]);have ba:s<=1:=(by dsimp only[s];rw[G6 N];have H:=Dg G.l T.l 2;rw[Gy,Gw,Ew (by norm_num:(0:Z)<=2)] at H;exact (D5 (by linarith)).te (F5 N.l));refine ⟨⟨bf,ba⟩,?_⟩;unfold x0;rw[b3,Eh Fh,Es,F5 N.l];field_simp[N.z]
 have V:∀ξ∈I (-x0 (1-i)) (x0 (1-i)),A ξ=√(1-ξ^2):=λξ j=>by
  dsimp only[A];split_ifs with M H
  ·obtain ⟨B,ai⟩:=ap (ξ:=-ξ) (by linarith) (by linarith[j.1]);set s:=√(1-(-ξ)^2)/(-ξ);have ak:k ξ=s:=(by rw[show ξ=-x s by rw[(a7 s B).1,ai];ring];exact U s ⟨by unfold Oz;linarith[B.1],B.2⟩);rw[ak,(Ib u r s (λh=>by linarith[h.2,B.1])).1];simpa only[s,neg_sq,neg_one_mul] using (Kw (sgn:=-1) (ξ:=ξ) (H6 rfl) (by linarith) (by linarith[j.1,a2])).1
  ·rfl
  ·obtain ⟨B,ai⟩:=ap (ξ:=ξ) (Fa H) j.2;set s:=√(1-ξ^2)/ξ;have ak:p ξ=s:=(by rw[show ξ=y s by rw[(a7 s B).2,ai]];exact a5 s ⟨by unfold Oz;linarith[B.1],B.2⟩);rw[ak,(Ib u r s (λh=>by linarith[h.2,B.1])).1];simpa only[s,Sc] using (Kw (sgn:=1) (ξ:=ξ) (H5 rfl) (by linarith) (by linarith[j.2,a2])).1
 have au:√(1-(1/√2:Z)^2)=1/√2:=(by rw[Gy,Gw,Ew (by norm_num),show (1:Z)-1/2=1/2 by norm_num,Eh Fh,Es]);have b2:O8 i r 1=0:=(Ib u r 1 (λh=>by linarith[h.2])).1;have a3:∀ξ∈I (-x (Oz i)) (-(1/√2)),A ξ=Og (-1) ξ (k ξ) (O8 i r (k ξ)):=λξ j=>by
  by_cases b0:ξ< -(1/√2)
  ·dsimp only[A];rw[H7 b0]
  ·obtain rfl:ξ=-(1/√2):=Fg j.2 (F4 b0);have aj:k (-(1/√2))=1:=(by rw[<-al];exact U 1 (Ri K.l));simp only[A,lt_irrefl,if_false,show -(1/√2:Z)<=1/√2 by linarith,if_true,aj,b2,Og,neg_sq,au];ring
 have a4:∀ξ∈I (1/√2) (y (Oz i)),A ξ=Og 1 ξ (p ξ) (O8 i r (p ξ)):=λξ j=>by
  by_cases T:1/√2< ξ
  ·dsimp only[A];rw[H2 (by linarith),H2 (F3 T)]
  ·obtain rfl:ξ=1/√2:=Fg (F4 T) j.1;have aj:p (1/√2)=1:=(by rw[<-ao];exact a5 1 (Ri K.l));simp only[A,show ¬ (1/√2:Z)< -(1/√2) by linarith,le_refl,if_false,if_true,aj,b2,Og,au];ring
 have b9:J A (I (-x (Oz i)) (y (Oz i))):=by
  have bj:J A (I (-x (Oz i)) (-(1/√2))):=(X.m ((W.m Dq).a ((K5 i r).cc W))).g a3;have bi:J A (I (1/√2) (y (Oz i))):=(X.m ((a0.m Dq).a ((K5 i r).cc a0))).g a4;have bl:J A (I (-x0 (1-i)) (x0 (1-i))):=ContinuousOn.g (f:=λξ=>√(1-ξ^2)) (by fun_prop) V;intro ξ j
  by_cases M:ξ< -(1/√2)
  ·exact (bj ξ ⟨j.1,M.l⟩).mn (Bw (Di Cr (Bg (F9 M))) λt C=>⟨C.1.1,C.2.l⟩)
  ·by_cases H:1/√2< ξ
   ·exact (bi ξ ⟨H.l,j.2⟩).mn (Bw (Di Cr (Bg (Eu H))) λt C=>⟨C.2.l,C.1.2⟩)
   ·exact (bl.ct (Ez (by linarith) (by linarith))).w
 have b8:∀ξ∈O (-x (Oz i)) (y (Oz i)),Y A (D ξ) ξ/\Y D (F ξ) ξ:=by
  have az:∀ξ∈O (-x (Oz i)) (-(1/√2)),Y (λt=>Og (-1) t (k t) (O8 i r (k t))) (O2 (-1) ξ (k ξ) (Oq u w (k ξ)).1 (Np i r (k ξ))) ξ/\Y (λt=>O2 (-1) t (k t) (Oq u w (k t)).1 (Np i r (k t))) (O3 (-1) ξ (k ξ) (Oq u w (k ξ)).1 (N8 u r w (k ξ)) (Np i r (k ξ)) (Nq i r (k ξ))) ξ:=λξ j=>(by obtain ⟨a1,ag⟩:=aa ξ j;exact Kg u (H6 rfl) (ag.d (by ring)) (J6 u Q am ad ae hw aw (k ξ) a1).1 (by linarith[(a8 (k ξ) (o a1)).1]));have av:∀ξ∈O (1/√2) (y (Oz i)),Y (λt=>Og 1 t (p t) (O8 i r (p t))) (O2 1 ξ (p ξ) (Oq u w (p ξ)).2 (Np i r (p ξ))) ξ/\Y (λt=>O2 1 t (p t) (Oq u w (p t)).2 (Np i r (p t))) (O3 1 ξ (p ξ) (Oq u w (p ξ)).2 (N9 u r w (p ξ)) (Np i r (p ξ)) (Nq i r (p ξ))) ξ:=λξ j=>(by obtain ⟨a1,ag⟩:=ab ξ j;exact Kg u (H5 rfl) ag (J6 u Q am ad ae hw aw (p ξ) a1).2 (by linarith[(a8 (p ξ) (o a1)).2]));have ac:∀ξ∈O (-x0 (1-i)) (x0 (1-i)),Y (λt=>√(1-t^2)) (-ξ/√(1-ξ^2)) ξ/\Y (λt=>-t/√(1-t^2)) (-1/((1-ξ^2)*√(1-ξ^2))) ξ:=λξ j=>by have S:0<1-ξ^2:=(by nlinarith only[j.1,j.2,a2]);have ah:0<√(1-ξ^2):=Sr S;have bg:Y (λt:Z=>1-t^2) (-2*ξ) ξ:=(((El ξ).pw 2).cs 1).d (by simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];ring);have ay:Y (λt:Z=>√(1-t^2)) (-ξ/√(1-ξ^2)) ξ:=(bg.q S.z).d (by field_simp[ah.z]);exact ⟨ay,((El ξ).n.v ay ah.z).d (by simp only[Sb,id_eq];field_simp[ah.z,S.z];rw[Ew S.l];ring)⟩
  have b1:∀ (g g' gL gR gM:Z->Z),(∀t< -(1/√2),g t=gL t)->(∀t,1/√2< t->g t=gR t)->(∀t∈O (-x0 (1-i)) (x0 (1-i)),g t=gM t)->(∀ξ∈O (-x (Oz i)) (-(1/√2)),Y gL (g' ξ) ξ)->(∀ξ∈O (1/√2) (y (Oz i)),Y gR (g' ξ) ξ)->(∀ξ∈I (-(1/√2)) (1/√2),Y gM (g' ξ) ξ)->∀ξ∈O (-x (Oz i)) (y (Oz i)),Y g (g' ξ) ξ:=λg g' gL gR gM hL hR hM dL dR dM ξ j=>by
   by_cases M:ξ< -(1/√2)
   ·exact (dL ξ ⟨j.1,M⟩).e (by filter_upwards [F9 M] with t C;exact hL t C)
   ·by_cases H:1/√2< ξ
    ·exact (dR ξ ⟨H,j.2⟩).e (by filter_upwards [Eu H] with t C;exact hR t C)
    ·have hm:ξ∈I (-(1/√2)) (1/√2):=⟨F4 M,F4 H⟩;exact (dM ξ hm).e (by filter_upwards [F8 (a:=-x0 (1-i)) (b:=x0 (1-i)) (by linarith[hm.1,P]) (by linarith[hm.2,P])] with t C;exact hM t C)
  have ar:∀ξ∈O (-x (Oz i)) (y (Oz i)),Y A (D ξ) ξ:=b1 A D (λt=>Og (-1) t (k t) (O8 i r (k t))) (λt=>Og 1 t (p t) (O8 i r (p t))) (λt=>√(1-t^2))
    (λt C=>by dsimp only[A];rw[H7 C])
    (λt C=>by dsimp only[A];rw[H2 (by linarith),H2 (F3 C)])
    (λt C=>V t (o C))
    (λξ j=>by dsimp only[D];rw[H7 j.2];exact (az ξ j).1)
    (λξ j=>by dsimp only[D];rw[H2 (by linarith[j.1,G]),H2 (F3 j.1)];exact (av ξ j).1)
    (λξ j=>by dsimp only[D];rw[H2 (not_lt_of_ge j.1),H7 j.2];exact (ac ξ ⟨by linarith[j.1,P],by linarith[j.2,P]⟩).1)
  have b7:∀ξ∈O (-x0 (1-i)) (x0 (1-i)),D ξ=-ξ/√(1-ξ^2):=λξ j=>(ar ξ ⟨by linarith[j.1,b5],by linarith[j.2,b4]⟩).unique ((ac ξ j).1.e (by filter_upwards [Ez j.1 j.2] with t C;exact V t C))
  have bb:∀ξ∈O (-x (Oz i)) (y (Oz i)),Y D (F ξ) ξ:=b1 D F (λt=>O2 (-1) t (k t) (Oq u w (k t)).1 (Np i r (k t))) (λt=>O2 1 t (p t) (Oq u w (p t)).2 (Np i r (p t))) (λt=>-t/√(1-t^2))
    (λt C=>by dsimp only[D];rw[H7 C])
    (λt C=>by dsimp only[D];rw[H2 (by linarith),H2 (F3 C)])
    b7
    (λξ j=>by dsimp only[F];rw[H7 j.2];exact (az ξ j).2)
    (λξ j=>by dsimp only[F];rw[H2 (by linarith[j.1,G]),H2 (F3 j.1)];exact (av ξ j).2)
    (λξ j=>by dsimp only[F];rw[H2 (not_lt_of_ge j.1),H7 j.2];exact (ac ξ ⟨by linarith[j.1,P],by linarith[j.2,P]⟩).2)
  exact λξ j=>⟨ar ξ j,bb ξ j⟩
 have b6:∀s∈P0 i,A (-x s)=-(s*(-x s)+O8 i r s)/\A (y s)=s*y s+O8 i r s:=λs B =>
  ⟨by rw[a3 (-x s) ⟨by linarith[R.1.an (Li K.l) B B.1],
        by have:=R.1.an B (Ri K.l) B.2;rw[show Os u w 1=1/√2 from al] at this;linarith⟩,U s B];unfold Og;ring,
   by rw[a4 (y s) ⟨by have:=R.2.an B (Ri K.l) B.2;rwa[show Ot u w 1=1/√2 from ao] at this,
        R.2.an (Li K.l) B B.1⟩,a5 s B];unfold Og;ring⟩
 have bd:=Kx u Q am ad ae hw a9 a6 V a3 a4
 exact ⟨k,p,A,D,F,a9,U,W,a6,a5,a0,
   V,a3,a4,
   λξ j=>⟨by dsimp only[D];rw[H7 j.2],by dsimp only[F];rw[H7 j.2]⟩,
   λξ j=>⟨by dsimp only[D];rw[H2 (by linarith[j.1,G]),H2 (F3 j.1)],
     by dsimp only[F];rw[H2 (by linarith[j.1,G]),H2 (F3 j.1)]⟩,
   b9,b8,b6,bd⟩
lemma Io (k:ℕ) {e f:Z} (g:0< e) (G:e<=1/12) (a7:0<=f) (a1:10*f/e^3<=1/100) {w:Nz e} (U:w∈Op e) {M K B:Z->Z} (av:∀ξ∈I (-Os g w (Oz e)) (-(1/√2)),M ξ∈P0 e/\-Os g w (M ξ)=ξ) (ao:∀s∈P0 e,M (-Os g w s)=s) (as:∀ξ∈I (1/√2) (Ot g w (Oz e)),K ξ∈P0 e/\Ot g w (K ξ)=ξ) (ad:∀s∈P0 e,K (Ot g w s)=s) (b0:∀ξ∈I (-Os g w (Oz e)) (-(1/√2)),B ξ=Og (-1) ξ (M ξ) (O8 e f (M ξ))) (aj:∀ξ∈I (1/√2) (Ot g w (Oz e)),B ξ=Og 1 ξ (K ξ) (O8 e f (K ξ))) (aq:J B (I (-Os g w (Oz e)) (Ot g w (Oz e)))) (aw:∀s∈Ico (Oz e) 1,∀ξ∈O (-Os g w s) (Ot g w s),0< B ξ^2-(s*ξ+O8 e f s)^2) {s:Z} (N:s∈Ico (Oz e) 1):let C:Z->Z:=λξ=>(if k=1 then ξ else 1)*(s*ξ+O8 e f s) /
   √(B ξ^2-(s*ξ+O8 e f s)^2)
  J C (O (-Os g w s) (Ot g w s)) /\
  I0 C V0 (-Os g w s) (-(1/√2)) /\
  I0 C V0 (-(1/√2)) (1/√2) /\
  I0 C V0 (1/√2) (Ot g w s) /\
  (∀ (T h ξ:Z),h∈Ioc s 1->ξ∈I (-Os g w (Oz e)) (Ot g w (Oz e)) ->
    (T=-1/\ξ=-Os g w h\/T=1/\ξ=Ot g w h) ->
    B ξ^2-(s*ξ+O8 e f s)^2=(h-s)*O9 s h ξ (O8 e f s) (O8 e f h) (Ns e f s h) /\
    (1/4:Z)<=O9 s h ξ (O8 e f s) (O8 e f h) (Ns e f s h)):=by
 intro C;set x:=Os g w;set y:=Ot g w;have F:s∈P0 e:=Cq N;have a3:e<=1:=G.t (by norm_num);have S:(0:Z)<1/√2:=(by positivity);have ag:=Kc g w;obtain ⟨_,V,W⟩:=Kd g G U;have al:Os g w 1=1/√2:=(by simp[Os]);have am:Ot g w 1=1/√2:=(by simp[Ot]);have a5:Oz e∈P0 e:=Li (by unfold Oz;linarith);have a8:(1:Z)∈P0 e:=Ri (by unfold Oz;linarith);have ai:1/√2< x s:=(by rw[<-al];exact V F a8 N.2);have R:1/√2< y s:=(by rw[<-am];exact W F a8 N.2);have ax:x s<=x (Oz e):=V.an a5 F N.1;have af:y s<=y (Oz e):=W.an a5 F N.1;have a2:J C (O (-x s) (y s)):=by
  unfold C
  have b6:K0 (λξ:Z=>if k=1 then ξ else (1:Z)):=by split_ifs <;> fun_prop
  exact ((b6.m ((Dc.m Ef).a Dc)).c).v (((aq.u λξ j=>⟨by linarith[j.1],by linarith[j.2]⟩).k 2).s (((X.m Dq).a X).k 2)).q λξ j=>(Sr (aw s N ξ j)).z
 have au:I0 C V0 (-(1/√2)) (1/√2):=(a2.u λξ j=>⟨by linarith[j.1],by linarith[j.2]⟩).i (by linarith);have a9:∀ (T h ξ:Z),h∈Ioc s 1->ξ∈I (-x (Oz e)) (y (Oz e))->(T=-1/\ξ=-x h\/T=1/\ξ=y h)->B ξ^2-(s*ξ+O8 e f s)^2=(h-s)*O9 s h ξ (O8 e f s) (O8 e f h) (Ns e f s h)/\(1/4:Z)<=O9 s h ξ (O8 e f s) (O8 e f h) (Ns e f s h):=λT h ξ a6 j ah=>by
  have H:h∈P0 e:=⟨N.1.t a6.1.l,a6.2⟩;have b5:B ξ^2=(h*ξ+O8 e f h)^2:=by
   rcases ah with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·rw[b0 (-x h) ⟨by linarith[V.an a5 H H.1],by linarith[al ▸ V.an H a8 a6.2]⟩,ao h H];unfold Og;ring
   ·rw[aj (y h) ⟨am ▸ W.an H a8 a6.2,W.an a5 H H.1⟩,ad h H];unfold Og;ring
  have b3:B ξ^2-(s*ξ+O8 e f s)^2=(h-s)*O9 s h ξ (O8 e f s) (O8 e f h) (Ns e f s h):=(by rw[b5];unfold O9;linear_combination -(((h+s)*ξ+O8 e f h+O8 e f s)*L7 g f s h));have ay:3/5<=|ξ|:=by
   have a4:=Md g G U H;rcases ah with ⟨_,rfl⟩ | ⟨_,rfl⟩
   ·rw[H0,G2 (by linarith[a4.2.1.1])];exact a4.2.1.1
   ·rw[G2 (by linarith[a4.2.2.1.1])];exact a4.2.2.1.1
  exact ⟨b3,K6 (ξ:=ξ) (Lx G F) (Lx G H) ay (Km g a3 a7 a1 s).1 (Km g a3 a7 a1 h).1 (Ke g a3 a7 a1 s h).1⟩
 have ac:∀ {ξ D d:Z},0< d->s< D->D<=1->|ξ|<=1->d<=2*(D-s)->B ξ^2-(s*ξ+O8 e f s)^2=(D-s)*O9 s D ξ (O8 e f s) (O8 e f D) (Ns e f s D)->(1/4:Z)<=O9 s D ξ (O8 e f s) (O8 e f D) (Ns e f s D)->‖C ξ‖<=‖8*(1/√d)‖:=λ{ξ D d} hd A _ hξ_abs a0 hQ1 hQ2=>by
  have ap:√d/4<=√(B ξ^2-(s*ξ+O8 e f s)^2):=by rw[hQ1,show √d/4=√(d/16) by rw[Eh hd.l,show √(16:Z)=4 by norm_num]];exact D5 (by nlinarith[a0,hQ2,Sp A])
  have b2:|(if k=1 then ξ else (1:Z))*(s*ξ+O8 e f s)|<=2:=by
   rw[Gq]
   have Q:|if k=1 then ξ else (1:Z)|<=1:=by split_ifs;exact hξ_abs;norm_num
   have hl:|s*ξ+O8 e f s|<=2:=(by have h1:|s*ξ|<=1:=(by rw[Gq,G2 (by linarith[(Lx G F).1])];nlinarith[N.2,hξ_abs,G8 ξ]);linarith[h1,(Km g a3 a7 a1 s).1,Gb (s*ξ) (O8 e f s)]);exact (Gf Q hl (G8 _) Fh).te (Sc 2)
  have ar:0<√d:=Sr hd;simp only[C,Q3];rw[Gt,Eo (D9 _),G2 (by positivity:0<8*(1/√d))]
  calc |(if k=1 then ξ else (1:Z))*(s*ξ+O8 e f s)| / √(B ξ^2-(s*ξ+O8 e f s)^2)
      <= 2/(√d/4):=div_le_div₀ (by norm_num) b2 (by positivity) ap
    _=8*(1/√d):=by field_simp[ar.z];ring
 have b1:I0 C V0 (-x s) (-(1/√2)):=by
  refine ((He (a:=-x s) (b:=-(1/√2)) (by linarith)).cm 8).mf ?_ ?_
  ·rw[show V0.restrict (uIoc (-x s) (-(1/√2)))=V0.restrict (O (-x s) (-(1/√2))) by rw[Fz (by linarith)];exact Bh Ej.y];exact (a2.u λξ j=>⟨j.1,by linarith[j.2,R,S]⟩).ae D4
  ·filter_upwards [Dz Ct] with ξ j;rw[Fz (by linarith)] at j;have P:ξ∈I (-x (Oz e)) (-(1/√2)):=⟨by linarith[j.1],j.2⟩;have r:=av ξ P;have A:s< M ξ:=(by by_contra hle;linarith[r.2,j.1,V.an r.1 F (F4 hle)]);have hQ:=a9 (-1) (M ξ) ξ ⟨A,r.1.2⟩ ⟨P.1,by linarith[P.2,R,af,S]⟩ (H5 ⟨rfl,r.2.y⟩);have a0:ξ - -x s<=2*(M ξ-s):=by
    obtain ⟨c,Q,ab⟩:=Ba (λt=>-x t) (λt=>-(Oq g w t).1) A ag.1.n.c λt _=>(Kb g w t).1.n;have aa:-x (M ξ) - -x s=-(Oq g w c).1*(M ξ-s):=(G4 (Sp A).z).p ab.y;have b4:=Ep (Md g G U ⟨N.1.t Q.1.l,Q.2.l.t r.1.2⟩).2.2.2.1;rw[r.2] at aa;nlinarith[Sp A]
   exact ac (by linarith[j.1]) A r.1.2 (by rw[G9 (by linarith[j.2,S])];linarith[j.1,(Md g G U F).2.1.2]) a0 hQ.1 hQ.2
 have az:I0 C V0 (1/√2) (y s):=by
  refine ((Hc (a:=1/√2) (b:=y s) R.l).cm 8).mf ?_ ?_
  ·rw[show V0.restrict (uIoc (1/√2) (y s))=V0.restrict (O (1/√2) (y s)) by rw[Fz R.l];exact Bh Ej.y];exact (a2.u λξ j=>⟨by linarith[j.1,ai,S],j.2⟩).ae D4
  ·filter_upwards [Dz Ct] with ξ j;rw[Fz R.l] at j
   by_cases he:ξ=y s
   ·rw[he];simp only[C,Q3]
    rw[show B (y s)^2-(s*y s+O8 e f s)^2=0 by rw[aj (y s) ⟨R.l,af⟩,ad s F];unfold Og;ring,
      Eb,div_zero,abs_zero];exact G8 _
   ·have ak:ξ< y s:=E6 j.2 he;have P:ξ∈I (1/√2) (y (Oz e)):=⟨j.1.l,by linarith⟩;have r:=as ξ P;have A:s< K ξ:=(by by_contra hle;linarith[r.2,ak,W.an r.1 F (F4 hle)]);have hQ:=a9 1 (K ξ) ξ ⟨A,r.1.2⟩ ⟨by linarith[P.1,ai,ax,S],P.2⟩ (H6 ⟨rfl,r.2.y⟩);have a0:y s-ξ<=2*(K ξ-s):=by
     obtain ⟨c,Q,ab⟩:=Ba y (λt=>(Oq g w t).2) A ag.2.c λt _=>(Kb g w t).2;have aa:y (K ξ)-y s=(Oq g w c).2*(K ξ-s):=(G4 (Sp A).z).p ab.y;have b4:=Ep (Md g G U ⟨N.1.t Q.1.l,Q.2.l.t r.1.2⟩).2.2.2.2.1;rw[r.2] at aa;nlinarith[Sp A]
    exact ac (Sp ak) A r.1.2 (by rw[G2 (by linarith[j.1,S])];linarith[j.2,(Md g G U F).2.2.1.2]) a0 hQ.1 hQ.2
 exact ⟨a2,b1,au,az,a9⟩
lemma Mg (k:ℕ) (hk:k=1\/k=2) {j F:Z} (r:0< j) (G:j<=1/12) (ad:0<=F) (ag:10*F/j^3<=1/100) (av:F<=j/8) {w:Nz j} (R:w∈Op j) (bq:∀s:P0 j,(w s).1=Ov r F w s.1/\(w s).2=Ow r F w s.1) {a9 a8 T:Z->Z} (bj:∀d∈I (-Os r w (Oz j)) (-(1/√2)),a9 d∈P0 j/\-Os r w (a9 d)=d) (bb:∀s∈P0 j,a9 (-Os r w s)=s) (bh:∀d∈I (1/√2) (Ot r w (Oz j)),a8 d∈P0 j/\Ot r w (a8 d)=d) (bf:∀s∈P0 j,a8 (Ot r w s)=s) (bc:∀d∈I (-x0 (1-j)) (x0 (1-j)),T d=√(1-d^2)) (bn:∀d∈I (-Os r w (Oz j)) (-(1/√2)),T d=Og (-1) d (a9 d) (O8 j F (a9 d))) (bt:∀d∈I (1/√2) (Ot r w (Oz j)),T d=Og 1 d (a8 d) (O8 j F (a8 d))) (bd:J T (I (-Os r w (Oz j)) (Ot r w (Oz j)))) (bk:∀s∈Ico (Oz j) 1,∀d∈O (-Os r w s) (Ot r w s),0< T d^2-(s*d+O8 j F s)^2):∀s∈Ico (Oz j) 1,I0 (λd=>(if k=1 then d else 1)*(s*d+O8 j F s)/√(T d^2-(s*d+O8 j F s)^2)) V0 (-Os r w s) (Ot r w s)/\∫ d in (-Os r w s)..(Ot r w s),(if k=1 then d else 1)*(s*d+O8 j F s)/√(T d^2-(s*d+O8 j F s)^2)=if k=1 then π*s/(2*(1+s^2)*√(1+s^2)) else 0:=by
 intro s C;set x:=Os r w;set y:=Ot r w;have K:s∈P0 j:=Cq C;have bv:j<=1:=G.t (by norm_num);have a4:(0:Z)<1/√2:=(by positivity);have af:(1:Z)∈P0 j:=Ri (by unfold Oz;linarith);have S:=Kc r w;obtain ⟨_,a0,a1⟩:=Kd r G R;have al:Os r w 1=1/√2:=(by simp[Os]);have ao:Ot r w 1=1/√2:=(by simp[Ot]);have a2:1/√2< x s:=(by rw[<-al];exact a0 K af C.2);have ac:1/√2< y s:=(by rw[<-ao];exact a1 K af C.2);have b0:x s<=x (Oz j):=a0.an (Li (by unfold Oz;linarith)) K C.1;have ax:y s<=y (Oz j):=a1.an (Li (by unfold Oz;linarith)) K C.1;obtain ⟨aw,a3,aj,ak,as⟩:=Io k r G ad ag R bj bb bh bf bn bt bd bk C
 let A:Z->Z:=λd=>(if k=1 then d else 1)*(s*d+O8 j F s)/√(T d^2-(s*d+O8 j F s)^2)
 let N:Z->Z:=λe=>Od k j F s e (x e) (y e) (Oq r w e).1 (Oq r w e).2/√(e-s);refine ⟨(a3.t aj).t ak,?_⟩;have b8:∀H,0< H->H<1-s->(∫ d in (-x (s+H))..(-(1/√2)),A d)+(∫ d in (1/√2)..(y (s+H)),A d)=∫ e in (s+H)..1,N e:=λH aa bs=>by
  have ap:s+H<=1:=(by linarith);have ay:J A ((λe=>-x e) '' uIcc (s+H) 1):=aw.u λd ⟨e,B,hEq⟩=>(by subst hEq;rw[G7 ap] at B;have P:e∈P0 j:=⟨by linarith[C.1,B.1,aa],B.2⟩;exact ⟨by linarith[a0 K P (by linarith[B.1,aa])],by linarith[(Md r G R P).2.1.1,ac,a4]⟩);have b1:J A (y '' uIcc (s+H) 1):=aw.u λd ⟨e,B,hEq⟩=>(by subst hEq;rw[G7 ap] at B;have P:e∈P0 j:=⟨by linarith[C.1,B.1,aa],B.2⟩;exact ⟨by linarith[(Md r G R P).2.2.1.1,a2,a4],a1 K P (by linarith[B.1,aa])⟩);have b6:J (λe=>-(Oq r w e).1) (uIcc (s+H) 1):=(Ea.o (Ks r w)).n.c;have b3:J (λe=>(Oq r w e).2) (uIcc (s+H) 1):=(E5.o (Ks r w)).c;have hL:=Ae (f:=λe=>-x e) (f':=λe=>-(Oq r w e).1) (g:=A) (a:=s+H) (b:=1) (λe _=>(Kb r w e).1.n) b6 ay;have hR:=Ae (f:=y) (f':=λe=>(Oq r w e).2) (g:=A) (a:=s+H) (b:=1) (λe _=>(Kb r w e).2) b3 b1;rw[show x 1=1/√2 from al] at hL;rw[show y 1=1/√2 from ao,Ax (1/√2) (y (s+H))] at hR;dsimp only[S1] at hL hR;have bo:I0 (λe=>A (-x e)*-(Oq r w e).1) V0 (s+H) 1:=((ay.o S.1.n.c λe B=>Set.mem_image_of_mem _ B).m b6).ii (μ:=V0);have bw:I0 (λe=>-(A (y e)*(Oq r w e).2)) V0 (s+H) 1:=((b1.o S.2.c λe B=>Set.mem_image_of_mem _ B).m b3).n.ii (μ:=V0)
  rw[<-hL,show ∫ d in (1/√2)..(y (s+H)),A d=∫ e in (s+H)..1,-(A (y e)*(Oq r w e).2) by rw[B4];linarith,
    <-B0 bo bw]
  refine Au λe B=>?_
  rw[G7 ap] at B;have W:s< e:=(by linarith[B.1,aa]);have P:e∈P0 j:=⟨by linarith[C.1,W],B.2⟩;have bx:=as (-1) e (-x e) ⟨W,B.2⟩ ⟨by linarith[a0 K P W,b0],by linarith[(Md r G R P).2.1.1,ac,ax,a4]⟩ (H5 ⟨rfl,rfl⟩);have c4:=as 1 e (y e) ⟨W,B.2⟩ ⟨by linarith[(Md r G R P).2.2.1.1,a2,b0,a4],by linarith[a1 K P W,ax]⟩ (H6 ⟨rfl,rfl⟩);dsimp only[A,N];rw[bx.1,c4.1,Et (Sp W).l,Et (Sp W).l];unfold Od Oa Nu;ring
 have b2:J (λp:Z × Z=>Od k j F p.1 p.2 (x p.2) (y p.2) (Oq r w p.2).1 (Oq r w p.2).2) (P0 j ×ˢ P0 j):=by
  have b4:=(I6 r bv ad ag {d | 3/5<=|d|} (λ_ h=>h)).1
  have hm:=b4.o (Dq.p (S.1.n.o E5).c) λp (Q:p∈P0 j ×ˢ P0 j) =>
   ⟨⟨Lx G Q.1,Lx G Q.2⟩,by show 3/5<=|-x p.2|;have hb:=(Md r G R Q.2).2.1.1;rw[H0,G2 (by linarith)];exact hb⟩
  have Q:=b4.o (Dq.p (S.2.o E5).c) λp (Q:p∈P0 j ×ˢ P0 j) =>
   ⟨⟨Lx G Q.1,Lx G Q.2⟩,by show 3/5<=|y p.2|;have hb:=(Md r G R Q.2).2.2.1.1;rw[G2 (by linarith)];exact hb⟩
  have bz:J (λp:Z × Z=>if k=1 then -x p.2 else (1:Z)) (P0 j ×ˢ P0 j):=by split_ifs;exact (S.1.n.o E5).c;exact X
  have c0:J (λp:Z × Z=>if k=1 then y p.2 else (1:Z)) (P0 j ×ˢ P0 j):=by split_ifs;exact (S.2.o E5).c;exact X
  unfold Od;exact (((bz.m hm).m ((Ea.o (Ks r w)).o E5).c).a ((c0.m Q).m ((E5.o (Ks r w)).o E5).c)).n
 have ah:I0 N V0 s 1:=by
  obtain ⟨M,hM⟩:=(Er.prod Er).b b2;refine ((He C.2.l).cm (max M 0)).mf ?_ ?_
  ·rw[show V0.restrict (uIoc s 1)=V0.restrict (O s 1) by rw[Fz C.2.l];exact Bh Ej.y];exact ((b2.o (X.p Dq) λe B=>⟨K,⟨C.1.t B.1.l,B.2.l⟩⟩).v ((Dq.s X).q) λe B=>(Sr (Sp B.1)).z).ae D4
  ·filter_upwards [Dz Ct] with e B;rw[Fz C.2.l] at B;have hb:|Od k j F s e (x e) (y e) (Oq r w e).1 (Oq r w e).2|<=max M 0:=(by have:=hM (s,e) ⟨K,⟨C.1.t B.1.l,B.2⟩⟩;rw[Q3] at this;exact this.t (Fn _ _));dsimp only[N];simp only[Q3];rw[Gt,Eo (D9 _),Eo (G3 (Ev M 0) (by positivity)),mul_one_div];exact Bc hb (D9 _)
 let D:ℕ->Z:=λn=>(1-s)/(n+2:Z);have U:∀n,0< D n:=λn=>Gr (Sp C.2) (by positivity);have V:∀n,D n<1-s:=λn=>div_lt_self (Sp C.2) (by exact_mod_cast Db (Ex n));have ab:∀n,s+D n∈P0 j:=λn=>⟨by linarith[C.1,U n],by linarith[V n]⟩;have ai:T0 (λn=>s+D n) Hb (𝓝 s):=by simpa using Cu.a (Cu.div_atTop (B9.atTop_add Cu:T0 (λn:ℕ=>(n:Z)+2) Hb Hb))
 have b7:T0 (λn=>(∫ d in (-x (s+D n))..(-(1/√2)),A d)+(∫ d in (1/√2)..(y (s+D n)),A d)) Hb (𝓝 ((∫ d in (-x s)..(-(1/√2)),A d)+∫ d in (1/√2)..(y s),A d)):=by
  have au:=A7 a3 Ek;rw[G7 (by linarith)] at au;have aq:=A7 ak Ek;rw[G7 ac.l] at aq
  have a6:∀n,-x (s+D n)∈I (-x s) (-(1/√2)):=λn =>
   ⟨by linarith[a0 K (ab n) (by linarith[U n])],
    by have:=a0 (ab n) af (by linarith[V n]);rw[al] at this;linarith[this]⟩
  have bi:∀n,y (s+D n)∈I (1/√2) (y s):=λn =>
   ⟨by have:=a1 (ab n) af (by linarith[V n]);rw[ao] at this;exact this.l,
    (a1 K (ab n) (by linarith[U n])).l⟩
  have c2:T0 (λn=>∫ d in (-x s)..(-x (s+D n)),A d) Hb (𝓝 0):=(by simpa only[x,A,Sb,S1,intervalIntegral.integral_same] using (au (-x s) (Li (by linarith))).td.o (A0 _ ((S.1.n.td s).o ai) (Cd a6)));have c5:T0 (λn=>∫ d in (1/√2)..(y (s+D n)),A d) Hb (𝓝 (∫ d in (1/√2)..(y s),A d)):=(by simpa only[y,A,S1] using (aq (y s) (Ri ac.l)).td.o (A0 _ ((S.2.td s).o ai) (Cd bi)));have br:∀n,∫ d in (-x (s+D n))..(-(1/√2)),A d=(∫ d in (-x s)..(-(1/√2)),A d)-∫ d in (-x s)..(-x (s+D n)),A d:=λn=>by
   linarith[A8 (a:=-x s) (b:=-x (s+D n)) (c:=-(1/√2))
     (a3.ms (by rw[G7 (a6 n).1,G7 (by linarith)];exact Cg (a6 n).2))
     (a3.ms (by rw[G7 (a6 n).2,G7 (by linarith)];exact Cp (a6 n).1))]
  have a7:=((Cu (x:=∫ d in (-x s)..(-(1/√2)),A d)).s c2).a c5;rw[S7] at a7;simpa only[br] using a7
 have bu:T0 (λn=>∫ e in (s+D n)..1,N e) Hb (𝓝 (∫ e in s..1,N e)):=by
  have ar:=A7 ah Ek;rw[G7 C.2.l] at ar;have h0:T0 (λn=>∫ e in s..(s+D n),N e) Hb (𝓝 0):=by simpa [S1] using (ar s (Li C.2.l)).td.o (A0 _ ai (Cd λn=>⟨by linarith[U n],by linarith[V n]⟩))
  have c3:∀n,∫ e in (s+D n)..1,N e=(∫ e in s..1,N e)-∫ e in s..(s+D n),N e:=λn=>by
   linarith[A8 (a:=s) (b:=s+D n) (c:=1)
     (ah.ms (by rw[G7 (by linarith[U n]),G7 C.2.l];exact Cg (by linarith[V n])))
     (ah.ms (by rw[G7 (by linarith[V n]),G7 C.2.l];exact Cp (by linarith[U n])))]
  have a7:=(Cu (x:=∫ e in s..1,N e)).s h0;rw[S7] at a7;simpa only[c3] using a7
 have ba:(∫ d in (-x s)..(-(1/√2)),A d)+∫ d in (1/√2)..(y s),A d=On k s+N7 k j F s:=by rw[show (λn=>(∫ d in (-x (s+D n))..(-(1/√2)),A d)+∫ d in (1/√2)..(y (s+D n)),A d)=λn=>∫ e in (s+D n)..1,N e from funext λn=>b8 (D n) (U n) (V n)] at b7;rw[Co b7 bu];exact Lp k hk r G ad ag av R bq s C
 have bg:∫ d in (-x s)..(y s),A d=(∫ d in (-x s)..(-(1/√2)),A d)+(∫ d in (-(1/√2))..(1/√2),A d)+∫ d in (1/√2)..(y s),A d:=(by rw[A8 a3 aj,A8 (a3.t aj) ak]);have be:∫ d in (-(1/√2))..(1/√2),A d=∫ d in (-(1/√2))..(1/√2),Ni k s (O8 j F s) d:=by refine Au λd a5=>?_;rw[G7 (by linarith)] at a5;have az:1/√2< x0 (1-j):=(by rw[<-Nx];unfold x0;exact Bx Gp (Sr (by positivity)) (D0 (by positivity) (by nlinarith[r,G])));have bp:d^2<=1/2:=(by have:=Dg (G8 d) (Em a5) 2;rwa[sq_abs,Gy,Gw,Ew (by norm_num:(0:Z)<=2)] at this);dsimp only[A,Ni];rw[bc d ⟨by linarith[a5.1,az],by linarith[a5.2,az]⟩,Ew (by linarith)]
 have b9:(∫ d in (-(1/√2))..(1/√2),Ni k s (O8 j F s) d)+N7 k j F s=∫ d in (-(1/√2))..(1/√2),Ni k s 0 d:=by
  unfold N7;split_ifs with c1
  ·have b5:∀h:Z,|h|<=j/8->I0 (λd=>Ni k s h d) V0 (-(1/√2)) (1/√2):=λh hh=>by
    have c6:K0 (λd:Z=>if k=1 then d else (1:Z)):=by split_ifs <;> fun_prop
    refine ((c6.m ((Dc.m Ef).a Dc)).c.v
      ((X.s (Dq.k 2)).s (((X.m Dq).a X).k 2)).q
      λd a5=>(Sr (by dsimp only[Pi.sub_apply,Pi.pow_apply,Pi.add_apply,S8,id_eq];linarith[Ko r (by linarith) (Lx G K).1 (by linarith) hh a5])).z).i (by linarith)
   rw[B3 (b5 _ ((Lv r ad s).1.t av)) (b5 0 (by simp;linarith))];ring
  ·rw[(Ib r F s (λh=>c1 h.2.l)).1,S6]
 have bm:(∫ d in (-(1/√2))..(1/√2),Ni k s 0 d)+On k s=if k=1 then π*s/(2*(1+s^2)*√(1+s^2)) else 0:=by
  have bl:1/√2<=x0 s:=by unfold x0;rw[Dy (Sr (by norm_num)) (Sr (by positivity))];simp only[Sc];exact D5 (by nlinarith[(Lx G K).1,C.2])
  rw[Ka k (by linarith[(Lx G K).1]) (by positivity) bl];unfold On;split_ifs
  ·have am:0<1+s^2:=by positivity
   rw[show 1/√2*√(1+s^2)=√((1+s^2)/2) by rw[Eh am.l];ring,
     show 1-(1/√2)^2*(1+s^2)=(1-s^2)/2 by rw[Gy,Gw,Ew (by norm_num:(0:Z)<=2)];ring]
   field_simp[am.z,(Sr am).z];ring
  ·ring
 linarith
lemma Hq:∫ a in (-(1/√2))..(1/√2),√(1-2*a^2)=(π/2)/√2:=by
 have e:(0:Z)<√2:=Sr (by norm_num);have b:√2^2=2:=Ew (by norm_num);have i:-(1/√2:Z)<1/√2:=(by linarith[show (0:Z)<1/√2 by positivity]);let F:Z->Z:=λa=>(a/2)*√(1-2*a^2)+(1/(2*√2))*arcsin (√2*a);have v:J F (I (-(1/√2)) (1/√2)):=(by unfold F;fun_prop);have B:J (λa:Z=>√(1-2*a^2)) (O (-(1/√2)) (1/√2)):=(by fun_prop);have x:∀a∈O (-(1/√2)) (1/√2),Y F (√(1-2*a^2)) a:=by
  intro a y;have f:0<1-2*a^2:=(by have g:|a|<1/√2:=H4.r y;have w:a^2<(1/√2)^2:=(by rw[<-sq_abs];exact sq_lt_sq' (by linarith[G8 a,g]) g);rw[Gy,Gw,b] at w;linarith);have s:0<√(1-2*a^2):=Sr f;have j:√(1-2*a^2)^2=1-2*a^2:=Ew f.l;have c:(√2*a)^2=2*a^2:=(by rw[mul_pow,b]);have p:√2*a≠1:=λh=>by have:=congrArg (·^2) h;rw[c] at this;linarith
  have m:√2*a≠-1:=λh=>by have:=congrArg (·^2) h;rw[c] at this;linarith
  have k:Y (λt:Z=>1-2*t^2) (-4*a) a:=by
   refine ((((El a).pw 2).cm 2).cs 1).d ?_
   simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];ring
  have A:=((El a).dc 2).fm (k.q f.z);have u:=((By m p).o a ((El a).cm √2)).cm (1/(2*√2));refine (A.fa u).d ?_
  simp only[id_eq,c];field_simp[s.z,e.z];rw[j];ring
 have n:=(Hg i v B x λ_ _=>D9 _).2;rw[Av i.l,Ad,n];dsimp only[F];have C:1-2*(1/√2)^2=0:=(by rw[Gy,Gw,b];norm_num);have H:1-2*(-(1/√2))^2=0:=(by rw[neg_sq,Gy,Gw,b];norm_num);have G:√2*(1/√2)=1:=(by field_simp[e.z]);have D:√2*(-(1/√2))=-1:=(by field_simp[e.z]);rw[C,H,G,D,Eb,Real.arcsin_one,Real.arcsin_neg,Real.arcsin_one];ring
lemma I8 {A C:Z} (D:0< A) (Q:A<=1/12) (ak:0<=C) (ar:10*C/A^3<=1/100) (bo:C<=A/8) {w:Nz A} (hw:w∈Op A) {aa a9 F:Z->Z} (br:∀e∈I (-Os D w (Oz A)) (-(1/√2)),aa e∈P0 A/\-Os D w (aa e)=e) (bn:∀e∈I (1/√2) (Ot D w (Oz A)),a9 e∈P0 A/\Ot D w (a9 e)=e) (b4:∀e∈I (-x0 (1-A)) (x0 (1-A)),F e=√(1-e^2)) (bv:∀e∈I (-Os D w (Oz A)) (-(1/√2)),F e=Og (-1) e (aa e) (O8 A C (aa e))) (c1:∀e∈I (1/√2) (Ot D w (Oz A)),F e=Og 1 e (a9 e) (O8 A C (a9 e))) (bk:J F (I (-Os D w (Oz A)) (Ot D w (Oz A)))) (b6:∀s∈Ico (Oz A) 1,∀e∈O (-Os D w s) (Ot D w s),0< F e^2-(s*e+O8 A C s)^2) {s:Z} (M:s∈Ico (Oz A) 1):let T:Set (Z × Z):={p | p.1∈O s 1/\p.2∈O (-Os D w p.1) (Ot D w p.1)}
  let G:Z × Z->Z:=λp=>(p.2+Np A C p.1)*(p.1*p.2+O8 A C p.1)/√(F p.2^2-(p.1*p.2+O8 A C p.1)^2)
  ∃R ≥ 0,∀e∈O (-Os D w s) (Ot D w s),e≠-(1/√2)->e≠1/√2->(∫⁻ j in O s 1,ENNReal.ofReal ‖T.indicator G (j,e)‖<=ENNReal.ofReal (R+2)) /\
   (∫ j in O s 1,T.indicator G (j,e)=√(F e^2-(s*e+O8 A C s)^2) -
     (O (-(1/√2)) (1/√2)).indicator (λt=>√(1-2*t^2)) e):=by
 intro T G;set x:=Os D w;set y:=Ot D w;have V:s∈P0 A:=Cq M;have aw:A<=1:=Q.t (by norm_num);have ai:(0:Z)<1/√2:=(by positivity);have ay:x 1=1/√2:=(by simp[x,Os]);have b0:y 1=1/√2:=(by simp[y,Ot]);have ac:1/√2< x0 (1-A):=(by rw[<-Nx];unfold x0;exact Bx Gp (Sr (by positivity)) (D0 (by positivity) (by nlinarith[D,Q])));have c9:=Kc D w;obtain ⟨_,a2,a3⟩:=Kd D Q hw;have ao:(1:Z)∈P0 A:=Ri (by unfold Oz;linarith);have b8:x s<=x (Oz A):=a2.an (Li (by unfold Oz;linarith)) V M.1;have b7:y s<=y (Oz A):=a3.an (Li (by unfold Oz;linarith)) V M.1
 have ae:∀j∈O s 1,1/√2< x j/\1/√2< y j:=λj B =>
  ⟨by rw[<-ay];exact a2 ⟨M.1.t B.1.l,B.2.l⟩ ao B.2,
   by rw[<-b0];exact a3 ⟨M.1.t B.1.l,B.2.l⟩ ao B.2⟩
 have b5:∀p∈T,0< F p.2^2-(p.1*p.2+O8 A C p.1)^2:=λp H=>b6 p.1 ⟨M.1.t H.1.1.l,H.1.2⟩ p.2 H.2;have bj:J G T:=by
  unfold G
  refine (((Df.a ((Ji A C).o Ea).c).m
    ((D7.m Df).a ((K5 A C).o Ea).c)).v
    (((bk.o Df λp H=>by
        have al:p.1∈P0 A:=⟨M.1.t H.1.1.l,H.1.2.l⟩
        exact ⟨by linarith[H.2.1,a2 V al H.1.1,b8],
               by linarith[H.2.2,a3 V al H.1.1,b7]⟩).k 2).s
      (((D7.m Df).a ((K5 A C).o Ea).c).k 2)).q
    λp H=>(Sr (b5 p H)).z)
 let S:Measure Z:=V0.restrict (O s 1);let W:Z->Z->Z:=λj e=>T.indicator G (j,e);have bf:J G (I (Oz A) (1-A) ×ˢ I (-(1/√2)) (1/√2)):=by
  refine ContinuousOn.g (f:=λp:Z × Z=>(p.2+Np A C p.1)*(p.1*p.2+O8 A C p.1)/√(1-p.2^2-(p.1*p.2+O8 A C p.1)^2)) ?_ ?_
  ·refine ((Df.a ((Ji A C).o Ea).c).m ((D7.m Df).a ((K5 A C).o Ea).c)).v
    (((X.s (Df.k 2)).s (((D7.m Df).a ((K5 A C).o Ea).c).k 2)).q)
    λp H=>(Sr (by
      have al:p.1∈P0 A:=⟨H.1.1,by linarith[H.1.2,D]⟩
      linarith[Ko D (by linarith) (Lx Q al).1 (by linarith[H.1.2])
        ((Lv D ak p.1).1.t bo) H.2])).z
  ·intro p H;have aj:p.2^2<=1/2:=by
    have:=Dg (G8 p.2) (Em H.2) 2;rwa[sq_abs,Gy,Gw,Ew (by norm_num:(0:Z)<=2)] at this
   dsimp only[G];rw[b4 p.2 ⟨by linarith[H.2.1,ac],by linarith[H.2.2,ac]⟩,Ew (by linarith)]
 obtain ⟨M0,c3⟩:=(Er.prod Er).b bf;set R:=max M0 0;have af:0<=R:=Ev _ _;have ap:∀j e:Z,0< F e^2-(j*e+O8 A C j)^2->Y (λt=>-√(F e^2-(t*e+O8 A C t)^2)) (G (j,e)) j:=by
  intro j e ba;have bm:Y (λt=>t*e+O8 A C t) (e+Np A C j) j:=(by simpa using ((El j).mc e).fa (K4 D C j));have bs:Y (λt=>F e^2-(t*e+O8 A C t)^2) (-(2*(j*e+O8 A C j)*(e+Np A C j))) j:=by
   refine ((bm.pw 2).cs (F e^2)).d ?_
   simp only[Nat.cast_ofNat,Nat.reduceSub,S5]
  have bp:0<√(F e^2-(j*e+O8 A C j)^2):=Sr ba;refine (bs.q ba.z).n.d ?_
  dsimp only[G];field_simp[bp.z]
 have am:(3/5:Z)<=1/√2:=(by rw[Ff (Sr (by norm_num))];have:(3/5*√2)^2<=1^2:=(by rw[mul_pow,Ew (by norm_num)];norm_num);nlinarith[D9 2]);have b2:∀ (e K:Z),e∈O (-x s) (y s)->K∈O s 1->F e^2=(K*e+O8 A C K)^2->(∀j∈O s 1,(j,e)∈T ↔ j∈O s K)->(∀j∈O s K,0<=G (j,e))->|e|<=1->(∫⁻ j,ENNReal.ofReal ‖W j e‖ ∂ S<=ENNReal.ofReal (R+2))/\(∫ j,W j e ∂ S=√(F e^2-(s*e+O8 A C s)^2)):=λe K _ a0 a4 ad au bu=>by
  have bt:K∈P0 A:=⟨M.1.t a0.1.l,a0.2.l⟩;have c6:J (λt=>-√(F e^2-(t*e+O8 A C t)^2)) (I s K):=((X.s (((Dq.m X).a (K5 A C).c).k 2)).q).n;have c5:J (λt=>G (t,e)) (O s K):=bj.o (Dq.p X) λt ht=>(ad t ⟨ht.1,ht.2.t a0.2⟩).r ht;have ah:=Hg a0.1 c6 c5 (λt ht=>ap t e (b5 (t,e) ((ad t ⟨ht.1,ht.2.t a0.2⟩).r ht))) au;rw[a4,Sf,Eb,Gl,Gn,Gs,<-a4] at ah;have a8:∀j∈O s 1,W j e=(O s K).indicator (λt=>G (t,e)) j:=λj B=>by
   dsimp only[W];by_cases hm:j∈O s K
   ·rw[S9 ((ad j B).r hm),S9 hm]
   ·rw[S0 (mt (ad j B).p hm),S0 hm]
  have bh:∫⁻ j,ENNReal.ofReal ‖W j e‖ ∂ S=ENNReal.ofReal (√(F e^2-(s*e+O8 A C s)^2)):=by
   have bq:∀j∈O s 1,ENNReal.ofReal ‖W j e‖=(O s K).indicator (λt=>ENNReal.ofReal (G (t,e))) j:=λj B=>by
    rw[a8 j B];by_cases hm:j∈O s K
    ·simp only[S9 hm,Q3,abs_of_nonneg (au j hm)]
    ·simp[S0 hm]
   rw[MeasureTheory.setLIntegral_congr_fun D4 bq,Ai D4,Set.inter_eq_left.r (Cf a0.2.l),<-A6 ah.1 ((Dz D4).u au),ah.2]
  have bl:√(F e^2-(s*e+O8 A C s)^2)<=2:=by have c2:|K*e|<=1:=(by rw[Gq,G2 (by linarith[(Lx Q bt).1])];nlinarith only[a0.2,bu,G8 e]);have c4:|K*e+O8 A C K|<=2:=(by linarith[c2,(Km D aw ak ar K).1,Gb (K*e) (O8 A C K)]);have b1:F e^2-(s*e+O8 A C s)^2<=4:=(by rw[a4];have:(K*e+O8 A C K)^2<=4:=(by rw[<-sq_abs];nlinarith only[G8 (K*e+O8 A C K),c4]);nlinarith only[this,Gj (s*e+O8 A C s)]);exact (D5 b1).t (by norm_num)
  exact ⟨by rw[bh];exact Bp (by linarith),
    by rw[Ak D4 a8,Am D4,
      Cx.r (Cf a0.2.l),ah.2]⟩
 refine ⟨R,af,λe a1 bw c0=>?_⟩
 by_cases h1:e< -(1/√2)
 ·have bc:e∈I (-x (Oz A)) (-(1/√2)):=⟨by linarith[a1.1,b8],h1.l⟩;have N:=br e bc
  have a7:=b2 e (aa e) a1
   ⟨by by_contra a6;linarith[N.2,a1.1,a2.an N.1 V (F4 a6)],
    E6 N.1.2 λaz=>by have:=N.2;rw[az,ay] at this;linarith[this,h1]⟩
   (by rw[bv e bc];unfold Og;ring)
   (λj B=>⟨λH=>⟨B.1,by by_contra hge;linarith[N.2,H.2.1,a2.an N.1 ⟨M.1.t B.1.l,B.2.l⟩ (F4 hge)]⟩,
     λav=>⟨B,by linarith[N.2,a2 ⟨M.1.t B.1.l,B.2.l⟩ N.1 av.2],by linarith[h1,(ae j B).2,ai]⟩⟩)
   (λj B=>by
     have ab:=Km D aw ak ar j
     exact Ge (mul_nonneg_of_nonpos_of_nonpos (by linarith[h1,am,(Ep ab.2.1).2])
       (by nlinarith only[h1,am,(Lx Q ⟨M.1.t B.1.l,B.2.l.t N.1.2⟩).1,(Ep ab.1).2])) (D9 _))
   (by rw[G9 (by linarith)];linarith[a1.1,(Md D Q hw V).2.1.2])
  exact ⟨a7.1,by rw[a7.2,S0 (λh=>by linarith[h.1,h1]),S7]⟩
 ·by_cases h2:1/√2< e
  ·have b9:e∈I (1/√2) (y (Oz A)):=⟨h2.l,by linarith[a1.2,b7]⟩;have N:=bn e b9
   have a7:=b2 e (a9 e) a1
    ⟨by by_contra a6;linarith[N.2,a1.2,a3.an N.1 V (F4 a6)],
     E6 N.1.2 λaz=>by have:=N.2;rw[az,b0] at this;linarith[this,h2]⟩
    (by rw[c1 e b9];unfold Og;ring)
    (λj B=>⟨λH=>⟨B.1,by by_contra hge;linarith[N.2,H.2.2,a3.an N.1 ⟨M.1.t B.1.l,B.2.l⟩ (F4 hge)]⟩,
      λav=>⟨B,by linarith[h2,(ae j B).1,ai],by linarith[N.2,a3 ⟨M.1.t B.1.l,B.2.l⟩ N.1 av.2]⟩⟩)
    (λj B=>by
      have ab:=Km D aw ak ar j
      exact Ge (G3 (by linarith[h2,am,(Ep ab.2.1).1])
        (by nlinarith only[h2,am,(Lx Q ⟨M.1.t B.1.l,B.2.l.t N.1.2⟩).1,(Ep ab.1).1])) (D9 _))
    (by rw[G2 (by linarith)];linarith[a1.2,(Md D Q hw V).2.2.1.2])
   exact ⟨a7.1,by rw[a7.2,S0 (λh=>by linarith[h.2,h2]),S7]⟩
  ·have U:e∈O (-(1/√2)) (1/√2):=⟨E6 (F4 h1) (Ne.y bw),E6 (F4 h2) c0⟩;have aj:e^2<1/2:=by
    have bb:=H4.r U;have b1:e^2<(1/√2)^2:=(by rw[<-sq_abs];exact sq_lt_sq' (by linarith[G8 e,bb]) bb);rwa[Gy,Gw,Ew (by norm_num:(0:Z)<=2)] at b1
   have a4:F e^2=1-e^2:=(by rw[b4 e ⟨by linarith[U.1,ac],by linarith[U.2,ac]⟩,Ew (by linarith)]);have aq:∀j∈I s 1,0< F e^2-(j*e+O8 A C j)^2:=λj B=>by
    rcases B.2.eq_or_lt with rfl | hσlt
    ·rw[a4,(Ib D C 1 (λh=>by linarith[h.2])).1];linarith
    ·have ax:j∈P0 A:=⟨M.1.t B.1,hσlt.l⟩
     exact b6 j ⟨ax.1,hσlt⟩ e ⟨by linarith[U.1,(by rw[<-ay];exact a2 ax ao hσlt:1/√2< x j)],
       by linarith[U.2,(by rw[<-b0];exact a3 ax ao hσlt:1/√2< y j)]⟩
   have ag:J (λj=>G (j,e)) (I s 1):=by unfold G;exact (((X (c:=e)).a (Ji A C).c).m ((Dq.m (X (c:=e))).a (K5 A C).c)).v (((X (c:=F e^2)).s (((Dq.m (X (c:=e))).a (K5 A C).c).k 2)).q) λj B=>(Sr (aq j B)).z
   have a8:∀j∈O s 1,W j e=G (j,e):=λj B=>S9 (s:=T) ⟨B,by linarith[U.1,(ae j B).1],by linarith[U.2,(ae j B).2]⟩ G;have bg:∫ j,W j e ∂ S=√(F e^2-(s*e+O8 A C s)^2)-√(1-2*e^2):=by
    rw[Ak D4 a8,<-Ad,
      <-Av M.2.l,
      A9 (λj B=>ap j e (aq j (by rwa[G7 M.2.l] at B))) (ag.i M.2.l),
      (Ib D C 1 (λh=>by linarith[h.2])).1,a4,show 1-e^2-(1*e+0)^2=1-2*e^2 by ring];ring
   have bi:∫⁻ j,ENNReal.ofReal ‖W j e‖ ∂ S<=ENNReal.ofReal (R+2):=by
    set P:=max s (1-A);have as:P<1:=H8 M.2 (by linarith);have a5:s<=P:=Fn _ _;have b3:∀j∈O P 1,0<=G (j,e):=λj B=>by have hz:=Ib D C j (λh=>by linarith[h.2,E7 (Ev s (1-A)) B.1]);dsimp only[G];rw[hz.1,hz.2.1,S6,S6];exact Ge (by nlinarith only[(Lx Q ⟨M.1.t (a5.t B.1.l),B.2.l⟩).1,Gj e]) (D9 _)
    have bx:∀j∈O s 1,ENNReal.ofReal ‖W j e‖<=ENNReal.ofReal R+(O P 1).indicator (λt=>ENNReal.ofReal (G (t,e))) j:=λj B=>by
     rw[a8 j B];by_cases a6:j<=1-A
     ·exact (Bp ((c3 (j,e) ⟨⟨M.1.t B.1.l,a6⟩,⟨U.1.l,U.2.l⟩⟩).t (Fn _ _))).t le_self_add
     ·have bd:j∈O P 1:=⟨H8 B.1 (Fa a6),B.2⟩;rw[S9 bd,Q3,Eo (b3 j bd)];exact le_add_self
    have c7:∫⁻ j in O P 1,ENNReal.ofReal (G (j,e))<=ENNReal.ofReal 1:=by
     rw[<-A6 ((ag.u (Cp a5)).integrableOn_Icc.ms o)
         ((Dz D4).u b3),
       <-Ad,<-Av as.l,
       A9 (λj B=>by rw[G7 as.l] at B;exact ap j e (aq j ⟨a5.t B.1,B.2⟩))
         ((ag.u (Cp a5)).i as.l)]
     refine Bp ?_
     have bz:√(F e^2-(P*e+O8 A C P)^2)<=1:=(by rw[a4];exact (D5 (by nlinarith only[Gj e,Gj (P*e+O8 A C P)])).te Es);linarith[bz,D9 (F e^2-(1*e+O8 A C 1)^2)]
    have be:Measurable (λj=>(O P 1).indicator (λt=>ENNReal.ofReal (G (t,e))) j):=by
     rw[show (λj=>(O P 1).indicator (λt=>ENNReal.ofReal (G (t,e))) j)=λj=>ENNReal.ofReal ((O P 1).indicator (λt=>G (t,e)) j) by ext t;by_cases h:t∈O P 1 <;> simp[h]]
     exact Bn.o (Hf Gi (ag.u (o.t (Cp a5))))
    have c8:S univ<=ENNReal.ofReal 1:=by simp only[S,Measure.restrict_apply_univ,Real.volume_Ioo];exact Bp (by linarith[(Lx Q V).1])
    calc ∫⁻ j,ENNReal.ofReal ‖W j e‖ ∂ S
        <= ∫⁻ j,(ENNReal.ofReal R+(O P 1).indicator (λt=>ENNReal.ofReal (G (t,e))) j) ∂ S:=D6 (Bm D4 bx)
      _=ENNReal.ofReal R*S univ+∫⁻ j in O P 1,ENNReal.ofReal (G (j,e)):=by rw[lintegral_add_right _ be,Dv,Ai D4,Set.inter_eq_left.r (Ck a5)]
      _<=ENNReal.ofReal R*ENNReal.ofReal 1+ENNReal.ofReal 1:=by gcongr
      _<=ENNReal.ofReal (R+2):=by rw[<-ENNReal.ofReal_mul af,Go,<-ENNReal.ofReal_add af Fh];exact Bp (by norm_num)
   exact ⟨bi,by rw[bg,S9 U]⟩
lemma Kh {i j:Z} (A:0< i) (U:i<=1/12) (ai:0<=j) (a7:10*j/i^3<=1/100) (a9:j<=i/8) {w:Nz i} (hw:w∈Op i) (ay:∀s:P0 i,(w s).1=Ov A j w s.1/\(w s).2=Ow A j w s.1) {a0 V C:Z->Z} (aa:∀e∈I (-Os A w (Oz i)) (-(1/√2)),a0 e∈P0 i/\-Os A w (a0 e)=e) (am:∀s∈P0 i,a0 (-Os A w s)=s) (a8:∀e∈I (1/√2) (Ot A w (Oz i)),V e∈P0 i/\Ot A w (V e)=e) (aq:∀s∈P0 i,V (Ot A w s)=s) (a1:∀e∈I (-x0 (1-i)) (x0 (1-i)),C e=√(1-e^2)) (ac:∀e∈I (-Os A w (Oz i)) (-(1/√2)),C e=Og (-1) e (a0 e) (O8 i j (a0 e))) (af:∀e∈I (1/√2) (Ot A w (Oz i)),C e=Og 1 e (V e) (O8 i j (V e))) (R:J C (I (-Os A w (Oz i)) (Ot A w (Oz i)))) (a2:∀s∈Ico (Oz i) 1,∀e∈O (-Os A w s) (Ot A w s),0< C e^2-(s*e+O8 i j s)^2):∀s∈P0 i,∫ e in (-Os A w s)..(Ot A w s),√(C e^2-(s*e+O8 i j s)^2)=(π/2)/√(1+s^2):=by
 intro s F;set x:=Os A w;set y:=Ot A w;have a3:(0:Z)<1/√2:=(by positivity);have ah:x 1=1/√2:=(by simp[x,Os]);have aj:y 1=1/√2:=(by simp[y,Ot]);have ak:1/√2< x0 (1-i):=by rw[<-Nx];unfold x0;exact Bx Gp (Sr (by positivity)) (D0 (by positivity) (by nlinarith[A,U]))
 by_cases b2:s=1
 ·subst b2;rw[ah,aj,(Ib A j 1 (λh=>by linarith[h.2])).1];have b9:∫ e in (-(1/√2))..(1/√2),√(C e^2-(1*e+0)^2)=∫ e in (-(1/√2))..(1/√2),√(1-2*e^2):=by
   refine Au λe H=>?_
   rw[G7 (by linarith)] at H;have bi:e^2<=1/2:=(by have:=Dg (G8 e) (Em H) 2;rwa[sq_abs,Gy,Gw,Ew (by norm_num:(0:Z)<=2)] at this);rw[a1 e ⟨by linarith[H.1,ak],by linarith[H.2,ak]⟩,Ew (by linarith)];congr 1;ring
  rw[b9,Hq];norm_num
 have K:s∈Ico (Oz i) 1:=⟨F.1,E6 F.2 b2⟩;have au:=Kc A w;obtain ⟨_,Q,S⟩:=Kd A U hw;have a5:(1:Z)∈P0 i:=Ri (by unfold Oz;linarith);have aw:1/√2< x s:=(by rw[<-ah];exact Q F a5 K.2);have ax:1/√2< y s:=(by rw[<-aj];exact S F a5 K.2);have av:x s<=x (Oz i):=Q.an (Li (by unfold Oz;linarith)) F K.1;have as:y s<=y (Oz i):=S.an (Li (by unfold Oz;linarith)) F K.1;let T:Set (Z × Z):={p | p.1∈O s 1/\p.2∈O (-x p.1) (y p.1)};let G:Z × Z->Z:=λp=>(p.2+Np i j p.1)*(p.1*p.2+O8 i j p.1)/√(C p.2^2-(p.1*p.2+O8 i j p.1)^2);have ap:IsOpen T:=(Gi.preimage Ea).inter ((isOpen_lt (au.1.n.o Ea) E5).inter (isOpen_lt E5 (au.2.o Ea)));have b7:∀p∈T,0< C p.2^2-(p.1*p.2+O8 i j p.1)^2:=λp D=>a2 p.1 ⟨K.1.t D.1.1.l,D.1.2⟩ p.2 D.2;have ao:J G T:=by
  unfold G
  refine (((Df.a ((Ji i j).o Ea).c).m
    ((D7.m Df).a ((K5 i j).o Ea).c)).v
    (((R.o Df λp D=>by
        have b0:p.1∈P0 i:=⟨K.1.t D.1.1.l,D.1.2.l⟩
        exact ⟨by linarith[D.2.1,Q F b0 D.1.1,av],by linarith[D.2.2,S F b0 D.1.1,as]⟩).k 2).s
      (((D7.m Df).a ((K5 i j).o Ea).c).k 2)).q
    λp D=>(Sr (b7 p D)).z)
 let M:Measure Z:=V0.restrict (O s 1);let B:Measure Z:=V0.restrict (O (-x s) (y s));let W:Z->Z->Z:=λg e=>T.indicator G (g,e);have b4:AEStronglyMeasurable (Dd W) (M.prod B):=(Hf ap ao).ae;obtain ⟨ab,_hM_nn,al⟩:=I8 A U ai a7 a9 hw aa a8 a1 ac af R a2 K;have ar:∀ᵐ e ∂ B,e∈O (-x s) (y s)/\e≠-(1/√2)/\e≠1/√2:=by have b1:∀c:Z,∀ᵐ e ∂ B,e≠c:=λc=>(by rw[ae_iff];simp only[not_not];exact Fg ((Measure.restrict_apply_le _ _).t (by rw[show {a:Z | a=c}={c} from rfl,Real.volume_singleton])) bot_le);filter_upwards [Dz D4,b1 (-(1/√2)),b1 (1/√2)] with e H h1 h2 using ⟨H,h1,h2⟩
 have bb:Integrable (Dd W) (M.prod B):=by
  refine ⟨b4,?_⟩;rw[hasFiniteIntegral_iff_norm];have b3:Measurable (λp:Z × Z=>ENNReal.ofReal ‖Dd W p‖):=Bn.o (continuous_norm.measurable.o (Hf ap ao));rw[Aq _ b3.aemeasurable];have b5:∫⁻ e,(∫⁻ g,ENNReal.ofReal ‖W g e‖ ∂ M) ∂ B<=ENNReal.ofReal (ab+2)*B univ:=by
   calc ∫⁻ e,(∫⁻ g,ENNReal.ofReal ‖W g e‖ ∂ M) ∂ B
       <= ∫⁻ _,ENNReal.ofReal (ab+2) ∂ B:= D6 (ar.u λe h=>(al e h.1 h.2.1 h.2.2).1)
     _=ENNReal.ofReal (ab+2)*B univ:=Dv _
  refine E7 b5 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_);simp[B,Real.volume_Ioo]
 have bd:=Ah bb;have bn:∫ g,(∫ e,W g e ∂ B) ∂ M=(π/2)/√(1+s^2)-(π/2)/√2:=by
  have ba:∀g∈O s 1,∫ e,W g e ∂ B=π*g/(2*(1+g^2)*√(1+g^2)):=λg N=>by
   have a6:g∈Ico (Oz i) 1:=⟨K.1.t N.1.l,N.2⟩;have a4:g∈P0 i:=Cq a6;have bk:-x s< -x g:=(by linarith[Q F a4 N.1]);have bh:y g< y s:=S F a4 N.1;have ad:=Mg 1 (H5 rfl) A U ai a7 a9 hw ay aa am a8 aq a1 ac af R a2 g a6;have ag:=Mg 2 (H6 rfl) A U ai a7 a9 hw ay aa am a8 aq a1 ac af R a2 g a6;simp only[if_true,show (2:ℕ)≠1 by norm_num,if_false,Sc] at ad ag;have bm:∀e∈O (-x s) (y s),W g e=(O (-x g) (y g)).indicator (λe=>G (g,e)) e:=λe _=>by
    dsimp only[W]
    by_cases hm:e∈O (-x g) (y g)
    ·have hT:(g,e)∈T:=⟨N,hm⟩;rw[S9 hT,S9 hm]
    ·have hT:(g,e) ∉ T:=λh=>hm h.2;rw[S0 hT,S0 hm]
   have bc:-x g<=y g:=(by have bg:1/√2< x g:=(by rw[<-ah];exact Q a4 a5 N.2);have bl:1/√2< y g:=(by rw[<-aj];exact S a4 a5 N.2);linarith);rw[Ak D4 bm,Am D4,Cx.r (Ed bk.l bh.l),<-Ad,<-Av bc];have b6:(λe=>G (g,e))=λe=>(e*(g*e+O8 i j g)/√(C e^2-(g*e+O8 i j g)^2))+Np i j g*((g*e+O8 i j g)/√(C e^2-(g*e+O8 i j g)^2)):=(by ext e;dsimp only[G];ring);rw[b6,B0 ad.1 (ag.1.cm _),Al,ad.2,ag.2,Sd,S6]
  rw[Ak D4 ba,<-Ad,<-Av K.2.l]
  have bf:=A9 (f:=λg:Z=>-(π/2)/√(1+g^2)) (f':=λg:Z=>π*g/(2*(1+g^2)*√(1+g^2))) (a:=s) (b:=1)
   (λg _=>by
     have P:0<1+g^2:=(by positivity);have az:0<√(1+g^2):=Sr P;have be:Y (λt:Z=>1+t^2) (2*g) g:=by
       refine (((El g).pw 2).ca 1).d ?_
       simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];ring
     refine ((Da g (-(π/2))).v (be.q P.z) az.z).d ?_
     field_simp[az.z,P.z];rw[Ew P.l];ring)
   (((Dc.m Ef).v
     ((Dc.m (Dc.a (Ef.k 2))).m
       ((Dc.a (Ef.k 2)).q)) λg=>by
         have P:0<1+g^2:=by positivity
         exact Fk (Fk Fy P.z) (Sr P).z).ii s 1)
  rw[bf];norm_num;ring
 have bj:∫ e,(∫ g,W g e ∂ M) ∂ B=(∫ e in (-x s)..(y s),√(C e^2-(s*e+O8 i j s)^2))-(π/2)/√2:=by
  have b8:(λe=>∫ g,W g e ∂ M) =ᵐ[B] λe=>√(C e^2-(s*e+O8 i j s)^2)-(O (-(1/√2)) (1/√2)).indicator (λt=>√(1-2*t^2)) e:=ar.u λe h=>(al e h.1 h.2.1 h.2.2).2;have bp:Integrable (λe=>√(C e^2-(s*e+O8 i j s)^2)) B:=by have hc:J (λe=>√(C e^2-(s*e+O8 i j s)^2)) (I (-x s) (y s)):=(((R.u λe H=>⟨by linarith[H.1,av],by linarith[H.2,as]⟩).k 2).s (((X.m Dq).a X).k 2)).q;exact hc.integrableOn_Icc.ms o
  have bo:Integrable ((O (-(1/√2)) (1/√2)).indicator (λt=>√(1-2*t^2))) B:=by rw[MeasureTheory.integrable_indicator_iff D4];have hc:J (λt:Z=>√(1-2*t^2)) (I (-(1/√2)) (1/√2)):=(by fun_prop);exact (hc.integrableOn_Icc.ms o).mono_measure (Measure.restrict_mono (Set.subset_univ _) Ha)
  rw[MeasureTheory.integral_congr_ae b8,MeasureTheory.integral_sub bp bo];have h1:∫ e,√(C e^2-(s*e+O8 i j s)^2) ∂ B=∫ e in (-x s)..(y s),√(C e^2-(s*e+O8 i j s)^2):=(by rw[Av (by linarith),Ad]);have h2:∫ e,(O (-(1/√2)) (1/√2)).indicator (λt=>√(1-2*t^2)) e ∂ B=(π/2)/√2:=(by rw[Am D4,Cx.r (Ed (by linarith) ax.l),<-Ad,<-Av (by linarith),Hq]);rw[h1,h2]
 linarith
lemma Ip {b d:Z} (e:0< b) (l:b<=1/12) (x:0<=d) (p:10*d/b^3<=1/100) (D:d<=b/8) {w:Nz b} (y:w∈Op b):J (N8 e d w) (P0 b)/\J (N9 e d w) (P0 b):=by
 have G:b<=1:=l.t (by norm_num);have u:=Kc e w;have P:K0 (λs=>(Oq e w s).1):=Ea.o (Ks e w);have Q:K0 (λs=>(Oq e w s).2):=E5.o (Ks e w);have a0:=(Kf e l x p D y).1;have H:=(Kf e l x p D y).2.1;have V:=(Kv 1 e l x p D y).1;have W:=(Kv 2 e l x p D y).1;have U:∀ (h:Z) (f r A K C M:Z->Z),J f (P0 b)->J r (P0 b)->J A (P0 b)->J K (P0 b)->J C (P0 b)->J M (P0 b)->(∀s∈P0 b,0< O9 s s (h*f s) (O8 b d s) (O8 b d s) (Np b d s))->(∀s∈P0 b,π*(f s+A s)*(s*f s+h*O8 b d s)≠0)->J (λs=>Mf h s (f s) (r s) (A s) (K s) (O8 b d s) (Np b d s) (Nq b d s) (C s) (M s)) (P0 b):=by intro h f r A K C M n F a1 a5 a2 a3 a7 a4;have B:J (O8 b d) (P0 b):=(K5 b d).c;have N:J (Np b d) (P0 b):=(Ji b d).c;have aa:J (Nq b d) (P0 b):=(Jj b d).c;have hL:J (λs=>s*f s+h*O8 b d s) (P0 b):=(Dq.m n).a (X.m B);have a6:J (λs=>f s+s*r s+h*Np b d s) (P0 b):=(n.a (Dq.m F)).a (X.m N);have T:J (λs=>O9 s s (h*f s) (O8 b d s) (O8 b d s) (Np b d s)) (P0 b):=(by unfold O9;exact (((X.m n).a N).m ((((Dq.a Dq).m (X.m n)).a B).a B)));let Q'fn:Z->Z:=λs=>(h*r s+Nq b d s)*((s+s)*(h*f s)+O8 b d s+O8 b d s)+(h*f s+Np b d s)*(2*(h*f s)+(s+s)*(h*r s)+2*Np b d s);have a9:J Q'fn (P0 b):=(((X.m F).a aa).m ((((Dq.a Dq).m (X.m n)).a B).a B)).a (((X.m n).a N).m (((X.m (X.m n)).a ((Dq.a Dq).m (X.m F))).a (X.m N)));have hD:J (λs=>π*(f s+A s)*(s*f s+h*O8 b d s)) (P0 b):=(X.m (n.a a1)).m hL;have a8:J (λs=>π*(r s+K s)*(s*f s+h*O8 b d s)+π*(f s+A s)*(f s+s*r s+h*Np b d s)) (P0 b):=((X.m (F.a a5)).m hL).a ((X.m (n.a a1)).m a6);have ab:J (λs=>M s*√(O9 s s (h*f s) (O8 b d s) (O8 b d s) (Np b d s))+C s*(Q'fn s/(2*√(O9 s s (h*f s) (O8 b d s) (O8 b d s) (Np b d s))))) (P0 b):=(a3.m T.q).a (a2.m (a9.v (X.m T.q) λs j=>Fk Fy (Sr (a7 s j)).z));have hN:J (λs=>C s*√(O9 s s (h*f s) (O8 b d s) (O8 b d s) (Np b d s))) (P0 b):=a2.m T.q;unfold Mf;exact ((ab.m hD).s (hN.m a8)).v (hD.k 2) λs j=>Fe 2 (a4 s j)
 refine ⟨?_,?_⟩
 ·exact U (-1) _ _ _ _ _ _ u.1.c P.c u.2.c Q.c
   (a0.s (u.2.c.m H)) (V.s ((Q.c.m H).a (u.2.c.m W)))
   (λs j=>by
     have g:=Md e l y j;have i:=Km e G x p s;rw[show (-1:Z)*Os e w s=-Os e w s by ring]
     linarith[K6 (ξ:=-Os e w s) g.1 g.1
       (by rw[H0,G2 (by linarith[g.2.1.1])];exact g.2.1.1) i.1 i.1 i.2.1])
   (λs j=>by
     have g:=Md e l y j;have i:=Km e G x p s;have R:0< Os e w s+Ot e w s:=(by linarith[g.2.1.1,g.2.2.1.1]);have S:0< s*Os e w s+(-1)*O8 b d s:=by nlinarith[g.1.1,g.2.1.1,(Ep i.1).2]
     exact Fk (Fk L.z R.z) S.z)
 ·exact U 1 _ _ _ _ _ _ u.2.c Q.c u.1.c P.c
   (a0.a (u.1.c.m H)) (V.a ((P.c.m H).a (u.1.c.m W)))
   (λs j=>by
     have g:=Md e l y j;have i:=Km e G x p s
     rw[Sc];linarith[K6 (ξ:=Ot e w s) g.1 g.1
       (by rw[G2 (by linarith[g.2.2.1.1])];exact g.2.2.1.1) i.1 i.1 i.2.1])
   (λs j=>by
     have g:=Md e l y j;have i:=Km e G x p s;have R:0< Ot e w s+Os e w s:=(by linarith[g.2.1.1,g.2.2.1.1]);have S:0< s*Ot e w s+1*O8 b d s:=by nlinarith[g.1.1,g.2.2.1.1,(Ep i.1).1]
     exact Fk (Fk L.z R.z) S.z)
lemma J7 {i H G sgn:Z} (j:0< i) (P:i<=1/12) (_hε₂:0< H) (b6:10*H/i^3<=1/100) (a9:sgn=1\/sgn=-1) {B:Z->Nz i} {g:Z->Z->Z} {S:Set Z} (c0:IsCompact S) (a7:∀d∈S,1/√2< sgn*d/\sgn*d< x0 (Oz i)) (ag:∀e∈I (0:Z) H,B e∈Op i) (ap:∀e∈I (0:Z) H,dist (B e) (O1 j)<=G*e) (af:∀e∈I (0:Z) H,∀d∈S,g e d∈P0 i/\(if sgn=-1 then -Os j (B e) (g e d) else Ot j (B e) (g e d))=d) (an:∀η>0,∃M>0,M<=H/\∀e∈I (0:Z) M,∀s∈P0 i,|(if sgn=-1 then N8 j e (B e) s else N9 j e (B e) s)-Ox s|< η):∀η>0,∃M>0,M<=H/\∀e∈I (0:Z) M,∀d∈S,|Og sgn d (g e d) (O8 i e (g e d))-√(1-d^2)|< η/\|O2 sgn d (g e d) (if sgn=-1 then (Oq j (B e) (g e d)).1 else (Oq j (B e) (g e d)).2) (Np i e (g e d))-(-d/√(1-d^2))|< η/\|O3 sgn d (g e d) (if sgn=-1 then (Oq j (B e) (g e d)).1 else (Oq j (B e) (g e d)).2) (if sgn=-1 then N8 j e (B e) (g e d) else N9 j e (B e) (g e d)) (Np i e (g e d)) (Nq i e (g e d))-(-1/((1-d^2)*√(1-d^2)))|< η:=by
 have al:i<=1:=P.t (by norm_num);have ac:∀d∈S,0< sgn*d/\sgn*d<1:=λd C=>⟨lt_trans (by positivity) (a7 d C).1,by linarith[(a7 d C).2,(Mu (Lx P (Li (by unfold Oz;linarith)))).2.1]⟩;let u:Z->Z:=λd=>√(1-d^2)/(sgn*d);have ab:∀d∈S,u d∈P0 i/\x0 (u d)=sgn*d:=λd C=>by have bn:sgn^2=1:=(by rcases a9 with rfl | rfl <;> norm_num);have a8:d^2=(sgn*d)^2:=(by nlinarith[bn]);obtain ⟨R,bs⟩:=ac d C;have ao:sgn≠0:=(by rcases a9 with rfl | rfl <;> norm_num);have aq:d≠0:=λh=>(by rw[h,Sd] at R;linarith);have c6:0<1-d^2:=(by nlinarith[a8,R,bs]);have bm:√(1-d^2)^2=1-d^2:=Ew c6.l;have b5:1+u d^2=1/(sgn*d)^2:=(by dsimp only[u];rw[Gy,bm,a8];field_simp[ao,aq];ring);have bu:x0 (u d)=sgn*d:=(by unfold x0;rw[b5,Eh Fh,Es,F5 R.l];field_simp[R.z]);have ba:u d<=1:=(by dsimp only[u];rw[G6 R];have D:=Dg (by positivity) (a7 d C).1.l 2;rw[Gy,Gw,Ew (by norm_num:(0:Z)<=2),<-a8] at D;exact (D5 (by linarith)).te (F5 R.l));have bg:Oz i<=u d:=(by have be:x0 (Oz i)^2*(1+Oz i^2)=1:=(by unfold x0;rw[Gy,Gw,Ew (by positivity)];field_simp[(by positivity:1+Oz i^2≠0)]);have bo:(sgn*d)^2*(1+u d^2)=1:=(by rw[b5];field_simp[ao,aq]);have c7:Oz i^2<=u d^2:=(by nlinarith only[be,bo,show (sgn*d)^2<=x0 (Oz i)^2 by nlinarith only[(a7 d C).2,R],Ei R,show (0:Z)<1+Oz i^2 by positivity]);nlinarith only[c7,show 0<=u d by dsimp only[u];positivity,(Lx P (Li (by unfold Oz;linarith))).1]);exact ⟨⟨bg,ba⟩,bu⟩
 have b9:∀e∈I (0:Z) H,∀d∈S,|g e d-u d|<=8*(max G 0*e):=λe n d C=>by
  have A:=af e n d C;have K:=ab d C;have a6:|x0 (g e d)-sgn*d|<=max G 0*e:=by
   have ax:=Mw j (B e) (O1 j) A.1;have F:4*i*dist (B e) (O1 j)<=max G 0*e:=(by have T:dist (B e) (O1 j)<=max G 0*e:=(ap e n).t (Bb (Fn _ _) n.1);nlinarith only[T,j,P,Fq (x:=B e) (y:=O1 j)]);have aw:∀f:Z->Z,(∀t∈P0 i,f t=w0 t)->1/√2-∫ t in g e d..1,f t=x0 (g e d):=λf hf=>by
    rw[Lm (g e d)];congr 1;refine Au λt ht=>?_
    rw[G7 A.1.2] at ht;exact hf t ⟨A.1.1.t ht.1,ht.2⟩
   have as:Os j (O1 j) (g e d)=x0 (g e d)/\Ot j (O1 j) (g e d)=x0 (g e d):=⟨aw _ λt ht=>by rw[Mc j _ ht];rfl,aw _ λt ht=>by rw[Mc j _ ht];rfl⟩;rcases a9 with rfl | rfl
   ·simp only[show (1:Z)≠-1 by norm_num,if_false,Sc] at A ⊢;have D:=ax.2;rw[A.2,as.2,Fb] at D;exact D.t F
   ·simp only[if_true] at A ⊢;have T:=ax.1;rw[show Os j (B e) (g e d)=(-1)*d by linarith[A.2],as.1,Fb] at T;exact T.t F
  rw[<-K.2] at a6;have b0:∀ {a b:Z},a∈P0 i->b∈P0 i->a< b->1/8*(b-a)<=|x0 a-x0 b|:=λ{a b} ha hb hab=>by obtain ⟨c,U,c5⟩:=Ba x0 w0 hab (λt _=>(Lj t).ct.w) (λt _=>Lj t);have b4:=(Mu (Lx P ⟨ha.1.t U.1.l,U.2.l.t hb.2⟩)).2.2.2;have c1:x0 b-x0 a=w0 c*(b-a):=(G4 (Sp hab).z).p c5.y;rw[Fb,G9 (by nlinarith[Sp hab,b4]:x0 b-x0 a<0)];nlinarith[c1,b4,Sp hab]
  by_cases he:g e d=u d
  ·rw[he,Sf,abs_zero];exact G3 (by norm_num) (G3 (Ev _ _) n.1)
  ·rcases lt_or_gt_of_ne he with b1 | hgt
   ·have:=b0 A.1 K.1 b1;rw[G9 (sub_neg.r b1)];linarith[this,a6]
   ·have:=b0 K.1 A.1 hgt;rw[G2 (Sp hgt)];rw[Fb] at a6;linarith[this,a6]
 obtain ⟨aj,ad,ae,bf⟩:=an 1 Gp;have ar:J Ox (P0 i):=by unfold Ox;exact ((X.m (Dq.k 2)).s X).v (((X.a (Dq.k 2)).k 2).m ((X.a (Dq.k 2)).q)) λ_ _=>by positivity
 obtain ⟨Mw',az⟩:=Er.b ar;set Bw':=max Mw' 0+1;let Q:=((Z × Z) × (Z × Z)) × ((Z × Z) × Z);let a2:Set Q:=((S ×ˢ P0 i) ×ˢ (I (-2:Z) (-(3/40)) ×ˢ I (-Bw') Bw')) ×ˢ ((I (-(1/100:Z)) (1/100) ×ˢ I (-(1/100:Z)) (1/100)) ×ˢ I (-(1/100:Z)) (1/100));have bt:IsCompact a2:=((c0.prod Er).prod (Er.prod Er)).prod ((Er.prod Er).prod Er);let ah:Q->(Z × Z) × Z:=λq=>((Og sgn q.1.1.1 q.1.1.2 q.2.1.1,O2 sgn q.1.1.1 q.1.1.2 q.1.2.1 q.2.1.2),O3 sgn q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1.2 q.2.2);have c2:J ah a2:=by
  unfold ah Og O2 O3;have b2:∀q∈a2,q.1.2.1≠0:=λq hq=>by linarith[hq.1.2.1.2]
  exact (((by fun_prop:K0 (λq:Q=>sgn*(q.1.1.2*q.1.1.1+q.2.1.1))).c).p
    ((by fun_prop:K0 (λq:Q=>sgn*q.1.1.2)).c.a
      ((by fun_prop:K0 (λq:Q=>q.1.1.1+q.2.1.2)).c.v (by fun_prop:K0 (λq:Q=>q.1.2.1)).c b2))).p
   ((by fun_prop:K0 (λq:Q=>(2*q.1.2.1^2+sgn*q.2.2*q.1.2.1)-sgn*(q.1.1.1+q.2.1.2)*q.1.2.2)).c.v
     ((by fun_prop:K0 (λq:Q=>q.1.2.1)).c.k 3) λq hq=>Fe 3 (b2 q hq))
 let W:Z->Z->Z:=λe d=>if sgn=-1 then (Oq j (B e) (g e d)).1 else (Oq j (B e) (g e d)).2
 let a5:Z->Z->Z:=λe d=>if sgn=-1 then N8 j e (B e) (g e d) else N9 j e (B e) (g e d)
 let p:=λ(e d:Z)=>(((d,g e d),(W e d,a5 e d)),((O8 i e (g e d),Np i e (g e d)),Nq i e (g e d)));let aa:=λ(d:Z)=>(((d,u d),(w0 (u d),Ox (u d))),(((0:Z),(0:Z)),(0:Z)));have bh:∀e∈I (0:Z) aj,∀d∈S,p e d∈a2:=λe n d C=>by
  have N:e∈I (0:Z) H:=⟨n.1,n.2.t ae⟩;have A:=(af e N d C).1;have b3:=Md j P (ag e N) A;have a4:=Mu (Lx P A);have bp:W e d∈I (-2:Z) (-(3/40)):=by
   dsimp only[W];split_ifs
   ·have T:=Ep (by rw[Mc j _ A];exact ((ag e N).1 ⟨g e d,A⟩).1:|(Oq j (B e) (g e d)).1-w0 (g e d)|<=1/20);exact ⟨(Ep b3.2.2.2.1).1,by linarith[T.2,a4.2.2.2]⟩
   ·have D:=Ep (by rw[Mc j _ A];exact ((ag e N).1 ⟨g e d,A⟩).2:|(Oq j (B e) (g e d)).2-w0 (g e d)|<=1/20);exact ⟨(Ep b3.2.2.2.2.1).1,by linarith[D.2,a4.2.2.2]⟩
  have bj:a5 e d∈I (-Bw') Bw':=(by have D:=az (g e d) A;rw[Q3] at D;have av:=Gh (a5 e d) (Ox (g e d)) 0;simp only[S7] at av;exact Ep (by dsimp only[Bw'];linarith[bf e n (g e d) A,D,av,Fn Mw' 0]));have V:=Km j al n.1 ((Bc (Bj N.2 (by norm_num)) (by positivity)).t b6) (g e d);exact ⟨⟨⟨C,A⟩,⟨bp,bj⟩⟩,⟨⟨Ep V.1,Ep V.2.1⟩,Ep V.2.2.1⟩⟩
 have b8:∀d∈S,aa d∈a2:=λd C=>(by have K:=(ab d C).1;have a4:=Mu (Lx P K);have D:=az (u d) K;rw[Q3] at D;exact ⟨⟨⟨C,K⟩,⟨⟨by linarith[a4.2.2.1],by linarith[a4.2.2.2]⟩,Ep (by dsimp only[Bw'];linarith[D,Fn Mw' 0])⟩⟩,⟨⟨by norm_num,by norm_num⟩,by norm_num⟩⟩);have bk:=Ay.p (Er.uc (λs _=>(Lk s).ct.w:J w0 (P0 i)));have bb:=Ay.p (Er.uc ar);have bd:∀r>0,∃M>0,∀e∈I (0:Z) M,∀d∈S,dist (p e d) (aa d)< r:=λr hr=>by
  obtain ⟨d1,c4,br⟩:=bk (r/2) (by positivity);obtain ⟨d2,c3,bz⟩:=bb (r/2) (by positivity);obtain ⟨ay,b7,_,bc⟩:=an (r/2) (by positivity);set a3:=min r (min d1 d2);have bw:0< a3:=H9 hr (H9 c4 c3);set a1:=8*max G 0+10/i^2+1;refine ⟨min (min aj ay) (a3/(2*a1)),H9 (H9 ad b7) (by positivity),λe n d C=>?_⟩;have N:e∈I (0:Z) H:=⟨n.1,(n.2.t ((Fw _ _).t (Fw _ _))).t ae⟩;have bl:e∈I (0:Z) ay:=⟨n.1,n.2.t ((Fw _ _).t (F6 _ _))⟩;have a0:e*a1< a3:=(by nlinarith only[(Ff (by positivity)).p (n.2.t (F6 _ _)),bw,n.1,show (0:Z)< a1 by positivity]);have ai:|g e d-u d|< a3:=(b9 e N d C).tt (by dsimp only[a1] at a0;nlinarith only[a0,n.1,Ev G 0,show (0:Z)<10/i^2 by positivity]);have A:=(af e N d C).1;have K:=(ab d C).1;have bx:|W e d-w0 (u d)|< r:=by
   have T:|W e d-w0 (g e d)|<=max G 0*e:=by
    have F:=(ap e N).t (Bb (Fn G (0:Z)) n.1);have U:=Lw j (B e) (O1 j) (g e d);rw[Mc j (O1 j) A] at U
    dsimp only[W];split_ifs;exact U.1.t F;exact U.2.t F
   have D:|w0 (g e d)-w0 (u d)|< r/2:=(by simpa only[Sg] using br _ A _ K (by rw[Sg];exact ai.tl ((F6 _ _).t (Fw _ _))));dsimp only[a1] at a0;nlinarith only[T,D,a0,Fw r (min d1 d2),n.1,Ev G 0,show (0:Z)<10/i^2 by positivity,Gh (W e d) (w0 (g e d)) (w0 (u d))]
  have bq:|a5 e d-Ox (u d)|< r:=(by have D:|Ox (g e d)-Ox (u d)|< r/2:=(by simpa only[Sg] using bz _ A _ K (by rw[Sg];exact ai.tl ((F6 _ _).t (F6 _ _))));linarith[bc e bl (g e d) A,D,Gh (a5 e d) (Ox (g e d)) (Ox (u d))]);have V:=Lv j n.1 (g e d);have am:10*e/i^2< r:=(by dsimp only[a1] at a0;linarith[show (10/i^2)*e< a3 by nlinarith only[a0,n.1,Ev G 0],Fw r (min d1 d2),show 10*e/i^2=(10/i^2)*e by ring]);have au:i^2<=i:=(by nlinarith only[j,al]);simp only[p,aa,Prod.dist_eq,dist_self,max_lt_iff,Sg,S7]
  exact ⟨⟨⟨hr,ai.tl (Fw _ _)⟩,⟨bx,bq⟩⟩,
    ⟨⟨by linarith[V.1,(Ff (by positivity:(0:Z)< i^2)).r (by nlinarith only[n.1,au,al]:e*i^2<=10*e),am],
      by linarith[V.2.1,(Dy j (by positivity:(0:Z)< i^2)).r (by nlinarith only[n.1,au]:e*i^2<=10*e*i),am]⟩,
     by linarith[V.2.2.1,Bc (by linarith[n.1]:e<=10*e) (by positivity:(0:Z)<=i^2),am]⟩⟩
 have bv:=Im bt c2 ad bh b8 bd;intro η c8;obtain ⟨M,bi,U⟩:=bv η c8;refine ⟨min M aj,H9 bi ad,(F6 _ _).t ae,λe n d C=>?_⟩;have F:=U e ⟨n.1,n.2.t (Fw _ _)⟩ d C;simp only[ah,p,aa,Prod.dist_eq,max_lt_iff,Sg] at F;have ak:=Kw a9 (ac d C).1 (ac d C).2;dsimp only[u] at F;rw[ak.1,ak.2.1,ak.2.2] at F;exact ⟨F.1.1,F.1.2,F.2⟩
lemma Mo:∃ (i:Z) (_hδ:0< i),i<=1/12/\∃ (H:Z) (_hε₂:0< H),10*H/i^3<=1/100/\H<=i/8/\let D:=x0 (1-7*i/2)
  ∃ (W V P a3 R:Z->Z->Z),(∀b∈Ioc (0:Z) H,D< W b (Oz i)/\D< V b (Oz i)/\W b (1-3*i)< D/\V b (1-3*i)< D/\(∀f∈I (-x0 (1-i)) (x0 (1-i)),P b f=√(1-f^2))/\J (P b) (I (-W b (Oz i)) (V b (Oz i)))/\J (R b) (I (-D) D)/\(∀f∈O (-W b (Oz i)) (V b (Oz i)),Y (P b) (a3 b f) f/\Y (a3 b) (R b f) f)/\(∀s∈P0 i,P b (-W b s)=-(s*(-W b s)+O8 i b s)/\P b (V b s)=s*V b s+O8 i b s)/\(∀s∈Ico (Oz i) 1,∀f∈O (-W b s) (V b s),0< P b f^2-(s*f+O8 i b s)^2)/\(∀s∈Ico (Oz i) 1,I0 (λf=>(s*f+O8 i b s)/√(P b f^2-(s*f+O8 i b s)^2)) V0 (-W b s) (V b s)/\∫ f in (-W b s)..(V b s),(s*f+O8 i b s)/√(P b f^2-(s*f+O8 i b s)^2)=0)/\(∀s∈P0 i,∫ f in (-W b s)..(V b s),√(P b f^2-(s*f+O8 i b s)^2)=(π/2)/√(1+s^2))) /\
   (∀Q>0,∃a8>0,a8<=H/\∀b∈Ioc (0:Z) a8,
     (∀s∈P0 i,|W b s-x0 s|< Q/\|V b s-x0 s|< Q) /\
     (∀f∈I (-D) D,
       |P b f-√(1-f^2)|< Q /\
       |a3 b f-(-f/√(1-f^2))|< Q /\
       |R b f-(-1/((1-f^2)*√(1-f^2)))|< Q)):=by
 obtain ⟨i,j,U,a5,b8,ag,ae,a2,b5,b9⟩:=Jq;have cd:i<=1:=U.t (by norm_num)
 classical
 let B:Z->Nz i:=λb=>if h:b∈I (0:Z) a5 then Classical.choose (b9 b h) else O1 j
 have K:∀b∈I (0:Z) a5,B b∈Op i/\(∀s:P0 i,(B b s).1=Ov j b (B b) s.1/\(B b s).2=Ow j b (B b) s.1)/\dist (B b) (O1 j)<=a2*b:=λb r=>(by dsimp only[B];rw[dif_pos r];exact Classical.choose_spec (b9 b r));set D:=x0 (1-7*i/2);have ai:∀ak aw:Z,0<=ak->ak< aw->x0 aw< x0 ak:=λak aw cb ay=>(by unfold x0;exact Bx Gp (Sr (by positivity)) (D0 (by positivity) (by nlinarith)));have am:D< x0 (Oz i):=ai (Oz i) (1-7*i/2) (by unfold Oz;linarith) (by unfold Oz;linarith);have a9:x0 (1-3*i)< D:=ai (1-7*i/2) (1-3*i) (by linarith) (by linarith);have af:x0 (1-i)< x0 (1-3*i):=ai (1-3*i) (1-i) (by linarith) (by linarith);have bw:0< min (x0 (Oz i)-D) (D-x0 (1-3*i)):=H9 (Sp am) (Sp a9);set H:=min a5 (min (x0 (Oz i)-D) (D-x0 (1-3*i))/(2*(a2+1)));have aa:0< H:=H9 b8 (by positivity);have T:H<=a5:=Fw _ _;have an:10*H/i^3<=1/100:=(Bc (Bj T (by norm_num)) (by positivity)).t ag;have br:H<=i/8:=T.t ae;have ah:∀b∈I (0:Z) a5,∀s∈P0 i,|Os j (B b) s-x0 s|<=a2*b/\|Ot j (B b) s-x0 s|<=a2*b:=λb r s F=>by
  have au:=Mw j (B b) (O1 j) F
  have hi:∫ t in s..1,(Oq j (O1 j) t).1=∫ t in s..1,w0 t/\∫ t in s..1,(Oq j (O1 j) t).2=∫ t in s..1,w0 t:=
   ⟨Au λt G=>by rw[G7 F.2] at G;rw[Mc j _ ⟨F.1.t G.1,G.2⟩];rfl,
    Au λt G=>by rw[G7 F.2] at G;rw[Mc j _ ⟨F.1.t G.1,G.2⟩];rfl⟩
  rw[show Os j (O1 j) s=x0 s by unfold Os;rw[Lm s,hi.1],
    show Ot j (O1 j) s=x0 s by unfold Ot;rw[Lm s,hi.2]] at au
  have hd:4*i*dist (B b) (O1 j)<=a2*b:=(by nlinarith only[(K b r).2.2,j,U,Fq (x:=B b) (y:=O1 j)]);exact ⟨au.1.t hd,au.2.t hd⟩
 have as:∀b∈I (0:Z) H,∃p:((Z->Z) × (Z->Z)) × ((Z->Z) × (Z->Z) × (Z->Z)),(∀f∈I (-Os j (B b) (Oz i)) (-(1/√2)),p.1.1 f∈P0 i/\-Os j (B b) (p.1.1 f)=f)/\(∀s∈P0 i,p.1.1 (-Os j (B b) s)=s)/\J p.1.1 (I (-Os j (B b) (Oz i)) (-(1/√2)))/\(∀f∈I (1/√2) (Ot j (B b) (Oz i)),p.1.2 f∈P0 i/\Ot j (B b) (p.1.2 f)=f)/\(∀s∈P0 i,p.1.2 (Ot j (B b) s)=s)/\J p.1.2 (I (1/√2) (Ot j (B b) (Oz i)))/\(∀f∈I (-x0 (1-i)) (x0 (1-i)),p.2.1 f=√(1-f^2))/\(∀f∈I (-Os j (B b) (Oz i)) (-(1/√2)),p.2.1 f=Og (-1) f (p.1.1 f) (O8 i b (p.1.1 f)))/\(∀f∈I (1/√2) (Ot j (B b) (Oz i)),p.2.1 f=Og 1 f (p.1.2 f) (O8 i b (p.1.2 f)))/\(∀f∈O (-Os j (B b) (Oz i)) (-(1/√2)),p.2.2.1 f=O2 (-1) f (p.1.1 f) (Oq j (B b) (p.1.1 f)).1 (Np i b (p.1.1 f))/\p.2.2.2 f=O3 (-1) f (p.1.1 f) (Oq j (B b) (p.1.1 f)).1 (N8 j b (B b) (p.1.1 f)) (Np i b (p.1.1 f)) (Nq i b (p.1.1 f)))/\(∀f∈O (1/√2) (Ot j (B b) (Oz i)),p.2.2.1 f=O2 1 f (p.1.2 f) (Oq j (B b) (p.1.2 f)).2 (Np i b (p.1.2 f))/\p.2.2.2 f=O3 1 f (p.1.2 f) (Oq j (B b) (p.1.2 f)).2 (N9 j b (B b) (p.1.2 f)) (Np i b (p.1.2 f)) (Nq i b (p.1.2 f)))/\J p.2.1 (I (-Os j (B b) (Oz i)) (Ot j (B b) (Oz i)))/\(∀f∈O (-Os j (B b) (Oz i)) (Ot j (B b) (Oz i)),Y p.2.1 (p.2.2.1 f) f/\Y p.2.2.1 (p.2.2.2 f) f)/\(∀s∈P0 i,p.2.1 (-Os j (B b) s)=-(s*(-Os j (B b) s)+O8 i b s)/\p.2.1 (Ot j (B b) s)=s*Ot j (B b) s+O8 i b s)/\(∀s∈Ico (Oz i) 1,∀f∈O (-Os j (B b) s) (Ot j (B b) s),0< p.2.1 f^2-(s*f+O8 i b s)^2):=λb r=>by obtain ⟨_,_,c6,c5,fm,c7,bz,h⟩:=Jt j U r.1 ((Bc (Bj (r.2.t T) (by norm_num)) (by positivity)).t ag) ((r.2.t T).t ae) (K b ⟨r.1,r.2.t T⟩).1 (K b ⟨r.1,r.2.t T⟩).2.1;exact ⟨((c6,c5),(fm,c7,bz)),h⟩
 let pf:=λb=>if h:b∈I (0:Z) H then Classical.choose (as b h) else ((λ_=>1,λ_=>1),(λ_=>0,λ_=>0,λ_=>0))
 let P:Z->Z->Z:=λb=>(pf b).2.1;let a3:Z->Z->Z:=λb=>(pf b).2.2.1;let R:Z->Z->Z:=λb=>(pf b).2.2.2;have ac (b:Z) (r:b∈I (0:Z) H):=(show Classical.choose (as b r)=pf b by dsimp only[pf];rw[dif_pos r]) ▸ Classical.choose_spec (as b r);have ao:=(Mu (s:=1-i) ⟨by linarith[U],by linarith⟩).2.1;have a4:1/√2< x0 (1-i):=(by rw[<-Nx];exact ai (1-i) 1 (by linarith) (by linarith));have ab:∀b∈I (0:Z) H,D< Os j (B b) (Oz i)/\D< Ot j (B b) (Oz i)/\Os j (B b) (1-3*i)< D/\Ot j (B b) (1-3*i)< D:=λb r=>(by have N:b∈I (0:Z) a5:=⟨r.1,r.2.t T⟩;have aj:a2*b< min (x0 (Oz i)-D) (D-x0 (1-3*i)):=(by have M:b*(2*(a2+1))<=min (x0 (Oz i)-D) (D-x0 (1-3*i)):=(Ff (by positivity)).p (r.2.t (F6 _ _));nlinarith only[M,r.1,b5,bw]);have bb:=ah b N (Oz i) (Li (by unfold Oz;linarith));have bd:=ah b N (1-3*i) ⟨by unfold Oz;linarith,by linarith⟩;exact ⟨by linarith[(Ep bb.1).1,aj,Fw (x0 (Oz i)-D) (D-x0 (1-3*i))],by linarith[(Ep bb.2).1,aj,Fw (x0 (Oz i)-D) (D-x0 (1-3*i))],by linarith[(Ep bd.1).2,aj,F6 (x0 (Oz i)-D) (D-x0 (1-3*i))],by linarith[(Ep bd.2).2,aj,F6 (x0 (Oz i)-D) (D-x0 (1-3*i))]⟩);have b3:∀b∈I (0:Z) H,∀f∈O (-x0 (1-i)) (x0 (1-i)),a3 b f=-f/√(1-f^2)/\R b f=-1/((1-f^2)*√(1-f^2)):=λb r f A=>by
  have C:=ac b r;obtain ⟨a0,a1,_,_⟩:=ab b r;have bi:∀t∈O (-x0 (1-i)) (x0 (1-i)),Y (λu=>√(1-u^2)) (-t/√(1-t^2)) t:=λt G=>by have bo:0<1-t^2:=(by nlinarith only[G.1,G.2,ao]);have c8:Y (λu:Z=>1-u^2) (-2*t) t:=(((El t).pw 2).cs 1).d (by simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];ring);exact (c8.q bo.z).d (by field_simp[(Sr bo).z])
  have b7:∀t∈O (-x0 (1-i)) (x0 (1-i)),a3 b t=-t/√(1-t^2):=λt G=>(C.2.2.2.2.2.2.2.2.2.2.2.2.1 t ⟨by linarith[G.1,af,a9,a0],by linarith[G.2,af,a9,a1]⟩).1.unique ((bi t G).e (by filter_upwards [F8 G.1 G.2] with u hu;exact C.2.2.2.2.2.2.1 u (o hu)));have b0:0<1-f^2:=(by nlinarith only[A.1,A.2,ao]);have bf:0<√(1-f^2):=Sr b0;have c4:Y (λt=>-t/√(1-t^2)) (-1/((1-f^2)*√(1-f^2))) f:=((El f).n.v (bi f A) bf.z).d (by simp only[Sb,id_eq];field_simp[bf.z,b0.z];rw[Ew b0.l];ring)
  exact ⟨b7 f A,
    (C.2.2.2.2.2.2.2.2.2.2.2.2.1 f ⟨by linarith[A.1,af,a9,a0],by linarith[A.2,af,a9,a1]⟩).2.unique
      (c4.e (by filter_upwards [F8 A.1 A.2] with u hu;exact b7 u hu))⟩
 refine ⟨i,j,U,H,aa,an,br,λb=>Os j (B b),λb=>Ot j (B b),P,a3,R,?_,?_⟩
 ·intro b r;have a6:b∈I (0:Z) H:=⟨r.1.l,r.2⟩;have N:b∈I (0:Z) a5:=⟨r.1.l,r.2.t T⟩;have ap:10*b/i^3<=1/100:=(Bc (Bj N.2 (by norm_num)) (by positivity)).t ag;have aq:b<=i/8:=N.2.t ae;obtain ⟨a0,a1,c0,c3⟩:=ab b a6;have C:=ac b a6;have bg:=Mg 2 (H6 rfl) j U r.1.l ap aq (K b N).1 (K b N).2.1 C.1 C.2.1 C.2.2.2.1 C.2.2.2.2.1 C.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.2.2.2.2.2.2.2;simp only[show (2:ℕ)≠1 by norm_num,if_false,Sc] at bg;have bv:=Kh j U r.1.l ap aq (K b N).1 (K b N).2.1 C.1 C.2.1 C.2.2.2.1 C.2.2.2.2.1 C.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.2.2.2.2.2.2.2;have bq:J (R b) (I (-D) D):=by
   have be:=Ip j U r.1.l ap aq (K b N).1;have bc:∀s∈P0 i,(Oq j (B b) s).1≠0/\(Oq j (B b) s).2≠0:=λs F=>(by have bj:=Mu (Lx U F);have M:=Ep (by rw[Mc j _ F];exact ((K b N).1.1 ⟨s,F⟩).1:|(Oq j (B b) s).1-w0 s|<=1/20);have h2:=Ep (by rw[Mc j _ F];exact ((K b N).1.1 ⟨s,F⟩).2:|(Oq j (B b) s).2-w0 s|<=1/20);exact ⟨by linarith[M.2,bj.2.2.2],by linarith[h2.2,bj.2.2.2]⟩);have bk:∀ {S:Set Z} {sgn:Z} {σ al av:Z->Z},J σ S->Ga σ S (P0 i)->J al (P0 i)->J av (P0 i)->(∀s∈P0 i,al s≠0)->(∀f∈S,R b f=O3 sgn f (σ f) (al (σ f)) (av (σ f)) (Np i b (σ f)) (Nq i b (σ f)))->J (R b) S:=λ{S sgn σ al av} hσc hσm hw1c hw1'c hwne heq=>by refine ContinuousOn.g ?_ heq;unfold O3;have b1:=hw1c.o hσc hσm;have bx:=hw1'c.o hσc hσm;exact (((X.m (b1.k 2)).a ((X.m ((Jj i b).cc hσc)).m b1)).s ((X.m (Dq.a ((Ji i b).cc hσc))).m bx)).v (b1.k 3) λf A=>Fe 3 (hwne _ (hσm A))
   have az:J (R b) (Ico (-D) (-(1/√2))):=bk (C.2.2.1.u λf A=>⟨by linarith[A.1,a0],A.2.l⟩) (λf A=>(C.1 f ⟨by linarith[A.1,a0],A.2.l⟩).1) (Ea.o (Ks j (B b))).c be.1 (λs F=>(bc s F).1) (λf A=>(C.2.2.2.2.2.2.2.2.2.1 f ⟨by linarith[A.1,a0],A.2⟩).2);have ax:J (R b) (Ioc (1/√2) D):=bk (C.2.2.2.2.2.1.u λf A=>⟨A.1.l,by linarith[A.2,a1]⟩) (λf A=>(C.2.2.2.1 f ⟨A.1.l,by linarith[A.2,a1]⟩).1) (E5.o (Ks j (B b))).c be.2 (λs F=>(bc s F).2) (λf A=>(C.2.2.2.2.2.2.2.2.2.2.1 f ⟨A.1,by linarith[A.2,a1]⟩).2)
   have c9:J (R b) (O (-x0 (1-i)) (x0 (1-i))):=
    (X.v ((X.s (Dq.k 2)).m
      ((X.s (Dq.k 2)).q)) λf A=>by
        have M:0<1-f^2:=by nlinarith only[A.1,A.2,ao]
        exact Fk M.z (Sr M).z).g λf A=>(b3 b a6 f A).2
   intro f A
   by_cases M:f< -(1/√2)
   ·exact (az f ⟨A.1,M⟩).mn (Bw (Di Cr (Bg (F9 M))) λt G=>⟨G.1.1,G.2⟩)
   ·by_cases h2:1/√2< f
    ·exact (ax f ⟨h2,A.2⟩).mn (Bw (Di Cr (Bg (Eu h2))) λt G=>⟨G.2,G.1.2⟩)
    ·exact (c9.ct (F8 (by linarith) (by linarith))).w
  exact ⟨a0,a1,c0,c3,C.2.2.2.2.2.2.1,C.2.2.2.2.2.2.2.2.2.2.2.1,bq,C.2.2.2.2.2.2.2.2.2.2.2.2.1,C.2.2.2.2.2.2.2.2.2.2.2.2.2.1,C.2.2.2.2.2.2.2.2.2.2.2.2.2.2,bg,bv⟩
 ·have b4:=Lo j U b8 ag ae (λb r=>(K b r).1) (λb r=>(K b r).2.2)
  have bs:=J7 (sgn:=-1) j U aa an (H6 rfl) (S:=I (-D) (-x0 (1-i))) Er (λf A=>⟨by linarith[A.2,a4],by linarith[A.1,am]⟩) (λb r=>(K b ⟨r.1,r.2.t T⟩).1) (λb r=>(K b ⟨r.1,r.2.t T⟩).2.2)
   (λb r f A=>by simp only[if_true];exact (ac b r).1 f ⟨by linarith[A.1,(ab b r).1],by linarith[A.2,a4]⟩)
   (λQ a7=>by obtain ⟨a8,ar,_,hc⟩:=b4 Q a7;exact ⟨min a8 H,H9 ar aa,F6 _ _,λb r s F=>by simpa only[if_true] using (hc b ⟨r.1,r.2.t (Fw _ _)⟩ s F).1⟩)
  have bt:=J7 (sgn:=1) j U aa an (H5 rfl) (S:=I (x0 (1-i)) D) Er (λf A=>⟨by linarith[A.1,a4],by linarith[A.2,am]⟩) (λb r=>(K b ⟨r.1,r.2.t T⟩).1) (λb r=>(K b ⟨r.1,r.2.t T⟩).2.2)
   (λb r f A=>by simp only[show (1:Z)≠-1 by norm_num,if_false];exact (ac b r).2.2.2.1 f ⟨by linarith[A.1,a4],by linarith[A.2,(ab b r).2.1]⟩)
   (λQ a7=>by obtain ⟨a8,ar,_,hc⟩:=b4 Q a7;exact ⟨min a8 H,H9 ar aa,F6 _ _,λb r s F=>by simpa only[show (1:Z)≠-1 by norm_num,if_false] using (hc b ⟨r.1,r.2.t (Fw _ _)⟩ s F).2⟩)
  intro Q a7;obtain ⟨bh,c1,b2,az⟩:=bs Q a7;obtain ⟨bl,c2,ca,ax⟩:=bt Q a7;refine ⟨min (min bh bl) (Q/(2*(a2+1))),H9 (H9 c1 c2) (by positivity),((Fw _ _).t (Fw _ _)).t b2,λb r=>?_⟩;have ba:b∈I (0:Z) bh:=⟨r.1.l,r.2.t ((Fw _ _).t (Fw _ _))⟩;have bu:b∈I (0:Z) bl:=⟨r.1.l,r.2.t ((Fw _ _).t (F6 _ _))⟩;have a6:b∈I (0:Z) H:=⟨r.1.l,ba.2.t b2⟩;have N:b∈I (0:Z) a5:=⟨r.1.l,a6.2.t T⟩;have b6:a2*b< Q:=(by have M:b*(2*(a2+1))<=Q:=(Ff (by positivity)).p (r.2.t (F6 _ _));nlinarith only[M,r.1,b5]);obtain ⟨a0,a1,_,_⟩:=ab b a6;have C:=ac b a6;refine ⟨λs F=>⟨(ah b N s F).1.tt b6,(ah b N s F).2.tt b6⟩,λf A=>?_⟩
  by_cases M:f<=-x0 (1-i)
  ·have ay:f< -(1/√2):=(by linarith);have hL:=az b ba f ⟨A.1,M⟩;simp only[if_true] at hL;have ad:=C.2.2.2.2.2.2.2.2.2.1 f ⟨by linarith[A.1,a0],ay⟩;dsimp only[P,a3,R];rw[C.2.2.2.2.2.2.2.1 f ⟨by linarith[A.1,a0],ay.l⟩,ad.1,ad.2];exact hL
  ·by_cases h2:x0 (1-i)<=f
   ·have bm:1/√2< f:=(by linarith);have hR:=ax b bu f ⟨h2,A.2⟩;simp only[show (1:Z)≠-1 by norm_num,if_false] at hR;have ad:=C.2.2.2.2.2.2.2.2.2.2.1 f ⟨bm,by linarith[A.2,a1]⟩;dsimp only[P,a3,R];rw[C.2.2.2.2.2.2.2.2.1 f ⟨bm.l,by linarith[A.2,a1]⟩,ad.1,ad.2];exact hR
   ·have bn:f∈O (-x0 (1-i)) (x0 (1-i)):=⟨Fa M,Fa h2⟩;have bp:=b3 b a6 f bn;dsimp only[P];rw[C.2.2.2.2.2.2.1 f (o bn),bp.1,bp.2];simp only[Sf,abs_zero,a7,and_self]
lemma Hi {f f' an:Z->Z} {a b s D B C:Z} (am:a< b) (b4:J f (I a b)) (bk:ConcaveOn Z (I a b) f) (c5:f a=0) (c4:f b=0) (M:∀e∈O a b,Y f (f' e) e/\Y f' (an e) e) (bj:∀e∈O a b,an e<0) (T:B∈O a b) (V:C∈O a b) (a5:B< C) (ap:f B=-(s*B+D)) (ao:f C=s*C+D) (b1:0< f B) (az:0< f C):∃A>0,∃G>0,∃l l' r r':Z->Z,I (B-A) (C+A) ⊆ O a b/\B+A< C-A/\l D=B/\r D=C/\J l (I (D-G) (D+G))/\J l' (I (D-G) (D+G))/\J r (I (D-G) (D+G))/\J r' (I (D-G) (D+G))/\(∀h∈I (D-G) (D+G),l h∈O (B-A) (B+A)/\r h∈O (C-A) (C+A)/\Y l (l' h) h/\Y r (r' h) h/\f (l h)=-(s*l h+h)/\f (r h)=s*r h+h/\0< f (l h)/\0< f (r h)/\0< f' (l h)+s/\0< s-f' (r h)/\M6 f a b s h=∫ e in (l h)..(r h),√(f e^2-(s*e+h)^2)):=by
 have b2:∀x∈O a b,∀y∈O a b,x< y->f' y< f' x:=λx hx y hy aa=>by obtain ⟨c,b9,ax⟩:=Ba f' an aa (λt ht=>(M t ⟨hx.1.tl ht.1,ht.2.tt hy.2⟩).2.ct.w) (λt ht=>(M t ⟨hx.1.t ht.1,ht.2.t hy.2⟩).2);have a7:f' y-f' x=an c*(y-x):=(G4 (Sp aa).z).p ax.y;have c2:=C7 (bj c ⟨hx.1.t b9.1,b9.2.t hy.2⟩) (Sp aa);linarith
 have b0:∀ (W:Z),∃c∈O B C,(f C+W*(s*C+D))-(f B+W*(s*B+D))=(f' c+W*s)*(C-B):=λW=>by obtain ⟨c,R,ax⟩:=Ba (λe=>f e+W*(s*e+D)) (λe=>f' e+W*s) a5 ((b4.u (E8 T.1.l V.2.l)).a (X.m ((X.m Dq).a X))) (λe j=>(((M e ⟨T.1.t j.1,j.2.t V.2⟩).1.a ((((El e).cm s).ac D).cm W)).d (by ring)));exact ⟨c,R,(G4 (Sp a5).z).p ax.y⟩
 have bi:0< f' B+s:=(by obtain ⟨c,R,a7⟩:=b0 1;have bv:0< f' c+s:=(by nlinarith only[a7,ap,ao,az,a5]);linarith[bv,b2 B T c ⟨T.1.t R.1,R.2.t V.2⟩ R.1]);have bf:0< s-f' C:=(by obtain ⟨c,R,a7⟩:=b0 (-1);have bu:f' c-s<0:=(by nlinarith only[a7,ap,ao,b1,a5]);linarith[bu,b2 c ⟨T.1.t R.1,R.2.t V.2⟩ C V R.2]);obtain ⟨ar,bq,bw⟩:=Bf.p (((M B T).1.ct.eventually (Eu b1)).and (((M B T).2.ct.a Cv).eventually (Eu bi)));obtain ⟨av,bt,bx⟩:=Bf.p (((M C V).1.ct.eventually (Eu az)).and ((Cv.s (M C V).2.ct).eventually (Eu bf)));set A:=min (min (min (B-a) (b-C)) (C-B)) (min ar av)/3;have F:0< A:=(by have:0< min (min (min (B-a) (b-C)) (C-B)) (min ar av):=H9 (H9 (H9 (Sp T.1) (Sp V.2)) (Sp a5)) (H9 bq bt);positivity);have a6:3*A=min (min (min (B-a) (b-C)) (C-B)) (min ar av):=(by dsimp only[A];ring);have a0:I (B-A) (C+A) ⊆ O a b:=λe j=>⟨by linarith[j.1,a6.tl ((Fw _ _).t ((Fw _ _).t (Fw _ _))),F],by linarith[j.2,a6.tl ((Fw _ _).t ((Fw _ _).t (F6 _ _))),F]⟩;have S:B+A< C-A:=by linarith[a6.tl ((Fw _ _).t (F6 _ _)),F]
 have ai:∀e∈I (B-A) (B+A),0< f e/\0< f' e+s:=λe j =>
  bw (by rw[Sg,H4];have h4:=a6.tl ((F6 _ _).t (Fw _ _));exact ⟨by linarith[j.1,h4,F],by linarith[j.2,h4,F]⟩)
 have ah:∀e∈I (C-A) (C+A),0< f e/\0< s-f' e:=λe j =>
  bx (by rw[Sg,H4];have h5:=a6.tl ((F6 _ _).t (F6 _ _));exact ⟨by linarith[j.1,h5,F],by linarith[j.2,h5,F]⟩)
 let Q:Z->Z:=λe=>-(f e+s*e);let P:Z->Z:=λe=>f e-s*e;have aq:∀e∈I (B-A) (B+A),Y Q (-(f' e+s)) e:=λe j=>((((M e (a0 ⟨j.1,j.2.t (S.l.t (by linarith))⟩)).1.fa ((El e).cm s)).fun_neg).d (by ring))
 have au:∀e∈I (C-A) (C+A),Y P (f' e-s) e:=λe j =>
  (((M e (a0 ⟨(by linarith:B-A<=C-A).t j.1,j.2⟩)).1.fs
    ((El e).cm s)).d (by ring))
 obtain ⟨_,l,ae,bn,bp,bh⟩:=Jr (by linarith:B-A< B+A)
  (λe j=>(aq e j).ct.w) (λe j=>aq e (o j))
  (λe j=>by linarith[(ai e (o j)).2])
 obtain ⟨_,r,af,bl,bo,bg⟩:=Jr (by linarith:C-A< C+A)
  (λe j=>(au e j).ct.w) (λe j=>au e (o j))
  (λe j=>by linarith[(ah e (o j)).2])
 have bc:Q B=D:=(by dsimp only[Q];linarith);have ba:P C=D:=(by dsimp only[P];linarith);have b3:∀ {g g':Z->Z} {x₀:Z},(∀e∈I (x₀-A) (x₀+A),Y g (g' e) e)->(∀e∈O (x₀-A) (x₀+A),g' e<0)->g x₀=D->D∈O (g (x₀+A)) (g (x₀-A)):=λ{g g'} {x₀} hgd hgn hg0=>by have be:StrictAntiOn g (I (x₀-A) (x₀+A)):=Bi (G1 _ _) (λe j=>(hgd e j).ct.w) λe j=>(by rw[Fc] at j;rw[(hgd e (o j)).deriv];exact hgn e j);rw[<-hg0];exact ⟨be ⟨by linarith,by linarith⟩ (Ri (by linarith)) (by linarith),be (Li (by linarith)) ⟨by linarith,by linarith⟩ (by linarith)⟩
 have b5:=b3 (g':=λe=>-(f' e+s)) (x₀:=B) aq (λe j=>by linarith[(ai e (o j)).2]) bc;have b6:=b3 (g':=λe=>f' e-s) (x₀:=C) au (λe j=>by linarith[(ah e (o j)).2]) ba;set G:=min (min (D-Q (B+A)) (Q (B-A)-D)) (min (D-P (C+A)) (P (C-A)-D))/2;have a8:0< G:=(by have:=H9 (H9 (Sp b5.1) (Sp b5.2)) (H9 (Sp b6.1) (Sp b6.2));positivity);have ag:2*G=min (min (D-Q (B+A)) (Q (B-A)-D)) (min (D-P (C+A)) (P (C-A)-D)):=(by dsimp only[G];ring);have a2:I (D-G) (D+G) ⊆ O (Q (B+A)) (Q (B-A)):=λh H=>⟨by linarith[H.1,ag.tl ((Fw _ _).t (Fw _ _)),a8],by linarith[H.2,ag.tl ((Fw _ _).t (F6 _ _)),a8]⟩;have a1:I (D-G) (D+G) ⊆ O (P (C+A)) (P (C-A)):=λh H=>⟨by linarith[H.1,ag.tl ((F6 _ _).t (Fw _ _)),a8],by linarith[H.2,ag.tl ((F6 _ _).t (F6 _ _)),a8]⟩;let l':Z->Z:=λh=>1 / -(f' (l h)+s);let r':Z->Z:=λh=>1/(f' (r h)-s);have b7:J f' (I (B-A) (C+A)):=λe j=>(M e (a0 j)).2.ct.w;have bb:=bp.u (a2.t o);have bd:=bo.u (a1.t o);have c0:J l' (I (D-G) (D+G)):=X.v ((b7.o bb λh H=>⟨(ae h (o (a2 H))).1.1,(ae h (o (a2 H))).1.2.t (by linarith)⟩).a X).n λh H=>by linarith[(ai (l h) (ae h (o (a2 H))).1).2]
 have bz:J r' (I (D-G) (D+G)):=
  X.v ((b7.o bd λh H =>
    ⟨(by linarith:B-A<=C-A).t (af h (o (a1 H))).1.1,
     (af h (o (a1 H))).1.2⟩).s X)
   λh H=>by linarith[(ah (r h) (af h (o (a1 H))).1).2]
 have ad:∀ {x y z:Z},x∈I a b->z∈I a b->x<=y->y<=z->x< z->(z-y)*f x+(y-x)*f z<=(z-x)*f y:=λ{x y z} hx hz aa hyz hxz=>(by have hd:0< z-x:=Sp hxz;have as:=bk.2 hx hz (Ge (Sn hyz) hd.l) (Ge (Sn aa) hd.l) (by field_simp[hd.z];ring);rw[show ((z-y)/(z-x)) • x+((y-x)/(z-x)) • z=y by simp only[S4];field_simp[hd.z];ring] at as;simp only[S4] at as;linarith[Bb as hd.l,show ((z-y)/(z-x)*f x+(y-x)/(z-x)*f z)*(z-x)=(z-y)*f x+(y-x)*f z by field_simp[hd.z]]);have b8:∀e∈I a b,0<=f e:=λe j=>by have:=ad (Li am.l) (Ri am.l) j.1 j.2 am;rw[c5,c4] at this;nlinarith only[this,am]
 refine ⟨A,F,G,a8,l,l',r,r',a0,S,
   by rw[<-bc,bn B ⟨by linarith,by linarith⟩],
   by rw[<-ba,bl C ⟨by linarith,by linarith⟩],
   bb,c0,bd,bz,λh H=>?_⟩
 have ay:=bh h (a2 H);have aw:=bg h (a1 H);have ab:=ae h (o (a2 H));have a9:=af h (o (a1 H));have a4:f (l h)=-(s*l h+h):=(by dsimp only[Q] at ab;linarith[ab.2]);have a3:f (r h)=s*r h+h:=(by dsimp only[P] at a9;linarith[a9.2]);have aj:=ai (l h) ab.1;have al:=ah (r h) a9.1;have K:l h< r h:=lt_trans ay.1.2 (lt_trans S aw.1.1);have U:l h∈O a b:=a0 ⟨ab.1.1,ab.1.2.t (by linarith)⟩;have N:r h∈O a b:=a0 ⟨(by linarith:B-A<=C-A).t a9.1.1,a9.1.2⟩;refine ⟨ay.1,aw.1,ay.2,aw.2,a4,a3,aj.1,al.1,aj.2,al.2,?_⟩;unfold M6;have ak:J (λe=>√(max 0 (f e^2-(s*e+h)^2))) (I a b):=(ContinuousOn.sup X ((b4.k 2).s (((X.m Dq).a X).k 2))).q;have bm:∫ e in a..b,√(max 0 (f e^2-(s*e+h)^2))=(∫ e in a..(l h),√(max 0 (f e^2-(s*e+h)^2)))+(∫ e in (l h)..(r h),√(max 0 (f e^2-(s*e+h)^2)))+(∫ e in (r h)..b,√(max 0 (f e^2-(s*e+h)^2))):=(by linarith[A8 (μ:=V0) (a:=a) (b:=l h) (c:=r h) ((ak.u (Cg U.2.l)).i U.1.l) ((ak.u (E8 U.1.l N.2.l)).i K.l),A8 (μ:=V0) (a:=a) (b:=r h) (c:=b) ((ak.u (Cg N.2.l)).i N.1.l) ((ak.u (Cp N.1.l)).i N.2.l)]);have br:∫ e in a..(l h),√(max 0 (f e^2-(s*e+h)^2))=0:=by
  refine (Au λe j=>?_).t Az;rw[G7 U.1.l] at j;have c1:f e+s*e+h<=0:=by
   rcases j.2.eq_or_lt with rfl | hlt
   ·linarith
   ·nlinarith only[ad ⟨j.1,j.2.t U.2.l⟩ (o N) hlt.l K.l (hlt.t K),a4,a3,al.1,hlt,K]
  rw[max_eq_left (by nlinarith only[c1,b8 e ⟨j.1,j.2.t U.2.l⟩]:f e^2-(s*e+h)^2<=0),Eb]
 have bs:∫ e in (r h)..b,√(max 0 (f e^2-(s*e+h)^2))=0:=by
  refine (Au λe j=>?_).t Az;rw[G7 N.2.l] at j;have c3:f e-(s*e+h)<=0:=by
   rcases j.1.eq_or_lt with rfl | hgt
   ·linarith
   ·nlinarith only[ad (o U) ⟨N.1.l.t j.1,j.2⟩ K.l hgt.l (K.t hgt),a4,a3,aj.1,hgt,K]
  rw[max_eq_left (by nlinarith only[c3,b8 e ⟨N.1.l.t j.1,j.2⟩]:f e^2-(s*e+h)^2<=0),Eb]
 rw[bm,br,bs,zero_add,S6];refine Au λe j=>?_
 rw[G7 K.l] at j;have hm:=ad (o U) (o N) j.1 j.2 K;rw[max_eq_right (by nlinarith only[show 0<=f e+(s*e+h) by nlinarith only[hm,a4,a3,al.1,j.1,K],show 0<=f e-(s*e+h) by nlinarith only[hm,a4,a3,aj.1,j.2,K]]:0<=f e^2-(s*e+h)^2)]
lemma I9 {f f' ag:Z->Z} {a b s j M U:Z} (dq:a< b) (au:J f (I a b)) (bk:ConcaveOn Z (I a b) f) (du:f a=0) (dt:f b=0) (ab:∀F∈O a b,Y f (f' F) F/\Y f' (ag F) F) (cq:J ag (O a b)) (cu:∀F∈O a b,ag F<0) (dc:M∈O a b) (dd:U∈O a b) (bq:M< U) (bx:f M=-(s*M+j)) (bu:f U=s*U+j) (cp:0< f M) (co:0< f U) (di:I0 (λF=>(s*F+j)/√(f F^2-(s*F+j)^2)) V0 M U):Y (M6 f a b s) (-(∫ F in M..U,(s*F+j)/√(f F^2-(s*F+j)^2))) j:=by
 obtain ⟨ρ,dz,a4,a8,l,l',r,r',a2,cw,aa,d2,cc,c7,cd,c6,a6⟩:=Hi dq au bk du dt ab cu dc dd bq bx bu cp co;set Ih:=I (j-a4) (j+a4);set al:=I (M-ρ) (U+ρ);set D2:=Ih ×ˢ U0;set D3:=D2 ×ˢ U0;have av:J f' al:=λF bd=>(ab F (a2 bd)).2.ct.w;have bo:J ag al:=cq.u a2;let C:Z->Z:=λh=>r h-l h;let a0:Z->Z:=λh=>r' h-l' h;have an:∀h∈Ih,0< C h:=λh H=>(by have R:=a6 h H;dsimp only[C];linarith[R.1.2,R.2.1.1,cw]);have ad:∀ {x y:Z},x∈U0->y∈U0->x*y∈U0:=λhx hy=>⟨G3 hx.1 hy.1,by nlinarith only[hx.1,hx.2,hy.1,hy.2]⟩;have ax:∀ {u:Z},u∈U0->1-u∈U0:=λD=>⟨by linarith[D.2],by linarith[D.1]⟩;have a9:∀h∈Ih,∀t∈U0,l h+t*C h∈al:=λh H t ht=>(by have R:=a6 h H;have ae:=an h H;exact ⟨by nlinarith only[R.1.1,ht.1,ae],by dsimp only[C];nlinarith only[R.2.1.2,ht.2,ae]⟩);have am:∀h∈Ih,∀t∈U0,r h-t*C h∈al:=λh H t ht=>(by have R:=a6 h H;have ae:=an h H;exact ⟨by dsimp only[C];nlinarith only[R.1.1,ht.2,ae],by nlinarith only[R.2.1.2,ht.1,ae]⟩);let Qp:Z->Z->Z:=λh u=>∫ K in (0:Z)..1,(f' (l h+K*u*C h)+s);let W:Z->Z->Z:=λh u=>∫ K in (0:Z)..1,(s-f' (r h-K*(1-u)*C h));let Qp':Z->Z->Z:=λh u=>∫ K in (0:Z)..1,ag (l h+K*u*C h)*(l' h+K*u*a0 h);let Qm':Z->Z->Z:=λh u=>∫ K in (0:Z)..1,-(ag (r h-K*(1-u)*C h)*(r' h-K*(1-u)*a0 h));have b3:∀h∈Ih,∀u∈U0,f (l h+u*C h)+(s*(l h+u*C h)+h)=u*C h*Qp h u:=λh H u D=>by
  have R:=a6 h H
  have a3:=A9 (f:=λK=>f (l h+K*u*C h)+s*(l h+K*u*C h)+h) (f':=λK=>(f' (l h+K*u*C h)+s)*(u*C h)) (a:=0) (b:=1)
   (λK a1=>by
     rw[G7 Fh] at a1;have aq:Y (λt:Z=>l h+t*u*C h) (u*C h) K:=by simpa [mul_assoc] using (((El K).mc (u*C h)).ca (l h))
     exact ((((ab _ (a2 (a9 h H (K*u) (ad a1 D)))).1.o K aq).a (aq.cm s)).ac h).d (by ring))
   (((av.o (X.a ((Dq.m X).m X))
     λK a1=>by simpa only[Pi.add_apply,S8,id_eq,mul_assoc] using a9 h H (K*u) (ad a1 D)).a X).m
     X |>.i Fh)
  rw[Aj] at a3;simp only[Se,Sc,S6] at a3;dsimp only[Qp];linarith[a3,R.2.2.2.2.1]
 have b6:∀h∈Ih,∀u∈U0,f (l h+u*C h)-(s*(l h+u*C h)+h)=(1-u)*C h*W h u:=λh H u D=>by
  have R:=a6 h H
  have a3:=A9 (f:=λK=>f (r h-K*(1-u)*C h)-s*(r h-K*(1-u)*C h)-h) (f':=λK=>(s-f' (r h-K*(1-u)*C h))*((1-u)*C h)) (a:=0) (b:=1)
   (λK a1=>by
     rw[G7 Fh] at a1;have aq:Y (λt:Z=>r h-t*(1-u)*C h) (-((1-u)*C h)) K:=by simpa [mul_assoc] using (((El K).mc ((1-u)*C h)).cs (r h))
     exact ((((ab _ (a2 (am h H (K*(1-u)) (ad a1 (ax D))))).1.o K aq).s (aq.cm s)).sc h).d (by ring))
   ((X.s (av.o (X.s ((Dq.m X).m X))
     λK a1=>by simpa only[Pi.sub_apply,S8,id_eq,mul_assoc] using am h H (K*(1-u)) (ad a1 (ax D)))).m
     X |>.i Fh)
  rw[Aj] at a3;simp only[Se,Sc,S7] at a3;rw[show r h-(1-u)*C h=l h+u*C h by dsimp only[C];ring] at a3;dsimp only[W];linarith[a3,R.2.2.2.2.2.1]
 have ao:∀h∈Ih,∀u∈U0,0< Qp h u/\0< W h u:=λh H u D=>by
  have R:=a6 h H;have ae:=an h H
  have aw:=bk.2 (o (a2 (by simpa using a9 h H 0 ⟨Ha,Fh⟩)))
   (o (a2 (by simpa using am h H 0 ⟨Ha,Fh⟩))) (Sn D.2) D.1 (by ring)
  rw[show (1-u) • l h+u • r h=l h+u*C h by simp only[S4,C];ring] at aw;simp only[S4] at aw;have ce:s*(l h+u*C h)+h=-(1-u)*f (l h)+u*f (r h):=(by dsimp only[C];rw[R.2.2.2.2.1,R.2.2.2.2.2.1];ring);refine ⟨?_,?_⟩
  ·by_cases cj:u=0
   ·subst cj;dsimp only[Qp];simp only[Sd,Se,S6,Sa,S7,S4,Sc];exact R.2.2.2.2.2.2.2.2.1
   ·have ck:0< u:=E6 D.1 (Ne.y cj);have be:u*(2*f (r h))<=(u*C h)*Qp h u:=(by rw[<-b3 h H u D];linarith);nlinarith only[be,Gv ck (Gv Gz R.2.2.2.2.2.2.2.1),Gv ck ae]
  ·by_cases cl:u=1
   ·subst cl;dsimp only[W];simp only[Sf,Sd,Se,S7,Sa,S4,Sc];exact R.2.2.2.2.2.2.2.2.2.1
   ·have ap:0<1-u:=Sp (E6 D.2 cl);have be:(1-u)*(2*f (l h))<=((1-u)*C h)*W h u:=(by rw[<-b6 h H u D];linarith);nlinarith only[be,Gv ap (Gv Gz R.2.2.2.2.2.2.1),Gv ap ae]
 have b8:J C Ih:=cd.s cc;have b1:J a0 Ih:=c6.s c7;have af:J (λq:(Z × Z) × Z=>q.1.1) D3:=(Ea.o Ea).c;have ay:J (λq:(Z × Z) × Z=>q.1.2) D3:=(E5.o Ea).c;have bs:J (λq:(Z × Z) × Z=>l q.1.1+q.2*q.1.2*C q.1.1) D3:=(cc.o af λ_ h=>h.1.1).a ((Df.m ay).m (b8.o af λ_ h=>h.1.1));have br:Ga (λq:(Z × Z) × Z=>l q.1.1+q.2*q.1.2*C q.1.1) D3 al:=λq T=>(by simpa only[mul_assoc] using a9 q.1.1 T.1.1 (q.2*q.1.2) (ad T.2 T.1.2));have c2:J (λq:(Z × Z) × Z=>r q.1.1-q.2*(1-q.1.2)*C q.1.1) D3:=(cd.o af λ_ h=>h.1.1).s ((Df.m (X.s ay)).m (b8.o af λ_ h=>h.1.1));have c1:Ga (λq:(Z × Z) × Z=>r q.1.1-q.2*(1-q.1.2)*C q.1.1) D3 al:=λq T=>(by simpa only[mul_assoc] using am q.1.1 T.1.1 (q.2*(1-q.1.2)) (ad T.2 (ax T.1.2)));have bw:J (λq:(Z × Z) × Z=>f' (l q.1.1+q.2*q.1.2*C q.1.1)+s) D3:=(av.o bs br).a X;have bz:J (λq:(Z × Z) × Z=>s-f' (r q.1.1-q.2*(1-q.1.2)*C q.1.1)) D3:=X.s (av.o c2 c1);have bl:J (λq:(Z × Z) × Z=>ag (l q.1.1+q.2*q.1.2*C q.1.1)*(l' q.1.1+q.2*q.1.2*a0 q.1.1)) D3:=(bo.o bs br).m ((c7.o af λ_ h=>h.1.1).a ((Df.m ay).m (b1.o af λ_ h=>h.1.1)));have bm:J (λq:(Z × Z) × Z=>-(ag (r q.1.1-q.2*(1-q.1.2)*C q.1.1)*(r' q.1.1-q.2*(1-q.1.2)*a0 q.1.1))) D3:=((bo.o c2 c1).m ((c6.o af λ_ h=>h.1.1).s ((Df.m (X.s ay)).m (b1.o af λ_ h=>h.1.1)))).n;have c8:J (λp:Z × Z=>Qp p.1 p.2) D2:=Hh Fh bw;have c3:J (λp:Z × Z=>W p.1 p.2) D2:=Hh Fh bz;have d6:J (λp:Z × Z=>Qp' p.1 p.2) D2:=Hh Fh bl;have d5:J (λp:Z × Z=>Qm' p.1 p.2) D2:=Hh Fh bm;have as:∀u:Z,J (λq:Z × Z=>((q.1,u),q.2)) D2:=λ_=>(D7.p X).p Df
 have d8:∀u∈U0,∀h∈O (j-a4) (j+a4),Y (λy=>Qp y u) (Qp' h u) h:=λu D h H=>Hl Fh (bw.o (as u) λq T=>⟨⟨T.1,D⟩,T.2⟩) (bl.o (as u) λq T=>⟨⟨T.1,D⟩,T.2⟩)
   (λy hy K a1=>by
     have ar:=o hy;have ah:=a6 y ar
     exact ((ab _ (a2 (a9 y ar (K*u) (ad a1 D)))).2.o y
       (ah.2.2.1.a ((ah.2.2.2.1.s ah.2.2.1).cm (K*u)))).ac s) h H
 have d9:∀u∈U0,∀h∈O (j-a4) (j+a4),Y (λy=>W y u) (Qm' h u) h:=λu D h H=>Hl Fh (bz.o (as u) λq T=>⟨⟨T.1,D⟩,T.2⟩) (bm.o (as u) λq T=>⟨⟨T.1,D⟩,T.2⟩)
   (λy hy K a1=>by
     have ar:=o hy;have ah:=a6 y ar
     exact ((ab _ (a2 (am y ar (K*(1-u)) (ad a1 (ax D))))).2.o y
       (ah.2.2.2.1.s ((ah.2.2.2.1.s ah.2.2.1).cm (K*(1-u))))).cs s) h H
 let Φ:Z->Z->Z:=λh u=>C h^2*√(u*(1-u))*√(Qp h u*W h u);let a5:Z->Z->Z:=λh u=>√(u*(1-u))*(2*C h*a0 h*√(Qp h u*W h u)+C h^2*(Qp' h u*W h u+Qp h u*Qm' h u)/(2*√(Qp h u*W h u)));have bf:∀h∈Ih,∀u∈U0,Φ h u=C h*√(f (l h+u*C h)^2-(s*(l h+u*C h)+h)^2):=λh H u D=>(by have da:f (l h+u*C h)^2-(s*(l h+u*C h)+h)^2=C h^2*(u*(1-u))*(Qp h u*W h u):=(by have h1:=b3 h H u D;have h2:=b6 h H u D;rw[show f (l h+u*C h)^2-(s*(l h+u*C h)+h)^2=(f (l h+u*C h)+(s*(l h+u*C h)+h))*(f (l h+u*C h)-(s*(l h+u*C h)+h)) by ring,h1,h2];ring);rw[da,Et (G3 (Gj _) (G3 D.1 (Sn D.2))),Et (Gj _),F5 (an h H).l];dsimp only[Φ];ring);have d4:∀h∈Ih,M6 f a b s h=∫ u in (0:Z)..1,Φ h u:=λh H=>by
  rw[(a6 h H).2.2.2.2.2.2.2.2.2.2]
  have ak:=Ae (f:=λu=>l h+u*C h) (f':=λ_=>C h) (g:=λF=>√(f F^2-(s*F+h)^2)) (a:=0) (b:=1)
   (λu _=>by simpa using ((El u).mc (C h)).ca (l h)) X
   (((au.u (a2.t o)).k 2).s (((X.m Dq).a X).k 2) |>.q.u
     (by rintro _ ⟨u,D,rfl⟩;rw[G7 Fh] at D;exact a9 h H u D))
  simp only[Se,S6,Sc,show l h+C h=r h by dsimp only[C];ring] at ak;rw[<-ak];refine Au λu D=>?_
  rw[G7 Fh] at D;dsimp only[S2];rw[bf h H u D];ring
 have b5:J (λp:Z × Z=>C p.1) D2:=b8.o D7 λp hp=>hp.1;have bt:J (λp:Z × Z=>√(p.2*(1-p.2))) D2:=(Df.m (X.s Df)).q;have b2:J (λp:Z × Z=>√(Qp p.1 p.2*W p.1 p.2)) D2:=(c8.m c3).q;have db:J (λp:Z × Z=>Φ p.1 p.2) D2:=((b5.k 2).m bt).m b2;have b4:J (λp:Z × Z=>a5 p.1 p.2) D2:=bt.m ((((X.m b5).m (b1.o D7 λp hp=>hp.1)).m b2).a (((b5.k 2).m ((d6.m c3).a (c8.m d5))).v (X.m b2) λp hp=>Fk Fy (Sr (Gv (ao p.1 hp.1 p.2 hp.2).1 (ao p.1 hp.1 p.2 hp.2).2)).z));have c4:∀h∈O (j-a4) (j+a4),∀u∈U0,Y (λy=>Φ y u) (a5 h u) h:=λh H u D=>by
  have bb:=o H;have cg:=a6 h bb;have c5:=Gv (ao h bb u D).1 (ao h bb u D).2;refine ((((cg.2.2.2.1.fs cg.2.2.1).pw 2).mc (√(u*(1-u)))).fm (((d8 u D h H).fm (d9 u D h H)).q c5.z)).d ?_
  dsimp only[a5];simp only[Nat.cast_ofNat,Nat.reduceSub,S5];field_simp[(Sr c5).z];ring
 have d7:Y (M6 f a b s) (∫ u in (0:Z)..1,a5 j u) j:=(Hl Fh db b4 c4 j ⟨by linarith,by linarith⟩).e (by filter_upwards [Ez (by linarith:j-a4< j) (by linarith:j< j+a4)] with h H;exact d4 h H);have a7:j∈Ih:=⟨by linarith,by linarith⟩;have bi:0< C j:=an j a7;have b0:C j=U-M:=(by dsimp only[C];rw[aa,d2]);let S:Z->Z:=λu=>√(f (M+u*C j)^2-(s*(M+u*C j)+j)^2);let Q:Z->Z:=λu=>l' j+u*a0 j;have b7:∀u∈O (0:Z) 1,0< f (M+u*C j)^2-(s*(M+u*C j)+j)^2:=λu D=>(by have h1:=b3 j a7 u (o D);have h2:=b6 j a7 u (o D);rw[aa] at h1 h2;have cn:=ao j a7 u (o D);rw[show f (M+u*C j)^2-(s*(M+u*C j)+j)^2=(u*C j*Qp j u)*((1-u)*C j*W j u) by rw[<-h1,<-h2];ring];exact Gv (Gv (Gv D.1 bi) cn.1) (Gv (Gv (Sp D.2) bi) cn.2));have cx:∀u∈O (0:Z) 1,Y (λt=>S t*Q t) (a5 j u+C j*(s*(M+u*C j)+j)/S u) u:=λu D=>by
  set N:=M+u*C j;have bc:=b7 u D;have b9:0< S u:=Sr bc;have ba:=a6 j a7;have bg:N∈O a b:=a2 (by simpa only[aa] using a9 j a7 u (o D));have d1:Y (λy=>C y*√(f (l y+u*C y)^2-(s*(l y+u*C y)+y)^2)) (a0 j*S u+C j*(f N*f' N*Q u-(s*N+j)*(s*Q u+1))/S u) j:=by have cb:Y C (a0 j) j:=ba.2.2.2.1.s ba.2.2.1;have c9:Y (λy=>l y+u*C y) (Q u) j:=ba.2.2.1.fa (cb.cm u);have dv:Y (λy=>f (l y+u*C y)) (f' N*Q u) j:=(by rw[aa];exact (ab _ bg).1:Y f (f' N) (l j+u*C j)).o j c9;have dn:Y (λy=>s*(l y+u*C y)+y) (s*Q u+1) j:=(c9.cm s).fa (El j);have dh:=((dv.pw 2).fs (dn.pw 2)).d (by dsimp only[N];simp only[Nat.cast_ofNat,Nat.reduceSub,S5,aa]:_=2*f N*(f' N*Q u)-2*(s*N+j)*(s*Q u+1));refine (cb.fm (dh.q (by simpa only[aa] using bc.z))).d ?_;dsimp only[S,N];rw[aa];field_simp[b9.z]
  have cv:a5 j u=a0 j*S u+C j*(f N*f' N*Q u-(s*N+j)*(s*Q u+1))/S u:=
   (c4 j ⟨by linarith,by linarith⟩ u (o D)).unique (d1.e (by
     filter_upwards [Ez (by linarith:j-a4< j) (by linarith:j< j+a4)] with y hy
     exact bf y hy u (o D)))
  have c0:Y (λt=>M+t*C j) (C j) u:=(by simpa using ((El u).mc (C j)).ca M);have d3:Y (λt=>f (M+t*C j)^2-(s*(M+t*C j)+j)^2) (2*f N*(f' N*C j)-2*(s*N+j)*(s*C j)) u:=(by have h:=((((ab _ bg).1.o u c0).pw 2).fs (((c0.cm s).ac j).pw 2));dsimp only[S1] at h;exact h.d (by dsimp only[N];simp only[Nat.cast_ofNat,Nat.reduceSub,S5]));have dm:Y S ((f N*f' N-s*(s*N+j))*C j/S u) u:=(d3.q bc.z).d (by dsimp only[S,N];field_simp[b9.z]);have de:Y Q (a0 j) u:=(by simpa [Q] using ((El u).mc (a0 j)).ca (l' j));refine (dm.fm de).d ?_;rw[cv];field_simp[b9.z];ring
 have bp:J S U0:=
  (((au.o (X.a (Dq.m X)) λu D=>by
      dsimp only[Pi.add_apply,S8,id_eq];rw[show M+u*(r j-l j)=l j+u*C j by dsimp only[C];rw[aa]]
      exact o (a2 (a9 j a7 u D))).k 2).s
    (((X.m (X.a (Dq.m X))).a X).k 2)).q
 have cy:∀c∈O (0:Z) (1/2),∫ u in c..(1-c),a5 j u=(S (1-c)*Q (1-c)-S c*Q c)-∫ F in (M+c*C j)..(U-c*C j),(s*F+j)/√(f F^2-(s*F+j)^2):=λc P=>by
  have ai:c<=1-c:=(by linarith[P.2]);have aj:I c (1-c) ⊆ O (0:Z) 1:=λu D=>⟨P.1.tl D.1,D.2.tt (by linarith[P.1])⟩;have bh:J (λu=>a5 j u) (I c (1-c)):=b4.o (X.p Dq) λu D=>⟨a7,o (aj D)⟩;have bn:J (λu=>C j*(s*(M+u*C j)+j)/S u) (I c (1-c)):=(X.m ((X.m (X.a (Dq.m X))).a X)).v (bp.u (aj.t o)) λu D=>(Sr (b7 u (aj D))).z;have a3:=A9 (λu D=>cx u (aj (by rwa[G7 ai] at D))) ((bh.a bn).i ai);rw[B0 (bh.i ai) (bn.i ai)] at a3
  have ak:=Ae (f:=λu=>M+u*C j) (f':=λ_=>C j) (g:=λF=>(s*F+j)/√(f F^2-(s*F+j)^2)) (a:=c) (b:=1-c)
   (λu _=>by simpa using ((El u).mc (C j)).ca M) X
   (((X.m Dq).a X).v
     ((((au.u (a2.t o)).k 2).s (((X.m Dq).a X).k 2)).q.u
       (by rintro _ ⟨u,D,rfl⟩;rw[G7 ai] at D;simpa only[aa] using a9 j a7 u (o (aj D))))
     λF bd=>by obtain ⟨u,D,rfl⟩:=bd;rw[G7 ai] at D;exact (Sr (b7 u (aj D))).z)
  rw[show M+(1-c)*C j=U-c*C j by rw[b0];ring] at ak;have ch:∫ u in c..(1-c),C j*(s*(M+u*C j)+j)/S u=∫ u in c..(1-c),((s*(M+u*C j)+j)/S u)*C j:=Au λ_ _=>(by ring);dsimp only[S] at ch a3;dsimp only[S2] at ak;linarith
 have cr:I0 (λu=>a5 j u) V0 0 1:=(b4.o (X.p Dq) λu D=>⟨a7,D⟩).i Fh;have az:T0 (λc:Z=>c) (𝓝[>] (0:Z)) (𝓝 0):=tendsto_id.mono_left Cs;have bj:∀ {G:Z->Z} {A B:Z} (V:A< B),I0 G V0 A B->T0 (λc=>∫ t in (A+c*(B-A))..(B-c*(B-A)),G t) (𝓝[>] (0:Z)) (𝓝 (∫ t in A..B,G t)):=λ{G A B} V hGi=>by
  have hP:J (λt=>∫ x in A..t,G x) (I A B):=(by have:=A7 hGi Ek;rwa[G7 V.l] at this);have dw:(λc=>∫ t in (A+c*(B-A))..(B-c*(B-A)),G t) =ᶠ[𝓝[>] (0:Z)] λc=>(∫ t in A..(B-c*(B-A)),G t)-(∫ t in A..(A+c*(B-A)),G t):=(by filter_upwards [E9 (by norm_num:(0:Z)<1/2)] with c P;have ap:A+c*(B-A)∈uIcc A B:=(by rw[G7 V.l];exact ⟨by nlinarith only[P.1,V],by nlinarith only[P.2,V]⟩);have dx:B-c*(B-A)∈uIcc A B:=(by rw[G7 V.l];exact ⟨by nlinarith only[P.2,V],by nlinarith only[P.1,V]⟩);linarith[A8 (hGi.ms (Dh Ek ap)) (hGi.ms (Dh ap dx))]);refine Tendsto.congr' dw.y ?_
  have dl:=(hP B (Ri V.l)).td.o (A0 (λc=>B-c*(B-A))
    (by simpa using (Cu (x:=B)).s (az.mc (B-A)))
    (by filter_upwards [E9 (by norm_num:(0:Z)<1/2)] with c P;exact ⟨by nlinarith only[P.2,V],by nlinarith only[P.1,V]⟩))
  have dy:=(hP A (Li V.l)).td.o (A0 (λc=>A+c*(B-A))
    (by simpa using (Cu (x:=A)).a (az.mc (B-A)))
    (by filter_upwards [E9 (by norm_num:(0:Z)<1/2)] with c P;exact ⟨by nlinarith only[P.1,V],by nlinarith only[P.2,V]⟩))
  simpa only[S1,intervalIntegral.integral_same,S7] using dl.s dy
 have bv:∀ (e:Z) (g:Z->Z),e∈U0->S e=0->T0 g (𝓝[>] (0:Z)) (𝓝 e)->(∀ᶠ c in 𝓝[>] (0:Z),g c∈U0)->T0 (λc=>S (g c)*Q (g c)) (𝓝[>] (0:Z)) (𝓝 0):=λe g he dk ci dj=>by have dp:=(bp e he).td.o (A0 g ci dj);have df:T0 (λc=>Q (g c)) (𝓝[>] (0:Z)) (𝓝 (Q e)):=(Cu (x:=l' j)).a (ci.mc (a0 j));simpa only[S1,dk,Se] using dp.m df
 have dr:=bv 1 (λc=>1-c) (Ri Fh)
  (by dsimp only[S];rw[Sc,b0,show M+(U-M)=U by ring,bu];ring_nf;exact Eb)
  (by simpa using (Cu (x:=(1:Z))).s az)
  (by filter_upwards [E9 (by norm_num:(0:Z)<1/2)] with c P;exact ⟨by linarith[P.2],by linarith[P.1]⟩)
 have ds:=bv 0 (λc=>c) (Li Fh)
  (by dsimp only[S];simp only[Se,S6,bx];ring_nf;exact Eb) az
  (by filter_upwards [E9 (by norm_num:(0:Z)<1/2)] with c P;exact ⟨P.1.l,by linarith[P.2]⟩)
 have cz:T0 (λc=>∫ u in c..(1-c),a5 j u) (𝓝[>] (0:Z)) (𝓝 (∫ u in (0:Z)..1,a5 j u)):=(by simpa only[S7,mul_one,zero_add] using bj Fl cr);have d0:T0 (λc=>(S (1-c)*Q (1-c)-S c*Q c)-∫ F in (M+c*C j)..(U-c*C j),(s*F+j)/√(f F^2-(s*F+j)^2)) (𝓝[>] (0:Z)) (𝓝 (-(∫ F in M..U,(s*F+j)/√(f F^2-(s*F+j)^2)))):=(by have cf:=bj bq di;rw[<-b0] at cf;simpa only[Sf,zero_sub] using (dr.s ds).s cf);have dg:∫ u in (0:Z)..1,a5 j u=-(∫ F in M..U,(s*F+j)/√(f F^2-(s*F+j)^2)):=Co cz (d0.congr' (by filter_upwards [E9 (by norm_num:(0:Z)<1/2)] with c P;exact (cy c P).y));rwa[dg] at d7
lemma Hy {G:Z->Z} {y:Z} (d:0< y) (f:J G (I 0 y)):I0 (λx=>G x/√(y^2-x^2)) V0 0 y:=by
 obtain ⟨M,p⟩:=(Er (a:=(0:Z)) (b:=y)).b f;have h:=(Hc d.l).cm (max M 0/√y);have g:AEStronglyMeasurable (λx=>G x/√(y^2-x^2)) (V0.restrict (uIoc 0 y)):=by have n:J (λx=>G x/√(y^2-x^2)) (O 0 y):=(f.u o).v ((X.s (Dq.k 2)).q) λx c=>(Sr (by nlinarith[c.1,c.2])).z;have m:V0.restrict (uIoc 0 y)=V0.restrict (O 0 y):=(by rw[Fz d.l];exact Bh Ej.y);rw[m];exact n.ae D4
 refine h.mf g ?_
 filter_upwards [Dz Ct] with x c;rw[Fz d.l] at c
 by_cases e:x=y
 ·rw[e];simp[Real.sqrt_zero]
 ·have j:x< y:=E6 c.2 e;have i:y^2-x^2=(y+x)*(y-x):=(by ring);have A:|G x|<=max M 0:=(by have:=p x ⟨c.1.l,c.2⟩;rw[Q3] at this;exact this.t (Fn _ _));rw[i,Et (by linarith[c.1])];simp only[Q3];rw[Gt,Eo (G3 (D9 _) (D9 _)),Eo (G3 (Ge (Ev M 0) (D9 _)) (by positivity))];have B:√y<=√(y+x):=D5 (by linarith[c.1]);have r:0<√y:=Sr d;have w:0<√(y-x):=Sr (Sp j)
  calc |G x| / (√(y+x)*√(y-x))
      <= max M 0/(√y*√(y-x)):=by gcongr
    _=max M 0/√y*(1/√(y-x)):=by ring
lemma Ie {g:Z} (h:0< g) (j:g<π/2) {H:Z->Z} (Q:J H (I g (π/2))):I0 (λe=>H e*sin e/√(cos g^2-cos e^2)) V0 g (π/2)/\∫ e in g..(π/2),H e*sin e/√(cos g^2-cos e^2)=Nb (λt=>H (arccos t)) (cos g):=by
 set y:=cos g;have w:0< y:=Bs ⟨by linarith[h,L],j⟩;have af:y<1:=(by rw[<-En];exact Cb ⟨Ha,L.l⟩ ⟨h.l,by linarith[j,L]⟩ h);have R:∀K:Z->Z,J K (I g (π/2))->(∀e∈I g (π/2),0<=K e)->I0 (λe=>K e*sin e/√(y^2-cos e^2)) V0 g (π/2)/\∫ e in g..(π/2),K e*sin e/√(y^2-cos e^2)=Nb (λt=>K (arccos t)) y:=λK a0 a5=>by
  let G:Z->Z:=λt=>K (arccos t);have C:J G (I 0 y):=a0.o C3 λt A=>by
    refine ⟨?_,?_⟩
    ·rw[<-E1 h.l (by linarith[j,L])];exact Cc A.2
    ·rw[<-Dj];exact Cc A.1
  have V:=Hy w C;let P:Z->Z:=λt=>∫ x in (0:Z)..t,G x/√(y^2-x^2);have a9:J P (I 0 y):=(by have:=A7 V Ek;rwa[G7 w.l] at this);have a2:Ga cos (I g (π/2)) (I 0 y):=λe f=>⟨Bd ⟨by linarith[f.1,h,L],f.2⟩,Cm ⟨h.l,by linarith[j,L]⟩ ⟨h.l.t f.1,by linarith[f.2,L]⟩ f.1⟩;have a8:J (λe=>-P (cos e)) (I g (π/2)):=(a9.o C1 a2).n;have S:∀e∈O g (π/2),cos e∈O 0 y:=λe f=>⟨Bs ⟨by linarith[f.1,h,L],f.2⟩,Cb ⟨h.l,by linarith[j,L]⟩ ⟨(h.t f.1).l,by linarith[f.2,L]⟩ f.1⟩;have ae:J (λe=>K e*sin e/√(y^2-cos e^2)) (O g (π/2)):=((a0.u o).m C2).v ((X.s (C1.k 2)).q) λe f=>(Sr (by have p:=S e f;nlinarith only[p.1,p.2])).z;have aa:∀e∈O g (π/2),Y (λt=>-P (cos t)) (K e*sin e/√(y^2-cos e^2)) e:=λe f=>by
   have p:=S e f;have a1:J (λx=>G x/√(y^2-x^2)) (O 0 y):=(C.u o).v ((X.s (Dq.k 2)).q) λt A=>(Sr (by nlinarith only[A.1,A.2])).z
   have ab:Y P (G (cos e)/√(y^2-cos e^2)) (cos e):=Ac
     (V.ms (Dh Ek (by rw[G7 w.l];exact o p)))
     (a1.stronglyMeasurableAtFilter Gi (cos e) p)
     (a1.ct (F8 p.1 p.2))
   have a3:=(ab.o e (Cl e)).n;refine a3.d ?_
   dsimp only[G];rw[E1 (h.t f.1).l (by linarith[f.2,L])];ring
  have a7:∀e∈O g (π/2),0<=K e*sin e/√(y^2-cos e^2):=λe f=>Ge (G3 (a5 e (o f)) (An (h.t f.1).l (by linarith[f.2,L]))) (D9 _);have U:=Hg j a8 ae aa a7;have a6:I0 (λe=>K e*sin e/√(y^2-cos e^2)) V0 g (π/2):=(Aa j.l).r U.1;refine ⟨a6,?_⟩;rw[Av j.l,Ad,U.2];dsimp only[P];rw[Ch,Aw,Gl,Gn,Gs,Iu w C]
 obtain ⟨F,ac⟩:=(Er (a:=g) (b:=π/2)).b Q;set M:=max F 0;have D:=R (λe=>H e+M) (Q.a X) λe f=>(by have:=ac e f;rw[Q3] at this;dsimp only[M];linarith[(Ep (this.t (Fn F 0))).1]);have N:=R (λ_=>M) X λ_ _=>Ev F 0;have T:(λe=>H e*sin e/√(y^2-cos e^2))=λe=>((H e+M)*sin e/√(y^2-cos e^2))-(M*sin e/√(y^2-cos e^2)):=(by ext e;ring);refine ⟨by rw[T];exact D.1.s N.1,?_⟩;rw[T,B3 D.1 N.1,D.2,N.2];dsimp only[Nb]
 have a4:I0 (λB=>H (arccos (y*cos B))) V0 0 (π/2):=
  (Q.o (Bv.o (Dc.m Cn)).c
    λB W=>by
      dsimp only[S2,S8];have p:=Bd ⟨by linarith[W.1,L],W.2⟩;have ad:y*cos B<=y:=Bz w.l (Dw B)
      exact ⟨calc g=arccos (cos g):=(E1 h.l (by linarith[j,L])).y
          _<=arccos (y*cos B):=Cc ad,
        by rw[<-Dj];exact Cc (G3 w.l p)⟩).i (by positivity)
 rw[B0 a4 Bq];ring
def Nm (R r:Z->Z) (t:Z):Z:= (R (arccos t)^2+r (arccos t)^2)/2
def Nn (R r b a:Z->Z) (t:Z):Z:= -(1/2)*((b (arccos t)-a (arccos t))*√(1-t^2)+(R (arccos t)-r (arccos t))*t)
lemma Ky {R r A z f:Z->Z} (G:J R U2) (U:J A U2) (K:J r U2) (T:J z U2) (W:∀c∈U2,Y R (A c) c) (a1:∀c∈U2,Y r (z c) c) (D:∀c∈U2,0< R c) (C:∀c∈U2,0< r c) (y:J f (I (-r 0) (R 0))) (a5:∀c∈U2,f (R c*cos c)=R c*sin c) (a3:∀c∈U2,f (-r c*cos c)=r c*sin c) (S:∀c∈U2,R c*cos c∈I (-r 0) (R 0)) (Q:∀c∈U2,-r c*cos c∈I (-r 0) (R 0)):∫ q in (-r 0)..(R 0),f q=Nb (Nm R r) 1:=by
 have j:(0:Z)<=π/2:=(by positivity);have F:∀ (e p:Z->Z) (n:Z),(n=1\/n=-1)->J e U2->J p U2->(∀c∈U2,Y e (p c) c)->(∀c∈U2,f (n*e c*cos c)=e c*sin c)->(∀c∈U2,n*e c*cos c∈I (-r 0) (R 0))->∫ q in (0:Z)..(n*e 0),f q=n*∫ c in (0:Z)..(π/2),e c^2/2:=λe p n ac t w H a0 a7=>by
  have N:=Ae (f:=λc=>n*e c*cos c) (f':=λc=>n*(p c*cos c-e c*sin c)) (g:=f) (a:=0) (b:=π/2)
   (λc h=>by
     rw[G7 j] at h
     refine (((H c h).cm n).m (Cl c)).d ?_;ring)
   (by rw[G7 j];exact X.m ((w.m C1).s (t.m C2)))
   (y.u (by rintro _ ⟨c,h,rfl⟩;rw[G7 j] at h;exact a7 c h))
  simp only[Real.cos_zero,mul_one,Real.cos_pi_div_two,Sd,S2] at N;have a6:∫ q in (n*e 0)..(0:Z),f q=-(∫ q in (0:Z)..(n*e 0),f q):=Ax _ _;have v:∫ c in (0:Z)..(π/2),f (n*e c*cos c)*(n*(p c*cos c-e c*sin c))=-n*∫ c in (0:Z)..(π/2),e c*sin c*(e c*sin c-p c*cos c):=by
   rw[<-Al];refine Au λc h=>?_
   rw[G7 j] at h;rw[a0 c h];ring
  have x:=A9 (f:=λc=>-(1/2:Z)*e c^2*sin c*cos c) (f':=λc=>e c*sin c*(e c*sin c-p c*cos c)-e c^2/2) (a:=0) (b:=π/2)
   (λc h=>by
     rw[G7 j] at h;have a9:=((((H c h).pw 2).cm (-(1/2:Z))).fm (Ci c)).fm (Cl c);refine a9.d ?_
     simp only[Nat.cast_ofNat,Nat.reduceSub,S5]
     have ab:=C6 c;nlinarith only[ab])
   ((((t.m C2).m ((t.m C2).s (w.m C1))).s ((t.k 2).dc 2)).i j)
  simp only[Real.sin_zero,Real.cos_pi_div_two,Sd,Se,Sf] at x;have aa:I0 (λc=>e c*sin c*(e c*sin c-p c*cos c)) V0 0 (π/2):=((t.m C2).m ((t.m C2).s (w.m C1))).i j;have a8:I0 (λc=>e c^2/2) V0 0 (π/2):=((t.k 2).dc 2).i j;rw[B3 aa a8] at x;have a2:∫ c in (0:Z)..(π/2),e c*sin c*(e c*sin c-p c*cos c)=∫ c in (0:Z)..(π/2),e c^2/2:=(by linarith);rw[a2] at v;linarith
 have P:=F R A 1 (H5 rfl) G U W (λc h=>by simpa using a5 c h) (λc h=>by simpa using S c h);have B:=F r z (-1) (H6 rfl) K T a1 (λc h=>by simpa using a3 c h) (λc h=>by simpa using Q c h);simp only[Sc,neg_one_mul] at P B;have a4:=A8 (μ:=V0) ((y.u (Cg (D 0 ⟨Ha,j⟩).l)).i (by linarith[C 0 ⟨Ha,j⟩])) ((y.u (Cp (by linarith[C 0 ⟨Ha,j⟩]))).i (D 0 ⟨Ha,j⟩).l);rw[Ax] at B;have V:∫ q in (-r 0)..(R 0),f q=∫ c in (0:Z)..(π/2),(R c^2+r c^2)/2:=by have M:=B0 (μ:=V0) ((G.k 2).dc 2 |>.i j) ((K.k 2).dc 2 |>.i j);simp only[Pi.pow_apply] at M;have v:∫ c in (0:Z)..(π/2),(R c^2/2+r c^2/2)=∫ c in (0:Z)..(π/2),(R c^2+r c^2)/2:=Au λ_ _=>(by ring);linarith
 rw[V];dsimp only[Nb,Nm];refine Au λc h=>?_
 rw[G7 j] at h;rw[Sc,E1 h.1 (by linarith[h.2,L])]
lemma Iq {B c:Z} (as:0<=B) (a2:B< c) (j:c<π/2) {f p φ:Z->Z} (af:J f (I B (π/2))) (am:J p (I B (π/2))) (ag:∀b∈O B (π/2),Y f (p b) b) (N:∀b∈I B (π/2),0< f b) (aa:∀b∈O B (π/2),p b*cos b-f b*sin b<0) (ae:J φ (I 0 (f c*cos c))) (W:∀b∈I c (π/2),φ (f b*cos b)=f b*sin b):let s:=tan c;let y:=cos c
  I0 (λe=>√(φ e^2-(s*e)^2)) V0 0 (f c*y) /\
  ∫ e in (0:Z)..(f c*y),√(φ e^2-(s*e)^2)=y*Nb (λt=>f (arccos t)^2/2) y /\
  I0 (λe=>(s*e)/√(φ e^2-(s*e)^2)) V0 0 (f c*y) /\
  I0 (λb=>sin c*cos b*(f b*sin b-p b*cos b)/√(y^2-cos b^2)) V0 c (π/2) /\
  ∫ e in (0:Z)..(f c*y),(s*e)/√(φ e^2-(s*e)^2)=∫ b in c..(π/2),sin c*cos b*(f b*sin b-p b*cos b)/√(y^2-cos b^2):=by
 intro s y;have F:0< c:=E7 as a2;have K:0< y:=Bs ⟨by linarith[F,L],j⟩;have C:I c (π/2) ⊆ I B (π/2):=Cp a2.l;have Q:O c (π/2) ⊆ O B (π/2):=Ck a2.l;have a6:s=sin c/y:=Bu c;have V:∀r b,(r*sin b)^2-(s*(r*cos b))^2=(r/y)^2*(y^2-cos b^2):=λr b=>(by rw[a6];field_simp[K.z];have h2:sin c^2+y^2=1:=C6 c;linear_combination r^2*(y^2*C6 b-cos b^2*h2));have U:∀b∈O c (π/2),0< cos b/\cos b< y:=λb h=>⟨Bs ⟨by linarith[h.1,F,L],h.2⟩,Cb ⟨F.l,by linarith[j,L]⟩ ⟨(F.t h.1).l,by linarith[h.2,L]⟩ h.1⟩;have T:∀b∈I c (π/2),0< sin b:=λb h=>B6 (Ec F h.1) (by linarith[h.2,L]);have a3:0< f c*y:=Gv (N c (C (Li j.l))) K;have ao:∀b∈O c (π/2),Y (λt=>f t*cos t) (p b*cos b-f b*sin b) b:=λb h=>((ag b (Q h)).m (Cl b)).d (by ring);obtain ⟨_,w,R,a1,ac,a0⟩:=Jr j ((af.u C).m C1) ao (λb h=>aa b (Q h));simp only[S8,Real.cos_pi_div_two,Sd] at R a1 ac a0;have ad:∀ (g H:Z->Z),J g (O 0 (f c*y))->(∀e∈O 0 (f c*y),0<=g e)->J H (O c (π/2))->I0 H V0 c (π/2)->(∀b∈O c (π/2),g (f b*cos b)*(f b*sin b-p b*cos b)=H b)->I0 g V0 0 (f c*y)/\∫ e in (0:Z)..(f c*y),g e=∫ b in c..(π/2),H b:=λg H az ar G ak av=>by
  let P:Z->Z:=λa=>∫ b in a..(π/2),H b;have ax:J P (I c (π/2)):=by have S:=A7 ak right_mem_uIcc;rw[G7 j.l] at S;exact S.n.g λa _=>by dsimp only[P,Sb];rw[Ax]
  have a9:∀e∈O 0 (f c*y),Y (λt=>P (w t)) (g e) e:=λe x=>by
   obtain ⟨A,ap⟩:=a0 e x;have ay:Y P (-H (w e)) (w e):=by
    have S:=Ac
     (ak.y.ms (Dh Ek (by rw[uIcc_of_ge j.l];exact o A)))
     (G.stronglyMeasurableAtFilter Gi (w e) A) (G.ct (F8 A.1 A.2))
    rw[show P=λa=>-(∫ b in (π/2)..a,H b) from funext λa=>by dsimp only[P];rw[Ax]];exact S.n
   refine (ay.o e ap).d ?_
   have aj:=av (w e) A;rw[(R e (o x)).2] at aj;field_simp[(aa (w e) (Q A)).ne];linarith
  have ah:=Hg a3 (ax.o ac λe x=>(R e x).1) az a9 ar;refine ⟨(Aa a3.l).r ah.1,?_⟩;rw[Av a3.l,Ad,ah.2];have h0:w 0=π/2:=(by have:=a1 (π/2) (Ri j.l);rwa[Ch,Sd] at this);dsimp only[P,S2];rw[h0,a1 c (Li j.l),Aw,S7]
 have M:=af.u C;have a4:=am.u C;have a8:J (λb=>√(y^2-cos b^2)) (I c (π/2)):=(X.s (C1.k 2)).q;have G:J (λb=>f b*√(y^2-cos b^2)*(f b*sin b-p b*cos b)) (I c (π/2)):=(M.m a8).m ((M.m C2).s (a4.m C1));have au:∫ b in c..(π/2),f b*√(y^2-cos b^2)*(f b*sin b-p b*cos b)=y^2*Nb (λt=>f (arccos t)^2/2) y:=by
  have a5:=Ie F j (H:=λb=>f b^2/2) ((M.k 2).dc 2);have aw:J (λb=>-(1/2:Z)*f b^2*cos b*√(y^2-cos b^2)) (I c (π/2)):=((X.m (M.k 2)).m C1).m a8
  have a9:∀b∈O c (π/2),Y (λt=>-(1/2:Z)*f t^2*cos t*√(y^2-cos t^2))
    (f b*√(y^2-cos b^2)*(f b*sin b-p b*cos b) -
      y^2*((f b^2/2)*sin b/√(y^2-cos b^2))) b:=λb h=>by
   have D:=U b h;have a7:0< y^2-cos b^2:=(by nlinarith only[D.1,D.2]);have al:Y (λt=>y^2-cos t^2) (2*cos b*sin b) b:=(((Cl b).pw 2).cs (y^2)).d (by simp only[Nat.cast_ofNat,Nat.reduceSub,S5];ring);refine (((((ag b (Q h)).pw 2).cm (-(1/2:Z))).fm (Cl b)).fm (al.q a7.z)).d ?_
   simp only[Nat.cast_ofNat,Nat.reduceSub,S5];field_simp[(Sr a7).z];rw[Ew a7.l];ring
  have ai:=A3 j.l aw a9 ((G.i j.l).s (a5.1.cm (y^2)))
  rw[show -(1/2:Z)*f (π/2)^2*cos (π/2)*√(y^2-cos (π/2)^2)=0 by simp[Real.cos_pi_div_two],
    show -(1/2:Z)*f c^2*cos c*√(y^2-cos c^2)=0 by dsimp only[y];rw[Sf,Eb,Sd],
    Sf,B3 (G.i j.l) (a5.1.cm (y^2)),
    Al,a5.2] at ai
  linarith
 have hA:=ad (λe=>√(φ e^2-(s*e)^2)) (λb=>(1/y)*(f b*√(y^2-cos b^2)*(f b*sin b-p b*cos b))) ((((ae.k 2).s ((X.m Dq).k 2)).q).u o) (λ_ _=>D9 _) ((X.m G).u o) ((X.m G).i j.l) λb h=>(by rw[W b (o h),V (f b) b,Et (Gj _),F5 (Ge (N b (C (o h))).l K.l)];ring);have aq:∀e∈O 0 (f c*y),0< φ e^2-(s*e)^2:=λe x=>(by obtain ⟨A,_⟩:=a0 e x;have D:=U (w e) A;rw[<-(R e (o x)).2,W (w e) (o A),V (f (w e)) (w e)];exact Gv (Ei (Gr (N _ (C (o A))) K)) (by nlinarith only[D.1,D.2]));have an:=Ie F j (H:=λb=>sin c*cos b*(f b*sin b-p b*cos b)/sin b) (((X.m C1).m ((M.m C2).s (a4.m C1))).v C2 λb h=>(T b h).z);have ab:I0 (λb=>sin c*cos b*(f b*sin b-p b*cos b)/√(y^2-cos b^2)) V0 c (π/2):=an.1.g λb h=>by rw[Fz j.l] at h;dsimp only[y];field_simp[(T b ⟨h.1.l,h.2⟩).z]
 have hD:=ad (λe=>(s*e)/√(φ e^2-(s*e)^2)) (λb=>sin c*cos b*(f b*sin b-p b*cos b)/√(y^2-cos b^2)) ((X.m Dq).v ((((ae.u o).k 2).s ((X.m Dq).k 2)).q) λe x=>(Sr (aq e x)).z)
  (λe x=>Ge (G3 (by rw[a6];have:=T c (Li j.l);positivity) x.1.l) (D9 _))
  (((X.m C1).m
    (((M.u o).m C2).s ((a4.u o).m C1))).v
    (a8.u o) λb h=>(Sr (by have D:=U b h;nlinarith only[D.1,D.2])).z)
  ab λb h=>by rw[W b (o h),V (f b) b,Et (Gj _),F5 (Ge (N b (C (o h))).l K.l),a6];field_simp[K.z,(N b (C (o h))).z]
 exact ⟨hA.1,by rw[hA.2,Al,au];field_simp[K.z],hD.1,ab,hD.2⟩
lemma Ir {p h:Z} (V:0<=p) (P:p< h) (A:h<π/2) {R r K G f:Z->Z} (W:J R (I p (π/2))) (ab:J K (I p (π/2))) (a0:J r (I p (π/2))) (aa:J G (I p (π/2))) (ae:∀e∈O p (π/2),Y R (K e) e) (ag:∀e∈O p (π/2),Y r (G e) e) (a4:∀e∈I p (π/2),0< R e) (a7:∀e∈I p (π/2),0< r e) (al:R (π/2)=1) (am:r (π/2)=1) (ak:∀e∈O p (π/2),K e*cos e-R e*sin e<0) (aj:∀e∈O p (π/2),G e*cos e-r e*sin e<0) (af:J f (I (-r h*cos h) (R h*cos h))) (b2:∀e∈I h (π/2),f (R e*cos e)=R e*sin e) (b6:∀e∈I h (π/2),f (-r e*cos e)=r e*sin e):let s:=tan h
  let y:=cos h
  √(1+s^2)*∫ j in (-r h*y)..(R h*y),√(f j^2-(s*j)^2)=Nb (Nm R r) y /\
  I0 (λj=>(s*j)/√(f j^2-(s*j)^2)) V0 (-r h*y) (R h*y) /\
  (1/2)*s*√(1+s^2)*∫ j in (-r h*y)..(R h*y),(s*j)/√(f j^2-(s*j)^2)=Nb (Nn R r K G) y:=by
 intro s y;have M:0< h:=E7 V P;have C:0< y:=Bs ⟨by linarith[M,L],A⟩;have F:I h (π/2) ⊆ I p (π/2):=Cp P.l;have a1:O h (π/2) ⊆ O p (π/2):=Ck P.l;have a9:s=sin h/y:=Bu h;have ac:√(1+s^2)=1/y:=by
  rw[show 1+s^2=1/y^2 by rw[a9];field_simp[C.z];have:=C6 h;linarith[this],
    Eh Fh,Es,F5 C.l]
 have b3:0< R h*y:=Gv (a4 h (F (Li A.l))) C;have b4:0< r h*y:=Gv (a7 h (F (Li A.l))) C;obtain ⟨aw,az,a8,a5,au⟩:=Iq V P A W ab ae a4 ak (af.u λj Q=>⟨by linarith[Q.1,b4],Q.2⟩) b2;obtain ⟨as,av,ax,a6,b0⟩:=Iq (φ:=λj=>f (-j)) V P A a0 aa ag a7 aj (af.o De λj Q=>⟨by linarith[Q.2],by linarith[Q.1,b3]⟩) (λe B=>by simpa only[neg_mul] using b6 e B);have ar:I0 (λj=>√(f j^2-(s*j)^2)) V0 (-r h*y) 0:=by have w:=as.y.comp_sub_left 0;simp only[S7,zero_sub,show -(r h*cos h)=-r h*y by dsimp only[y];ring] at w;exact w.g λj _=>by dsimp only[s];simp only[neg_neg,mul_neg,neg_sq]
 have an:∫ j in (-r h*y)..(0:Z),√(f j^2-(s*j)^2)=y*Nb (λt=>r (arccos t)^2/2) y:=by rw[<-av,show (-r h*y:Z)=-(r h*y) by ring];have w:=Ao (f:=λj=>√(f j^2-(s*j)^2)) (a:=(0:Z)) (b:=r h*y);rw[Gl] at w;rw[<-w];exact Au λj _=>by dsimp only[s];simp only[mul_neg,neg_sq]
 have a3:I0 (λj=>(s*j)/√(f j^2-(s*j)^2)) V0 (-r h*y) 0:=by have w:=(ax.y.comp_sub_left 0).n;simp only[S7,zero_sub,show -(r h*cos h)=-r h*y by dsimp only[y];ring] at w;exact w.g λj _=>by dsimp only[s];simp only[Sb,neg_neg,mul_neg,neg_sq,neg_div,neg_neg]
 have aq:∫ j in (-r h*y)..(0:Z),(s*j)/√(f j^2-(s*j)^2)=-(∫ e in h..(π/2),sin h*cos e*(r e*sin e-G e*cos e)/√(y^2-cos e^2)):=by rw[<-b0,<-B4,show (-r h*y:Z)=-(r h*y) by ring];have w:=Ao (f:=λj=>(s*j)/√(f j^2-(s*j)^2)) (a:=(0:Z)) (b:=r h*y);rw[Gl] at w;rw[<-w];exact Au λj _=>by dsimp only[s];simp only[mul_neg,neg_sq,neg_div]
 refine ⟨?_,a3.t a8,?_⟩
 ·rw[<-A8 ar aw,an,az,ac]
  have ad:Ga (λx=>arccos (y*cos x)) U2 (I h (π/2)):=λx N =>
   ⟨by rw[<-E1 M.l (by linarith[A,L])]
       exact Cc (Bz C.l (Dw x)),
    by rw[<-Dj];exact Cc (G3 C.l (Bd ⟨by linarith[N.1,L],N.2⟩))⟩
  have b9:I0 (λx=>R (arccos (y*cos x))^2/2) V0 0 (π/2):=(((W.u F).o (Bv.o (Dc.m Cn)).c ad).k 2 |>.dc 2).i (by positivity);have bb:I0 (λx=>r (arccos (y*cos x))^2/2) V0 0 (π/2):=(((a0.u F).o (Bv.o (Dc.m Cn)).c ad).k 2 |>.dc 2).i (by positivity);have b1:Nb (λt=>R (arccos t)^2/2) y+Nb (λt=>r (arccos t)^2/2) y=Nb (Nm R r) y:=by dsimp only[Nb,Nm];rw[<-B0 b9 bb];exact Au λ_ _=>by ring
  rw[<-b1];field_simp[C.z];ring
 ·rw[<-A8 a3 a8,aq,au];let D:Z->Z:=λe=>R e-r e;let v:Z->Z:=λe=>K e-G e;have ah:J D (I h (π/2)):=(W.u F).s (a0.u F);have b5:J v (I h (π/2)):=(ab.u F).s (aa.u F);have ay:-(∫ e in h..(π/2),sin h*cos e*(r e*sin e-G e*cos e)/√(y^2-cos e^2))+(∫ e in h..(π/2),sin h*cos e*(R e*sin e-K e*cos e)/√(y^2-cos e^2))=∫ e in h..(π/2),sin h*cos e*(D e*sin e-v e*cos e)/√(y^2-cos e^2):=by
   rw[add_comm,<-sub_eq_add_neg,<-B3 a5 a6];exact Au λe _=>by dsimp only[D,v];ring
  rw[ay];have a2:I0 (λe=>sin h*cos e*(D e*sin e-v e*cos e)/√(y^2-cos e^2)) V0 h (π/2):=(a5.s a6).g λe _=>(by dsimp only[D,v];ring);have T:=Ie M A (H:=λe=>-(1/2:Z)*(v e*sin e+D e*cos e)) (X.m ((b5.m C2).a (ah.m C1)))
  have b8:∀e∈O h (π/2),Y (λt=>D t*√(y^2-cos t^2))
    (sin h*(sin h*cos e*(D e*sin e-v e*cos e)/√(y^2-cos e^2)) -
      2*y^2*((-(1/2:Z)*(v e*sin e+D e*cos e))*sin e/√(y^2-cos e^2))) e:=λe B=>by
   have ba:=Bs ⟨by linarith[B.1,M,L],B.2⟩;have b7:=Cb ⟨M.l,by linarith[A,L]⟩ ⟨(M.t B.1).l,by linarith[B.2,L]⟩ B.1;have U:0< y^2-cos e^2:=(by nlinarith only[ba,b7]);have ao:Y (λt=>y^2-cos t^2) (2*cos e*sin e) e:=(((Cl e).pw 2).cs (y^2)).d (by simp only[Nat.cast_ofNat,Nat.reduceSub,S5];ring);refine (((ae e (a1 B)).fs (ag e (a1 B))).fm (ao.q U.z)).d ?_
   dsimp only[D,v];field_simp[(Sr U).z];rw[Ew U.l];have w:sin h^2+y^2=1:=C6 h;linear_combination -D e*cos e*sin e*w+v e*(cos e^2*w-y^2*C6 e)
  have S:=A3 A.l (ah.m ((X.s (C1.k 2)).q)) b8 ((a2.cm (sin h)).s (T.1.cm (2*y^2)));dsimp only[S8,Pi.sub_apply,Pi.pow_apply] at S
  rw[show D (π/2)*√(y^2-cos (π/2)^2)=0 by dsimp only[D];rw[al,am,Sf,Se],
    show D h*√(y^2-cos h^2)=0 by dsimp only[y];rw[Sf,Eb,Sd],
    Sf,B3 (a2.cm (sin h)) (T.1.cm (2*y^2)),
    Al,Al,T.2] at S
  have ap:Nb (λt=>-(1/2:Z)*(v (arccos t)*sin (arccos t)+D (arccos t)*cos (arccos t))) y=Nb (Nn R r K G) y:=by
   dsimp only[Nb,Nn,D,v];refine Au λx N=>?_
   rw[G7 (by positivity:(0:Z)<=π/2)] at N;have ai:y*cos x∈I (-1:Z) 1:=⟨by nlinarith only[C,Bd ⟨by linarith[N.1,L],N.2⟩],(Bz C.l (Dw x)).t (Dw h)⟩;rw[E4,Dr ai.1 ai.2]
  rw[ap] at S;rw[ac,a9]
  rw[show (1/2)*(sin h/y)*(1/y) *
      ∫ e in h..(π/2),sin h*cos e*(D e*sin e-v e*cos e)/√(y^2-cos e^2) =
      (sin h*∫ e in h..(π/2),sin h*cos e*(D e*sin e-v e*cos e)/√(y^2-cos e^2))/(2*y^2) by ring,
    G4 (by positivity:(2*y^2:Z)≠0)];linarith
lemma Ki {a b:Z->Z} {c d:Z} (n:Y a d c) (m:Y b d c) (l:a c=b c):Y (λx=>if x<=c then a x else b x) d c:=by
 dsimp only[Y];rw[B7,Metric.tendsto_nhds];intro h f;have k:=(Metric.tendsto_nhds.p (B7.p n)) h f;have j:=(Metric.tendsto_nhds.p (B7.p m)) h f;filter_upwards [k,j] with x g e;simp only[Sh,if_pos le_rfl] at g e ⊢
 by_cases i:x<=c
 ·simpa only[if_pos i] using g
 ·simpa only[if_neg i,l] using e
lemma If {F i G:Z} (U:0< F) (T:F< i) (a1:i<π/4) (ac:cos F< G) (b1:G<1) {g g' g'':Z->Z} (ak:∀j∈I (0:Z) (cos i),g j=√(1-j^2)) (cg:J g (I 0 G)) (ba:J g'' (I 0 G)) (a9:∀j∈O (0:Z) G,Y g (g' j) j/\Y g' (g'' j) j) (c1:∀j∈I (1/2:Z) G,0< g j) (b3:∀j∈I (1/2:Z) G,g' j<0) (bu:g G/G< tan F):∃H K S:Z->Z,(∀f∈I i (π/2),H f=1/\K f=0/\S f=0)/\(∀f∈I F (π/2),0< H f/\H f*cos f∈I 0 G/\g (H f*cos f)=H f*sin f)/\J H (I F (π/2))/\J K (I F (π/2))/\J S (I F (π/2))/\(∀f∈O F (π/2),Y H (K f) f/\Y K (S f) f)/\(∀f∈I F i,let j:=H f*cos f
        let D:=g' j*cos f-sin f;let N:=cos f+sin f*g' j
        j∈O (1/2) G/\D<0 /\
        K f=H f*N/D /\
        S f=H f*(N^2+1+g' j^2)/D^2-H f^2*g'' j/D^3):=by
 have bv:1/√2< cos i:=(by rw[show (1/√2:Z)=cos (π/4) by rw[Ce];field_simp[Sr (by norm_num:(0:Z)<2)];rw[Ew (by norm_num)]];exact Cb ⟨(U.t T).l,by linarith[a1,L]⟩ ⟨by positivity,by linarith[L]⟩ a1);have ap:(1/2:Z)< cos i:=((Dn (by norm_num) (Sr (by norm_num))).r (by have:√2<2:=(by rw[Eg (by norm_num)];norm_num);linarith)).t bv;have ad:cos i< cos F:=Cb ⟨U.l,by linarith[T,a1,L]⟩ ⟨(U.t T).l,by linarith[a1,L]⟩ T;have c0:(1/2:Z)< G:=ap.t (ad.t ac);let V:Z->Z:=λj=>arctan (g j/j);let am:Z->Z:=λj=>(g' j*j-g j)/(j^2+g j^2);have c2:J V (I (1/2) G):=Real.continuous_arctan.cc ((cg.u λj P=>⟨by linarith[P.1],P.2⟩).v Dq λj P=>by linarith[P.1]);have c5:∀j∈O (1/2) G,Y V (am j) j:=λj P=>by
  have a7:0< j:=(by linarith[P.1]);have hq:Y (λt=>g t/t) ((g' j*j-g j)/j^2) j:=((a9 j ⟨a7,P.2⟩).1.v (El j) a7.z).d (by simp only[id_eq,mul_one]);refine (HasDerivAt.o (h:=λt=>g t/t) j (Real.hasDerivAt_arctan (g j/j)) hq).d ?_
  dsimp only[am];field_simp[a7.z,(by positivity:(0:Z)< j^2+g j^2).z,(by positivity:(0:Z)<1+(g j/j)^2).z]
 have bt:∀j∈O (1/2) G,am j<0:=λj P=>div_neg_of_neg_of_pos (by nlinarith only[show (0:Z)< j by linarith[P.1],c1 j (o P),b3 j (o P)]) (by nlinarith only[P.1,Gj (g j)]);obtain ⟨_,B,c8,c7,c6,c3⟩:=Jr c0 c2 c5 bt;have b8:V G< F:=(by have M:=C5 bu;rwa[Dp (by linarith[U,L]) (by linarith[T,a1,L])] at M);have b6:i< V (1/2):=(by have ci:g (1/2)=√(3/4):=(by rw[ak (1/2) ⟨by norm_num,ap.l⟩];congr 1;norm_num);have a4:tan i< g (1/2)/(1/2):=(by have cl:tan i<1:=(by rw[<-Real.tan_pi_div_four];exact C9 ⟨by linarith[U,T,L],by linarith[a1,L]⟩ ⟨by linarith[L],by linarith[L]⟩ a1);have cq:(1:Z)<√(3/4)/(1/2):=(by rw[Fi (by norm_num:(0:Z)<1/2),Sc,Real.lt_sqrt (by norm_num)];norm_num);linarith);have h2:=C5 a4;rwa[Dp (by linarith[U,T,L]) (by linarith[a1,L])] at h2);have bz:I F i ⊆ O (V G) (V (1/2)):=λf x=>⟨b8.tl x.1,x.2.tt b6⟩;set ay:=max (V G) 0;set az:=min (V (1/2)) (π/2);have a3:I F i ⊆ O ay az:=λf x=>⟨H8 (b8.tl x.1) (U.tl x.1),H9 (x.2.tt b6) (x.2.tt (by linarith[a1,L]))⟩;let C:Z->Z:=λf=>B f/cos f;let Dfn:Z->Z:=λf=>g' (B f)*cos f-sin f;let Nfn:Z->Z:=λf=>cos f+sin f*g' (B f);let a0:Z->Z:=λf=>C f*Nfn f/Dfn f;let a5:Z->Z:=λf=>C f*(Nfn f^2+1+g' (B f)^2)/Dfn f^2-C f^2*g'' (B f)/Dfn f^3;have W:∀f∈O ay az,0< cos f/\0< sin f/\B f∈O (1/2) G/\g (B f)=C f*sin f/\0< C f/\Dfn f<0/\Y B (C f/Dfn f) f/\Y C (a0 f) f/\Y a0 (a5 f) f:=λf x=>by
  have bb:0< f:=(Ev _ _).tt x.1;have bd:f<π/2:=x.2.tl (F6 _ _);have be:f∈O (V G) (V (1/2)):=⟨(Fn _ _).tt x.1,x.2.tl (Fw _ _)⟩;have hc:0< cos f:=Bs ⟨by linarith[bb,L],bd⟩;have hs:0< sin f:=B6 bb (by linarith[bd,L]);obtain ⟨al,bs⟩:=c3 f be;have a7:0< B f:=(by linarith[al.1]);have bh:g (B f)/B f=sin f/cos f:=(by have:=congrArg tan (c8 f (o be)).2;rwa[Do,Bu] at this);have au:g (B f)=C f*sin f:=(by dsimp only[C];rw[div_eq_div_iff a7.z hc.z] at bh;field_simp[hc.z];linarith);have b7:0< C f:=Gr a7 hc;have af:Dfn f<0:=(by dsimp only[Dfn];nlinarith only[b3 (B f) (o al),hc,hs]);have aq:B f=C f*cos f:=(Du _ hc.z).y;have cj:Dfn f^2+Nfn f^2=1+g' (B f)^2:=(by dsimp only[Dfn,Nfn];linear_combination (1+g' (B f)^2)*C6 f);have hC:Dfn f*sin f-Nfn f*cos f=-1:=by dsimp only[Dfn,Nfn];linear_combination -(C6 f)
  have aw:Y B (C f/Dfn f) f:=bs.d (by
    dsimp only[am]
    rw[show g' (B f)*B f-g (B f)=C f*Dfn f by dsimp only[Dfn];rw[au];linear_combination g' (B f)*aq,
      show B f^2+g (B f)^2=C f^2 by rw[au,aq];linear_combination C f^2*C6 f]
    field_simp[b7.z,af.ne])
  have b9:Y C (a0 f) f:=(aw.v (Cl f) hc.z).d (by
    dsimp only[a0];rw[aq]
    exact (λR D N s c cp b0 ce=>by field_simp[cp,b0];linear_combination R*ce :
      ∀R D N s c:Z,c≠0->D≠0->D*s-N*c=-1->(R/D*c-R*c*-s)/c^2=R*N/D) (C f) (Dfn f) (Nfn f) (sin f) (cos f) hc.z af.ne hC)
  have bf:=(a9 (B f) ⟨a7,al.2⟩).2.o f aw;have cn:Y Nfn (Dfn f+sin f*(g'' (B f)*(C f/Dfn f))) f:=((Cl f).fa ((Ci f).fm bf)).d (by dsimp only[Dfn,S2];ring);have cm:Y Dfn (-Nfn f+cos f*(g'' (B f)*(C f/Dfn f))) f:=((bf.fm (Cl f)).fs (Ci f)).d (by dsimp only[Nfn,S2];ring)
  have bw:Y a0 (a5 f) f:=((b9.fm cn).v cm af.ne).d (by
    dsimp only[a5,a0]
    exact (λR D N s c gp ah b0 M h2=>by field_simp[b0];linear_combination R*D*M+R^2*ah*h2 :
      ∀R D N s c gp ah:Z,D≠0->D^2+N^2=1+gp^2->D*s-N*c=-1->((R*N/D*N+R*(D+s*(ah*(R/D))))*D-R*N*(-N+c*(ah*(R/D))))/D^2 =
          R*(N^2+1+gp^2)/D^2-R^2*ah/D^3) (C f) (Dfn f) (Nfn f) (sin f) (cos f) (g' (B f)) (g'' (B f)) af.ne cj hC)
  exact ⟨hc,hs,al,au,b7,af,aw,b9,bw⟩
 have an:i∈O ay az:=a3 (Ri T.l);have ab:cos i∈O (1/2) G:=⟨ap,ad.t ac⟩;have ae:0< sin i:=(W i an).2.1;have a8:0< cos i:=(W i an).1;have ax:1-cos i^2=sin i^2:=(by linarith[C6 i]);have ag:√(1-cos i^2)=sin i:=(by rw[ax,F5 ae.l]);have aj:B i=cos i:=(by have cb:V (cos i)=i:=(by dsimp only[V];rw[ak (cos i) ⟨a8.l,Ha⟩,ag,<-Bu,Dp (by linarith[U,T,L]) (by linarith[a1,L])]);have h:=c7 (cos i) (o ab);rwa[cb] at h);have ai:g' (cos i)=-cos i/sin i/\g'' (cos i)=-1/sin i^3:=by
  have bl:∀t∈O (0:Z) (cos i),Y (λu=>√(1-u^2)) (-t/√(1-t^2)) t:=λt A=>(by have aa:0<1-t^2:=(by nlinarith only[A.1,A.2,Dw i,ad,ac,b1]);exact ((((El t).pw 2).cs 1).q aa.z).d (by simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];field_simp[(Sr aa).z]));have b2:∀t∈O (0:Z) (cos i),g' t=-t/√(1-t^2):=λt A=>(a9 t ⟨A.1,A.2.t ab.2⟩).1.unique ((bl t A).e (by filter_upwards [F8 A.1 A.2] with u hu;exact ak u (o hu)));have br:∀t∈O (0:Z) (cos i),g'' t=-1/((1-t^2)*√(1-t^2)):=λt A=>by
   have aa:0<1-t^2:=(by nlinarith only[A.1,A.2,Dw i,ad,ac,b1]);have bk:=Sr aa
   exact (a9 t ⟨A.1,A.2.t ab.2⟩).2.unique ((((El t).n.v (bl t A) bk.z).d
     (by simp only[Sb,id_eq];field_simp[bk.z,aa.z];rw[Ew aa.l];ring)).e
     (by filter_upwards [F8 A.1 A.2] with u hu;exact b2 u hu))
  have cf:ContinuousAt (λt:Z=>-t/√(1-t^2)) (cos i):=Dm.n.v (Cv.s (Dm.k 2)).q (by rw[ag];exact ae.z);have cd:ContinuousAt (λt:Z=>-1/((1-t^2)*√(1-t^2))) (cos i):=Cv.v ((Cv.s (Dm.k 2)).m (Cv.s (Dm.k 2)).q) (by rw[ag,ax];positivity);have bi:=Co ((a9 (cos i) ⟨a8,ab.2⟩).2.ct.td.mono_left Cs) ((cf.td.mono_left Cs).congr' (by filter_upwards [Ioo_mem_nhdsLT a8] with t A;exact (b2 t A).y));have bg:=Co ((ba.ct (Ez a8 ab.2)).td.mono_left Cs) ((cd.td.mono_left Cs).congr' (by filter_upwards [Ioo_mem_nhdsLT a8] with t A;exact (br t A).y));rw[ag] at bi;rw[ag,ax] at bg;exact ⟨bi,by rw[bg];ring⟩
 have a2:C i=1/\a0 i=0/\a5 i=0:=by have bn:C i=1:=(by dsimp only[C];rw[aj,Gm a8.z]);have hN:Nfn i=0:=(by dsimp only[Nfn];rw[aj,ai.1];field_simp[ae.z];ring);have hD:Dfn i=-1/sin i:=(by dsimp only[Dfn];rw[aj,ai.1];field_simp[ae.z];linarith[C6 i]);refine ⟨bn,by dsimp only[a0];rw[hN,Sd,Gk],?_⟩;dsimp only[a5];rw[bn,hN,hD,aj,ai.1,ai.2];field_simp[ae.z];nlinarith only[C6 i]
 let H:Z->Z:=λf=>if f<=i then C f else 1
 let K:Z->Z:=λf=>if f<=i then a0 f else 0
 let S:Z->Z:=λf=>if f<=i then a5 f else 0
 have bx:∀f∈I i (π/2),H f=1/\K f=0/\S f=0:=λf x=>by
  by_cases he:f=i;· rw[he];simp only[H,K,S,if_pos le_rfl];exact a2
  ·simp only[H,K,S,if_neg (not_le_of_gt (lt_of_le_of_ne x.1 (Ne.symm he))),and_self]
 have bq:∀f∈O F (π/2),Y H (K f) f/\Y K (S f) f:=λf x=>by
  by_cases M:f< i
  ·have Q:=W f (a3 ⟨x.1.l,M.l⟩);dsimp only[K,S];rw[H7 M.l,H7 M.l]
   exact ⟨Q.2.2.2.2.2.2.2.1.e (by filter_upwards [F9 M] with t A;dsimp only[H];rw[H7 (Fo.p A).l]),
     Q.2.2.2.2.2.2.2.2.e (by filter_upwards [F9 M] with t A;rw[H7 (Fo.p A).l])⟩
  ·by_cases h2:f=i
   ·rw[h2];have Q:=W i an;dsimp only[H,K,S];rw[H7 Ha,H7 Ha,a2.2.1,a2.2.2]
    exact ⟨Ki (by simpa only[a2.2.1] using Q.2.2.2.2.2.2.2.1) (Da i (1:Z)) a2.1,
      Ki (by simpa only[a2.2.2] using Q.2.2.2.2.2.2.2.2) (Da i (0:Z)) a2.2.1⟩
   ·have a4:i< f:=E6 (F4 M) (Ne.y h2);dsimp only[K,S];rw[H2 (F3 a4),H2 (F3 a4)]
    exact ⟨(Da f (1:Z)).e (by filter_upwards [Eu a4] with t A;dsimp only[H];rw[H2 (F3 (Fu.p A))]),
      (Da f (0:Z)).e (by filter_upwards [Eu a4] with t A;rw[H2 (F3 (Fu.p A))])⟩
 have as:J C (I F i):=λf x=>(W f (a3 x)).2.2.2.2.2.2.2.1.ct.w;have c4:J a0 (I F i):=λf x=>(W f (a3 x)).2.2.2.2.2.2.2.2.ct.w;have c9:J a5 (I F i):=by have bc:J B (I F i):=c6.u (bz.t o);have ar:Ga B (I F i) (O (1/2) G):=λf x=>(W f (a3 x)).2.2.1;have ch:J g' (O (1/2) G):=λj P=>(a9 j ⟨by linarith[P.1],P.2⟩).2.ct.w;have av:J (λf=>g' (B f)) (I F i):=ch.o bc ar;have ca:J (λf=>g'' (B f)) (I F i):=ba.o bc λf x=>⟨by linarith[(ar x).1],(ar x).2.l⟩;have bj:J Dfn (I F i):=(av.m C1).s C2;have co:J Nfn (I F i):=C1.a (C2.m av);exact ((as.m (((co.k 2).a X).a (av.k 2))).v (bj.k 2) λf x=>Fe 2 (W f (a3 x)).2.2.2.2.2.1.ne).s (((as.k 2).m ca).v (bj.k 3) λf x=>Fe 3 (W f (a3 x)).2.2.2.2.2.1.ne)
 have ao:∀ (u:Z->Z) (v:Z),J u (I F i)->u i=v->J (λf=>if f<=i then u f else v) (I F (π/2)):=λu v bp bm f x=>by
  by_cases M:f< i
  ·exact ((bp f ⟨x.1,M.l⟩).mn (Bw (Di Cr (Bg (F9 M))) λt A=>⟨A.1.1,A.2.l⟩)).e
    (by filter_upwards [Bg (F9 M)] with t A;rw[H7 (Fo.p A).l]) (H7 M.l)
  ·by_cases h2:i< f
   ·exact (Bo (b:=v)).e (by filter_upwards [Bg (Eu h2)] with t A;rw[H2 (F3 (Fu.p A))]) (H2 (F3 h2))
   ·rw[Fg (F4 h2) (F4 M),B5];intro η bo;obtain ⟨d,hd,cr⟩:=B5.p (bp i (Ri T.l)) η bo;refine ⟨d,hd,λt A ck=>?_⟩;simp only[if_pos le_rfl,bm]
    by_cases a6:t<=i;· rw[H7 a6,<-bm];exact cr ⟨A.1,a6⟩ ck
    ·rw[H2 a6,dist_self];exact bo
 refine ⟨H,K,S,bx,λf x=>?_,ao C 1 as a2.1,ao a0 0 c4 a2.2.1,ao a5 0 c9 a2.2.2,bq,λf x=>?_⟩
 ·by_cases a6:f<=i
  ·have Q:=W f (a3 ⟨x.1,a6⟩);simp only[H,C,if_pos a6,div_mul_cancel₀ _ Q.1.ne'];exact ⟨Q.2.2.2.2.1,⟨by linarith[Q.2.2.1.1],Q.2.2.1.2.l⟩,Q.2.2.2.1⟩
  ·have a4:i< f:=Fa a6;have b4:cos f<=cos i:=Cm ⟨(U.t T).l,by linarith[a1,L]⟩ ⟨(U.t T).l.t a4.l,by linarith[x.2,L]⟩ a4.l;have b5:0<=cos f:=Bd ⟨by linarith[x.1,U,L],x.2⟩;simp only[H,if_neg a6,Sc];exact ⟨Gp,⟨b5,b4.t (ad.l.t ac.l)⟩,by rw[ak (cos f) ⟨b5,b4⟩,show 1-cos f^2=sin f^2 by linarith[C6 f],F5 (An (U.l.t x.1) (by linarith[x.2,L]))]⟩
 ·have Q:=W f (a3 x);dsimp only[H,K,S];simp only[if_pos x.2,C,div_mul_cancel₀ _ Q.1.ne'];exact ⟨Q.2.2.1,Q.2.2.2.2.2.1,rfl,rfl⟩
def Oh (c b:Z) (F1':Z->Z) (a:Z):Z:= 1+(2/π)*∫ t in c..b,F1' t*(cos a/√(cos a^2-t^2))
def Oi (b a:Z) (F2':Z->Z) (c:Z):Z:= -(4/π)*∫ t in b..a,F2' t*∫ d in (0:Z)..1,1/√(1-t^2-d^2*sin c^2)
set_option maxHeartbeats 400000 in
lemma M4 {w j A:Z} (P:0< w) (H:w< j) (a7:j<1) (a0:0< A) (ap:A< arccos j):∃R>0,∀ {F1 F1' F2 F2':Z->Z} {a1 a2:Z},0<=a1->0<=a2->(∀t∈U0,Y F1 (F1' t) t)->J F1' U0->(∀t∈U0,t ∉ O w j->F1' t=0)->F1 w=0->F1 j=0->(∀t∈I w j,|F1' t|<=a1)->(∀t∈U0,Y F2 (F2' t) t)->J F2' U0->(∀t∈U0,t ∉ O w j->F2' t=0)->F2 w=0->F2 j=0->(∀t∈I w j,|F2' t|<=a2)->∃V A2 S B2:Z->Z,J (Oh w j F1') (I (-A) A)/\J V (I (-A) A)/\J A2 (I (-A) A)/\J (Oi w j F2') (I (-A) A)/\J S (I (-A) A)/\J B2 (I (-A) A)/\(∀g∈O (-A) A,Y (Oh w j F1') (V g) g/\Y V (A2 g) g/\Y (Oi w j F2') (S g) g/\Y S (B2 g) g)/\V 0=0/\S 0=0/\(∀g∈I (-A) A,|Oh w j F1' g-1|<=R*a1/\|V g|<=R*a1/\|A2 g|<=R*a1/\|Oi w j F2' g|<=R*a2/\|S g|<=R*a2/\|B2 g|<=R*a2)/\(∀g∈O 0 A,Oh w j F1' g=1+Nc F1' (cos g)/\Oi w j F2' g*sin g=2*∫ U in g..(π/2),Nc F2' (cos U)/\-(1/2)*(S g*sin g+Oi w j F2' g*cos g)=Nc F2' (cos g)):=by
 have c5:arccos j<π/2:=(by rw[<-Dj];exact Ca (by linarith) (by linarith) (by linarith));have ab:A<π/2:=ap.t c5;have c7:j< cos A:=(by rw[<-Dr (by linarith only[P,H]) a7.l];exact Cb ⟨a0.l,by linarith only[ab,L]⟩ ⟨Cy j,Cz j⟩ ap);have aq:∀g∈I (-A) A,∀t∈I w j,0< cos g^2-t^2:=λg C t B=>(by have cw:cos A<=cos g:=(by have bs:|g|<=A:=Em C;rw[<-Real.cos_abs g];exact Cm ⟨G8 g,(bs.t ab.l).t (by linarith only[L])⟩ ⟨a0.l,by linarith only[ab,L]⟩ bs);have d2:0< t:=P.tl B.1;nlinarith only[cw,c7,B.2,d2]);have b4:∀g∈I (-A) A,∀t∈I w j,∀r∈U0,0<1-t^2-r^2*sin g^2:=λg C t B r N=>(by have hE:=aq g C t B;have be:=C6 g;have cn:r^2<=1:=(by nlinarith only[N.1,N.2]);nlinarith only[hE,be,cn,Gj (sin g)]);let KA0:Z->Z->Z:=λg t=>cos g/√(cos g^2-t^2);let KA1:Z->Z->Z:=λg t=>t^2*sin g/((cos g^2-t^2)*√(cos g^2-t^2));let KA2:Z->Z->Z:=λg t=>t^2*cos g*(cos g^2-t^2+3*sin g^2)/((cos g^2-t^2)^2*√(cos g^2-t^2));let bh:Z × Z->Z->Z:=λp r=>1/√(1-p.2^2-r^2*sin p.1^2);let a9:Z × Z->Z->Z:=λp r=>r^2*sin p.1*cos p.1/((1-p.2^2-r^2*sin p.1^2)*√(1-p.2^2-r^2*sin p.1^2));let b1:Z × Z->Z->Z:=λp r=>r^2*(cos p.1^2-sin p.1^2)/((1-p.2^2-r^2*sin p.1^2)*√(1-p.2^2-r^2*sin p.1^2))+3*(r^2*sin p.1*cos p.1)^2/((1-p.2^2-r^2*sin p.1^2)^2*√(1-p.2^2-r^2*sin p.1^2));let KB0:Z->Z->Z:=λg t=>∫ r in (0:Z)..1,bh (g,t) r;let KB1:Z->Z->Z:=λg t=>∫ r in (0:Z)..1,a9 (g,t) r;let KB2:Z->Z->Z:=λg t=>∫ r in (0:Z)..1,b1 (g,t) r;set Box:=I (-A) A ×ˢ I w j;have T:∀p∈Box,0< cos p.1^2-p.2^2:=λp F=>aq p.1 F.1 p.2 F.2;have bd:∀p∈Box,√(cos p.1^2-p.2^2)≠0:=λp F=>(Sr (T p F)).z;have b7:J (λp:Z × Z=>cos p.1) Box:=(Cn.o Ea).c;have bo:J (λp:Z × Z=>sin p.1) Box:=(Cj.o Ea).c;have a8:J (λp:Z × Z=>cos p.1^2-p.2^2) Box:=(b7.k 2).s (Df.k 2);have ao:J (λp:Z × Z=>KA0 p.1 p.2) Box:=b7.v a8.q bd;have ad:J (λp:Z × Z=>KA1 p.1 p.2) Box:=((Df.k 2).m bo).v (a8.m a8.q) λp F=>Fk (T p F).z (bd p F);have am:J (λp:Z × Z=>KA2 p.1 p.2) Box:=(((Df.k 2).m b7).m (a8.a (X.m (bo.k 2)))).v ((a8.k 2).m a8.q) λp F=>Fk (Fe 2 (T p F).z) (bd p F);have av:∀q∈Box ×ˢ U0,0<1-q.1.2^2-q.2^2*sin q.1.1^2:=λq G=>b4 q.1.1 G.1.1 q.1.2 G.1.2 q.2 G.2;have au:∀q∈Box ×ˢ U0,√(1-q.1.2^2-q.2^2*sin q.1.1^2)≠0:=λq G=>(Sr (av q G)).z;have ar:J (λq:(Z × Z) × Z=>sin q.1.1) (Box ×ˢ U0):=(Cj.o (Ea.o Ea)).c;have b9:J (λq:(Z × Z) × Z=>cos q.1.1) (Box ×ˢ U0):=(Cn.o (Ea.o Ea)).c;have a3:J (λq:(Z × Z) × Z=>1-q.1.2^2-q.2^2*sin q.1.1^2) (Box ×ˢ U0):=(X.s ((E5.o Ea).c.k 2)).s ((Df.k 2).m (ar.k 2));have bm:J (λq:(Z × Z) × Z=>bh q.1 q.2) (Box ×ˢ U0):=X.v a3.q au;have b5:J (λq:(Z × Z) × Z=>a9 q.1 q.2) (Box ×ˢ U0):=(((Df.k 2).m ar).m b9).v (a3.m a3.q) λq G=>Fk (av q G).z (au q G);have bl:J (λq:(Z × Z) × Z=>b1 q.1 q.2) (Box ×ˢ U0):=(((Df.k 2).m ((b9.k 2).s (ar.k 2))).v (a3.m a3.q) λq G=>Fk (av q G).z (au q G)).a ((X.m ((((Df.k 2).m ar).m b9).k 2)).v ((a3.k 2).m a3.q) λq G=>Fk (Fe 2 (av q G).z) (au q G));have al:J (λp:Z × Z=>KB0 p.1 p.2) Box:=Hh Fh bm;have ac:J (λp:Z × Z=>KB1 p.1 p.2) Box:=Hh Fh b5;have an:J (λp:Z × Z=>KB2 p.1 p.2) Box:=Hh Fh bl;have a6:IsCompact Box:=Er.prod Er;obtain ⟨cy,bt⟩:=a6.b ao;obtain ⟨cx,cq⟩:=a6.b ad;obtain ⟨db,cp⟩:=a6.b am;obtain ⟨d4,ck⟩:=a6.b al;obtain ⟨d0,co⟩:=a6.b ac;obtain ⟨d8,cv⟩:=a6.b an;set Q:=max (max (max cy cx) (max db d4)) (max d0 d8);set R:=(4/π)*(j-w)*(Q+1)+1;have c3:0<=Q:=((Fv _).t (bt (0,w) ⟨⟨by linarith only[a0],a0.l⟩,Li H.l⟩)).t ((Fn _ _).t ((Fn _ _).t (Fn _ _)));have c2:0< R:=(by have:0<(4/π)*(j-w)*(Q+1):=Gv (Gv (by positivity) (Sp H)) (by linarith only[c3]);dsimp only[R];linarith only[this]);have br:∀ {f:Z->Z} {f' a:Z},Y f f' a->0< f a->Y (λx=>f x*√(f x)) ((3/2)*f'*√(f a)) a:=λhf F=>(hf.fm (hf.q F.z)).d (by field_simp[(Sr F).z];rw[Ew F.l];ring);have bp:∀g∈O (-A) A,∀t∈I w j,Y (λa=>KA0 a t) (KA1 g t) g/\Y (λa=>KA1 a t) (KA2 g t) g:=λg C t B=>by
  have T:=aq g (o C) t B;have W:=Sr T;have c0:Y (λa=>cos a^2-t^2) (-2*cos g*sin g) g:=(((Cl g).pw 2).sc (t^2)).d (by simp only[Nat.cast_ofNat,Nat.reduceSub,S5];ring)
  exact ⟨((Cl g).v (c0.q T.z) W.z).d (by dsimp only[KA1];field_simp[W.z,T.z];rw[Ew T.l];ring),
    (((Ci g).cm (t^2)).v (br c0 T) (Fk T.z W.z)).d (by dsimp only[KA2];field_simp[W.z,T.z];ring)⟩
 have bn:∀g∈O (-A) A,∀t∈I w j,Y (λa=>KB0 a t) (KB1 g t) g/\Y (λa=>KB1 a t) (KB2 g t) g:=λg C t B=>by
  have bu:∀a∈O (-A) A,∀r∈U0,Y (λx=>bh (x,t) r) (a9 (a,t) r) a/\Y (λx=>a9 (x,t) r) (b1 (a,t) r) a:=λa D r N=>by
   have a5:=b4 a (o D) t B r N;have W:=Sr a5;have bw:Y (λx=>1-t^2-r^2*sin x^2) (-2*r^2*sin a*cos a) a:=((((Ci a).pw 2).cm (r^2)).cs (1-t^2)).d (by simp only[Nat.cast_ofNat,Nat.reduceSub,S5];ring);have cb:Y (λx=>r^2*sin x*cos x) (r^2*(cos a^2-sin a^2)) a:=(((Ci a).cm (r^2)).fm (Cl a)).d (by ring)
   exact ⟨((Da a (1:Z)).v (bw.q a5.z) W.z).d (by dsimp only[a9];field_simp[W.z,a5.z];rw[Ew a5.l];ring),
     (cb.v (br bw a5) (Fk a5.z W.z)).d (by dsimp only[b1];field_simp[W.z,a5.z];ring)⟩
  have ay:Ga (λp:Z × Z=>((p.1,t),p.2)) (I (-A) A ×ˢ U0) (Box ×ˢ U0):=λp F=>⟨⟨F.1,B⟩,F.2⟩;have b2:J (λp:Z × Z=>((p.1,t),p.2)) (I (-A) A ×ˢ U0):=(D7.p X).p Df;exact ⟨Hl Fh (bm.o b2 ay) (b5.o b2 ay) (λa D r N=>(bu a D r N).1) g C,Hl Fh (b5.o b2 ay) (bl.o b2 ay) (λa D r N=>(bu a D r N).2) g C⟩
 refine ⟨R,c2,λ{F1 F1' F2 F2' a1 a2} hM₁ hM₂ hF1d hF1'c hF1supp hF1y₂ hF1y₁ hF1b hF2d hF2'c hF2supp hF2y₂ hF2y₁ hF2b=>?_⟩;have ak:I w j ⊆ U0:=E8 P.l a7.l;let V:Z->Z:=λg=>(2/π)*∫ t in w..j,F1' t*KA1 g t;let A2:Z->Z:=λg=>(2/π)*∫ t in w..j,F1' t*KA2 g t;let S:Z->Z:=λg=>-(4/π)*∫ t in w..j,F2' t*KB1 g t;let B2:Z->Z:=λg=>-(4/π)*∫ t in w..j,F2' t*KB2 g t;have ag:J (λp:Z × Z=>F1' p.2) Box:=(hF1'c.u ak).o Df λp F=>F.2;have af:J (λp:Z × Z=>F2' p.2) Box:=(hF2'c.u ak).o Df λp F=>F.2;have aa:∀ {c:Z} {F':Z->Z} {K:Z->Z->Z},J (λp:Z × Z=>F' p.2) Box->J (λp:Z × Z=>K p.1 p.2) Box->J (λg=>c*∫ t in w..j,F' t*K g t) (I (-A) A):=λb0 bf=>X.m (Hh H.l (b0.m bf));have az:∀ {c:Z} {F':Z->Z} {K K':Z->Z->Z},J (λp:Z × Z=>F' p.2) Box->J (λp:Z × Z=>K p.1 p.2) Box->J (λp:Z × Z=>K' p.1 p.2) Box->(∀a∈O (-A) A,∀t∈I w j,Y (λx=>K x t) (K' a t) a)->∀g∈O (-A) A,Y (λx=>c*∫ t in w..j,F' t*K x t) (c*∫ t in w..j,F' t*K' g t) g:=λb0 bf cl hd g C=>(Hl H.l (b0.m bf) (b0.m cl) (λa D t B=>(hd a D t B).cm _) g C).cm _;have bi:∀g∈O (-A) A,Y (Oh w j F1') (V g) g/\Y V (A2 g) g/\Y (Oi w j F2') (S g) g/\Y S (B2 g) g:=λg C=>⟨(az ag ao ad (λa D t B=>(bp a D t B).1) g C).ca 1,az ag ad am (λa D t B=>(bp a D t B).2) g C,az af al ac (λa D t B=>(bn a D t B).1) g C,az af ac an (λa D t B=>(bn a D t B).2) g C⟩;have bk:∀ (c M m:Z) (F':Z->Z) (K:Z->Z->Z),0<=c->c<=4/π->0<=M->J F' (I w j)->(∀t∈I w j,|F' t|<=M)->J (λp:Z × Z=>K p.1 p.2) Box->(∀p∈Box,‖K p.1 p.2‖<=m)->m<=Q->∀g∈I (-A) A,c*|∫ t in w..j,F' t*K g t|<=R*M:=λc M m F' K _ da hM d3 d1 hK ah cj g C=>by
  have d9:J (λt=>F' t*K g t) (I w j):=d3.m (hK.o (X.p Dq) λt B=>⟨C,B⟩);have c8:|∫ t in w..j,F' t*K g t|<=(j-w)*(M*(Q+1)):=by
   calc |∫ t in w..j,F' t*K g t|
       <= ∫ t in w..j,|F' t*K g t|:=Ab H.l
     _<=∫ _ in w..j,M*(Q+1):=by
         refine Ar H.l (d9.i H.l).abs Bq λt B=>?_
         rw[Gq];have:=ah (g,t) ⟨C,B⟩;rw[Q3] at this;exact Gf (d1 t B) (by linarith only[this,cj]) (G8 _) hM
     _=(j-w)*(M*(Q+1)):=by rw[Sa,S4]
  have h1:=Gf da c8 (G8 _) (by positivity);dsimp only[R];nlinarith only[h1,hM]
 refine ⟨V,A2,S,B2,X.a (aa ag ao),aa ag ad,aa ag am,aa af al,aa af ac,aa af an,
   bi,by simp[V,KA1],by simp[S,KB1,a9],λg C=>?_,λg C=>?_⟩
 ·have ax:(0:Z)<=2/π:=(by positivity);have as:(0:Z)<=4/π:=(by positivity);have bc:=λ{m K} hK ah hm=>bk (2/π) a1 m F1' K ax (Bc (by norm_num) L.l) hM₁ (hF1'c.u ak) hF1b hK ah hm g C;have bb:=λ{m K} hK ah hm=>bk (4/π) a2 m F2' K as Ha hM₂ (hF2'c.u ak) hF2b hK ah hm g C
  exact ⟨by simpa only[Oh,add_sub_cancel_left,abs_mul,abs_of_nonneg ax] using bc ao bt (by simp only[Q,le_max_iff,le_rfl,true_or]),
    by simpa only[V,abs_mul,abs_of_nonneg ax] using bc ad cq (by simp only[Q,le_max_iff,le_rfl,true_or,or_true]),
    by simpa only[A2,abs_mul,abs_of_nonneg ax] using bc am cp (by simp only[Q,le_max_iff,le_rfl,true_or,or_true]),
    by simpa only[Oi,abs_mul,abs_neg,abs_of_nonneg as] using bb al ck (by simp only[Q,le_max_iff,le_rfl,true_or,or_true]),
    by simpa only[S,abs_mul,abs_neg,abs_of_nonneg as] using bb ac co (by simp only[Q,le_max_iff,le_rfl,true_or,or_true]),
    by simpa only[B2,abs_mul,abs_neg,abs_of_nonneg as] using bb an cv (by simp only[Q,le_max_iff,le_rfl,or_true])⟩
 ·have c1:g< arccos j:=C.2.t ap;have ai:g<π/2:=C.2.t ab;have a4:j< cos g:=by
   rw[<-Dr (by linarith only[P,H]) a7.l];exact Cb ⟨C.1.l,by linarith only[ai,L]⟩ ⟨Cy j,Cz j⟩ c1
  have b8:0< cos g:=(P.t H).t a4;have b6:cos g<=1:=Dw g;have ci:Oh w j F1' g=1+Nc F1' (cos g):=by
   rw[Iv b8 (hF1'c.u (E8 Ha b6))];have aj:=Hy b8 (hF1'c.u (E8 Ha b6));have ae:∀x:Z,0<=x->x<=cos g->x∈uIcc (0:Z) (cos g):=λx h1 h2=>(by rw[G7 b8.l];exact ⟨h1,h2⟩);have c6:=A8 (aj.ms (Dh Ek (ae w P.l (H.l.t a4.l)))) (aj.ms (Dh (ae w P.l (H.l.t a4.l)) (ae j (P.t H).l a4.l)));have c4:=A8 (aj.ms (Dh Ek (ae j (P.t H).l a4.l))) (aj.ms (Dh (ae j (P.t H).l a4.l) right_mem_uIcc));have hz:∀a b:Z,a<=b->(∀t∈I a b,t∈U0/\t ∉ O w j)->∫ t in a..b,F1' t/√(cos g^2-t^2)=0:=λa b cz h=>(Au λt B=>by rw[G7 cz] at B;rw[hF1supp t (h t B).1 (h t B).2,Gk]).t Az;have d5:=hz 0 w P.l λt B=>⟨⟨B.1,B.2.t (H.l.t a7.l)⟩,λh=>by linarith only[h.1,B.2]⟩;have d6:=hz j (cos g) a4.l λt B=>⟨⟨(P.t H).l.t B.1,B.2.t b6⟩,λh=>by linarith only[h.2,B.1]⟩;have cu:∫ t in (0:Z)..(cos g),F1' t/√(cos g^2-t^2)=∫ t in w..j,F1' t/√(cos g^2-t^2):=(by linarith only[c6,c4,d5,d6]);rw[cu];dsimp only[Oh];have ch:∫ t in w..j,F1' t*(cos g/√(cos g^2-t^2))=cos g*∫ t in w..j,F1' t/√(cos g^2-t^2):=by rw[<-Al];exact Au λ_ _=>by ring
   rw[ch];ring
  have bj:∀a∈O (0:Z) A,Oi w j F2' a*sin a=2*∫ U in a..(π/2),Nc F2' (cos U):=λa D=>by
   have bv:0< sin a:=B6 D.1 (by linarith only[D.2.t ab,L]);rw[Ii P H a7 hF2d hF2'c hF2supp hF2y₂ hF2y₁ D.1 (D.2.t ap)];dsimp only[Oi];rw[mul_assoc,<-Aj];have cd:∀t∈uIcc w j,F2' t*(∫ r in (0:Z)..1,1/√(1-t^2-r^2*sin a^2))*sin a=F2' t*arcsin (sin a/√(1-t^2)):=λt B=>by
    rw[G7 H.l] at B;have ba:0<1-t^2:=(by nlinarith only[B.1,B.2,P,a7]);have aw:0<√(1-t^2):=Sr ba;set u:=sin a/√(1-t^2);have bz:0< u:=Gr bv aw;have d7:u<1:=(by rw[div_lt_one aw,Real.lt_sqrt bv.l];have hE:=aq a ⟨by linarith only[D.1,a0],D.2.l⟩ t B;have be:=C6 a;nlinarith only[hE,be]);have bg:∀r∈U0,0<1-t^2-r^2*sin a^2:=λr N=>b4 a ⟨by linarith only[D.1,a0],D.2.l⟩ t B r N
    have bq:=A9 (f:=λr=>arcsin (r*u)) (f':=λr=>sin a/√(1-t^2-r^2*sin a^2)) (a:=0) (b:=1)
     (λr N=>by
       rw[G7 Fh] at N;have cg:r*u<1:=(by nlinarith only[N.1,N.2,bz,d7]);refine ((By (by linarith only[G3 N.1 bz.l]) cg.ne).o r ((El r).mc u)).d ?_
       have cr:1-(r*u)^2=(1-t^2-r^2*sin a^2)/(1-t^2):=by dsimp only[u];field_simp[aw.z,ba.z];rw[Ew ba.l]
       rw[cr,Eh (bg r N).l];dsimp only[u];field_simp[aw.z,(Sr (bg r N)).z])
     ((X.v ((X.s ((Dq.k 2).m X)).q) λr N=>(Sr (bg r N)).z).i Fh)
    simp only[Se,Sc,Real.arcsin_zero,S7] at bq;rw[<-bq,mul_assoc];congr 1;rw[mul_comm,<-Al];exact Au λ_ _=>by ring
   rw[Au cd];ring
  have c9:J (Nc F2') U0:=(X.m Dq).m (Hh (by positivity) (hF2'c.o (D7.m (Cj.o E5).c) λq G=>⟨G3 G.1.1 (An G.2.1 (by linarith only[G.2.2,L])),(Bz G.1.1 (Dt q.2)).t G.1.2⟩));have b3:J (λU=>Nc F2' (cos U)) U2:=c9.o C1 λU bx=>⟨Bd ⟨by linarith only[bx.1,L],bx.2⟩,Dw U⟩;have ce:=((bi g ⟨by linarith only[C.1,a0],C.2⟩).2.2.1).fm (Ci g);have cc:Y (λa=>2*∫ U in a..(π/2),Nc F2' (cos U)) (-2*Nc F2' (cos g)) g:=by
   have hi:I0 (λU=>Nc F2' (cos U)) V0 (π/2) g:=(b3.i (by positivity)).y.ms (Dh Ek (by rw[uIcc_of_ge (by positivity:(0:Z)<=π/2)];exact ⟨C.1.l,ai.l⟩));have h1:=Ac hi ((b3.u o).stronglyMeasurableAtFilter Gi g ⟨C.1,ai⟩) (b3.ct (Ez C.1 ai))
   exact ((h1.n.cm (2:Z)).e (Filter.Eventually.of_forall λa=>by
     dsimp only[Sb];rw[Ax])).d (by ring)
  have cf:=ce.unique (cc.e (by filter_upwards [F8 C.1 C.2] with a D;exact bj a D));exact ⟨ci,bj g C,by linarith only[cf]⟩
lemma Ia {f a R b aa V c s p j i g q:Z} (n:0< f) (ai:f<=a^6/2000) (b4:f<=R*a^6/2000) (_hκ_14:f<=1/4) (m:0< a) (x:a<=1) (ab:s^2+c^2=1) (y:0< c) (a3:c<=1) (T:a<=s) (G:s<=1) (a5:a<=q) (a1:q<=1) (al:q^2=1-g^2) (A:0< b) (ag:g=b*c) (ap:p=b*s) (az:0< p) (a9:|p-q|<=f) (bd:|j-(-g/q)|<=f) (be:|i-(-1/((1-g^2)*q))|<=f) (am:j*c-s<0) (bc:aa=b*(c+s*j)/(j*c-s)) (bi:V=b*((c+s*j)^2+1+j^2)/(j*c-s)^2-b^2*i/(j*c-s)^3):|b-1|<=R/\|aa|<=R/\|V|<=R:=by
 have k:0< s:=m.tl T;have v:0< q:=m.tl a5;have H:a^2<=a:=(by nlinarith only[m,x]);have M:a^3<=a^2:=(by nlinarith only[H,m]);have U:a^4<=a^3:=(by nlinarith only[M,m]);have F:a^6<=a^4:=(by have bm:0<=a^4:=G5 m.l 4;have:a^6=a^4*a^2:=(by ring);rw[this];exact (Bj (H.t x) bm).t (Go _).l);have W:a^6<=1:=F.t (U.t (M.t (H.t x)));have S:0< a^2:=Gx m 2;have ay:0< a^3:=Gx m 3;have u:0< a^6:=Gx m 6;set D:=j*c-s;set N:=c+s*j;set h:=f/a^2;set e:=f/a^6;have ae:h<=e:=Bl n.l u (F.t (U.t M));have b0:b^2-1=(p-q)*(p+q):=(by have w:g^2+p^2=b^2:=(by rw[ag,ap];linear_combination b^2*ab);linarith);have ad:|b^2-1|<=3*f:=(by have b9:p<=2:=(by linarith[(Ep a9).2,a1,_hκ_14]);rw[b0,Gq,Eo (add_pos az v).l];nlinarith only[a9,b9,a1,n,G8 (p-q)]);have C:|b-1|<=3*f:=(by have bh:|b-1| * (b+1)=|b^2-1|:=(by rw[<-G2 (by linarith:0< b+1),<-Gq];congr 1;ring);nlinarith only[bh,ad,A,G8 (b-1)]);have ac:b<=2:=(by linarith[(Ep C).2,_hκ_14]);have bj:|g-c|<=3*f:=(by rw[show g-c=(b-1)*c by rw[ag];ring,Gq,G2 y];nlinarith only[C,a3,y,G8 (b-1)]);have aq:|q-s|<=4*f:=by
  calc |q-s|<=|q-p|+|(b-1)*s|:=by rw[show q-s=(q-p)+(b-1)*s by rw[ap];ring];exact Gb _ _
    _=|p-q|+|b-1| * s:=by rw[Fb,Gq,G2 k]
    _<=4*f:=by nlinarith only[a9,C,G,k,G8 (b-1)]
 have ao:|j-(-c/s)|<=8*h:=by
  have P:|c*(q-s)-s*(g-c)|<=7*f:=(by have:=H1 (c*(q-s)) (s*(g-c));rw[Gq,Gq,G2 y,G2 k] at this;nlinarith only[this,aq,bj,a3,G,y,k,G8 (q-s),G8 (g-c)]);have a8:|-g/q-(-c/s)|<=7*h:=by
   rw[show -g/q-(-c/s)=(c*(q-s)-s*(g-c))/(q*s) by field_simp[v.z,k.z];ring,
     Gt,G2 (Gv v k),show 7*h=7*f/a^2 by dsimp only[h];ring]
   exact (Bc P (Gv v k).l).t (Bl (by linarith) S (by nlinarith only[a5,T,m]))
  have a4:f<=h:=(Ff S).r (by nlinarith only[n,H,x])
  calc |j-(-c/s)|=|(j-(-g/q))+(-g/q-(-c/s))|:=by ring_nf
    _<=|j-(-g/q)|+|-g/q-(-c/s)|:=Gb _ _
    _<=8*h:=by linarith
 set d:=-1/s;have a6:|D-d|<=8*h:=(by rw[show D-d=(j-(-c/s))*c by dsimp only[D,d];field_simp[k.z];linear_combination -ab,Gq,G2 y];nlinarith only[ao,a3,y,G8 (j-(-c/s))]);have an:|N|<=8*h:=(by rw[show N=(j-(-c/s))*s by dsimp only[N];field_simp[k.z];ring,Gq,G2 k];nlinarith only[ao,G,k,G8 (j-(-c/s))]);have a7:8*h<=1/2:=(by rw[show 8*h=8*f/a^2 by dsimp only[h];ring,Fd S];nlinarith only[ai,F,U,M,m]);have K:(1/2:Z)<=|D|:=(by have av:d<=-1:=(by dsimp only[d];rw[Fd k];linarith);rw[G9 am];linarith[av,(Ep a6).2,a7]);have ax:|aa|<=32*h:=by
  rw[bc,Gt,Gq,G2 A];have P:b*|N|<=16*h:=by nlinarith only[ac,an,A,G8 N]
  calc b*|N| / |D|<=(16*h)/(1/2):=(Bc P (by linarith)).t
        (Bl (by positivity) (by norm_num) K)
    _=32*h:=by ring
 have bk:D^2+N^2=1+j^2:=(by dsimp only[D,N];linear_combination (1+j^2)*ab);have ar:V=2*b*(N/D)^2+(b-1)-(b^2*i-D^3)/D^3:=(by rw[bi];field_simp[am.ne];linear_combination -b*D*bk);have ah:|i-d^3|<=13*e:=by
  have P:|(q-s)*(s^2+s*q+q^2)|<=12*f:=(by have Q:s^2+s*q+q^2<=3:=(by nlinarith only[k,v,G,a1]);rw[Gq,G2 (show 0< s^2+s*q+q^2 by nlinarith only[k,v])];exact (Gf aq Q (by nlinarith only[k,v]) (by positivity)).t (by linarith[show 4*f*3=12*f by ring]));have bb:a^6<=q^3*s^3:=(by have:=Dg S.l (by nlinarith only[a5,T,m]:a^2<=q*s) 3;linarith[this,show (a^2)^3=a^6 by ring,show (q*s)^3=q^3*s^3 by ring]);have a8:|-1/((1-g^2)*q)-d^3|<=12*e:=by
   have ak:0< q^3*s^3:=Gv (Gx v 3) (Gx k 3)
   rw[show -1/((1-g^2)*q)-d^3=(q-s)*(s^2+s*q+q^2)/(q^3*s^3) by dsimp only[d];rw[<-al];field_simp[v.z,k.z];ring,
     Gt,G2 ak,show 12*e=12*f/a^6 by dsimp only[e];ring]
   exact (Bc P ak.l).t (Bl (by linarith) u bb)
  have a4:f<=e:=(Ff u).r (by nlinarith only[n,W])
  calc |i-d^3|=|(i-(-1/((1-g^2)*q)))+(-1/((1-g^2)*q)-d^3)|:=by ring_nf
    _<=|i-(-1/((1-g^2)*q))|+|-1/((1-g^2)*q)-d^3|:=Gb _ _
    _<=13*e:=by linarith
 have a0:|d|<=1/a:=(by dsimp only[d];rw[Gt,H0,abs_one,G2 k];exact Bl Fh m T);have b5:|D|<=2/a:=by
  have bn:(1/2:Z)<=1/a:=(Ff m).r (by linarith)
  have ba:|D|<=|d|+|D-d|:=by calc |D|=|d+(D-d)|:=by ring_nf
   _<=|d|+|D-d|:=Gb _ _
  linarith[ba,a0,a6,a7,bn,show 2/a=2*(1/a) by ring]
 have b6:|D^3-d^3|<=56*e:=(by have br:|D^2+D*d+d^2|<=7/a^2:=(by have w:=Gb (D^2+D*d) (d^2);have B:=Gb (D^2) (D*d);rw[Gu] at w;rw[Gu,Gq] at B;have Q:|D|^2+|D| * |d|+|d|^2<=7/a^2:=(by have:=(show (2/a)^2+(2/a)*(1/a)+(1/a)^2=7/a^2 by ring);nlinarith only[b5,a0,G8 D,G8 d,this]);linarith);rw[show D^3-d^3=(D-d)*(D^2+D*d+d^2) by ring,Gq];have bg:=Gf a6 br (G8 _) (by positivity);have bf:(8*h)*(7/a^2)=56*f/a^4:=(by dsimp only[h];ring);have bp:56*f/a^4<=56*e:=(by rw[show 56*e=56*f/a^6 by dsimp only[e];ring];exact Bl (by linarith) u F);linarith);have au:|i|<=2/a^3:=by
  have aw:|d^3|<=1/a^3:=(by rw[Gu];exact (Dg (G8 _) a0 3).t (by rw[Gy,Gw]));have b2:13*e<=1/a^3:=by have w:13*e<=13/2000:=(by rw[show 13*e=13*f/a^6 by dsimp only[e];ring,Fd u];linarith);have B:(1:Z)<=1/a^3:=(Ff ay).r (by linarith);linarith
  calc |i|=|d^3+(i-d^3)|:=by ring_nf
    _<=|d^3|+|i-d^3|:=Gb _ _
    _<=1/a^3+1/a^3:=Gd aw (ah.t b2)
    _=2/a^3:=by ring
 have b8:|b^2*i-D^3|<=75*e:=(by have bl:|(b^2-1)*i|<=6*e:=(by rw[Gq];have w:=Gf ad au (G8 _) (by linarith);have B:6*f/a^3<=6*e:=(by rw[show 6*e=6*f/a^6 by dsimp only[e];ring];exact Bl (by linarith) u (F.t U));linarith[w,B,show (3*f)*(2/a^3)=6*f/a^3 by ring]);rw[show b^2*i-D^3=(b^2-1)*i+(i-d^3)-(D^3-d^3) by ring];linarith[H1 ((b^2-1)*i+(i-d^3)) (D^3-d^3),Gb ((b^2-1)*i) (i-d^3),bl,ah,b6]);have b1:|(b^2*i-D^3)/D^3|<=600*e:=by
  rw[Gt,Gu];have af:(1/8:Z)<=|D|^3:=by have:=Dg (by norm_num:(0:Z)<=1/2) K 3;norm_num at this;exact this
  calc |b^2*i-D^3| / |D|^3<=(75*e)/(1/8):=
        (Bc b8 (by linarith)).t (Bl (by positivity) (by norm_num) af)
    _=600*e:=by ring
 have b3:|2*b*(N/D)^2|<=64*e:=by
  rw[Gq,Gq,G2 Gz,G2 A,Gu,Gt];have bo:|N| / |D|<=16*h:=by
   calc |N| / |D|<=(8*h)/(1/2):=(Bc an (by linarith)).t (Bl (by positivity) (by norm_num) K)
     _=16*h:=by ring
  have bq:(|N| / |D|)^2<=16*h:=(by nlinarith only[bo,a7,Ge (G8 N) (G8 D)]);nlinarith only[ac,A,bq,ae,Gj (|N| / |D|)]
 have as:|V|<=667*e:=(by rw[ar];have Q:3*f<=3*e:=(by rw[show 3*e=3*f/a^6 by dsimp only[e];ring,Ff u];nlinarith only[n,W]);linarith[H1 (2*b*(N/D)^2+(b-1)) ((b^2*i-D^3)/D^3),Gb (2*b*(N/D)^2) (b-1),b3,C,Q,b1]);have a2:2000*e<=R:=(by rw[show 2000*e=2000*f/a^6 by dsimp only[e];ring,Fd u];linarith);have aj:0<=e:=(by positivity);have b7:3*f<=2000*e:=by rw[show 2000*e=2000*f/a^6 by dsimp only[e];ring,Ff u];nlinarith only[n,W]
 exact ⟨C.t (b7.t a2),ax.t ((by linarith:32*h<=2000*e).t a2),
   as.t ((by linarith:667*e<=2000*e).t a2)⟩
lemma J1 {d A c:Z} (u:0< d) (B:d< A) (m:A<π/4) (y:cos d< c) (C:c<1) {x:Z} (Q:0< x):∃i>0,∀ {g g' g'':Z->Z},(∀b∈I (0:Z) (cos A),g b=√(1-b^2))->J g (I 0 c)->J g'' (I 0 c)->(∀b∈O (0:Z) c,Y g (g' b) b/\Y g' (g'' b) b)->(∀b∈I (1/2:Z) c,|g b-√(1-b^2)|<=i/\|g' b-(-b/√(1-b^2))|<=i/\|g'' b-(-1/((1-b^2)*√(1-b^2)))|<=i)->∃f n v:Z->Z,(∀a∈I A (π/2),f a=1/\n a=0/\v a=0)/\(∀a∈I d (π/2),0< f a/\f a*cos a∈I 0 c/\g (f a*cos a)=f a*sin a)/\J f (I d (π/2))/\J n (I d (π/2))/\J v (I d (π/2))/\(∀a∈O d (π/2),Y f (n a) a/\Y n (v a) a)/\(∀a∈I d (π/2),|f a-1|<=x/\|n a|<=x/\|v a|<=x):=by
 have F:0< cos d:=Bs ⟨by linarith[u,L],by linarith[B,m,L]⟩;have N:0< sin d:=B6 u (by linarith[B,m,L]);have G:0< c:=F.t y;have a0:0<1-c^2:=(by nlinarith only[G,C]);set h:=√(1-c^2);have D:0< h:=Sr a0;have a6:h<=1:=Dk.r (by nlinarith only[Gj c]);have ab:h< sin d:=(by have ao:h^2< sin d^2:=(by rw[Ew a0.l];have as:=C6 d;nlinarith only[as,F,y]);nlinarith only[ao,D,N]);have au:h/c< tan d:=(by rw[Bu,Dn G F];nlinarith only[ab,y,F,N,D]);set e:=min (sin d) h;have q:0< e:=H9 N D;have K:e<=1:=(F6 _ _).t a6;have a8:e^6<=e:=by
  have R:e^2<=e:=(by nlinarith only[q,K]);have h3:e^3<=e^2:=(by nlinarith only[R,q]);have h4:e^4<=e^3:=by nlinarith only[h3,q]
  calc e^6=e^4*e^2:=by ring
    _<=e^4*1:=Bj (R.t K) (G5 q.l 4)
    _=e^4:=Go _
    _<=e:=h4.t (h3.t R)
 set k:=(tan d-h/c)*c/2;have a1:0< k:=(by dsimp only[k];positivity);set i:=min (min (e^6/2000) (k/2)) (min (x*e^6/2000) (1/4));have T:0< i:=H9 (H9 (by positivity) (by positivity)) (H9 (by positivity) (by norm_num));have V:i<=e^6/2000:=(Fw _ _).t (Fw _ _);have a5:i<=k/2:=(Fw _ _).t (F6 _ _);have ae:i<=x*e^6/2000:=(F6 _ _).t (Fw _ _);have U:i<=1/4:=(F6 _ _).t (F6 _ _);have ac:(1/2:Z)< c:=by
  have a4:1/√2< cos d:=by
   rw[show (1/√2:Z)=cos (π/4) by
     rw[Ce];field_simp[Sr (by norm_num:(0:Z)<2)];rw[Ew (by norm_num)]]
   exact Cb ⟨u.l,by linarith[B,m,L]⟩ ⟨by positivity,by linarith[L]⟩ (B.t m)
  have aq:(1/2:Z)<1/√2:=(by rw[Dn (by norm_num) (Sr (by norm_num))];have:√2<2:=(by rw[Eg (by norm_num)];norm_num);linarith);exact aq.t (a4.t y)
 refine ⟨i,T,λ{g g' g''} hg_circ hg_c hg''_c hg_d hg_cl=>?_⟩;have W:∀b∈I (1/2:Z) c,0< g b:=λb j=>(by have hq:h<=√(1-b^2):=D5 (by nlinarith only[j.1,j.2]);have p:=(Ep (hg_cl b j).1).1;have ap:i<=e/2:=(by linarith);linarith[hq,p,ap,F6 (sin d) h,D]);have a7:∀b∈I (1/2:Z) c,g' b<0:=λb j=>(by have af:0<√(1-b^2):=Sr (by nlinarith only[j.1,j.2,C]);have ad:√(1-b^2)<=1:=Dk.r (by nlinarith only[Gj b]);have aj:-b/√(1-b^2)<=-(1/2):=(by rw[Fd af];linarith[j.1,ad]);linarith[aj,(Ep (hg_cl b j).2.1).2,U]);have a3:g c/c< tan d:=(by have p:=(Ep (hg_cl c (Ri ac.l)).1).2;rw[Fm G];have ar:g c<=h+k/2:=(by linarith);have al:k=(tan d*c-h)/2:=(by dsimp only[k];field_simp[G.z]);linarith);obtain ⟨f,n,v,S,M,an,ah,ag,am,a2⟩:=If u B m y C hg_circ hg_c hg''_c hg_d W a7 a3;refine ⟨f,n,v,S,M,an,ah,ag,am,λa w=>?_⟩
 by_cases H:a<=A
 ·obtain ⟨s,ai,aa,a9⟩:=a2 a ⟨w.1,H⟩;have p:=hg_cl (f a*cos a) (o s);have ak:0<1-(f a*cos a)^2:=(by nlinarith only[s.1,s.2,C]);exact Ia T V ae U q K (C6 a) (Bs ⟨by linarith[w.1,u,L],by linarith[H,m,L]⟩) (Dw a) ((Fw _ _).t (Ag (by linarith[u,L]) (by linarith[H,m,L]) w.1)) (Dt a) ((F6 _ _).t (D5 (by nlinarith only[s.1,s.2]))) (Dk.r (by nlinarith only[Gj (f a*cos a)])) (Ew ak.l) (M a w).1 rfl (M a w).2.2 (W _ (o s)) p.1 p.2.1 p.2.2 ai aa a9
 ·have P:=S a ⟨F7 H,w.2⟩;rw[P.1,P.2.1,P.2.2];simp only[Sf,abs_zero];exact ⟨Q.l,Q.l,Q.l⟩
lemma M5 {d q n c₀ B:Z} (k:0< d) (H:d< q) (N:q< n) (an:n<1) {G G':Z->Z} (ap:J G (I 0 n)) (al:J G' (I 0 n)) (a0:∀x∈I (0:Z) d,G x=c₀/\G' x=0) (aq:∀x∈O (d/2) n,Y G (G' x) x) (af:∀x∈I (0:Z) n,|G' x|<=B) (ai:∀y∈I q n,Nb G y=c₀*(π/2)):∃F F':Z->Z,(∀t∈U0,Y F (F' t) t)/\J F' U0/\(∀t∈U0,t ∉ O d q->F' t=0)/\F 0=0/\F d=0/\F q=0/\(∀t∈I d q,|F' t|<=(π/2)*B)/\(∀y∈I 0 n,F y=Nb G y-c₀*(π/2))/\(∀y∈I 0 d ∪ I q 1,F y=0):=by
 let P:Z->Z:=λx=>if x<=d/2 then c₀ else G x
 let Gc':Z->Z:=λx=>if x<=d/2 then 0 else G' x
 have U:∀x∈I (0:Z) n,P x=G x/\Gc' x=G' x:=λx R=>by
  by_cases h:x<=d/2
  ·have hb:=a0 x ⟨R.1,by linarith⟩;simp only[P,Gc',if_pos h,hb.1,hb.2,and_self]
  ·simp only[P,Gc',if_neg h,and_self]
 have ag:J P (I 0 n):=ap.g λx R=>(U x R).1;have a5:J Gc' (I 0 n):=al.g λx R=>(U x R).2;have ak:∀x∈O (-1:Z) n,Y P (Gc' x) x:=λx R=>by
  by_cases h:x< d
  ·have hz:Gc' x=0:=by
    dsimp only[Gc'];split_ifs with a8;rfl;exact (a0 x ⟨by linarith,h.l⟩).2
   rw[hz];refine (Da x c₀).e ?_
   filter_upwards [F9 h] with t K
   dsimp only[P];split_ifs with a8;rfl;exact (a0 t ⟨by linarith,(Fo.p K).l⟩).1
  ·have W:d/2< x:=(by linarith);rw[(U x ⟨by linarith,R.2.l⟩).2]
   exact (aq x ⟨W,R.2⟩).e (by
     filter_upwards [Eu W] with t K;dsimp only[P];rw[H2 (F3 (Fu.p K))])
 let A:Z->Z:=λy=>Nb P y-c₀*(π/2);let Q:Z->Z:=λy=>∫ j in (0:Z)..(π/2),Gc' (y*cos j)*cos j;have S:(0:Z)<=π/2:=(by positivity);have a6:Ga (λp:Z × Z=>p.1*cos p.2) (I (d/2) n ×ˢ U2) (I 0 n):=λp hp=>⟨G3 (by linarith[hp.1.1,k]) (Bd ⟨by linarith[hp.2.1,L],hp.2.2⟩),(Bz (by linarith[hp.1.1,k]) (Dw p.2)).t hp.1.2⟩;have a7:J (λp:Z × Z=>p.1*cos p.2) (I (d/2) n ×ˢ U2):=D7.m (Cn.o E5).c;have ah:J Q (I (d/2) n):=Hh S ((a5.o a7 a6).m (Cn.o E5).c)
 have ab:∀y∈O (d/2) n,Y A (Q y) y:=λy f =>
  (Hl S (ag.o a7 a6)
    ((a5.o a7 a6).m (Cn.o E5).c)
    (λa ha j s=>by
      have as:=Bd ⟨by linarith[s.1,L],s.2⟩
      simpa only[Sc] using (ak _ ⟨by nlinarith only[ha.1,k,as],(Bz (by linarith[ha.1,k]) (Dw j)).tt ha.2⟩).o a
        ((El a).mc (cos j))) y f).sc _
 have a4:∀ {b y},0<=y->y<=b->∀j∈uIcc (0:Z) (π/2),y*cos j∈I 0 b:=λ{b y} hy0 hyb j s=>(by rw[G7 S] at s;exact ⟨G3 hy0 (Bd ⟨by linarith[s.1,L],s.2⟩),(Bz hy0 (Dw j)).t hyb⟩);have a3:∀y∈I 0 n,A y=Nb G y-c₀*(π/2):=λy f=>by dsimp only[A,Nb];rw[Au λj s=>(U _ (a4 f.1 f.2 j s)).1]
 have a2:∀y∈I (0:Z) d,A y=0/\Q y=0:=λy f=>by
  refine ⟨?_,?_⟩
  ·rw[a3 y ⟨f.1,f.2.t (H.l.t N.l)⟩];dsimp only[Nb];rw[Au λj s=>(a0 _ (a4 f.1 f.2 j s)).1,Sa,S7,S4];ring
  ·dsimp only[Q]
   exact (Au λj s=>by
     have r:=a4 f.1 f.2 j s
     rw[(U _ ⟨r.1,r.2.t (H.l.t N.l)⟩).2,(a0 _ r).2,Se]).t Az
 have a1:∀y∈I q n,A y=0:=λy f=>by rw[a3 y ⟨(k.t H).l.t f.1,f.2⟩,ai y f,Sf]
 have ae:∀y∈O q n,Q y=0:=λy f=>(ab y ⟨by linarith[k,H,f.1],f.2⟩).unique
   ((Da y (0:Z)).e (by
     filter_upwards [F8 f.1 f.2] with t K;exact a1 t (o K)))
 set M:=(q+n)/2;have C:q< M/\M< n:=⟨by dsimp only[M];linarith,by dsimp only[M];linarith⟩
 let F:Z->Z:=λy=>if y<=d/2 then 0 else if y<=M then A y else 0
 let F':Z->Z:=λy=>if y<=d/2 then 0 else if y<=M then Q y else 0
 have T:∀y< d,F y=0/\F' y=0:=λy f=>by
  dsimp only[F,F'];split_ifs with v _
  ·exact ⟨rfl,rfl⟩
  ·exact a2 y ⟨by linarith,f.l⟩
  ·exact ⟨rfl,rfl⟩
 have V:∀y,q< y->F y=0/\F' y=0:=λy f=>by
  dsimp only[F,F'];split_ifs with _ r
  ·exact ⟨rfl,rfl⟩
  ·exact ⟨a1 y ⟨f.l,r.t C.2.l⟩,ae y ⟨f,r.tt C.2⟩⟩
  ·exact ⟨rfl,rfl⟩
 have am:∀t∈U0,Y F (F' t) t:=λt _=>by
  by_cases v:t< d
  ·rw[(T t v).2];exact (Da t (0:Z)).e (by filter_upwards [F9 v] with u z;exact (T u z).1)
  ·by_cases r:q< t
   ·rw[(V t r).2];exact (Da t (0:Z)).e (by filter_upwards [Eu r] with u z;exact (V u z).1)
   ·have D:t∈O (d/2) M:=⟨by linarith,by linarith[r,C.1]⟩;rw[show F' t=Q t by dsimp only[F'];rw[H2 (F3 D.1),H7 D.2.l]]
    exact (ab t ⟨D.1,D.2.t C.2⟩).e (by
      filter_upwards [F8 D.1 D.2] with u z;dsimp only[F];rw[H2 (F3 z.1),H7 z.2.l])
 have aa:J F' U0:=λt _=>by
  by_cases v:t< d
  ·exact ((Cv:ContinuousAt (λ_=>(0:Z)) t).g (by filter_upwards [F9 v] with u z;exact (T u z).2.y)).w
  ·by_cases r:q< t
   ·exact ((Cv:ContinuousAt (λ_=>(0:Z)) t).g (by filter_upwards [Eu r] with u z;exact (V u z).2.y)).w
   ·have D:t∈O (d/2) M:=⟨by linarith,by linarith[r,C.1]⟩
    exact ((ah.ct (Ez D.1 (D.2.t C.2))).g (by
      filter_upwards [F8 D.1 D.2] with u z;dsimp only[F'];rw[H2 (F3 z.1),H7 z.2.l])).w
 have ad:∀t∈U0,t ∉ O d q->F' t=0:=λt _ ao=>by
  by_cases v:t< d;· exact (T t v).2
  ·by_cases r:q< t;· exact (V t r).2
   ·rcases show t=d\/t=q by
     by_contra hc;exact ao ⟨E6 (F4 v) (λe=>hc (H5 e.y)),E6 (F4 r) (λe=>hc (H6 e))⟩ with h | h
    ·rw[h];dsimp only[F'];rw[H2 (by linarith),H7 (by linarith[H,C.1])];exact (a2 d (Ri k.l)).2
    ·rw[h];have hz:T0 F' (𝓝[>] q) (𝓝 0):=Cu.congr' (by filter_upwards [Cr] with u z;exact (V u z).2.y);exact Co ((aa.ct (Ez (k.t H) (N.t an))).td.mono_left Cs) hz
 have aj:∀t∈I d q,|F' t|<=(π/2)*B:=λt K=>by
  dsimp only[F'];rw[H2 (by linarith[K.1,k]),H7 (K.2.t C.1.l)];have a9:∀j∈U2,t*cos j∈I 0 n:=λj s=>a4 (k.l.t K.1) (K.2.t N.l) j (by rwa[G7 S]);have hi:I0 (λj=>Gc' (t*cos j)*cos j) V0 0 (π/2):=((a5.o (X.m C1) a9).m C1).i S
  calc |Q t|<=∫ j in (0:Z)..(π/2),|Gc' (t*cos j)*cos j|:=Ab S
    _<=∫ _ in (0:Z)..(π/2),B:=Ar S hi.abs Bq λj s=>by
        rw[Gq,(U _ (a9 j s)).2]
        exact (Bj (Em ⟨Real.neg_one_le_cos j,Dw j⟩) (G8 _)).t
          (by rw[Go];exact af _ (a9 j s))
    _=(π/2)*B:=by rw[Sa,S7,S4]
 refine ⟨F,F',am,aa,ad,(T 0 k).1,
   by dsimp only[F];rw[H2 (by linarith),H7 (by linarith[H,C.1])];exact (a2 d (Ri k.l)).1,
   by dsimp only[F];rw[H2 (by linarith),H7 C.1.l];exact a1 q (Li N.l),
   aj,λy f=>?_,λy f=>?_⟩
 ·by_cases v:y<=d/2
  ·dsimp only[F];rw[H7 v];linarith[(a2 y ⟨f.1,by linarith⟩).1,a3 y f]
  ·by_cases r:y<=M
   ·dsimp only[F];rw[H2 v,H7 r];exact a3 y f
   ·dsimp only[F];rw[H2 v,H2 r];linarith[a1 y ⟨by linarith[r,C.1],f.2⟩,a3 y f]
 ·rcases f with ar | hhi
  ·by_cases ac:y< d;· exact (T y ac).1
   ·rw[Fg ar.2 (F4 ac)];dsimp only[F];rw[H2 (by linarith),H7 (by linarith[H,C.1])];exact (a2 d (Ri k.l)).1
  ·by_cases W:q< y;· exact (V y W).1
   ·rw[Fg (F4 W) hhi.1];dsimp only[F];rw[H2 (by linarith),H7 C.1.l];exact a1 q (Li N.l)
lemma Ld {c a4 T h:Z} (D:0< c) (B:c< a4) (C:a4< T) (K:T<π/4) (ai:0<=h) (W:h<=1) {f j P g i Q:Z->Z} (ay:∀e∈I T (π/2),f e=1/\j e=0/\P e=0) (az:∀e∈I T (π/2),g e=1/\i e=0/\Q e=0) (bt:J f (I c (π/2))) (bd:J j (I c (π/2))) (b2:J P (I c (π/2))) (bj:J g (I c (π/2))) (bi:J i (I c (π/2))) (b4:J Q (I c (π/2))) (as:∀e∈O c (π/2),Y f (j e) e/\Y j (P e) e) (ar:∀e∈O c (π/2),Y g (i e) e/\Y i (Q e) e) (al:∀e∈I c (π/2),|f e-1|<=h/\|j e|<=h/\|P e|<=h) (aj:∀e∈I c (π/2),|g e-1|<=h/\|i e|<=h/\|Q e|<=h) (ak:∀y∈I (cos a4) (cos c),Nb (Nm f g) y=π/2/\Nb (Nn f g j i) y=0):let r:=cos c
  let F:=cos a4;let p:=cos T;let M:=(2*π/sin c)*h
  ∃R F1' S F2':Z->Z,(∀t∈U0,Y R (F1' t) t)/\J F1' U0/\(∀t∈U0,t ∉ O p F->F1' t=0)/\R 0=0/\R p=0/\R F=0/\(∀t∈I p F,|F1' t|<=M)/\(∀t∈U0,Y S (F2' t) t)/\J F2' U0/\(∀t∈U0,t ∉ O p F->F2' t=0)/\S 0=0/\S p=0/\S F=0/\(∀t∈I p F,|F2' t|<=M)/\(∀y∈I 0 r,R y=Nb (Nm f g) y-π/2/\S y=Nb (Nn f g j i) y)/\(∀y∈I 0 p ∪ I F 1,R y=0/\S y=0):=by
 intro r F p M;have H:0< sin c:=B6 D (by linarith[B,C,K,L]);have a1:0< p:=Bs ⟨by linarith[D,B,C,L],by linarith[K,L]⟩;have a8:p< F:=Cb ⟨(D.t B).l,by linarith[C,K,L]⟩ ⟨(D.t (B.t C)).l,by linarith[K,L]⟩ C;have aa:F< r:=Cb ⟨D.l,by linarith[B,C,K,L]⟩ ⟨(D.t B).l,by linarith[C,K,L]⟩ B;have V:r<1:=(by rw[<-En];exact Cb ⟨Ha,by linarith[L]⟩ ⟨D.l,by linarith[B,C,K,L]⟩ D);have ag:arccos r=c:=E1 D.l (by linarith[B,C,K,L]);have b0:arccos p=T:=E1 (D.t (B.t C)).l (by linarith[K,L]);have A:Ga arccos (I 0 r) (I c (π/2)):=λx b=>⟨by rw[<-ag];exact Cc b.2,by rw[<-Dj];exact Cc b.1⟩;have ah:Ga arccos (I 0 p) (I T (π/2)):=λx b=>⟨by rw[<-b0];exact Cc b.2,by rw[<-Dj];exact Cc b.1⟩;have U:∀x∈I (0:Z) r,sin c<=√(1-x^2):=λx b=>(by rw[<-F5 H.l];apply D5;have bv:=C6 c;nlinarith only[bv,b.1,b.2,show r=cos c from rfl,a1,a8,aa]);let G1m':Z->Z:=λx=>-(f (arccos x)*j (arccos x)+g (arccos x)*i (arccos x))/√(1-x^2);let G2m':Z->Z:=λx=>(1/2)*((P (arccos x)-Q (arccos x))+2*x*(j (arccos x)-i (arccos x))/√(1-x^2)-(f (arccos x)-g (arccos x)));have a0:∀x∈I (0:Z) p,Nm f g x=1/\Nn f g j i x=0/\G1m' x=0/\G2m' x=0:=λx b=>(by have u:=ay _ (ah b);have w:=az _ (ah b);dsimp only[Nm,Nn,G1m',G2m'];rw[u.1,u.2.1,u.2.2,w.1,w.2.1,w.2.2];norm_num);have a2:=bt.o C3 A;have a9:=bd.o C3 A;have aw:=b2.o C3 A;have a3:=bj.o C3 A;have ab:=bi.o C3 A;have ax:=b4.o C3 A;have ac:J (λx:Z=>√(1-x^2)) (I 0 r):=(X.s (Dq.k 2)).q;have am:∀x∈I (0:Z) r,√(1-x^2)≠0:=λx b=>(H.tl (U x b)).z;have aq:∀x∈O (p/2) r,Y (Nm f g) (G1m' x) x/\Y (Nn f g j i) (G2m' x) x:=λx b=>by
  have a7:0< x:=(by linarith[b.1,a1]);have ae:x<1:=b.2.t V;have ap:0<1-x^2:=(by nlinarith only[a7,ae]);have af:0<√(1-x^2):=Sr ap
  have a5:arccos x∈O c (π/2):=
   ⟨by rw[<-ag];exact Ca (by linarith) b.2 V.l,
    by rw[<-Dj];exact Ca (by norm_num) a7 ae.l⟩
  have a6:=Real.hasDerivAt_arccos (by linarith) ae.ne;have an:=(as _ a5).1.o x a6;have b6:=(as _ a5).2.o x a6;have ao:=(ar _ a5).1.o x a6;have b3:=(ar _ a5).2.o x a6;have br:Y (λt:Z=>1-t^2) (-2*x) x:=(((El x).pw 2).cs 1).d (by simp only[Nat.cast_ofNat,Nat.reduceSub,S5,id_eq];ring);have b1:Y (λt:Z=>√(1-t^2)) (-x/√(1-x^2)) x:=(br.q ap.z).d (by field_simp[af.z])
  refine ⟨(((an.pw 2).fa (ao.pw 2)).dc 2).d (by
      dsimp only[G1m',S2];simp only[Nat.cast_ofNat,Nat.reduceSub,S5];field_simp[af.z];ring),
    ((((b6.fs b3).fm b1).fa ((an.fs ao).fm (El x))).cm (-(1/2:Z))).d (by
      dsimp only[G2m',S2];simp only[id_eq,mul_one];field_simp[af.z];ring)⟩
 have bf:∀x∈I (0:Z) r,|G1m' x|<=4*h/sin c:=λx b=>(by dsimp only[G1m'];have u:=al _ (A b);have w:=aj _ (A b);have bu:|f (arccos x)|<=2:=Em ⟨by linarith[(Ep u.1).1,W],by linarith[(Ep u.1).2,W]⟩;have bx:|g (arccos x)|<=2:=Em ⟨by linarith[(Ep w.1).1,W],by linarith[(Ep w.1).2,W]⟩;rw[Gt,H0,G2 (H.tl (U x b))];have ad:|f (arccos x)*j (arccos x)+g (arccos x)*i (arccos x)|<=4*h:=(by have h1:=Gb (f (arccos x)*j (arccos x)) (g (arccos x)*i (arccos x));rw[Gq,Gq] at h1;have h2:=Gf bu u.2.1 (G8 _) (by norm_num);have h3:=Gf bx w.2.1 (G8 _) (by norm_num);linarith);exact (Bc ad (H.tl (U x b)).l).t (Bl (by positivity) H (U x b)));have bg:∀x∈I (0:Z) r,|G2m' x|<=4*h/sin c:=λx b=>(by dsimp only[G2m'];have u:=al _ (A b);have w:=aj _ (A b);have c0:|f (arccos x)-g (arccos x)|<=2*h:=(by rw[show f (arccos x)-g (arccos x)=(f (arccos x)-1)-(g (arccos x)-1) by ring];exact (H1 _ _).t (by linarith[u.1,w.1]));have bq:|j (arccos x)-i (arccos x)|<=2*h:=(H1 _ _).t (by linarith[u.2.1,w.2.1]);have bk:|P (arccos x)-Q (arccos x)|<=2*h:=(H1 _ _).t (by linarith[u.2.2,w.2.2]);have bh:|2*x*(j (arccos x)-i (arccos x))/√(1-x^2)|<=4*h/sin c:=(by rw[Gt,Gq,Gq,G2 Gz,Eo b.1,G2 (H.tl (U x b))];have ad:2*x*|j (arccos x)-i (arccos x)|<=4*h:=(by nlinarith only[b.1,b.2.t V.l,bq,ai]);exact (Bc ad (H.tl (U x b)).l).t (Bl (by positivity) H (U x b)));have b8:2*h<=2*h/sin c:=(by rw[Ff H];nlinarith only[ai,Dt c]);rw[Gq,G2 (by norm_num:(0:Z)<1/2)];have h1:=H1 ((P (arccos x)-Q (arccos x))+2*x*(j (arccos x)-i (arccos x))/√(1-x^2)) (f (arccos x)-g (arccos x));have h2:=Gb (P (arccos x)-Q (arccos x)) (2*x*(j (arccos x)-i (arccos x))/√(1-x^2));linarith[h1,h2,bk,bh,c0,b8,show 4*h/sin c=2*(2*h/sin c) by ring]);have b5:(π/2)*(4*h/sin c)=M:=(by dsimp only[M];ring);obtain ⟨R,F1',c1,bp,bz,bw,b9,ba,au,bc,bo⟩:=M5 (c₀:=1) (G:=Nm f g) (G':=G1m') a1 a8 aa V (((a2.k 2).a (a3.k 2)).dc 2) ((((a2.m a9).a (a3.m ab)).n).v ac am) (λx b=>⟨(a0 x b).1,(a0 x b).2.2.1⟩) (λx b=>(aq x b).1) bf (λy N=>by rw[Sc];exact (ak y N).1);obtain ⟨S,F2',bs,bl,bm,c2,bb,b7,av,be,bn⟩:=M5 (c₀:=0) (G:=Nn f g j i) (G':=G2m') a1 a8 aa V (X.m (((a9.s ab).m ac).a ((a2.s a3).m Dq))) (X.m (((aw.s ax).a (((X.m Dq).m (a9.s ab)).v ac am)).s (a2.s a3))) (λx b=>⟨(a0 x b).2.1,(a0 x b).2.2.2⟩) (λx b=>(aq x b).2) bg (λy N=>by rw[Se];exact (ak y N).2);rw[b5] at au av
 exact ⟨R,F1',S,F2',c1,bp,bz,bw,b9,ba,au,bs,bl,bm,c2,bb,b7,av,
   λy N=>⟨by simpa only[Sc] using bc y N,by simpa only[Se,S7] using be y N⟩,
   λy N=>⟨bo y N,bn y N⟩⟩
lemma No {k v i m c:Z} (H:0< k) (r:k< v) (q:v< i) (x:i< m) (A:m<π/2) {K C B fm fm' fm'':Z->Z} (a0:J B (I (-i) i)) (a4:J fm (I k (π/2))) (a1:J fm'' (I k (π/2))) (N:∀b∈O (-i) i,Y K (C b) b/\Y C (B b) b) (P:∀b∈O k (π/2),Y fm (fm' b) b/\Y fm' (fm'' b) b) (Q:∀b∈O k i,K b=fm b) (T:∀b∈I m (π/2),fm b=c/\fm' b=0/\fm'' b=0):∃F F' F'':Z->Z,(∀b∈O (-i) i,F b=K b/\F' b=C b/\F'' b=B b)/\(∀b∈O k (π/2),F b=fm b/\F' b=fm' b/\F'' b=fm'' b)/\(∀b∈I m (π/2),F b=c/\F' b=0/\F'' b=0)/\(∀b∈U2,Y F (F' b) b/\Y F' (F'' b) b)/\J F U2/\J F' U2/\J F'' U2/\(∀b∈I k (π/2),F b=fm b):=by
 have M:∀b∈O k i,C b=fm' b:=λb d=>(N b ⟨by linarith[d.1,H,r,q],d.2⟩).1.unique
   ((P b ⟨d.1,d.2.t (x.t A)⟩).1.e (by
     filter_upwards [F8 d.1 d.2] with a j;exact Q a j))
 have U:∀b∈O k i,B b=fm'' b:=λb d=>(N b ⟨by linarith[d.1,H,r,q],d.2⟩).2.unique
   ((P b ⟨d.1,d.2.t (x.t A)⟩).2.e (by
     filter_upwards [F8 d.1 d.2] with a j;exact M a j))
 let F:Z->Z:=λb=>if b<=v then K b else if b<=m then fm b else c
 let F':Z->Z:=λb=>if b<=v then C b else if b<=m then fm' b else 0
 let F'':Z->Z:=λb=>if b<=v then B b else if b<=m then fm'' b else 0
 have D:∀b∈O (-i) i,F b=K b/\F' b=C b/\F'' b=B b:=λb d=>by
  dsimp only[F,F',F'']
  by_cases n:b<=v;· simp only[if_pos n,and_self]
  ·have f:b∈O k i:=⟨r.t (Fa n),d.2⟩;simp only[if_neg n,if_pos (d.2.trans x).le];exact ⟨(Q b f).y,(M b f).y,(U b f).y⟩
 have z:∀b∈O k (π/2),F b=fm b/\F' b=fm' b/\F'' b=fm'' b:=λb d=>by
  dsimp only[F,F',F'']
  by_cases n:b<=v
  ·have f:b∈O k i:=⟨d.1,n.tt q⟩;simp only[if_pos n];exact ⟨Q b f,M b f,U b f⟩
  ·by_cases p:b<=m;· simp only[if_neg n,if_pos p,and_self]
   ·simp only[if_neg n,if_neg p];have S:=T b ⟨F7 p,d.2.l⟩;exact ⟨S.1.y,S.2.1.y,S.2.2.y⟩
 have G:∀b,m< b->F b=c/\F' b=0/\F'' b=0:=λb d=>(by simp only[F,F',F'',if_neg (not_le_of_gt ((q.trans x).trans d)),if_neg (not_le_of_gt d),and_self]);have W:∀b∈I m (π/2),F b=c/\F' b=0/\F'' b=0:=λb d=>by
  by_cases h:b=m
  ·rw[h];simp only[F,F',F'',if_neg (not_le_of_gt (q.trans x)),if_pos le_rfl];exact T m (Li A.l)
  ·exact G b (E6 d.1 (Ne.y h))
 have R:∀b∈U2,Y F (F' b) b/\Y F' (F'' b) b:=λb d=>by
  by_cases n:b< i
  ·have f:b∈O (-i) i:=⟨by linarith[d.1,H,r,q],n⟩;have h:=N b f;have s:=D b f;rw[s.2.1,s.2.2]
   exact ⟨h.1.e (by filter_upwards [F8 f.1 f.2] with a j;exact (D a j).1),
          h.2.e (by filter_upwards [F8 f.1 f.2] with a j;exact (D a j).2.1)⟩
  ·by_cases p:m< b
   ·have s:=G b p;rw[s.2.1,s.2.2]
    exact ⟨(Da b c).e (by filter_upwards [Eu p] with a j;exact (G a j).1),
           (Da b (0:Z)).e (by filter_upwards [Eu p] with a j;exact (G a j).2.1)⟩
   ·have f:b∈O k (π/2):=⟨by linarith,by linarith⟩;have h:=P b f;have s:=z b f;rw[s.2.1,s.2.2]
    exact ⟨h.1.e (by filter_upwards [F8 f.1 f.2] with a j;exact (z a j).1),
           h.2.e (by filter_upwards [F8 f.1 f.2] with a j;exact (z a j).2.1)⟩
 have V:J F U2:=λb d=>(R b d).1.ct.w;have a3:J F' U2:=λb d=>(R b d).2.ct.w;have a2:J F'' U2:=λb d=>by
  by_cases n:b< i
  ·have f:b∈O (-i) i:=⟨by linarith[d.1,H,r,q],n⟩
   exact ((a0.ct (Ez f.1 f.2)).g (by
     filter_upwards [F8 f.1 f.2] with a j;exact (D a j).2.2.y)).w
  ·by_cases p:m< b
   ·exact ((Cv:ContinuousAt (λ_=>(0:Z)) b).g (by
       filter_upwards [Eu p] with a j;exact (G a j).2.2.y)).w
   ·have f:b∈O k (π/2):=⟨by linarith,by linarith⟩
    exact ((a1.ct (Ez f.1 f.2)).g (by
      filter_upwards [F8 f.1 f.2] with a j;exact (z a j).2.2.y)).w
 exact ⟨F,F',F'',D,z,W,R,V,a3,a2,Kz (r.t (q.t (x.t A))) (V.u (Cp H.l)) a4 λb d=>(z b d).1⟩
set_option maxHeartbeats 400000 in
lemma Lq {n a0 M d7 N:Z} (F:0< n) (aa:n< a0) (a3:a0< M) (ac:M<π/4) (j:n< d7/\d7< N/\N< a0) {p a8 al w a7 an:Z->Z} (cn:∀e∈I M (π/2),p e=1/\a8 e=0/\al e=0) (co:∀e∈I M (π/2),w e=1/\a7 e=0/\an e=0) (dy:∀e∈I n (π/2),0< p e) (dz:∀e∈I n (π/2),0< w e) (as:J p (I n (π/2))) (d4:J a8 (I n (π/2))) (cx:J al (I n (π/2))) (ap:J w (I n (π/2))) (dd:J a7 (I n (π/2))) (cz:J an (I n (π/2))) (ej:∀e∈O n (π/2),Y p (a8 e) e/\Y a8 (al e) e) (eh:∀e∈O n (π/2),Y w (a7 e) e/\Y a7 (an e) e) (eb:∀e∈I n (π/2),|p e-1|<=1/1000/\|a8 e|<=1/1000/\|al e|<=1/1000) (e5:∀e∈I n (π/2),|w e-1|<=1/1000/\|a7 e|<=1/1000/\|an e|<=1/1000) {F1 F1' F2 F2' b7 bs aw br:Z->Z} (d5:∀t∈U0,Y F1 (F1' t) t) (bv:J F1' U0) (d8:F1 0=0) (da:∀t∈U0,Y F2 (F2' t) t) (bu:J F2' U0) (d9:F2 0=0) (cg:∀y∈I 0 (cos n),F1 y=Nb (Nm p w) y-π/2/\F2 y=Nb (Nn p w a8 a7) y) (cj:∀y∈I 0 (cos M) ∪ I (cos a0) 1,F1 y=0/\F2 y=0) (e6:J bs (I (-N) N)) (ea:J br (I (-N) N)) (b8:∀e∈O (-N) N,Y (Oh (cos M) (cos a0) F1') (b7 e) e/\Y b7 (bs e) e/\Y (Oi (cos M) (cos a0) F2') (aw e) e/\Y aw (br e) e) (e1:b7 0=0) (cs:aw 0=0) (dv:∀e∈I (-N) N,|Oh (cos M) (cos a0) F1' e-1|<=1/100/\|b7 e|<=1/100/\|bs e|<=1/100/\|Oi (cos M) (cos a0) F2' e|<=1/100/\|aw e|<=1/100/\|br e|<=1/100) (bn:∀e∈O 0 N,Oh (cos M) (cos a0) F1' e=1+Nc F1' (cos e)/\Oi (cos M) (cos a0) F2' e*sin e=2*∫ D in e..(π/2),Nc F2' (cos D)/\-(1/2)*(aw e*sin e+Oi (cos M) (cos a0) F2' e*cos e)=Nc F2' (cos e)):∃R Q R'' r P ad:Z->Z,(∀e∈I M (π/2),R e=1/\Q e=0/\R'' e=0/\r e=1/\P e=0/\ad e=0)/\J R U2/\J Q U2/\J R'' U2/\J r U2/\J P U2/\J ad U2/\(∀e∈U2,Y R (Q e) e/\Y Q (R'' e) e/\Y r (P e) e/\Y P (ad e) e)/\Q 0=0/\P 0=0/\(∀e∈U2,|R e-1|<=1/20/\|Q e|<=1/20/\|R'' e|<=1/20/\|r e-1|<=1/20/\|P e|<=1/20/\|ad e|<=1/20)/\(∀y∈I 0 (cos M) ∪ I (cos a0) 1,Nb (Nm R r) y=π/2/\Nb (Nn R r Q P) y=0)/\(∀e∈I n (π/2),R e=p e/\r e=w e):=by
 set a2:=cos n;set bg:=cos a0;set bd:=cos M;have af:M<π/2:=(by linarith only[ac,L]);have ch:0< bd:=Bs ⟨by linarith only[F,aa,a3,L],af⟩;have bo:bd< bg:=Cb ⟨(F.t aa).l,by linarith only[a3,ac,L]⟩ ⟨(F.t (aa.t a3)).l,by linarith only[ac,L]⟩ a3;have cu:bg< a2:=Cb ⟨F.l,by linarith only[aa,a3,ac,L]⟩ ⟨(F.t aa).l,by linarith only[a3,ac,L]⟩ aa;have a5:a2<1:=(by rw[<-En];exact Cb ⟨Ha,L.l⟩ ⟨F.l,by linarith only[aa,a3,ac,L]⟩ F);have be:0< a2:=ch.t (bo.t cu);have bp:arccos a2=n:=E1 F.l (by linarith only[aa,a3,ac,L]);have ag:Ga arccos (I 0 a2) (I n (π/2)):=λx hx=>⟨by rw[<-bp];exact Cc hx.2,by rw[<-Dj];exact Cc hx.1⟩;have b6:Ga arccos U0 U2:=λx hx=>⟨Cy x,by rw[<-Dj];exact Cc hx.1⟩;have cl:∀ (F':Z->Z),J F' U0->J (Nc F') U0:=λF' eg=>(X.m Dq).m (Hh (by positivity) (eg.o (D7.m (Cj.o E5).c) λq hq=>⟨G3 hq.1.1 (An hq.2.1 (by linarith only[hq.2.2,L])),(Bz hq.1.1 (Dt q.2)).t hq.1.2⟩));have b4:=cl F1' bv;have b5:=cl F2' bu;have ce:∀t∈I (0:Z) a2,Nm p w t=1+Nc F1' t:=by
  refine Jf be ((((as.o C3 ag).k 2).a ((ap.o C3 ag).k 2)).dc 2) (X.a (b4.u (E8 Ha a5.l))) λy U=>?_
  have hi:I0 (λW=>Nc F1' (y*cos W)) V0 0 (π/2):=(b4.o (X.m C1) λW a6=>⟨G3 U.1 (Bd ⟨by linarith only[a6.1,L],a6.2⟩),(Bz U.1 (Dw W)).t (U.2.t a5.l)⟩).i (by positivity);have ed:Nb (λt=>1+Nc F1' t) y=π/2+Nb (Nc F1') y:=(by dsimp only[Nb];rw[B0 Bq hi,Sa,S7,S4,Go]);rw[ed,Kl d5 bv d8 y ⟨U.1,U.2.t a5.l⟩,(cg y U).1];ring
 have cf:∀t∈I (0:Z) a2,Nn p w a8 a7 t=Nc F2' t:=by
  refine Jf be (X.m ((((d4.o C3 ag).s (dd.o C3 ag)).m ((X.s (Dq.k 2)).q)).a (((as.o C3 ag).s (ap.o C3 ag)).m Dq))) (b5.u (E8 Ha a5.l)) λy U=>?_
  rw[Kl da bu d9 y ⟨U.1,U.2.t a5.l⟩,(cg y U).2]
 let ab:Z->Z:=λe=>(p e^2+w e^2)/2;let ah:Z->Z:=λe=>p e*a8 e+w e*a7 e;let am:Z->Z:=λe=>a8 e^2+p e*al e+a7 e^2+w e*an e;let a1:Z->Z:=λe=>p e-w e;let ai:Z->Z:=λe=>a8 e-a7 e;let av:Z->Z:=λe=>al e-an e;have au:∀e∈O n (π/2),Y ab (ah e) e/\Y ah (am e) e/\Y a1 (ai e) e/\Y ai (av e) e:=λe h=>by
  have H:=ej e h;have K:=eh e h
  exact ⟨(((H.1.pw 2).fa (K.1.pw 2)).dc 2).d (by
      dsimp only[ah];simp only[Nat.cast_ofNat,Nat.reduceSub,S5];ring),
    ((H.1.fm H.2).fa (K.1.fm K.2)).d (by dsimp only[am];ring),
    H.1.fs K.1,H.2.fs K.2⟩
 have cr:∀e∈O n N,Oh bd bg F1' e=ab e/\Oi bd bg F2' e=a1 e:=λe h=>by
  have ax:e<π/2:=h.2.t (j.2.2.t (a3.t af));have ba:0< e:=F.t h.1;have bb:=bn e ⟨ba,h.2⟩;have bt:∀D,n<=D->D<=π/2->cos D∈I (0:Z) a2:=λD h1 h2=>⟨Bd ⟨by linarith only[F,h1,L],h2⟩,Cm ⟨F.l,by linarith only[aa,a3,ac,L]⟩ ⟨by linarith only[F,h1],by linarith only[h2,L]⟩ h1⟩;refine ⟨by rw[bb.1,<-ce (cos e) (bt e h.1.l ax.l)];dsimp only[Nm,ab];rw[E1 ba.l (by linarith only[ax,L])],?_⟩;have dt:J (λD=>Nc F2' (cos D)) (I e (π/2)):=b5.o C1 λD a9=>⟨(bt D (h.1.l.t a9.1) a9.2).1,Dw D⟩
  have d2:=A3 (f:=λD=>a1 D*sin D) ax.l (((as.s ap).u (Cp h.1.l)).m C2)
   (λD a9=>by
     have de:0< D:=ba.t a9.1;have c6:=cf (cos D) (bt D (h.1.t a9.1).l a9.2.l);dsimp only[Nn] at c6
     rw[E1 de.l (by linarith only[a9.2,L]),
       show 1-cos D^2=sin D^2 by have:=C6 D;linarith only[this],
       F5 (An de.l (by linarith only[a9.2,L]))] at c6
     refine ((au D ⟨h.1.t a9.1,a9.2⟩).2.2.1.fm (Ci D)).d ?_
     dsimp only[a1,ai];linarith only[c6])
   (dt.cm (-2) |>.i ax.l)
  have e7:a1 (π/2)=0:=(by dsimp only[a1];rw[(cn (π/2) (Ri af.l)).1,(co (π/2) (Ri af.l)).1,Sf]);rw[e7,Se,Gn,Al] at d2;exact mul_right_cancel₀ (B6 ba (by linarith only[ax,L])).z (by linarith only[bb.2.1,d2])
 have ak:∀e∈I M (π/2),ab e=1/\ah e=0/\am e=0/\a1 e=0/\ai e=0/\av e=0:=λe h=>(by have H:=cn e h;have K:=co e h;dsimp only[ab,ah,am,a1,ai,av];rw[H.1,H.2.1,H.2.2,K.1,K.2.1,K.2.2];norm_num);obtain ⟨A,A',A'',b0,c2,bf,ee,dh,ef,e8,e2⟩:=No (c:=1) (fm:=ab) (fm':=ah) (fm'':=am) F j.1 j.2.1 (j.2.2.t a3) af e6 (((as.k 2).a (ap.k 2)).dc 2) ((((d4.k 2).a (as.m cx)).a (dd.k 2)).a (ap.m cz)) (λe h=>⟨(b8 e h).1,(b8 e h).2.1⟩) (λe h=>⟨(au e h).1,(au e h).2.1⟩) (λe h=>(cr e h).1) (λe h=>⟨(ak e h).1,(ak e h).2.1,(ak e h).2.2.1⟩);obtain ⟨B,B',B'',ao,az,bc,ay,ar,b2,bw,cq⟩:=No (c:=0) (fm:=a1) (fm':=ai) (fm'':=av) F j.1 j.2.1 (j.2.2.t a3) af ea (as.s ap) (cx.s cz) (λe h=>⟨(b8 e h).2.2.1,(b8 e h).2.2.2⟩) (λe h=>⟨(au e h).2.2.1,(au e h).2.2.2⟩) (λe h=>(cr e h).2) (λe h=>⟨(ak e h).2.2.2.1,(ak e h).2.2.2.2.1,(ak e h).2.2.2.2.2⟩);have ct:∀e∈U2,|A e-1|<=1/100/\|A' e|<=1/100/\|A'' e|<=1/100/\|B e|<=1/100/\|B' e|<=1/100/\|B'' e|<=1/100:=λe h=>by
  by_cases h1:e< N
  ·have T:e∈O (-N) N:=⟨by linarith only[h.1,F,j.1,j.2.1],h1⟩;rw[(b0 e T).1,(b0 e T).2.1,(b0 e T).2.2,(ao e T).1,(ao e T).2.1,(ao e T).2.2];exact dv e (o T)
  ·by_cases h2:M<=e
   ·rw[(bf e ⟨h2,h.2⟩).1,(bf e ⟨h2,h.2⟩).2.1,(bf e ⟨h2,h.2⟩).2.2,(bc e ⟨h2,h.2⟩).1,(bc e ⟨h2,h.2⟩).2.1,(bc e ⟨h2,h.2⟩).2.2];norm_num
   ·have T:e∈O n (π/2):=⟨by linarith only[h1,j.1,j.2.1],by linarith only[h2,af]⟩;rw[(c2 e T).1,(c2 e T).2.1,(c2 e T).2.2,(az e T).1,(az e T).2.1,(az e T).2.2];have H:=eb e (o T);have K:=e5 e (o T);have cc:∀x y:Z,|x|<=1/1000->|y|<=1/1000->|x-y|<=1/100:=λx y hx U=>(H1 x y).t (by linarith only[hx,U]);have dq:|p e|<=2:=Em ⟨by linarith only[(Ep H.1).1],by linarith only[(Ep H.1).2]⟩;have dn:|w e|<=2:=Em ⟨by linarith only[(Ep K.1).1],by linarith only[(Ep K.1).2]⟩;have dk:∀a:Z,|a-1|<=1/1000->|a^2-1|<=3/1000:=λa ha=>by
     have ei:|a+1|<=3:=(by rw[show a+1=(a-1)+2 by ring];exact (Gb (a-1) 2).t (by norm_num;linarith only[ha]));rw[show a^2-1=(a-1)*(a+1) by ring,Gq];exact (Gf ha ei (G8 _) (by norm_num)).t (by norm_num)
    have bj:∀a b:Z,|a|<=2->|b|<=1/1000->|a*b|<=2/1000:=λa b ha G=>(by rw[Gq];exact (Gf ha G (G8 _) (by norm_num)).t (by norm_num));have b3:∀b:Z,|b|<=1/1000->|b^2|<=1/1000:=λb G=>(by rw[sq,Gq];exact (Gf G G (G8 _) (by norm_num)).t (by norm_num));dsimp only[ab,ah,am,a1,ai,av]
    refine ⟨?_,(Gb _ _).t (by linarith only[bj _ _ dq H.2.1,bj _ _ dn K.2.1]),?_,
      by rw[show p e-w e=(p e-1)-(w e-1) by ring];exact cc _ _ H.1 K.1,
      cc _ _ H.2.1 K.2.1,cc _ _ H.2.2 K.2.2⟩
    ·rw[show (p e^2+w e^2)/2-1=((p e^2-1)+(w e^2-1))/2 by ring,Gt,G2 (by norm_num:(0:Z)<2)];linarith only[Gb (p e^2-1) (w e^2-1),dk _ H.1,dk _ K.1]
    ·exact ((Gb _ _).t (Gd ((Gb _ _).t (Gd (Gb _ _) Ha)) Ha)).t
      (by linarith only[b3 _ H.2.1,bj _ _ dq H.2.2,b3 _ K.2.1,bj _ _ dn K.2.2])
 let S:Z->Z:=λe=>√(4*A e-B e^2);let V:Z->Z:=λe=>(2*A' e-B e*B' e)/S e;let S'':Z->Z:=λe=>(2*A'' e-B' e^2-B e*B'' e-V e^2)/S e;let R:Z->Z:=λe=>(S e+B e)/2;let Q:Z->Z:=λe=>(V e+B' e)/2;let R'':Z->Z:=λe=>(S'' e+B'' e)/2;let r:Z->Z:=λe=>(S e-B e)/2;let P:Z->Z:=λe=>(V e-B' e)/2;let ad:Z->Z:=λe=>(S'' e-B'' e)/2;have b9:∀e∈U2,0<4*A e-B e^2/\|S e-2|<=2/100/\|V e|<=2/100/\|S'' e|<=2/100:=λe h=>by
  have G:=ct e h;have dl:=Ep G.1;have dm:=Ep G.2.2.2.1;have c3:(198/100:Z)^2<=4*A e-B e^2/\4*A e-B e^2<=(202/100:Z)^2:=⟨by nlinarith only[dl.1,dm.1,dm.2],by nlinarith only[dl.2,Gj (B e)]⟩;have bz:198/100<=S e:=(by have:=D5 c3.1;rwa[F5 (by norm_num)] at this);have e4:S e<=202/100:=(by have:=D5 c3.2;rwa[F5 (by norm_num)] at this);have cv:0< S e:=(by linarith only[bz]);have d3:∀x:Z,|x|<=3/100->|x/S e|<=2/100:=λx hx=>(by rw[Gt,G2 cv,Fd cv];linarith only[hx,bz]);have bh:∀a b:Z,|a|<=2/100->|b|<=2/100->|a*b|<=1/1000:=λa b ha G=>by rw[Gq];exact (Gf ha G (G8 _) (by norm_num)).t (by norm_num)
  have c9:|V e|<=2/100:=d3 _ ((H1 _ _).t (by
    rw[Gq,G2 (by norm_num:(0:Z)<2)]
    linarith only[G.2.1,bh _ _ (G.2.2.2.1.t (by norm_num)) (G.2.2.2.2.1.t (by norm_num))]))
  have cd:|S'' e|<=2/100:=d3 _ (((H1 _ _).t (Gd ((H1 _ _).t (Gd (H1 _ _) Ha)) Ha)).t (by
    rw[Gq,G2 (by norm_num:(0:Z)<2),sq,sq]
    linarith only[G.2.2.1,bh _ _ (G.2.2.2.2.1.t (by norm_num)) (G.2.2.2.2.1.t (by norm_num)),
      bh _ _ (G.2.2.2.1.t (by norm_num)) (G.2.2.2.2.2.t (by norm_num)),bh _ _ c9 c9]))
  exact ⟨by linarith only[c3.1,show (0:Z)<(198/100)^2 by norm_num],Em ⟨by linarith only[bz],by linarith only[e4]⟩,c9,cd⟩
 have bi:∀e∈U2,Y S (V e) e/\Y V (S'' e) e:=λe h=>by have dr:=ee e h;have cb:=ay e h;have aq:=b9 e h;have bx:0< S e:=Sr aq.1;have e0:Y (λa=>4*A a-B a^2) (4*A' e-2*B e*B' e) e:=((dr.1.cm 4).fs (cb.1.pw 2)).d (by simp only[Nat.cast_ofNat,Nat.reduceSub,S5]);have dg:Y S (V e) e:=(e0.q aq.1.z).d (by dsimp only[V,S];field_simp[bx.z];ring);have dx:Y (λa=>2*A' a-B a*B' a) (2*A'' e-B' e^2-B e*B'' e) e:=((dr.2.cm 2).fs (cb.1.fm cb.2)).d (by ring);exact ⟨dg,(dx.v dg bx.z).d (by dsimp only[S'',V];field_simp[bx.z])⟩
 have cy:∀e∈U2,S e≠0:=λe h=>(Sr (b9 e h).1).z;have bm:J S U2:=((X.m dh).s (ar.k 2)).q;have c1:J V U2:=((X.m ef).s (ar.m b2)).v bm cy;have d0:J S'' U2:=((((X.m e8).s (b2.k 2)).s (ar.m bw)).s (c1.k 2)).v bm cy;have ck:∀e∈I n (π/2),R e=p e/\r e=w e:=λe h=>by have e3:S e=p e+w e:=(by dsimp only[S];rw[e2 e h,cq e h];dsimp only[ab,a1];rw[show 4*((p e^2+w e^2)/2)-(p e-w e)^2=(p e+w e)^2 by ring,F5 (add_pos (dy e h) (dz e h)).l]);dsimp only[R,r];rw[e3,cq e h];dsimp only[a1];exact ⟨by ring,by ring⟩
 have cp:∀t∈O (0:Z) 1,¬ t<=a2->arccos t∈O (0:Z) n:=λt C ae =>
  ⟨by rw[<-Real.arccos_one];exact Ca (by linarith only[C.1]) C.2 Ha,
   by rw[<-bp];exact Ca (by linarith only[be]) (Fa ae) C.2.l⟩
 have ci:∀t∈U0,Nm R r t=A (arccos t):=λt C=>(by dsimp only[Nm,R,r];have b3:=Ew (b9 _ (b6 C)).1.l;dsimp only[S] at b3 ⊢;linear_combination b3/4);have dw:∀t∈U0,Nm R r t=1+Nc F1' t:=Kz Fl ((dh.o C3 b6).g ci) (X.a b4) λt C=>by
   by_cases ae:t<=a2
   ·have di:=ck _ (ag ⟨C.1.l,ae⟩);rw[show Nm R r t=Nm p w t by dsimp only[Nm];rw[di.1,di.2]];exact ce t ⟨C.1.l,ae⟩
   ·have a4:=cp t C ae;rw[ci t (o C),(b0 _ ⟨by linarith only[a4.1,F,j.1,j.2.1],a4.2.t (j.1.t j.2.1)⟩).1,(bn _ ⟨a4.1,a4.2.t (j.1.t j.2.1)⟩).1,Dr (by linarith only[C.1]) C.2.l]
 have bq:∀t∈U0,Nn R r Q P t=-(1/2)*(B' (arccos t)*√(1-t^2)+B (arccos t)*t):=λt _=>(by dsimp only[Nn,R,r,Q,P];ring);have cw:J (Nn R r Q P) U0:=(X.m (((b2.o C3 b6).m ((X.s (Dq.k 2)).q)).a ((ar.o C3 b6).m Dq))).g bq;have ds:∀t∈I (0:Z) a2,Nn R r Q P t=Nc F2' t:=Kz be (cw.u (E8 Ha a5.l)) (b5.u (E8 Ha a5.l)) λt C=>by
   have a4:arccos t∈O n (π/2):=
    ⟨by rw[<-bp];exact Ca (by linarith only[C.1]) C.2 a5.l,
     by rw[<-Dj];exact Ca (by norm_num) C.1 (C.2.l.t a5.l)⟩
   rw[bq t ⟨C.1.l,C.2.l.t a5.l⟩,(az _ a4).1,(az _ a4).2.1];exact cf t (o C)
 have du:∀t∈U0,Nn R r Q P t=Nc F2' t:=Kz Fl cw b5 λt C=>by
   by_cases ae:t<=a2;· exact ds t ⟨C.1.l,ae⟩
   ·have a4:=cp t C ae;have hl:=ao _ ⟨by linarith only[a4.1,F,j.1,j.2.1],a4.2.t (j.1.t j.2.1)⟩;have bb:=bn _ ⟨a4.1,a4.2.t (j.1.t j.2.1)⟩;have ec:cos (arccos t)=t:=Dr (by linarith only[C.1]) C.2.l;rw[bq t (o C),hl.1,hl.2.1,<-E4 t];have df:=bb.2.2;rw[ec] at df;exact df
 have c7:(0:Z)∈O (-N) N:=⟨by linarith only[F,j.1,j.2.1],F.t (j.1.t j.2.1)⟩;have db:V 0=0:=(by dsimp only[V];rw[(b0 0 c7).2.1,(ao 0 c7).2.1,e1,cs];norm_num);have d6:B' 0=0:=by rw[(ao 0 c7).2.1,cs]
 refine ⟨R,Q,R'',r,P,ad,?_,
   (bm.a ar).dc 2,(c1.a b2).dc 2,(d0.a bw).dc 2,
   (bm.s ar).dc 2,(c1.s b2).dc 2,(d0.s bw).dc 2,
   λe h=>⟨((bi e h).1.fa (ay e h).1).dc 2,((bi e h).2.fa (ay e h).2).dc 2,((bi e h).1.fs (ay e h).1).dc 2,((bi e h).2.fs (ay e h).2).dc 2⟩,
   by dsimp only[Q];rw[db,d6];norm_num,by dsimp only[P];rw[db,d6];norm_num,?_,?_,ck⟩
 ·intro e h;have ca:=bf e h;have aj:=bc e h;have cd:S e=2:=(by dsimp only[S];rw[ca.1,aj.1];norm_num);have d1:V e=0:=(by dsimp only[V];rw[ca.2.1,aj.1];norm_num);have e9:S'' e=0:=(by dsimp only[S''];rw[ca.2.2,aj.1,aj.2.1,d1];norm_num);dsimp only[R,Q,R'',r,P,ad];rw[cd,d1,e9,aj.1,aj.2.1,aj.2.2];norm_num
 ·intro e h;have aq:=b9 e h;have c8:=ct e h;have c5:∀a b:Z,|a|<=2/100->|b|<=1/100->|(a+b)/2|<=1/20/\|(a-b)/2|<=1/20:=λa b ha G=>by
   have bk:=Ep ha;have bl:=Ep G;exact ⟨Em ⟨by linarith only[bk.1,bl.1],by linarith only[bk.2,bl.2]⟩,Em ⟨by linarith only[bk.1,bl.2],by linarith only[bk.2,bl.1]⟩⟩
  have h0:=c5 _ _ aq.2.1 c8.2.2.2.1;have h1:=c5 _ _ aq.2.2.1 c8.2.2.2.2.1;have h2:=c5 _ _ aq.2.2.2 c8.2.2.2.2.2;dsimp only[R,Q,R'',r,P,ad]
  exact ⟨by simpa only[show (S e+B e)/2-1=(S e-2+B e)/2 by ring] using h0.1,h1.1,h2.1,
         by simpa only[show (S e-B e)/2-1=(S e-2 - B e)/2 by ring] using h0.2,h1.2,h2.2⟩
 ·intro y U;have b1:y∈U0:=U.elim (λdp=>⟨dp.1,dp.2.t (bo.l.t (cu.l.t a5.l))⟩) (λdj=>⟨(ch.t bo).l.t dj.1,dj.2⟩);have c0:(0:Z)<=π/2:=(by positivity);have c4:∀W∈uIcc (0:Z) (π/2),y*cos W∈U0:=λW a6=>by
   rw[G7 c0] at a6;exact ⟨G3 b1.1 (Bd ⟨by linarith only[a6.1,L],a6.2⟩),(Bz b1.1 (Dw W)).t b1.2⟩
  refine ⟨?_,?_⟩
  ·dsimp only[Nb];rw[Au λW a6=>dw _ (c4 W a6)];have hi:I0 (λW=>Nc F1' (y*cos W)) V0 0 (π/2):=(b4.o (X.m C1) λW a6=>c4 W (by rwa[G7 c0])).i c0;rw[B0 Bq hi,Sa,S7,S4,Go];change π/2+Nb (Nc F1') y=π/2;rw[Kl d5 bv d8 y b1,(cj y U).1,S6]
  ·dsimp only[Nb];rw[Au λW a6=>du _ (c4 W a6)];change Nb (Nc F2') y=0;rw[Kl da bu d9 y b1,(cj y U).2]
set_option maxHeartbeats 400000 in
lemma J8:∃ (w:Z) (_hδ:0< w),w<=1/12/\∃ (i:Z) (_hε:0< i),let A:=arctan (1-13*w/4)
  let a1:=arctan (1-3*w);let af:=arctan (1-w)
  ∃ (xf yf ff:Z->Z) (R R' R'' r r' ax:Z->Z),0< A/\A< a1/\a1< af/\af<π/4/\(∀e∈I af (π/2),R e=1/\R' e=0/\R'' e=0/\r e=1/\r' e=0/\ax e=0)/\J R U2/\J R' U2/\J R'' U2/\J r U2/\J r' U2/\J ax U2/\(∀e∈U2,Y R (R' e) e/\Y R' (R'' e) e/\Y r (r' e) e/\Y r' (ax e) e)/\R' 0=0/\r' 0=0/\(∀e∈U2,|R e-1|<=1/20/\|R' e|<=1/20/\|R'' e|<=1/20/\|r e-1|<=1/20/\|r' e|<=1/20/\|ax e|<=1/20)/\(∀y∈I 0 (cos af) ∪ I (cos a1) 1,Nb (Nm R r) y=π/2/\Nb (Nn R r R' r') y=0)/\(∀e∈I A (π/2),ff (R e*cos e)=R e*sin e/\ff (-r e*cos e)=r e*sin e) /\
   (∀s∈I (1-3*w) (1-w),
     0< xf s/\0< yf s /\
     xf s< r A*cos A/\yf s< R A*cos A /\
     ff (-xf s)=-(s*(-xf s)+O8 w i s)/\ff (yf s)=s*yf s+O8 w i s /\
     (∀b∈O (-xf s) (yf s),0< ff b^2-(s*b+O8 w i s)^2) /\
     I0 (λb=>(s*b+O8 w i s)/√(ff b^2-(s*b+O8 w i s)^2)) V0 (-xf s) (yf s) /\
     ∫ b in (-xf s)..(yf s),(s*b+O8 w i s)/√(ff b^2-(s*b+O8 w i s)^2)=0 /\
     ∫ b in (-xf s)..(yf s),√(ff b^2-(s*b+O8 w i s)^2)=(π/2)/√(1+s^2)):=by
 obtain ⟨w,V,ab,fm,fh,_,_,bk,bm,ac,a5,bb,eb,eq⟩:=Mo;set N:=x0 (1-7*w/2);set a0:=1-13*w/4;set A:=arctan a0;set a1:=arctan (1-3*w);set af:=arctan (1-w);set C:=cos A;set K:=cos a1;set av:=cos af;have b3:0< a0:=(by dsimp only[a0];linarith only[ab]);have d8:a0<1-3*w:=(by dsimp only[a0];linarith only[V]);have d7:1-3*w<1-w:=(by linarith only[V]);have bu:1-w<1:=(by linarith only[V]);have P:0< A:=(by rw[<-Real.arctan_zero];exact C5 b3);have T:A< a1:=C5 d8;have a3:a1< af:=C5 d7;have U:af<π/4:=(by rw[<-Real.arctan_one];exact C5 bu);have bq:C=x0 a0:=Dl a0;have b4:K=x0 (1-3*w):=Dl (1-3*w);have ae:av=x0 (1-w):=Dl (1-w);have ad:∀aj au:Z,0<=aj->aj< au->x0 au< x0 aj:=λaj au d1 bl=>(by unfold x0;exact Bx Gp (Sr (by positivity)) (D0 (by positivity) (by nlinarith)));have Q:C< N:=(by rw[bq];exact ad (1-7*w/2) a0 (by linarith only[ab]) (by dsimp only[a0];linarith only[V]));have bp:N<1:=(by have:=(Mu (s:=1-7*w/2) ⟨by linarith only[ab],by linarith only[V]⟩).2.1;linarith only[this]);have D:0< av:=Bs ⟨by linarith only[P,T,a3,L],by linarith only[U,L]⟩;have H:av< K:=(by rw[ae,b4];exact ad (1-3*w) (1-w) (by linarith only[ab]) d7);have M:K< C:=(by rw[b4,bq];exact ad a0 (1-3*w) b3.l d8);have b0:C<1:=Q.t bp;have cw:(1/2:Z)< av:=(by have S:(1/2:Z)<1/√2:=(by rw[Dn (by norm_num) (Sr (by norm_num))];have:√2<2:=(by rw[Eg (by norm_num)];norm_num);linarith);exact S.t (by rw[ae,<-Nx];exact ad (1-w) 1 (by linarith only[ab]) bu));have c9:(1/2:Z)< K:=cw.t H;set bh:=(A+a1)/2;set bz:=(bh+a1)/2;have b6:A< bh/\bh< bz/\bz< a1:=(by dsimp only[bh,bz];exact ⟨by linarith only[T],by linarith only[T],by linarith only[T]⟩);have cd:arccos K=a1:=E1 (P.t T).l (by linarith only[a3,U,L]);obtain ⟨a7,ch,dw⟩:=M4 D H (M.t b0) (P.t (b6.1.t b6.2.1)) (by rw[cd];exact b6.2.2);have bs:0< sin A:=B6 P (by linarith only[T,a3,U,L]);set a2:=min (min (1/1000) (sin A/(200*π*a7+4))) ((C-K)/4);have ca:0< a2:=H9 (H9 (by norm_num) (by positivity)) (by linarith only[M]);have a8:a2<=1/1000:=(Fw _ _).t (Fw _ _);have cb:a2<=sin A/(200*π*a7+4):=(Fw _ _).t (F6 _ _);have di:a2<=(C-K)/4:=F6 _ _;obtain ⟨κ,dv,ce⟩:=J1 P (T.t a3) U Q bp ca;set a6:=min (min (min κ (1/4)) ((C-K)/4)) (min (K-1/2) (N-C)/2);have dm:0< a6:=H9 (H9 (H9 dv (by norm_num)) (by linarith only[M])) (by positivity);have am:a6<=κ:=((Fw _ _).t (Fw _ _)).t (Fw _ _);have b5:a6<=1/4:=((Fw _ _).t (Fw _ _)).t (F6 _ _);have dk:a6<=(C-K)/4:=(Fw _ _).t (F6 _ _);obtain ⟨et,bo,dl,ef⟩:=eq a6 dm;set i:=et;obtain ⟨ak,al,_,_,ck,c3,cu,bg,bc,eh,bx,ct⟩:=eb i ⟨bo,dl⟩;have aw:=ef i ⟨bo,Ha⟩;have ek:∀b∈I (1/2:Z) N,|ac i b-√(1-b^2)|<=κ/\|a5 i b-(-b/√(1-b^2))|<=κ/\|bb i b-(-1/((1-b^2)*√(1-b^2)))|<=κ:=λb f=>(by have hm:=aw.2 b ⟨by linarith only[f.1,Q,M,H,D],f.2⟩;exact ⟨hm.1.l.t am,hm.2.1.l.t am,hm.2.2.l.t am⟩);have em:∀b∈I (1/2:Z) N,|ac i (-b)-√(1-b^2)|<=κ/\|(-a5 i (-b))-(-b/√(1-b^2))|<=κ/\|bb i (-b)-(-1/((1-b^2)*√(1-b^2)))|<=κ:=λb f=>(by have hm:=aw.2 (-b) ⟨by linarith only[f.2],by linarith only[f.1,Q,M,H,D]⟩;simp only[even_two.neg_pow] at hm;refine ⟨hm.1.l.t am,?_,hm.2.2.l.t am⟩;rw[show -a5 i (-b) - -b/√(1-b^2)=-(a5 i (-b) - -(-b)/√(1-b^2)) by ring,H0];exact hm.2.1.l.t am);have cz:J (ac i) (I 0 N):=c3.u λb f=>⟨by linarith only[f.1,ak,Q,M,H,D],f.2.t al.l⟩;have d2:J (λb=>ac i (-b)) (I 0 N):=c3.o De λb f=>⟨by linarith only[f.2,ak],by linarith only[f.1,al,Q,M,H,D]⟩
 obtain ⟨aa,b8,fe,bv,aq,b2,be,cy,c7,ai⟩:=ce (g:=ac i) (g':=a5 i) (g'':=bb i)
  (λb f=>ck b ⟨by linarith only[f.1,D,ae],by rw[<-ae];exact f.2⟩)
  cz (cu.u λb f=>⟨by linarith only[f.1,Q,M,H,D],f.2⟩)
  (λb f=>bg b ⟨by linarith only[f.1,ak,Q,M,H,D],f.2.t al⟩) ek
 obtain ⟨W,b7,fg,bw,ao,b1,bi,d5,c5,ah⟩:=ce (g:=λb=>ac i (-b)) (g':=λb=>-a5 i (-b)) (g'':=λb=>bb i (-b))
  (λb f=>by simpa only[even_two.neg_pow] using ck (-b) ⟨by rw[<-ae];linarith only[f.2],by linarith only[f.1,D,ae]⟩)
  d2 (cu.o De λb f=>⟨by linarith only[f.2],by linarith only[f.1,Q,M,H,D]⟩)
  (λb f=>by
    have hd:=bg (-b) ⟨by linarith only[f.2,ak],by linarith only[f.1,al,Q,M,H,D]⟩
    exact ⟨(hd.1.o b (Ee b)).d (by ring),((hd.2.o b (Ee b)).n).d (by ring)⟩) em
 have dn:∀y∈I K C,Nb (Nm aa W) y=π/2/\Nb (Nn aa W b8 b7) y=0:=by
  have cj:∀e∈O A (π/2),b8 e*cos e-aa e*sin e<0/\b7 e*cos e-W e*sin e<0:=λe j=>by have ds:=Ag (by linarith only[P,L]) j.2.l j.1.l;have f7:=Bd ⟨by linarith only[j.1,P,L],j.2.l⟩;have e0:a2<=sin A/4:=cb.t (Bl bs.l (by norm_num) (by nlinarith only[ch,L]));have d6:∀ {F F':Z->Z},|F e-1|<=a2->|F' e|<=a2->F' e*cos e-F e*sin e<0:=λ{F F'} S h2=>(by have fc:1/2<=F e:=(by linarith only[(Ep S).1,a8]);have f6:F' e<=sin A/4:=(by linarith only[(Ep h2).2,e0]);nlinarith only[fc,f6,ds,f7,Dw e,bs]);exact ⟨d6 (ai e (o j)).1 (ai e (o j)).2.1,d6 (ah e (o j)).1 (ah e (o j)).2.1⟩
  have e6:(7/10:Z)< K:=(by have S:(7/10:Z)<1/√2:=(Fi (Sr Gz)).r (by nlinarith[Ew Fx,D9 2]);exact S.t ((show (1/√2:Z)< av by rw[ae,<-Nx];exact ad (1-w) 1 (by linarith only[ab]) bu).t H));have ci:∀b∈O (1/2:Z) N,-b/√(1-b^2)<=-(1/2):=λb f=>(Fd (Sr (by nlinarith only[f.1,f.2,bp]))).r (by linarith only[f.1,Dk.r (by nlinarith only[Gj b]:1-b^2<=1)]);have cg:∀y∈O K C,Nb (Nm aa W) y=π/2/\Nb (Nn aa W b8 b7) y=0:=λy hy=>by
   set B:=arccos y
   have a9:B∈O A a1:=
    ⟨by rw[<-E1 P.l (by linarith only[T,a3,U,L])];exact Ca (by linarith only[D,H,hy.1]) hy.2 b0.l,
     by rw[<-cd];exact Ca (by linarith only[D,H]) hy.1 (hy.2.l.t b0.l)⟩
   have bj:B<π/2:=a9.2.t (a3.t (U.t (by linarith only[L])));have ar:cos B=y:=Dr (by linarith only[D,H,hy.1]) (hy.2.l.t b0.l);have ed:0< y:=(D.t H).t hy.1;set s:=tan B;have ag:s∈O a0 (1-3*w):=(by have c2:=C9 ⟨by linarith only[P,L],by linarith only[T,a3,U,L]⟩ ⟨by linarith only[P,a9.1,L],bj⟩ a9.1;have c0:=C9 ⟨by linarith only[P,a9.1,L],bj⟩ ⟨by linarith only[P,T,L],by linarith only[a3,U,L]⟩ a9.2;dsimp only[A,a1] at c2 c0;rw[Do] at c2 c0;exact ⟨c2,c0⟩);have cx:0< s:=b3.t ag.1;have a4:s∈P0 w:=⟨by unfold Oz;dsimp only[a0] at ag;linarith only[ag.1,V],by linarith only[ag.2,V]⟩;have az:s∈Ico (Oz w) 1:=⟨a4.1,by linarith only[ag.2,V]⟩;have c6:O8 w i s=0:=by unfold O8 O4;rw[H2 (λh=>by have:=(Ff V).p h.1;linarith only[this,ag.2,V]),Sd]
   have bf:x0 s∈O K C:=(by rw[b4,bq];exact ⟨ad s (1-3*w) cx.l ag.2,ad a0 s b3.l ag.1⟩);have b9:bk i s∈O (1/2) N/\bm i s∈O (1/2) N:=(by have S:=aw.1 s a4;have d9:a6<=(K-1/2)/2:=(F6 _ _).t (Bc (Fw _ _) Fx);have db:a6<=(N-C)/2:=(F6 _ _).t (Bc (F6 _ _) Fx);exact ⟨⟨by linarith only[(Ep S.1.l).1,bf.1,d9,c9],by linarith only[(Ep S.1.l).2,bf.2,db,Q]⟩,⟨by linarith only[(Ep S.2.l).1,bf.1,d9,c9],by linarith only[(Ep S.2.l).2,bf.2,db,Q]⟩⟩);have cc:∀ (g g':Z->Z) (u v:Z),J g (I (1/2) N)->(∀b∈O (1/2) N,Y g (g' b) b/\g' b<0)->u∈I (1/2) N->v∈I (1/2) N->g u=s*u->g v=s*v->u=v:=λg g' u v f8 df hu hv dg dh=>by
    by_contra hne;have cq:∀p q:Z,p∈I (1/2) N->q∈I (1/2) N->p< q->g p=s*p->g q=s*q->False:=λp q hp hq f9 fa f4=>by obtain ⟨c,hc,de⟩:=Ba (λt=>g t-s*t) (λt=>g' t-s) f9 ((f8.s (X.m Dq)).u (E8 hp.1 hq.2)) (λt ht=>(df t ⟨hp.1.tt ht.1,ht.2.tl hq.2⟩).1.fs (((hasDerivAt_id' t).cm s).d (Go s)));rw[show g q-s*q-(g p-s*p)=0 by linarith only[fa,f4],Gk] at de;linarith only[de,(df c ⟨hp.1.tt hc.1,hc.2.tl hq.2⟩).2,cx]
    rcases lt_or_gt_of_ne hne with bl | hgt;exact cq u v hu hv bl dg dh;exact cq v u hv hu hgt dh dg
   have as:B∈I A (π/2):=o ⟨a9.1,bj⟩;have cr:∀ {F:Z->Z},F B*cos B∈I 0 N->|F B-1|<=a2->F B*y∈I (1/2) N:=λS h2=>(by rw[ar] at S;exact ⟨by nlinarith only[(Ep h2).1,a8,e6,hy.1],S.2⟩);have cf:∀ {F:Z->Z},F B*sin B=s*(F B*y):=λ{F}=>by dsimp only[s];rw[Bu,ar];field_simp[ed.z]
   have cn:bm i s=aa B*y:=cc (ac i) (a5 i) (bm i s) (aa B*y) (cz.u (Cp (by norm_num))) (λb f=>⟨(bg b ⟨by linarith only[f.1,ak,Q,M,H,D],f.2.t al⟩).1,by linarith only[(Ep (aw.2 b ⟨by linarith only[f.1,Q,M,H,D],f.2.l⟩).2.1.l).2,ci b f,b5]⟩) (o b9.2) (cr (aq B as).2.1 (ai B as).1)
    (by have h:=(bc s a4).2;rw[c6,S6] at h;exact h)
    (by have h:=(aq B as).2.2;rw[ar] at h;rw[h];exact cf)
   have cl:bk i s=W B*y:=cc (λb=>ac i (-b)) (λb=>-a5 i (-b)) (bk i s) (W B*y) (d2.u (Cp (by norm_num)))
    (λb f=>by
      have hd:=(bg (-b) ⟨by linarith only[f.2,ak],by linarith only[f.1,al,Q,M,H,D]⟩).1;have hm:=aw.2 (-b) ⟨by linarith only[f.2],by linarith only[f.1,Q,M,H,D]⟩;simp only[even_two.neg_pow] at hm;have ez:|-a5 i (-b) - -b/√(1-b^2)|< a6:=by rw[show -a5 i (-b) - -b/√(1-b^2)=-(a5 i (-b) - -(-b)/√(1-b^2)) by ring,H0];exact hm.2.1
      exact ⟨(hd.o b (Ee b)).d (by ring),by linarith only[(Ep ez.l).2,ci b f,b5]⟩)
    (o b9.1) (cr (ao B as).2.1 (ah B as).1)
    (by have h:=(bc s a4).1;rw[c6,S6] at h;linarith only[h])
    (by have h:=(ao B as).2.2;rw[ar] at h;rw[h];exact cf)
   have bd:=Ir P.l a9.1 bj b2 be b1 bi (λe j=>(c7 e j).1) (λe j=>(c5 e j).1) (λe j=>(aq e j).1) (λe j=>(ao e j).1) (bv (π/2) (Ri (by linarith only[U,L]))).1 (bw (π/2) (Ri (by linarith only[U,L]))).1 (λe j=>(cj e j).1) (λe j=>(cj e j).2)
    (c3.u λb f=>by
      rw[ar,show -W B*y=-(W B*y) by ring,<-cl,<-cn] at f
      exact ⟨by linarith only[f.1,b9.1.2,ak],by linarith only[f.2,b9.2.2,al]⟩)
    (λe j=>(aq e ⟨a9.1.l.t j.1,j.2⟩).2.2)
    (λe j=>by simpa only[neg_mul] using (ao e ⟨a9.1.l.t j.1,j.2⟩).2.2)
   dsimp only at bd;rw[ar] at bd;have ay:=ct s a4;have ba:=(bx s az).2;rw[c6] at ay ba;simp only[S6] at ay ba;rw[cl,cn,show -(W B*y)=-W B*y by ring] at ay ba
   exact ⟨by dsimp only[s] at ay ⊢;rw[<-bd.1,ay];field_simp[(Sr (by positivity:(0:Z)<1+tan B^2)).z],
          by rw[<-bd.2.2,ba,Sd]⟩
  have ap:Ga arccos (I 0 C) (I A (π/2)):=λx hx =>
   ⟨by rw[<-E1 P.l (by linarith only[T,a3,U,L])];exact Cc hx.2,
    by rw[<-Dj];exact Cc hx.1⟩
  have cs:∀ {G:Z->Z},J G (I 0 C)->J (Nb G) (I 0 C):=λf3=>Hh (by positivity) (f3.o (D7.m (Cn.o E5).c) λp hp=>⟨G3 hp.1.1 (Bd ⟨by linarith only[hp.2.1,L],hp.2.2⟩),(Bz hp.1.1 (Dw p.2)).t hp.1.2⟩);have eo:J (Nm aa W) (I 0 C):=(((b2.o C3 ap).k 2).a ((b1.o C3 ap).k 2)).dc 2;have ej:J (Nn aa W b8 b7) (I 0 C):=X.m ((((be.o C3 ap).s (bi.o C3 ap)).m ((X.s (Dq.k 2)).q)).a (((b2.o C3 ap).s (b1.o C3 ap)).m Dq));have d4:I K C ⊆ I 0 C:=Cp (D.t H).l;exact λy hy=>⟨Kz M ((cs eo).u d4) X (λt ht=>(cg t ht).1) y hy,Kz M ((cs ej).u d4) X (λt ht=>(cg t ht).2) y hy⟩
 obtain ⟨F1,F1',F2,F2',da,d3,dz,f0,e3,e5,ey,dd,d0,e1,f1,dt,dx,ex,dj,dr⟩:=Ld P T a3 U ca.l (by linarith only[a8]) bv bw b2 be cy b1 bi d5 c7 c5 ai ah dn;set bn:=(2*π/sin A)*a2;have cv:0<=bn:=(by dsimp only[bn];positivity);obtain ⟨fl,fj,fk,fi,_,_,en,_,_,es,ei,eg,ee,e4,dp⟩:=dw cv cv da d3 dz e3 e5 ey dd d0 e1 dt dx ex;have an:a7*bn<=1/100:=by
  dsimp only[bn];have eu:a2/sin A<=1/(200*π*a7+4):=by rw[Dy bs (by positivity),Sc];exact (Ff (by positivity)).p cb
  calc a7*((2*π/sin A)*a2)=(2*π*a7)*(a2/sin A):=by ring
    _<=(2*π*a7)*(1/(200*π*a7+4)):=Bj eu (by positivity)
    _=(2*π*a7)/(200*π*a7+4):=by ring
    _<=1/100:=(Dy (by positivity) (by norm_num)).r (by linarith only[ch,L])
 obtain ⟨R,R',R'',r,r',ax,du,er,e9,e2,ep,e8,dy,el,ev,ew,ec,dq,bt⟩:=Lq P T a3 U b6 bv bw (λe j=>(aq e j).1) (λe j=>(ao e j).1) b2 be cy b1 bi d5 c7 c5 (λe j=>⟨(ai e j).1.t a8,(ai e j).2.1.t a8,(ai e j).2.2.t a8⟩) (λe j=>⟨(ah e j).1.t a8,(ah e j).2.1.t a8,(ah e j).2.2.t a8⟩) da d3 f0 dd d0 f1 dj dr en es ei eg ee
   (λe j=>by
     have hb:=e4 e j
     exact ⟨hb.1.t an,hb.2.1.t an,hb.2.2.1.t an,
       hb.2.2.2.1.t an,hb.2.2.2.2.1.t an,hb.2.2.2.2.2.t an⟩)
   dp
 refine ⟨w,V,ab,i,bo,bk i,bm i,ac i,R,R',R'',r,r',ax,P,T,a3,U,du,er,e9,e2,ep,e8,dy,el,ev,ew,ec,dq,?_,?_⟩
 ·intro e j;rw[(bt e j).1,(bt e j).2];exact ⟨(aq e j).2.2,by simpa only[neg_mul] using (ao e j).2.2⟩
 ·intro s hs;have a4:s∈P0 w:=⟨by unfold Oz;linarith only[hs.1,V],by linarith only[hs.2,V]⟩;have az:s∈Ico (Oz w) 1:=⟨a4.1,by linarith only[hs.2,V]⟩;have S:=aw.1 s a4;have c8:∀ {aj au:Z},0<=aj->aj<=au->x0 au<=x0 aj:=λd1 fd=>(by rcases fd.eq_or_lt with rfl | bl;exact Ha;exact (ad _ _ d1 bl).l);have e7:x0 s<=K:=(by rw[b4];exact c8 (by linarith only[ab]) hs.1);have ea:av<=x0 s:=(by rw[ae];exact c8 (by linarith only[hs.1,ab]) hs.2);have br:A∈I A (π/2):=Li (by linarith only[T,a3,U,L]);have cp:=bt A br;have b5:a6<=1/4:=(Fw _ _).t ((Fw _ _).t (F6 _ _));have co:∀ {u Rv:Z},|u-x0 s|< a6->|Rv-1|<=a2->0< u/\u< Rv*cos A:=λ{u Rv} hu hRv=>by
   have f5:1-(C-K)/4<=Rv:=(by linarith only[(Ep hRv).1,di]);have f2:u< K+(C-K)/4:=(by linarith only[(H4.p hu).2,e7,dk]);have fb:C-(C-K)/4<=Rv*C:=(by nlinarith only[f5,b0,D,H,M]);exact ⟨by linarith only[(Ep hu.l).1,ea,b5,cw],by change u< Rv*C;linarith only[f2,fb,M]⟩
  have c1:=co S.1 (ah A br).1;have c4:=co S.2 (ai A br).1;rw[<-cp.2] at c1;rw[<-cp.1] at c4;exact ⟨c1.1,c4.1,c1.2,c4.2,(bc s a4).1,(bc s a4).2,eh s az,(bx s az).1,(bx s az).2,ct s a4⟩
lemma J9 {n:Z} (G:0< n) (V:n<π/4) {P f P'':Z->Z} (U:∀b∈I n (π/2),P b=1/\f b=0/\P'' b=0) (D:J P U2) (a2:J f U2) (al:J P'' U2) (a3:∀b∈U2,Y P (f b) b/\Y f (P'' b) b) (ap:f 0=0) (F:∀b∈U2,|P b-1|<=1/20/\|f b|<=1/20/\|P'' b|<=1/20):∃q A x:Z->Z,0< P 0/\cos n< P 0/\(∀b∈O (0:Z) (π/2),f b*cos b-P b*sin b<0)/\StrictAntiOn (λb=>P b*cos b) U2/\q (P 0)=0/\(∀e∈I 0 (P 0),0<=q e)/\J q (I 0 (P 0))/\J x (O 0 (P 0))/\(∀e∈O 0 (P 0),Y q (A e) e/\Y A (x e) e/\x e<0)/\(∀e∈I 0 (cos n),q e=√(1-e^2))/\(∀e∈O 0 (cos n),A e=-e/√(1-e^2)/\x e=-1/((1-e^2)*√(1-e^2)))/\(∀b∈U2,P b*cos b∈I 0 (P 0)/\q (P b*cos b)=P b*sin b)/\(∀C∈U2,∀g:Z->Z,(∀b∈I C (π/2),g (P b*cos b)=P b*sin b)->∀e∈I 0 (P C*cos C),q e=g e):=by
 have N:(0:Z)<π/2:=(by positivity);have aj:0< P 0:=(by linarith[(Ep (F 0 (Li N.l)).1).1]);have ag:0< cos n:=Bs ⟨by linarith[G,L],by linarith[V,L]⟩;have H:∀b∈O (0:Z) (π/2),f b*cos b-P b*sin b<0:=λb h=>by have ai:(1/2:Z)*b< sin b:=(by have h2:(1/2:Z)<2/π:=(by rw[Fi L];linarith[Dx]);nlinarith only[Real.mul_le_sin h.1.l h.2.l,h2,h.1]);obtain ⟨c,hc,av⟩:=Ba f P'' h.1 (a2.u (E8 Ha h.2.l)) (λt ht=>(a3 t ⟨ht.1.l,ht.2.l.t h.2.l⟩).2);have aq:f b=P'' c*b:=(by have:=(G4 (Sp h.1).z).p av.y;linarith[this,ap]);have am:|f b|<=(1/20)*b:=(by rw[aq,Gq,G2 h.1];nlinarith only[(F c ⟨hc.1.l,hc.2.l.t h.2.l⟩).2.2,h.1]);have au:19/20<=P b:=(by linarith[(Ep (F b (o h)).1).1]);nlinarith only[(Ep am).2,au,ai,Bd ⟨by linarith[h.1,L],h.2.l⟩,Dw b,h.1]
 have a8:∀b∈O (0:Z) (π/2),Y (λt=>P t*cos t) (f b*cos b-P b*sin b) b:=λb h=>((a3 b (o h)).1.fm (Cl b)).d (by ring);obtain ⟨_,j,M,S,T,a0⟩:=Jr N (D.m C1) a8 H;simp only[S8,Real.cos_zero,mul_one,Real.cos_pi_div_two,Sd] at M S T a0;have R:StrictAntiOn (λb=>P b*cos b) U2:=Bi (G1 0 (π/2)) (D.m C1) λb h=>(by rw[Fc] at h;rw[(a8 b h).deriv];exact H b h);have ah:cos n< P 0:=(by have h1:=R (Li N.l) ⟨G.l,by linarith[V,L]⟩ G;dsimp only at h1;rwa[En,Go,(U n (Li (by linarith[V,L]))).1,Sc] at h1);let q:Z->Z:=λe=>P (j e)*sin (j e);let A:Z->Z:=λe=>(f (j e)*sin (j e)+P (j e)*cos (j e))/(f (j e)*cos (j e)-P (j e)*sin (j e));let x:Z->Z:=λe=>(P (j e)^2-P (j e)*P'' (j e)+2*f (j e)^2)/(f (j e)*cos (j e)-P (j e)*sin (j e))^3;have ao:arccos (cos n)=n:=E1 G.l (by linarith[V,L]);have a6:∀e∈I 0 (cos n),j e=arccos e/\arccos e∈I n (π/2):=λe i=>(by have r:arccos e∈I n (π/2):=⟨by rw[<-ao];exact Cc i.2,by rw[<-Dj];exact Cc i.1⟩;have hl:=S (arccos e) ⟨G.l.t r.1,r.2⟩;rw[(U _ r).1,Sc,Dr (by linarith[i.1]) (i.2.t (Dw n))] at hl;exact ⟨hl,r⟩);have w:=T.u o;have B:Ga j (O 0 (P 0)) U2:=λe i=>(M e (o i)).1;have a9:∀b∈U2,P b*cos b∈I 0 (P 0)/\q (P b*cos b)=P b*sin b:=λb h=>by
  have aw:0< P b:=(by linarith[(Ep (F b h).1).1]);have ae:=R.an (Li N.l) h h.1;rw[En,Go] at ae
  exact ⟨⟨G3 aw.l (Bd ⟨by linarith[h.1,L],h.2⟩),ae⟩,
    by dsimp only[q];rw[S b h]⟩
 refine ⟨q,A,x,aj,ah,H,R,
   by dsimp only[q];have:=S 0 (Li N.l);rw[En,Go] at this;rw[this,Real.sin_zero,Sd],
   λe i=>by have r:=(M e i).1;exact G3 (by linarith[(Ep (F _ r).1).1]) (An r.1 (by linarith[r.2,L])),
   (D.o T λe i=>(M e i).1).m (Cj.cc T),
   ((((D.o w B).k 2).s ((D.o w B).m (al.o w B))).a (X.m ((a2.o w B).k 2))).v ((((a2.o w B).m (Cn.cc w)).s ((D.o w B).m (Cj.cc w))).k 3) λe i=>Fe 3 (H _ (a0 e i).1).ne,
   λe i=>?_,
   λe i=>by obtain ⟨he,r⟩:=a6 e i;dsimp only[q];rw[he,(U _ r).1,Sc,E4],
   λe i=>?_,a9,λC ab g hg e i=>?_⟩
 ·obtain ⟨a1,aa⟩:=a0 e i;set b:=j e with a7;have K:=a3 b (o a1);have Q:=H b a1;have ax:Y (λa=>P a*sin a) (f b*sin b+P b*cos b) b:=(K.1.fm (Ci b)).d (by ring);have as:Y (λa=>f a*sin a+P a*cos a) (P'' b*sin b+2*f b*cos b-P b*sin b) b:=((K.2.fm (Ci b)).fa (K.1.fm (Cl b))).d (by ring);have ar:Y (λa=>f a*cos a-P a*sin a) (P'' b*cos b-2*f b*sin b-P b*cos b) b:=((K.2.fm (Cl b)).fs (K.1.fm (Ci b))).d (by ring);have ak:(P'' b*sin b+2*f b*cos b-P b*sin b)*(f b*cos b-P b*sin b)-(f b*sin b+P b*cos b)*(P'' b*cos b-2*f b*sin b-P b*cos b)=P b^2-P b*P'' b+2*f b^2:=(by linear_combination (P b^2-P b*P'' b+2*f b^2)*C6 b);have hb:=F b (o a1);have ac:=Ep hb.1;have af:=Ep hb.2.2
  refine ⟨(ax.o e aa).d (by dsimp only[A];rw[<-a7];ring),
    ((as.v ar Q.ne).o e aa).d (by dsimp only[x];rw[<-a7,ak];field_simp[Q.ne]),
    div_neg_of_pos_of_neg (by nlinarith only[ac.1,ac.2,af.1,af.2,Gj (f b)])
      (by nlinarith only[Q,sq_pos_of_neg Q])⟩
 ·obtain ⟨he,r⟩:=a6 e (o i);have a5:=U _ r;have a4:0<1-e^2:=(by nlinarith only[i.1,i.2,Dw n,ag]);have ad:0<√(1-e^2):=Sr a4;dsimp only[A,x];rw[he,a5.1,a5.2.1,a5.2.2,E4,Dr (by linarith[i.1]) (i.2.l.t (Dw n))];exact ⟨by field_simp[ad.z];ring,by field_simp[ad.z,a4.z];linear_combination -√(1-e^2)*Ew a4.l⟩
 ·have W:=M e ⟨i.1,i.2.t (a9 C ab).1.2⟩;have ay:C<=j e:=(by by_contra hlt;linarith[R W.1 ab (Fa hlt),W.2,i.2]);dsimp only[q];rw[<-hg (j e) ⟨ay,W.1.2⟩,W.2]
lemma Kj {H K:Z} (a3:0< H) (a2:H< K) (W:K<π/4) {R V R'' r T a5 g:Z->Z} (Q:∀a∈I K (π/2),R a=1/\V a=0/\R'' a=0/\r a=1/\T a=0/\a5 a=0) (br:J R U2) (bj:J V U2) (b9:J R'' U2) (bm:J r U2) (bk:J T U2) (bd:J a5 U2) (a6:∀a∈U2,Y R (V a) a/\Y V (R'' a) a/\Y r (T a) a/\Y T (a5 a) a) (bg:V 0=0) (bi:T 0=0) (S:∀a∈U2,|R a-1|<=1/20/\|V a|<=1/20/\|R'' a|<=1/20/\|r a-1|<=1/20/\|T a|<=1/20/\|a5 a|<=1/20) (af:∀a∈I H (π/2),g (R a*cos a)=R a*sin a/\g (-r a*cos a)=r a*sin a):∃f f' B:Z->Z,-r 0< R 0/\f (-r 0)=0/\f (R 0)=0/\f 0=1/\(∀b∈I (-r 0) (R 0),0<=f b/\f b<=1)/\J f (I (-r 0) (R 0))/\J B (O (-r 0) (R 0))/\(∀b∈O (-r 0) (R 0),Y f (f' b) b/\Y f' (B b) b/\B b<0)/\ConcaveOn Z (I (-r 0) (R 0)) f/\(∀b∈I (-cos K) (cos K),f b=√(1-b^2))/\(∀a∈U2,R a*cos a∈I (-r 0) (R 0)/\-r a*cos a∈I (-r 0) (R 0)/\f (R a*cos a)=R a*sin a/\f (-r a*cos a)=r a*sin a)/\(∀a∈O (0:Z) (π/2),V a*cos a-R a*sin a<0/\T a*cos a-r a*sin a<0)/\StrictAntiOn (λa=>R a*cos a) U2/\StrictMonoOn (λa=>-(r a*cos a)) U2/\(∀b∈I (-r H*cos H) (R H*cos H),f b=g b):=by
 obtain ⟨bo,ag,ae,M,_,av,aq,b7,b2,bf,b0,bc,as,an,ax,b6⟩:=J9 (a3.t a2) W (λa i=>⟨(Q a i).1,(Q a i).2.1,(Q a i).2.2.1⟩) br bj b9 (λa i=>⟨(a6 a i).1,(a6 a i).2.1⟩) bg (λa i=>⟨(S a i).1,(S a i).2.1,(S a i).2.2.1⟩);obtain ⟨ak,ai,a8,N,_,au,ap,b3,b1,bb,az,be,ar,ao,aw,b8⟩:=J9 (a3.t a2) W (λa i=>⟨(Q a i).2.2.2.1,(Q a i).2.2.2.2.1,(Q a i).2.2.2.2.2⟩) bm bk bd (λa i=>⟨(a6 a i).2.2.1,(a6 a i).2.2.2⟩) bi (λa i=>⟨(S a i).2.2.2.1,(S a i).2.2.2.2.1,(S a i).2.2.2.2.2⟩);have P:0< cos K:=Bs ⟨by linarith[a3,a2,L],by linarith[W,L]⟩
 let f:Z->Z:=λb=>if 0<=b then bo b else ak (-b)
 let f':Z->Z:=λb=>if 0< b then ag b else if b<0 then -ai (-b) else 0
 let B:Z->Z:=λb=>if 0< b then ae b else if b<0 then a8 (-b) else -1
 have a7:∀b∈I (-cos K) (cos K),f b=√(1-b^2):=λb j=>by
  dsimp only[f];split_ifs with F
  ·exact as b ⟨F,j.2⟩
  ·simpa only[neg_sq] using ar (-b) ⟨by linarith,by linarith[j.1]⟩
 have ab:∀b∈O (-cos K) (cos K),f' b=-b/√(1-b^2)/\B b=-1/((1-b^2)*√(1-b^2)):=λb j=>by
  rcases lt_trichotomy b 0 with A | rfl | h1
  ·dsimp only[f',B];rw[H2 (not_lt.r A.l),H7 A,H2 (not_lt.r A.l),H7 A];have D:=ao (-b) ⟨by linarith,by linarith[j.1]⟩;simp only[neg_sq] at D;exact ⟨by rw[D.1];ring,D.2⟩
  ·dsimp only[f',B];simp
  ·dsimp only[f',B];rw[H7 h1,H7 h1];exact an b ⟨h1,j.2⟩
 have G:∀b∈O (-r 0) (R 0),Y f (f' b) b/\Y f' (B b) b/\B b<0:=λb j=>by
  rcases lt_trichotomy b 0 with A | rfl | h1
  ·have U:=be (-b) ⟨by linarith,by linarith[j.1]⟩;have am:¬ 0< b:=not_lt.r A.l
   rw[show f' b=-ai (-b) by dsimp only[f'];rw[H2 am,H7 A],
     show B b=a8 (-b) by dsimp only[B];rw[H2 am,H7 A]]
   exact ⟨((U.1.o b (Ee b)).d (by ring)).e (by
       filter_upwards [F9 A] with t h;dsimp only[f,S2];rw[H2 (F3 (Fo.p h))]),
     (((U.2.1.o b (Ee b)).n).d (by ring)).e (by
       filter_upwards [F9 A] with t h;dsimp only[f',Sb,S2];rw[H2 (not_lt_of_gt (Fo.p h)),H7 (Fo.p h)]),
     U.2.2⟩
  ·have bq:Y (λt:Z=>1-t^2) 0 0:=(((El (0:Z)).pw 2).cs 1).d (by norm_num);have aj:Y (λt:Z=>√(1-t^2)) 0 0:=(by simpa using bq.q (by norm_num));have bl:Y (λt:Z=>-t/√(1-t^2)) (-1) 0:=((Ee (0:Z)).v aj (by norm_num)).d (by norm_num);rw[show f' 0=0 by dsimp only[f'];simp,show B 0=-1 by dsimp only[B];simp]
   exact ⟨aj.e (by filter_upwards [F8 (Fj.r P) P] with t h;exact a7 t (o h)),
     bl.e (by filter_upwards [F8 (Fj.r P) P] with t h;exact (ab t h).1),by norm_num⟩
  ·have U:=bc b ⟨h1,j.2⟩;rw[show f' b=ag b by dsimp only[f'];rw[H7 h1],show B b=ae b by dsimp only[B];rw[H7 h1]]
   exact ⟨U.1.e (by filter_upwards [Eu h1] with t h;dsimp only[f];rw[H7 (Fu.p h).l]),
     U.2.1.e (by filter_upwards [Eu h1] with t h;dsimp only[f'];rw[H7 (Fu.p h)]),U.2.2⟩
 have a4:J f (I (-r 0) (R 0)):=λb j=>by
  rcases lt_trichotomy b 0 with A | rfl | h1
  ·have aa:J (λt=>ak (-t)) (I (-r 0) 0):=bb.o De λt h=>⟨by linarith[h.2],by linarith[h.1]⟩
   exact ((aa b ⟨j.1,A.l⟩).mn (Bw (Di Cr (Bg (F9 A))) λt h=>⟨h.1.1,h.2.l⟩)).e
    (by filter_upwards [Bg (F9 A)] with t h;dsimp only[f];rw[H2 (F3 (Fo.p h))])
    (by dsimp only[f];rw[H2 (F3 A)])
  ·exact (G 0 ⟨Fj.r N,M⟩).1.ct.w
  ·exact ((bf b ⟨h1.l,j.2⟩).mn (Bw (Di Cr (Bg (Eu h1))) λt h=>⟨h.2.l,h.1.2⟩)).e
    (by filter_upwards [Bg (Eu h1)] with t h;dsimp only[f];rw[H7 (Fu.p h).l])
    (by dsimp only[f];rw[H7 h1.l])
 have b4:J B (O (-r 0) (R 0)):=λb j=>by
  rcases lt_trichotomy b 0 with A | rfl | h1
  ·have aa:J (λt=>a8 (-t)) (O (-r 0) 0):=az.o De λt h=>⟨by linarith[h.2],by linarith[h.1]⟩
   exact ((aa.ct (F8 j.1 A)).g (by
     filter_upwards [F9 A] with t h;dsimp only[B];rw[H2 (not_lt_of_gt (Fo.p h)),H7 (Fo.p h)])).w
  ·have bp:ContinuousAt (λt:Z=>-1/((1-t^2)*√(1-t^2))) 0:=
    Cv.v ((Cv.s (Dm.k 2)).m (Cv.s (Dm.k 2)).q) (by norm_num)
   exact (bp.g (by filter_upwards [F8 (Fj.r P) P] with t h;exact (ab t h).2.y)).w
  ·exact ((b0.ct (F8 h1 j.2)).g (by
      filter_upwards [Eu h1] with t h;dsimp only[B];rw[H7 (Fu.p h)])).w
 have ad:∀x∈O (-r 0) (R 0),∀y∈O (-r 0) (R 0),x< y->f' y< f' x:=λx C y hy a9=>by obtain ⟨c,D,a1⟩:=Ba f' B a9 (λt h=>(G t ⟨C.1.tl h.1,h.2.tt hy.2⟩).2.1.ct.w) (λt h=>(G t ⟨C.1.t h.1,h.2.t hy.2⟩).2.1);linarith[(G4 (Sp a9).z).p a1.y,C7 (G c ⟨C.1.t D.1,D.2.t hy.2⟩).2.2 (Sp a9)]
 have ay:ConcaveOn Z (I (-r 0) (R 0)) f:=by
  have al:∀x∈O (-r 0) (R 0),Y (deriv f) (B x) x:=λx C=>(G x C).2.1.e (by filter_upwards [F8 C.1 C.2] with t h;exact (G t h).1.deriv)
  exact concaveOn_of_deriv2_nonpos (G1 _ _) a4
   (λx C=>by rw[Fc] at C;exact (G x C).1.differentiableAt.differentiableWithinAt)
   (λx C=>by rw[Fc] at C;exact (al x C).differentiableAt.differentiableWithinAt)
   (λx C=>by rw[Fc] at C;rw[Function.iterate_succ_apply',Function.iterate_one,(al x C).deriv];exact (G x C).2.2.l)
 have a0:f 0=1:=(by simpa using a7 0 ⟨neg_nonpos.r P.l,P.l⟩);have b5:∀b∈I (-r 0) (R 0),f b<=1:=λb j=>by
  have ah:f' 0=0:=(by dsimp only[f'];simp);rcases lt_trichotomy b 0 with A | rfl | h1
  ·obtain ⟨c,D,a1⟩:=Ba f f' A (a4.u (E8 j.1 M.l))
    (λt h=>(G t ⟨j.1.tt h.1,h.2.t M⟩).1)
   nlinarith only[(G4 (Sp A).z).p a1.y,a0,ah,ad c ⟨j.1.tt D.1,D.2.t M⟩ 0 ⟨Fj.r N,M⟩ D.2,A]
  ·exact a0.l
  ·obtain ⟨c,D,a1⟩:=Ba f f' h1 (a4.u (E8 (neg_nonpos.r N.l) j.2))
    (λt h=>(G t ⟨(Fj.r N).t h.1,h.2.tl j.2⟩).1)
   nlinarith only[(G4 (Sp h1).z).p a1.y,a0,ah,ad 0 ⟨Fj.r N,M⟩ c ⟨(Fj.r N).t D.1,D.2.tl j.2⟩ D.1,h1]
 have ac:H∈U2:=⟨a3.l,by linarith[a2,W,L]⟩
 refine ⟨f,f',B,by linarith,
   by dsimp only[f];rw[H2 (by linarith),Gs];exact b3,
   by dsimp only[f];rw[H7 M.l];exact b7,
   a0,λb j=>⟨by dsimp only[f];split_ifs with F;exact b2 b ⟨F,j.2⟩;exact b1 (-b) ⟨by linarith,by linarith[j.1]⟩,b5 b j⟩,
   a4,b4,G,ay,a7,λa i=>?_,λa i=>⟨av a i,au a i⟩,aq,ap.n,λb j=>?_⟩
 ·have hR:=ax a i;have hL:=aw a i
  refine ⟨⟨by linarith[N,hR.1.1],hR.1.2⟩,⟨by linarith[hL.1.2],by linarith[M,hL.1.1]⟩,
    by dsimp only[f];rw[H7 hR.1.1];exact hR.2,?_⟩
  by_cases F:0<=-r a*cos a
  ·have ba:r a*cos a=0:=Fg (by linarith) hL.1.1;have bh:a=π/2:=by
    by_contra hne;have bs:=Bs ⟨by linarith[i.1,L],E6 i.2 hne⟩;have bn:0< r a:=(by linarith[(Ep (S a i).2.2.2.1).1]);nlinarith only[ba,bs,bn]
   subst bh;rw[Ch,Sd,a0,Real.sin_pi_div_two,Go,(Q (π/2) (Ri (by linarith[W,L]))).2.2.2.1]
  ·dsimp only[f];rw[H2 F,show -(-r a*cos a)=r a*cos a by ring];exact hL.2
 ·by_cases F:0<=b
  ·dsimp only[f];rw[H7 F];exact b6 H ac g (λa i=>(af a i).1) b ⟨F,j.2⟩
  ·dsimp only[f];rw[H2 F];have:=b8 H ac (λt=>g (-t)) (λa i=>by simpa only[neg_mul] using (af a i).2) (-b) ⟨by linarith,by linarith[j.1]⟩;simpa only[neg_neg] using this
set_option maxHeartbeats 400000 in
lemma klee3D_counterexample:¬ (type_of% @OMA.S_mo_70391.main):=by
 intro dd;obtain ⟨W,bj,dt,ε,du,xf,yf,ff,R,R',R'',r,r',dw,ad,an,ao,a9,b2,bl,bf,d9,bh,bg,db,am,df,di,b5,br,cy,c2⟩:=J8;set Q:=arctan (1-13*W/4);set cd:=arctan (1-3*W);set c9:=arctan (1-W);obtain ⟨f,f',dx,a5,b0,az,bk,ah,a1,d4,aj,ae,bt,S,bz,bn,bo,aa⟩:=Kj ad (an.t ao) a9 b2 bl bf d9 bh bg db am df di b5 cy;set a:=-r 0;set b:=R 0;set K:Set E3:=Na f a b;have ai:(0:Z)<π/2:=(by positivity);have a8:∀w∈U2,19/20<=R w/\19/20<=r w:=λw A=>⟨by linarith only[(Ep (b5 w A).1).1],by linarith only[(Ep (b5 w A).2.2.2.1).1]⟩;have ac:=(a8 0 (Li ai.l)).1;have ab:=(a8 0 (Li ai.l)).2;have as:Q∈U2:=⟨ad.l,by linarith only[an,ao,a9,L]⟩;have au:(1/√2:Z)< cos c9:=(by rw[show (1/√2:Z)=cos (π/4) by rw[Ce];field_simp[Sr (by norm_num:(0:Z)<2)];rw[Ew (by norm_num)]];exact Cb ⟨(ad.t (an.t ao)).l,by linarith only[a9,L]⟩ ⟨by positivity,by linarith only[L]⟩ a9);have bm:(1/2:Z)<1/√2:=(by rw[Dn (by norm_num) (Sr (by norm_num))];have:√2<2:=(by rw[Eg (by norm_num)];norm_num);linarith);have d2:IsCompact K:=Ja a1;have d3:Convex Z K:=L0 (λe j=>(ah e j).1) ae;have d8:(interior K).Nonempty:=Hz (r:=1/2) (by norm_num) (by dsimp only[a];linarith only[ab]) (by dsimp only[b];linarith only[ac]) λt ht=>(by rw[bt t ⟨by linarith only[ht.1,bm,au],by linarith only[ht.2,bm,au]⟩,Real.le_sqrt (by norm_num) (by nlinarith only[ht.1,ht.2])];nlinarith only[ht.1,ht.2]);have cq:∀u:E3,‖u‖=1->OMA.S_mo_70391.maxSection K u=Kk*ENNReal.ofReal π:=by
  have c1:∀ {s D G M:Z},G∈O a b->M∈O a b->G< M->f G=-(s*G+D)->f M=s*M+D->0< f G->0< f M->∫ e in G..M,√(f e^2-(s*e+D)^2)=(π/2)/√(1+s^2)->I0 (λe=>(s*e+D)/√(f e^2-(s*e+D)^2)) V0 G M->∫ e in G..M,(s*e+D)/√(f e^2-(s*e+D)^2)=0->M6 f a b s D=(π/2)/√(1+s^2)/\∀h:Z,M6 f a b s h<=M6 f a b s D:=λ{s D G M} hl₀ hr₀ hlr hfl hfr hflp hfrp hA hint hD=>by
    obtain ⟨_,_,dy,cg,_,_,_,_,_,_,ag,d6,_,_,_,_,de⟩:=Hi a5 a1 ae b0 az (λe j=>⟨(aj e j).1,(aj e j).2.1⟩) (λe j=>(aj e j).2.2) hl₀ hr₀ hlr hfl hfr hflp hfrp;have c3:M6 f a b s D=(π/2)/√(1+s^2):=(by have ck:=(de D ⟨by linarith only[cg],by linarith only[cg]⟩).2.2.2.2.2.2.2.2.2.2;rw[ag,d6] at ck;exact ck.t hA);have dq:Y (M6 f a b s) 0 D:=by have hd:=I9 a5 a1 ae b0 az (λe j=>⟨(aj e j).1,(aj e j).2.1⟩) d4 (λe j=>(aj e j).2.2) hl₀ hr₀ hlr hfl hfr hflp hfrp hint;rwa[hD,Gl] at hd
    exact ⟨c3,Hn a5 a1 ae b0 az (by rw[c3];positivity) dq⟩
  have cw:∀s:Z,0<=s->∃D:Z,M6 f a b s D=(π/2)/√(1+s^2)/\∀h:Z,M6 f a b s h<=M6 f a b s D:=λs hs=>by
   by_cases co:s=0
   ·subst co;refine ⟨0,?_,λh=>?_⟩
    ·dsimp only[M6];have b6:∫ e in a..b,√(max 0 (f e^2-(0*e+0)^2))=∫ e in a..b,f e:=Au λe j=>(by rw[G7 a5.l] at j;simp only[Se,S6,zero_pow two_ne_zero,S7,max_eq_right (sq_nonneg (f e)),Real.sqrt_sq (ah e j).1]);rw[b6];have ds:=Ky bl bf bh bg (λw A=>(am w A).1) (λw A=>(am w A).2.2.1) (λw A=>by linarith only[(a8 w A).1]) (λw A=>by linarith only[(a8 w A).2]) a1 (λw A=>(S w A).2.2.1) (λw A=>(S w A).2.2.2) (λw A=>(S w A).1) (λw A=>(S w A).2.1);rw[ds,(br 1 (H6 (Ri (Dw cd)))).1];simp
    ·dsimp only[M6];have hi:∀c:Z,I0 (λe=>√(max 0 (f e^2-(0*e+c)^2))) V0 a b:=λc=>((ContinuousOn.sup X ((a1.k 2).s (((X.m Dq).a X).k 2))).q).i a5.l;refine Ar a5.l (hi h) (hi 0) λe _=>D5 ?_
     simp only[Se,zero_add,S6,zero_pow two_ne_zero,S7];exact max_le_max_left 0 (by linarith only[Gj h])
   ·have d7:0< s:=E6 hs (Ne.y co)
    by_cases cf:s∈I (1-3*W) (1-W)
    ·obtain ⟨ax,ay,av,aw,b9,bb,_,d1,cz,bc⟩:=c2 s cf;set D:=O8 W ε s;set G:=-xf s;set M:=yf s;have cx:R Q*cos Q< b:=(by have n:=bn (Li ai.l) as ad;dsimp only at n;rwa[En,Go] at n);have cv:a< -r Q*cos Q:=(by have n:=bo (Li ai.l) as ad;dsimp only at n;rw[En,Go] at n;linarith only[n]);have a6:I G M ⊆ I (-r Q*cos Q) (R Q*cos Q):=λe j=>⟨by linarith only[j.1,av],j.2.t aw.l⟩;have bp:G∈O a b:=⟨by linarith only[cv,av],by linarith only[ax,ac]⟩;have bs:M∈O a b:=⟨by linarith only[ay,ab],aw.t cx⟩;have af:G< M:=(by linarith only[ax,ay]);have bu:∀e∈O a b,0< f e:=λe j=>by
      have cj:(0:Z)∈I a b:=⟨by dsimp only[a];linarith only[ab],by dsimp only[b];linarith only[ac]⟩
      by_cases N:e<=0
      ·have al:0< -a:=(by dsimp only[a];linarith only[ab]);have ce:a≠0:=(by linarith only[al]);have n:=ae.2 (Li a5.l) cj (Ge (neg_nonneg.r N) al.l) (Ge (Sn j.1.l) al.l) (by field_simp[al.z,ce];ring);rw[show (-e / -a) • a+((e-a) / -a) • (0:Z)=e by simp only[S4,Sd,S6];field_simp[al.z,ce],b0,bk] at n;simp only[S4,Sd,zero_add,mul_one] at n;exact Ec (Gr (Sp j.1) al) n
      ·have ar:0< b:=(by dsimp only[b];linarith only[ac]);have n:=ae.2 cj (Ri a5.l) (Ge (Sn j.2.l) ar.l) (Ge (F7 N) ar.l) (by field_simp[ar.z];ring);rw[show ((b-e)/b) • (0:Z)+(e/b) • b=e by simp only[S4,Sd,zero_add];field_simp[ar.z],bk,az] at n;simp only[S4,mul_one,Sd,S6] at n;exact Ec (Gr (Sp j.2) ar) n
     exact ⟨D,c1 bp bs af
       (by rw[aa G (a6 (Li af.l))];exact b9)
       (by rw[aa M (a6 (Ri af.l))];exact bb) (bu G bp) (bu M bs)
       ((Au λe j=>by rw[G7 af.l] at j;rw[aa e (a6 j)]).t bc)
       (d1.g λe j=>by rw[Fz af.l] at j;rw[aa e (a6 ⟨j.1.l,j.2⟩)])
       ((Au λe j=>by rw[G7 af.l] at j;rw[aa e (a6 j)]).t cz)⟩
    ·set H:=arctan s;set y:=cos H;have a4:0< H:=(by dsimp only[H];rw[<-Real.arctan_zero];exact C5 d7);have ak:H<π/2:=Real.arctan_lt_pi_div_two s;have a7:0< y:=Bs ⟨by linarith only[a4,L],ak⟩;have b8:tan H=s:=Do s;have d5:y∈I 0 (cos c9) ∪ I (cos cd) 1:=by
      have dg:s<1-3*W\/1-W< s:=by by_contra h;exact cf ⟨F4 λn=>h (H5 n),F4 λV=>h (H6 V)⟩
      rcases dg with dr | hhi
      ·exact H6 ⟨Cm ⟨a4.l,by linarith only[ak,L]⟩ ⟨(ad.t an).l,by linarith only[ao,a9,L]⟩ (C5 dr).l,Dw H⟩
      ·exact H5 ⟨a7.l,Cm ⟨(ad.t (an.t ao)).l,by linarith only[a9,L]⟩ ⟨a4.l,by linarith only[ak,L]⟩ (C5 hhi).l⟩
     have a3:=o ⟨a4,ak⟩;have ap:=Ir Ha a4 ak bl bf bh bg (λw A=>(am w (o A)).1) (λw A=>(am w (o A)).2.2.1) (λw A=>by linarith only[(a8 w A).1]) (λw A=>by linarith only[(a8 w A).2]) (b2 (π/2) (Ri (by linarith only[a9,L]))).1 (b2 (π/2) (Ri (by linarith only[a9,L]))).2.2.2.1 (λw A=>(bz w A).1) (λw A=>(bz w A).2) (a1.u λe j=>⟨(S H a3).2.1.1.t j.1,j.2.t (S H a3).1.2⟩) (λw A=>(S w ⟨a4.l.t A.1,A.2⟩).2.2.1) (λw A=>(S w ⟨a4.l.t A.1,A.2⟩).2.2.2);dsimp only at ap;rw[b8] at ap;set G:=-r H*y;set M:=R H*y;have bd:0< R H:=(by linarith only[(a8 H a3).1]);have ba:0< r H:=(by linarith only[(a8 H a3).2]);have c5:0< sin H:=B6 a4 (by linarith only[ak,L]);have ct:M< b:=(by have n:=bn (Li ai.l) a3 a4;dsimp only at n;rwa[En,Go] at n);have cr:a< G:=(by have n:=bo (Li ai.l) a3 a4;dsimp only at n;rw[En,Go] at n;dsimp only[G,y];linarith only[n]);have c0:=br y d5
     exact ⟨0,c1 ⟨cr,by linarith only[Gv ba a7,ac]⟩ ⟨by linarith only[Gv bd a7,ab],ct⟩
       (by linarith only[Gv ba a7,Gv bd a7])
       (by rw[(S H a3).2.2.2,S6,<-b8,Bu];dsimp only[G,y] at a7 ⊢;field_simp[a7.z])
       (by rw[(S H a3).2.2.1,S6,<-b8,Bu];dsimp only[M,y] at a7 ⊢;field_simp[a7.z])
       (by rw[(S H a3).2.2.2];exact Gv ba c5) (by rw[(S H a3).2.2.1];exact Gv bd c5)
       (by simp only[S6];have n:=ap.1;rw[c0.1] at n;rw[Gg (Sr (by positivity)).z,mul_comm];exact n)
       (by simpa only[S6] using ap.2.1)
       (by simp only[S6];have V:=ap.2.2;rw[c0.2] at V;exact (Fs.p V).resolve_left (by positivity))⟩
  intro u hu
  by_cases aq:u 1=0/\u 2=0
  ·simp only[OMA.S_mo_70391.maxSection];refine Fg (iSup_le λt=>?_) (le_iSup_of_le (0:Z) ?_)
   ·rw[Jd (λe j=>(ah e j).1) hu aq.1 aq.2 t];gcongr
    split_ifs with hm
    ·have ci:=ah _ hm;have dn:f (u 0*t)^2<=1:=(by nlinarith only[ci.1,ci.2]);nlinarith only[dn,L]
    ·exact L.l
   ·rw[Jd (λe j=>(ah e j).1) hu aq.1 aq.2 0];simp only[Sd,show (0:Z)∈Icc a b from ⟨by dsimp only[a];linarith only[ab],by dsimp only[b];linarith only[ac]⟩,if_true,bk,one_pow,mul_one,le_rfl]
  ·have bx:∀v:E3,‖v‖=1->(v 1≠0\/v 2≠0)->v 0<=0->OMA.S_mo_70391.maxSection K v=Kk*ENNReal.ofReal π:=λv hv be dl=>by
    set ρ:=√((v 1)^2+(v 2)^2);have bw:0< ρ:=Sr (by rcases be with n | V <;> positivity);set s:=-v 0/ρ;obtain ⟨D,cl,dh⟩:=cw s (Ge (by linarith only[dl]) bw.l);have cb:2*√(1+s^2)*((π/2)/√(1+s^2))=π:=(by field_simp[(Sr (by positivity:(0:Z)<1+s^2)).z]);simp only[OMA.S_mo_70391.maxSection];refine Fg (iSup_le λt=>?_) (le_iSup_of_le (D*ρ) ?_)
    ·rw[It a5.l a1 hv be t];gcongr;change 2*√(1+s^2)*M6 f a b s (t/ρ)<=π;have b1:=Bj (dh (t/ρ)) (by positivity:(0:Z)<=2*√(1+s^2));rw[cl] at b1;linarith only[b1,cb]
    ·rw[It a5.l a1 hv be (D*ρ)];change Kk*ENNReal.ofReal π<=Kk*ENNReal.ofReal (2*√(1+s^2)*M6 f a b s (D*ρ/ρ));rw[mul_div_cancel_right₀ D bw.z,cl,cb]
   have c7:u 1≠0\/u 2≠0:=by by_contra hc;exact aq ⟨by_contra λn=>hc (H5 n),by_contra λV=>hc (H6 V)⟩
   by_cases cn:u 0<=0;· exact bx u hu c7 cn
   ·rw[<-L2 K u];exact bx (-u) (by rw[norm_neg];exact hu) (c7.imp (by simp) (by simp)) (by change -(u 0)<=0;linarith only[cn])
 have cu:¬ ∃ (c:E3) (dk:Z),K=Metric.closedBall c dk:=by
  have cc:(1/√2:Z)<19/20:=by rw[Fm (Sr (by norm_num))];nlinarith only[Ew (by norm_num:(0:Z)<=2),D9 2]
  refine Jv (by dsimp only[a];linarith only[ab,cc,show -1/√2=-(1/√2) by ring]) (by dsimp only[b];linarith only[ac,cc])
   (λe j=>(ah e j).1) (λe j=>bt e ⟨by linarith only[j.1,au,show -1/√2=-(1/√2) by ring],by linarith only[j.2,au]⟩) ?_
  by_contra hall;have da:∀e∈I a b,f e=√(max 0 (1-e^2)):=λe j=>(by by_contra hne;exact hall ⟨e,j,hne⟩);set P:=1-3*W/2;obtain ⟨ax,ay,av,aw,b9,bb,bq,_,_,bc⟩:=c2 P ⟨by dsimp only[P];linarith only[bj],by dsimp only[P];linarith only[bj]⟩;set N:=O8 W ε P;set T:=-xf P;set U:=yf P;have a2:T< U:=(by linarith only[ax,ay]);have dv:0< N:=(by dsimp only[N,O8,O4];rw[show (P-(1-2*W))/W=1/2 by dsimp only[P];field_simp[bj.z];ring,H7 ⟨by norm_num,by norm_num⟩];positivity);have a6:I T U ⊆ I (-r Q*cos Q) (R Q*cos Q):=λe j=>⟨by linarith only[j.1,av],j.2.t aw.l⟩;have bv:I T U ⊆ I a b:=a6.t (E8 (S Q as).2.1.1 (S Q as).1.2);have b7:∀e∈I T U,ff e^2=1-e^2:=Kz a2 ((a1.u bv |>.g λt ht=>(aa t (a6 ht)).y).k 2) (X.s (Dq.k 2)) λe j=>(by have hp:=bq e j;have dj:ff e=√(max 0 (1-e^2)):=(by rw[<-aa e (a6 (o j))];exact da e (bv (o j)));rw[dj,Ew (Fn 0 _)] at hp ⊢;have c6:0< max 0 (1-e^2):=(by linarith only[hp,Gj (P*e+N)]);by_contra hne;have b1:1-e^2<=0:=(by by_contra hgt;exact hne (max_eq_right (Fa hgt).l));rw[max_eq_left b1] at c6;exact lt_irrefl 0 c6);set q:=1+P^2;have a0:0< q:=(by dsimp only[q];positivity);set F:=-P*N/q;have b4:0<1-N^2/q:=(by have hm:=bq ((T+U)/2) ⟨by linarith only[a2],by linarith only[a2]⟩;rw[b7 _ ⟨by linarith only[a2],by linarith only[a2]⟩] at hm;have dp:1-((T+U)/2)^2-(P*((T+U)/2)+N)^2=(1-N^2/q)-q*((T+U)/2-F)^2:=(by dsimp only[q,F];field_simp[a0.z];ring);nlinarith only[hm,dp,a0,Gj ((T+U)/2-F)]);set C:=√((1-N^2/q)/q);have b3:0< C:=Sr (Gr b4 a0);have ca:∀e:Z,1-e^2-(P*e+N)^2=q*(C^2-(e-F)^2):=λe=>(by rw[Ew (Gr b4 a0).l];dsimp only[q,F];field_simp[a0.z];ring);have c4:∀x∈I T U,ff x^2=(P*x+N)^2->(x-F)^2=C^2:=λx hx dm=>(by nlinarith only[b7 x hx,ca x,dm,a0]);have ag:T=F-C/\U=F+C:=by
   rcases Bk.p (c4 T (Li a2.l) (by rw[b9];ring)) with n | n <;>
   rcases Bk.p (c4 U (Ri a2.l) (by rw[bb])) with V | V
   ·linarith only[n,V,a2]
   ·linarith only[n,V,a2,b3]
   ·exact ⟨by linarith only[n],by linarith only[V]⟩
   ·linarith only[n,V,a2]
  have cp:∫ e in T..U,√(ff e^2-(P*e+N)^2)=√q*C^2*(π/2):=by
   have n:∫ e in T..U,√(ff e^2-(P*e+N)^2)=√q*∫ e in (F-C)..(F+C),√(C^2-(e-F)^2):=by rw[ag.1,ag.2,<-Al];refine Au λe j=>?_;rw[G7 (by linarith only[b3]:F-C<=F+C)] at j;rw[b7 e ⟨by linarith only[j.1,ag.1],by linarith only[j.2,ag.2]⟩,ca e,Et a0.l]
   have ch:=Ae (f:=λB=>F-C*cos B) (f':=λB=>C*sin B) (g:=λe=>√(C^2-(e-F)^2)) (a:=0) (b:=π) (λB _=>(((Cl B).cm C).cs F).d (by ring)) (X.m C2) ((X.s ((Dq.s X).k 2)).q);simp only[Real.cos_zero,mul_one,Real.cos_pi,mul_neg_one,sub_neg_eq_add,S2] at ch;have b6:∫ B in (0:Z)..π,√(C^2-(F-C*cos B-F)^2)*(C*sin B)=C^2*∫ B in (0:Z)..π,sin B^2:=by
    rw[<-Al];refine Au λB bi=>?_;rw[G7 L.l] at bi
    rw[show C^2-(F-C*cos B-F)^2=(C*sin B)^2 by linear_combination -C^2*C6 B,
      F5 (G3 b3.l (An bi.1 bi.2))];ring
   have c8:=A9 (f:=λB=>(B-sin B*cos B)/2) (f':=λB=>sin B^2) (a:=0) (b:=π)
    (λB _=>(((El B).fs ((Ci B).fm (Cl B))).dc 2).d (by linear_combination -(C6 B)/2))
    ((Cj.k 2).c.i L.l)
   simp only[Real.sin_pi,Real.sin_zero,Se,S7,zero_div] at c8;rw[n,<-ch,b6,c8];ring
  have d0:√q*C^2*(π/2)<(π/2)/√q:=by
   rw[Ew (Gr b4 a0).l,show √q*((1-N^2/q)/q)*(π/2)=(1-N^2/q)*((π/2)/√q) by
     field_simp[(Sr a0).z,a0.z];rw[Ew a0.l]]
   nlinarith only[show (0:Z)< N^2/q by positivity,show (0:Z)<(π/2)/√q by positivity]
  linarith only[bc,cp,d0]
 exact cu (dd K d2 d3 d8 ⟨Kk*ENNReal.ofReal π,cq⟩)
end
end Klee3D
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70391.main) := Klee3D.klee3D_counterexample
