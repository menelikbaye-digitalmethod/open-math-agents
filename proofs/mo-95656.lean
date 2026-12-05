import OMAStatements.S_mo_95656

/-!
# Moment estimates for temporal Hölder norms of continuous processes

Source: warsaga, MathOverflow question 95656 (CC BY-SA 4.0).
https://mathoverflow.net/questions/95656
Thomas Kojar's answer discusses SPDE semigroups and cites Da Prato and Zabczyk.
Theorem 1.1 of V. Krätschmer and M. Urusov, J. Theoret. Probab. 36 (2023),
1454–1486, proves a more general quantitative Kolmogorov–Chentsov theorem.
https://doi.org/10.1007/s10959-022-01207-8

This interval proof uses adjacent dyadic increments and gives an explicit
constant for the actual seminorm of an almost surely continuous version.
The full norm also requires a moment bound at time zero.
Formalization: @thomasharvey94.
-/

section

namespace HolderMoment
open Set Filter
open scoped Topology

noncomputable def grid (n k:ℕ) : ℝ := (k:ℝ)/(2:ℝ)^n
noncomputable def ix (n:ℕ) (t:ℝ) : ℕ := ⌊t*(2:ℝ)^n⌋₊
noncomputable def snap (n:ℕ) (t:ℝ) : ℝ := grid n (ix n t)
def I := Icc (0:ℝ) 1

theorem ix_bounds {t:ℝ} (ht:0 ≤ t) (n:ℕ) :
    (ix n t:ℝ) ≤ t*(2:ℝ)^n ∧ t*(2:ℝ)^n < (ix n t:ℝ)+1 :=
  ⟨Nat.floor_le (mul_nonneg ht (by positivity)),Nat.lt_floor_add_one _⟩
theorem ix_le {t:ℝ} (ht:t ≤ 1) (n:ℕ) : ix n t ≤ 2^n := by
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_of_le_one_left (by positivity) ht
theorem ix_step {t:ℝ} (ht:0 ≤ t) (n:ℕ) : ix (n+1) t=2*ix n t ∨ ix (n+1) t=2*ix n t+1 := by
  obtain ⟨h1,h2⟩:=ix_bounds ht n
  obtain ⟨h3,h4⟩:=ix_bounds ht (n+1)
  rw [pow_succ] at h3 h4
  have hlo : (2*(ix n t):ℕ) ≤ ix (n+1) t := by
    by_contra! hh
    have h : ((ix (n+1) t:ℝ)+1) ≤ 2*(ix n t:ℝ) := by exact_mod_cast (show ix (n+1) t+1 ≤ 2*ix n t by omega)
    linarith
  have hhi : ix (n+1) t ≤ 2*ix n t+1 := by
    by_contra! hh
    have h : 2*(ix n t:ℝ)+2 ≤ (ix (n+1) t:ℝ) := by exact_mod_cast (show 2*ix n t+2 ≤ ix (n+1) t by omega)
    linarith
  omega
theorem grid_double (n k:ℕ) : grid (n+1) (2*k)=grid n k := by
  simp [grid,pow_succ]
  ring
theorem grid_add (n k:ℕ) : grid n (k+1)-grid n k=(1/2:ℝ)^n := by
  unfold grid
  push_cast
  rw [div_pow,one_pow]
  ring
theorem snap_mem {t:ℝ} (ht:t∈I) (n:ℕ) : snap n t∈I := by
  constructor
  · dsimp [snap,grid];positivity
  · dsimp [snap,grid]
    rw [div_le_one (by positivity)]
    exact_mod_cast ix_le ht.2 n
theorem snap_bounds {t:ℝ} (ht:0 ≤ t) (n:ℕ) : snap n t ≤ t ∧ t-snap n t ≤ (1/2:ℝ)^n := by
  obtain ⟨h1,h2⟩:=ix_bounds ht n
  unfold snap grid
  constructor
  · exact (div_le_iff₀ (by positivity)).mpr h1
  · rw [div_pow,one_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith
theorem snap_tendsto {t:ℝ} (ht:0 ≤ t) : Tendsto (fun n=> snap n t) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _=> dist_nonneg) _ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1))
  intro n
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (snap_bounds ht n).1)]
  linarith [(snap_bounds ht n).2]
theorem ix_close {s t:ℝ} (hs:0 ≤ s) (hst:s ≤ t) {n:ℕ} (hd:t-s ≤ (1/2:ℝ)^n) :
    ix n t=ix n s ∨ ix n t=ix n s+1 := by
  have hmn : ix n s ≤ ix n t := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hst (by positivity))
  have hmul : (t-s)*(2:ℝ)^n ≤ 1 := by
    rw [div_pow,one_pow] at hd
    exact (le_div_iff₀ (by positivity)).mp hd
  have hhi : ix n t ≤ ix n s+1 := by
    by_contra! h
    have h' : (ix n s:ℝ)+2 ≤ (ix n t:ℝ) := by exact_mod_cast (show ix n s+2 ≤ ix n t by omega)
    linarith [(ix_bounds hs n).2,(ix_bounds (hs.trans hst) n).1]
  omega

end HolderMoment
end

section

namespace HolderMoment
open Set Filter
open scoped Topology

noncomputable def ratio (γ:ℝ) : ℝ := (1/2:ℝ)^γ
noncomputable def chainConstant (γ:ℝ) : ℝ := (1+2/(1-ratio γ))/ratio γ
theorem ratio_pos (γ:ℝ) : 0 < ratio γ := Real.rpow_pos_of_pos (by norm_num) _
theorem ratio_lt_one {γ:ℝ} (hγ:0 < γ) : ratio γ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
theorem pow_ratio (γ:ℝ) (n:ℕ) : ((1/2:ℝ)^n)^γ=(ratio γ)^n := by
  unfold ratio
  rw [←Real.rpow_natCast_mul (by norm_num),←Real.rpow_mul_natCast (by norm_num),mul_comm]
theorem constant_pos {γ:ℝ} (hγ:0 < γ) : 0 < chainConstant γ :=
  div_pos (add_pos zero_lt_one (div_pos (by norm_num) (sub_pos.mpr (ratio_lt_one hγ)))) (ratio_pos _)

variable {E:Type*} [PseudoMetricSpace E]

def EdgeBounds (f:ℝ→E) (A r:ℝ) : Prop :=
  ∀ n k:ℕ, k < 2^n → dist (f (grid n k)) (f (grid n (k+1))) ≤ A*r^n

theorem grid_step_bound {f:ℝ→E} {A r:ℝ} (hA:0 ≤ A) (hr:0 ≤ r) (h1:r ≤ 1) (hf:EdgeBounds f A r)
    {t:ℝ} (ht:t∈I) (n:ℕ) : dist (f (snap n t)) (f (snap (n+1) t)) ≤ A*r^n := by
  rcases ix_step ht.1 n with h|h
  · simp [snap,h,grid_double,mul_nonneg hA (pow_nonneg hr _)]
  · have hk : 2*ix n t < 2^(n+1) := by have hh:=ix_le ht.2 (n+1);omega
    have hh:=hf (n+1) (2*ix n t) hk
    rw [grid_double] at hh
    simp only [snap,h]
    exact hh.trans (by rw [pow_succ];exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hr n) h1) hA)

theorem snap_error {f:ℝ→E} (hc:ContinuousOn f I) {A r:ℝ} (hA:0 ≤ A) (hr:0 ≤ r) (h1:r < 1)
    (hf:EdgeBounds f A r) {t:ℝ} (ht:t∈I) (n:ℕ) : dist (f (snap n t)) (f t) ≤ A*r^n/(1-r) := by
  have hlim : Tendsto (fun n=> f (snap n t)) atTop (𝓝 (f t)) :=
    (hc t ht).tendsto.comp ((tendsto_nhdsWithin_iff.mpr ⟨snap_tendsto ht.1,Eventually.of_forall (snap_mem ht)⟩))
  exact dist_le_of_le_geometric_of_tendsto r A h1 (grid_step_bound hA hr h1.le hf ht) hlim n

theorem holder_chain_le {f:ℝ→E} (hc:ContinuousOn f I) {γ A:ℝ} (hγ:0 < γ) (hA:0 ≤ A)
    (hf:EdgeBounds f A (ratio γ)) {s t:ℝ} (hs:s∈I) (ht:t∈I) (hst:s ≤ t) :
    dist (f s) (f t) ≤ chainConstant γ*A*(t-s)^γ := by
  rcases hst.eq_or_lt with rfl|hd
  · simp [Real.zero_rpow hγ.ne']
  let r:=ratio γ
  have hr:0 < r := ratio_pos _
  have h1:r < 1 := ratio_lt_one hγ
  obtain ⟨n,hsmall,hlarge⟩ := exists_nat_pow_near_of_lt_one (sub_pos.mpr hd)
    (show t-s ≤ 1 by linarith [hs.1,ht.2]) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hsn:=snap_error hc hA hr.le h1 hf hs n
  have htn:=snap_error hc hA hr.le h1 hf ht n
  have hmiddle : dist (f (snap n s)) (f (snap n t)) ≤ A*r^n := by
    rcases ix_close hs.1 hd.le hlarge with h|h
    · simp [snap,h,mul_nonneg hA (pow_nonneg hr.le _)]
    · have hk : ix n s < 2^n := by have hh:=ix_le ht.2 n;omega
      simpa [snap,h] using hf n (ix n s) hk
  have htri : dist (f s) (f t) ≤ (1+2/(1-r))*A*r^n := by
    have htri := dist_triangle4 (f s) (f (snap n s)) (f (snap n t)) (f t)
    rw [dist_comm (f (snap n s)) (f s)] at hsn
    calc _ ≤ _ := htri
         _ ≤ A*r^n/(1-r)+A*r^n+A*r^n/(1-r) := by linarith
         _ = _ := by ring
  have hpow := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (1/2:ℝ)^(n+1)) hsmall.le hγ.le
  rw [pow_ratio,pow_succ] at hpow
  have he : r^n ≤ (t-s)^γ/r := (le_div_iff₀ hr).mpr hpow
  calc _ ≤ _ := htri
       _ ≤ (1+2/(1-r))*A*((t-s)^γ/r) := mul_le_mul_of_nonneg_left he (mul_nonneg (add_nonneg zero_le_one (div_nonneg (by norm_num) (sub_nonneg.mpr h1.le))) hA)
       _ = _ := by unfold chainConstant;dsimp [r];ring

theorem holder_chain {f:ℝ→E} (hc:ContinuousOn f I) {γ A:ℝ} (hγ:0 < γ) (hA:0 ≤ A)
    (hf:EdgeBounds f A (ratio γ)) {s t:ℝ} (hs:s∈I) (ht:t∈I) :
    dist (f s) (f t) ≤ chainConstant γ*A*(dist s t)^γ := by
  rcases le_total s t with h|h
  · simpa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h),neg_sub] using holder_chain_le hc hγ hA hf hs ht h
  · rw [dist_comm (f s),dist_comm s]
    simpa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h),neg_sub] using holder_chain_le hc hγ hA hf ht hs h

end HolderMoment
end

section

namespace HolderMoment
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
variable {Ω E:Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]

noncomputable def jump (X:ℝ→Ω→E) (n k:ℕ) (ω:Ω) := dist (X (grid n k) ω) (X (grid n (k+1)) ω)
noncomputable def weightedJump (X:ℝ→Ω→E) (p γ:ℝ) (n k:ℕ) (ω:Ω) :=
  ENNReal.ofReal (((ratio γ)^(-p))^n)*ENNReal.ofReal ((jump X n k ω)^p)
noncomputable def budget (X:ℝ→Ω→E) (p γ:ℝ) (ω:Ω) :=
  ∑' n:ℕ,∑ k∈Finset.range (2^n),weightedJump X p γ n k ω
noncomputable def seriesRatio (p γ R:ℝ) := 2*(ratio γ)^(-p)*R
def IncrementMeasurable (X:ℝ→Ω→E) := ∀ s t:ℝ, Measurable (fun ω=>dist (X s ω) (X t ω))

theorem measurable_jump {X:ℝ→Ω→E} (hm:IncrementMeasurable X) (p γ:ℝ) (n k:ℕ) :
    Measurable (weightedJump X p γ n k) :=
  measurable_const.mul (ENNReal.measurable_ofReal.comp ((hm _ _).pow_const _))
theorem measurable_budget {X:ℝ→Ω→E} (hm:IncrementMeasurable X) (p γ:ℝ) :
    Measurable (budget X p γ) := Measurable.tsum (fun n=>Finset.measurable_sum _ (fun k _=>measurable_jump hm p γ n k))

theorem budget_expectation (μ:Measure Ω) {X:ℝ→Ω→E} (hm:IncrementMeasurable X)
    {p γ K R:ℝ} (hK:0≤ K) (hR:0≤ R) (hsmall:seriesRatio p γ R<1)
    (hinc:∀ n k:ℕ, k<2^n → (∫⁻ ω,ENNReal.ofReal ((jump X n k ω)^p) ∂μ)≤ ENNReal.ofReal (K*R^n)) :
    (∫⁻ ω,budget X p γ ω ∂μ) ≤ ENNReal.ofReal (K/(1-seriesRatio p γ R)) := by
  let A:ℝ := (ratio γ)^(-p)
  let q:=seriesRatio p γ R
  have hA : 0≤ A := (Real.rpow_pos_of_pos (ratio_pos _) _).le
  have hq : 0≤ q := mul_nonneg (mul_nonneg (by norm_num) hA) hR
  have hterm (n k:ℕ) (hk:k<2^n) :
      (∫⁻ ω,weightedJump X p γ n k ω ∂μ) ≤ ENNReal.ofReal ((A^n)*(K*R^n)) := by
    unfold weightedJump
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (pow_nonneg hA n)]
    gcongr;exact hinc n k hk
  have hrow (n:ℕ) : (∫⁻ ω,∑ k∈Finset.range (2^n),weightedJump X p γ n k ω ∂μ) ≤ ENNReal.ofReal (K*q^n) := by
    rw [lintegral_finsetSum _ (fun k _=>measurable_jump hm p γ n k)]
    calc _ ≤ ∑ _k∈Finset.range (2^n),ENNReal.ofReal ((A^n)*(K*R^n)) :=
             Finset.sum_le_sum (fun k hk=>hterm n k (Finset.mem_range.mp hk))
         _ = _ := by
           rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>mul_nonneg (pow_nonneg hA _) (mul_nonneg hK (pow_nonneg hR _)))]
           congr 1
           simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
           change _=K*(2*A*R)^n
           rw [mul_pow,mul_pow]
           ring
  unfold budget
  rw [lintegral_tsum (fun n=>(Finset.measurable_sum _ (fun k _=>measurable_jump hm p γ n k)).aemeasurable)]
  calc _ ≤ ∑' n:ℕ,ENNReal.ofReal (K*q^n) := ENNReal.tsum_le_tsum hrow
       _ = _ := by
         rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>mul_nonneg hK (pow_nonneg hq _)) ((summable_geometric_of_lt_one hq hsmall).mul_left K),
           tsum_mul_left,tsum_geometric_of_lt_one hq hsmall,div_eq_mul_inv]

omit [MeasurableSpace Ω] in
theorem budget_edges (X:ℝ→Ω→E) {γ p:ℝ} (hp:0< p) (ω:Ω) (hfin:budget X p γ ω≠∞) :
    EdgeBounds (fun t=>X t ω) ((budget X p γ ω).toReal^(p⁻¹)) (ratio γ) := by
  intro n k hk
  have h : weightedJump X p γ n k ω ≤ budget X p γ ω :=
    (Finset.single_le_sum (f:=fun j=>weightedJump X p γ n j ω) (fun _ _=>zero_le) (Finset.mem_range.mpr hk)).trans (ENNReal.le_tsum (f:=fun m=>∑ j∈Finset.range (2^m),weightedJump X p γ m j ω) n)
  have hj : 0 ≤ jump X n k ω := dist_nonneg
  have hr : 0 ≤ ratio γ := (ratio_pos _).le
  have he : weightedJump X p γ n k ω = ENNReal.ofReal ((jump X n k ω/(ratio γ)^n)^p) := by
    rw [weightedJump,←ENNReal.ofReal_mul (pow_nonneg (Real.rpow_pos_of_pos (ratio_pos _) _).le _),Real.div_rpow hj (pow_nonneg hr n)]
    congr 1
    rw [Real.rpow_neg hr,inv_pow,←Real.rpow_natCast_mul hr,←Real.rpow_mul_natCast hr,mul_comm (n:ℝ) p]
    ring
  rw [he] at h
  have hv := (ENNReal.toReal_mono hfin h)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (div_nonneg hj (pow_nonneg hr n)) _)] at hv
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hj (pow_nonneg hr n)) _) hv (inv_nonneg.mpr hp.le)
  rw [←Real.rpow_mul (div_nonneg hj (pow_nonneg hr n)),mul_inv_cancel₀ hp.ne',Real.rpow_one] at hpow
  exact (div_le_iff₀ (pow_pos (ratio_pos _) n)).mp hpow

end HolderMoment
end

section

namespace HolderMoment
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
variable {Ω E:Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]

noncomputable def quotient (f:ℝ→E) (γ s t:ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (dist (f s) (f t)/(dist s t)^γ)
noncomputable def seminorm (f:ℝ→E) (γ:ℝ) : ℝ≥0∞ := ⨆ (s:I) (t:I),quotient f γ s t
noncomputable def dyadicSemi (f:ℝ→E) (γ:ℝ) : ℝ≥0∞ :=
  ⨆ (n:ℕ) (k:Fin (2^n+1)) (j:Fin (2^n+1)),quotient f γ (grid n k) (grid n j)

theorem grid_mem (n k:ℕ) (hk:k≤2^n) : grid n k∈I := by
  constructor
  · dsimp [grid];positivity
  · rw [grid,div_le_one (by positivity)];exact_mod_cast hk

theorem seminorm_dyadic {f:ℝ→E} {γ:ℝ} (hγ:0<γ) (hf:ContinuousOn f I) :
    seminorm f γ=dyadicSemi f γ := by
  apply le_antisymm
  · apply iSup_le;intro s
    apply iSup_le;intro t
    by_cases hst:s=t
    · subst t;simp [quotient,Real.zero_rpow hγ.ne']
    have hs := (tendsto_nhdsWithin_iff.mpr ⟨snap_tendsto s.2.1,Eventually.of_forall (snap_mem s.2)⟩)
    have ht := (tendsto_nhdsWithin_iff.mpr ⟨snap_tendsto t.2.1,Eventually.of_forall (snap_mem t.2)⟩)
    have hnum := ((hf s s.2).tendsto.comp hs).dist ((hf t t.2).tendsto.comp ht)
    have hdist := (snap_tendsto s.2.1).dist (snap_tendsto t.2.1)
    have hpos : 0<dist (s:ℝ) t := dist_pos.mpr (fun he=>hst (Subtype.ext he))
    have hden := hdist.rpow_const (p:=γ) (Or.inl hpos.ne')
    have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hnum.div hden (Real.rpow_pos_of_pos hpos γ).ne')
    apply le_of_tendsto' hlim
    intro n
    let k : Fin (2^n+1) := ⟨ix n s,Nat.lt_succ_of_le (ix_le s.2.2 n)⟩
    let j : Fin (2^n+1) := ⟨ix n t,Nat.lt_succ_of_le (ix_le t.2.2 n)⟩
    exact le_iSup_of_le n (le_iSup_of_le k (le_iSup_of_le j le_rfl))
  · apply iSup_le;intro n
    apply iSup_le;intro k
    apply iSup_le;intro j
    exact le_iSup_of_le (⟨_,grid_mem n k (Nat.le_of_lt_succ k.isLt)⟩:I)
      (le_iSup_of_le (⟨_,grid_mem n j (Nat.le_of_lt_succ j.isLt)⟩:I) le_rfl)

theorem seminorm_meas (μ:Measure Ω) {X:ℝ→Ω→E} (hm:IncrementMeasurable X) {γ:ℝ} (hγ:0<γ)
    (hc:∀ᵐ ω ∂μ,ContinuousOn (fun t=>X t ω) I) :
    AEMeasurable (fun ω=>seminorm (fun t=>X t ω) γ) μ := by
  have hdy : Measurable (fun ω=>dyadicSemi (fun t=>X t ω) γ) :=
    Measurable.iSup (fun n=>Measurable.iSup (fun k=>Measurable.iSup (fun j=>ENNReal.measurable_ofReal.comp ((hm _ _).div_const _))))
  exact hdy.aemeasurable.congr (hc.mono (fun _ h=>(seminorm_dyadic hγ h).symm))

omit [MeasurableSpace Ω] in
theorem semi_le_budget {X:ℝ→Ω→E} {γ p:ℝ} (hγ:0<γ) (hp:0<p) {ω:Ω}
    (hc:ContinuousOn (fun t=>X t ω) I) :
    (seminorm (fun t=>X t ω) γ)^p ≤ ENNReal.ofReal ((chainConstant γ)^p)*budget X p γ ω := by
  have hC:=constant_pos hγ
  by_cases hfin:budget X p γ ω=∞
  · simp [hfin,(ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hC p)).ne']
  let D:=budget X p γ ω
  let A:=D.toReal^(p⁻¹)
  have hA:0≤A := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hs : seminorm (fun t=>X t ω) γ ≤ ENNReal.ofReal (chainConstant γ*A) := by
    apply iSup_le;intro s
    apply iSup_le;intro t
    apply ENNReal.ofReal_le_ofReal
    by_cases he:s=t
    · subst t;simp [mul_nonneg hC.le hA]
    have hd : 0<dist (s:ℝ) t := dist_pos.mpr (fun h=>he (Subtype.ext h))
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hd γ)).mpr <| holder_chain hc hγ hA (budget_edges X hp ω hfin) s.2 t.2
  apply (ENNReal.rpow_le_rpow hs hp.le).trans_eq
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le hA) hp.le,Real.mul_rpow hC.le hA,ENNReal.ofReal_mul (Real.rpow_nonneg hC.le _)]
  dsimp [A]
  rw [←Real.rpow_mul ENNReal.toReal_nonneg,inv_mul_cancel₀ hp.ne',Real.rpow_one,ENNReal.ofReal_toReal hfin]

theorem seminorm_moment (μ:Measure Ω) {X:ℝ→Ω→E} (hm:IncrementMeasurable X) {p γ K R:ℝ}
    (hp:0<p) (hγ:0<γ) (hK:0≤K) (hR:0≤R) (hsmall:seriesRatio p γ R<1)
    (hc:∀ᵐ ω ∂μ,ContinuousOn (fun t=>X t ω) I)
    (hinc:∀ n k:ℕ,k<2^n → (∫⁻ ω,ENNReal.ofReal ((jump X n k ω)^p) ∂μ)≤ENNReal.ofReal (K*R^n)) :
    (∫⁻ ω,(seminorm (fun t=>X t ω) γ)^p ∂μ) ≤ ENNReal.ofReal ((chainConstant γ)^p*(K/(1-seriesRatio p γ R))) := by
  apply (lintegral_mono_ae (hc.mono fun _ h=>semi_le_budget hγ hp h)).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (Real.rpow_nonneg (constant_pos hγ).le _)]
  gcongr;exact budget_expectation μ hm hK hR hsmall hinc

end HolderMoment
end

section

namespace HolderMoment
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
variable {Ω E:Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]

theorem seriesRatio_eq (p γ β:ℝ) : seriesRatio p γ (ratio (1+β))=ratio (β-γ*p) := by
  unfold seriesRatio ratio
  rw [←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  calc
    _ = (1/2:ℝ)^(-1:ℝ)*(1/2:ℝ)^(γ*(-p))*(1/2:ℝ)^(1+β) := by norm_num
    _ = _ := by rw [←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num)];congr 1;ring

theorem holder_seminorm_moment (μ:Measure Ω) {X:ℝ→Ω→E} (hm:IncrementMeasurable X)
    {p γ β K:ℝ} (hp:0 < p) (hγ:0 < γ) (hgap:γ*p < β) (hK:0 ≤ K)
    (hc:∀ᵐ ω ∂μ,ContinuousOn (fun t=>X t ω) I)
    (hinc:∀ s∈I,∀ t∈I,(∫⁻ ω,ENNReal.ofReal ((dist (X s ω) (X t ω))^p) ∂μ) ≤
      ENNReal.ofReal (K*(dist s t)^(1+β))) :
    (∫⁻ ω,(seminorm (fun t=>X t ω) γ)^p ∂μ) ≤
      ENNReal.ofReal ((chainConstant γ)^p*(K/(1-ratio (β-γ*p)))) := by
  rw [←seriesRatio_eq p γ β]
  apply seminorm_moment μ hm hp hγ hK (ratio_pos _).le
    (by rw [seriesRatio_eq];exact ratio_lt_one (sub_pos.mpr hgap)) hc
  intro n k hk
  have h := hinc _ (grid_mem n k hk.le) _ (grid_mem n (k+1) hk)
  rw [Real.dist_eq,abs_sub_comm,grid_add,abs_of_nonneg (by positivity),pow_ratio] at h
  exact h

end HolderMoment
end

section

namespace HolderMoment
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
variable {Ω E:Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]

noncomputable def radius (f:ℝ→E) (y:E) : ℝ≥0∞ := ⨆ t:I,ENNReal.ofReal (dist (f t) y)
noncomputable def fullNorm (f:ℝ→E) (γ:ℝ) (y:E) := radius f y + seminorm f γ

theorem radius_dyadic {f:ℝ→E} (hf:ContinuousOn f I) (y:E) :
    radius f y = ⨆ (n:ℕ) (k:Fin (2^n+1)),ENNReal.ofReal (dist (f (grid n k)) y) := by
  apply le_antisymm
  · apply iSup_le;intro t
    have ht := (tendsto_nhdsWithin_iff.mpr ⟨snap_tendsto t.2.1,Eventually.of_forall (snap_mem t.2)⟩)
    have hd := ((hf t t.2).tendsto.comp ht).dist (tendsto_const_nhds (x:=y))
    apply le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hd)
    intro n
    let k : Fin (2^n+1) := ⟨ix n t,Nat.lt_succ_of_le (ix_le t.2.2 n)⟩
    exact le_iSup_of_le n (le_iSup_of_le k le_rfl)
  · apply iSup_le;intro n
    apply iSup_le;intro k
    exact le_iSup_of_le (⟨_,grid_mem n k (Nat.le_of_lt_succ k.isLt)⟩:I) le_rfl

theorem fullNorm_meas (μ:Measure Ω) {X:ℝ→Ω→E} {y:E} (hm:IncrementMeasurable X)
    (hy:∀ t:ℝ,Measurable (fun ω=>dist (X t ω) y)) {γ:ℝ} (hγ:0 < γ)
    (hc:∀ᵐ ω ∂μ,ContinuousOn (fun t=>X t ω) I) :
    AEMeasurable (fun ω=>fullNorm (fun t=>X t ω) γ y) μ := by
  have hdy : Measurable (fun ω=>⨆ (n:ℕ) (k:Fin (2^n+1)),ENNReal.ofReal (dist (X (grid n k) ω) y)) :=
    Measurable.iSup (fun n=>Measurable.iSup (fun k=>ENNReal.measurable_ofReal.comp (hy _)))
  have hrad : AEMeasurable (fun ω=>radius (fun t=>X t ω) y) μ :=
    hdy.aemeasurable.congr (hc.mono fun _ h=>(radius_dyadic h y).symm)
  exact hrad.add (seminorm_meas μ hm hγ hc)

theorem radius_le (f:ℝ→E) {γ:ℝ} (hγ:0 < γ) (y:E) :
    radius f y ≤ ENNReal.ofReal (dist (f 0) y)+seminorm f γ := by
  apply iSup_le;intro t
  have htri := ENNReal.ofReal_le_ofReal (dist_triangle (f t) (f 0) y)
  rw [ENNReal.ofReal_add dist_nonneg dist_nonneg,add_comm] at htri
  apply htri.trans
  gcongr
  have hright : quotient f γ t 0 ≤ seminorm f γ :=
    le_iSup_of_le t (le_iSup_of_le (⟨0,by constructor <;> norm_num⟩:I) le_rfl)
  apply LE.le.trans _ hright
  apply ENNReal.ofReal_le_ofReal
  by_cases h:(t:ℝ)=0
  · simp [h]
  have hd : 0 < dist (t:ℝ) 0 := dist_pos.mpr h
  have hle : dist (t:ℝ) 0 ≤ 1 := by simpa [Real.dist_eq,abs_of_nonneg t.2.1] using t.2.2
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hd γ)).mpr
    (mul_le_of_le_one_right dist_nonneg (Real.rpow_le_one hd.le hle hγ.le))

theorem fullNorm_pow_le (f:ℝ→E) {p γ:ℝ} (hp:0 < p) (hγ:0 < γ) (y:E) :
    (fullNorm f γ y)^p ≤ (3:ℝ≥0∞)^p*((ENNReal.ofReal (dist (f 0) y))^p+(seminorm f γ)^p) := by
  let a:=ENNReal.ofReal (dist (f 0) y)
  let s:=seminorm f γ
  have hnorm : fullNorm f γ y ≤ (3:ℝ≥0∞)*max a s := by
    calc
      _ ≤ (a+s)+s := add_le_add_left (radius_le f hγ y) s
      _ ≤ (max a s+max a s)+max a s := add_le_add (add_le_add (le_max_left ..) (le_max_right ..)) (le_max_right ..)
      _ = _ := by ring
  apply (ENNReal.rpow_le_rpow hnorm hp.le).trans
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  gcongr
  rcases le_total a s with h|h
  · rw [max_eq_right h];exact le_add_self
  · rw [max_eq_left h];exact le_self_add

theorem holder_full_moment (μ:Measure Ω) {X:ℝ→Ω→E} {y:E} (hm:IncrementMeasurable X)
    (hy:∀ t:ℝ,Measurable (fun ω=>dist (X t ω) y)) {p γ β K M:ℝ}
    (hp:0 < p) (hγ:0 < γ) (hgap:γ*p < β) (hK:0 ≤ K)
    (hc:∀ᵐ ω ∂μ,ContinuousOn (fun t=>X t ω) I)
    (hinc:∀ s∈I,∀ t∈I,(∫⁻ ω,ENNReal.ofReal ((dist (X s ω) (X t ω))^p) ∂μ) ≤
      ENNReal.ofReal (K*(dist s t)^(1+β)))
    (hinit:(∫⁻ ω,(ENNReal.ofReal (dist (X 0 ω) y))^p ∂μ) ≤ ENNReal.ofReal M) :
    (∫⁻ ω,(fullNorm (fun t=>X t ω) γ y)^p ∂μ) ≤ (3:ℝ≥0∞)^p*
      (ENNReal.ofReal M+ENNReal.ofReal ((chainConstant γ)^p*(K/(1-ratio (β-γ*p))))) := by
  apply (lintegral_mono (fun ω=>fullNorm_pow_le (fun t=>X t ω) hp hγ y)).trans
  rw [lintegral_const_mul' _ _ (by finiteness),lintegral_add_left]
  · gcongr
    exact holder_seminorm_moment μ hm hp hγ hgap hK hc hinc
  · exact (ENNReal.measurable_ofReal.comp (hy 0)).pow_const _

end HolderMoment
end

theorem OMA.solution : type_of% @OMA.S_mo_95656.main := by
  intro Ω E instΩ instE μ X y hm hy p γ β K hp hγ hgap hK hc hinc
  exact ⟨HolderMoment.seminorm_meas μ hm hγ hc, HolderMoment.fullNorm_meas μ hm hy hγ hc,
    HolderMoment.holder_seminorm_moment μ hm hp hγ hgap hK hc hinc,
    fun M hi=>HolderMoment.holder_full_moment μ hm hy hp hγ hgap hK hc hinc hi⟩
