import OMAStatements.S_mo_307910

open OMA.S_mo_307910 MeasureTheory Set Filter
open scoped MeasureTheory InnerProductSpace

namespace SharedMeanTransport

private theorem row_ext (r s : Row) (hll : r.ll = s.ll) (hlh : r.lh = s.lh)
    (hhl : r.hl = s.hl) (hhh : r.hh = s.hh) : r = s := by
  cases r
  cases s
  simp_all

private theorem unit_prob {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    0 ≤ (x-a)/(b-a) ∧ (x-a)/(b-a) ≤ 1 := by
  have hd := sub_pos.mpr hab
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le,
    (div_le_iff₀ hd).mpr (by have := hx.2; linarith)⟩

private theorem marginal_reconstruct {r : Row} {p q : ℝ}
    (hp : highY r = p) (hq : highZ r = q) (hsum : r.ll+r.lh+r.hl+r.hh=1) :
    r.ll = 1-p-q+r.hh ∧ r.lh = q-r.hh ∧ r.hl = p-r.hh := by
  unfold highY at hp
  unfold highZ at hq
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem candidate_feasible (a b c d x : ℝ) (hab : a < b) (hcd : c < d)
    (hx : x ∈ Icc a b) (hx' : x ∈ Icc c d) :
    feasible a b c d x (comonotone a b c d x) := by
  let p := (x-a)/(b-a)
  let q := (x-c)/(d-c)
  obtain ⟨hp₀,hp₁⟩ := unit_prob hab hx
  obtain ⟨hq₀,hq₁⟩ := unit_prob hcd hx'
  have hpmean : a+(b-a)*p=x := by
    dsimp [p]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (sub_pos.mpr hab).ne']
    ring
  have hqmean : c+(d-c)*q=x := by
    dsimp [q]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (sub_pos.mpr hcd).ne']
    ring
  have hll : 0 ≤ 1-p-q+min p q := by
    rcases le_total p q with h | h
    · rw [min_eq_left h]
      linarith only [hq₁]
    · rw [min_eq_right h]
      linarith only [hp₁]
  change 0 ≤ 1-p-q+min p q ∧ 0 ≤ q-min p q ∧ 0 ≤ p-min p q ∧ 0 ≤ min p q ∧
    (1-p-q+min p q)+(q-min p q)+(p-min p q)+min p q=1 ∧
    a+(b-a)*(p-min p q+min p q)=x ∧ c+(d-c)*(q-min p q+min p q)=x
  exact ⟨hll, sub_nonneg.mpr (min_le_right _ _), sub_nonneg.mpr (min_le_left _ _),
    le_min hp₀ hq₀, by ring, by rw [sub_add_cancel, hpmean], by rw [sub_add_cancel, hqmean]⟩

private theorem cost_gap (a b c d : ℝ) (r s : Row) (p q : ℝ)
    (hrp : highY r = p) (hrq : highZ r = q) (hrt : r.ll+r.lh+r.hl+r.hh=1)
    (hsp : highY s = p) (hsq : highZ s = q) (hst : s.ll+s.lh+s.hl+s.hh=1) :
    loss a b c d r - loss a b c d s = 2*(b-a)*(d-c)*(s.hh-r.hh) := by
  obtain ⟨hrl, hrh, hrhl⟩ := marginal_reconstruct hrp hrq hrt
  obtain ⟨hsl, hsh, hshl⟩ := marginal_reconstruct hsp hsq hst
  unfold loss
  rw [hrl, hrh, hrhl, hsl, hsh, hshl]
  ring

private theorem binary (a b c d x : ℝ) (hab : a < b) (hcd : c < d)
    (hx : x ∈ Icc a b) (hx' : x ∈ Icc c d) :
    feasible a b c d x (comonotone a b c d x) ∧
      ∀ r : Row, feasible a b c d x r →
        loss a b c d (comonotone a b c d x) ≤ loss a b c d r ∧
        (loss a b c d r = loss a b c d (comonotone a b c d x) ↔ r = comonotone a b c d x) := by
  refine ⟨candidate_feasible a b c d x hab hcd hx hx', ?_⟩
  intro r hr
  obtain ⟨_, hrlh, hrhl, _, hrt, hya, hza⟩ := hr
  let p := (x-a)/(b-a)
  let q := (x-c)/(d-c)
  let s := comonotone a b c d x
  have hp : highY r = p := by
    apply (eq_div_iff (sub_pos.mpr hab).ne').mpr
    linarith
  have hq : highZ r = q := by
    apply (eq_div_iff (sub_pos.mpr hcd).ne').mpr
    linarith
  have hsp : highY s = p := by simp [s, comonotone, highY, p]
  have hsq : highZ s = q := by simp [s, comonotone, highZ, q]
  have hst : s.ll+s.lh+s.hl+s.hh=1 := by dsimp [s, comonotone]; ring
  have ht : r.hh ≤ s.hh := by
    change r.hh ≤ min p q
    apply le_min
    · unfold highY at hp
      linarith
    · unfold highZ at hq
      linarith
  have hgap := cost_gap a b c d r s p q hp hq hrt hsp hsq hst
  have hfactor : 0 < 2*(b-a)*(d-c) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) (sub_pos.mpr hcd)
  refine ⟨sub_nonneg.mp (hgap ▸ mul_nonneg hfactor.le (sub_nonneg.mpr ht)), ?_⟩
  constructor
  · intro h
    change loss a b c d r = loss a b c d s at h
    have h0 : 2*(b-a)*(d-c)*(s.hh-r.hh)=0 := hgap.symm.trans (sub_eq_zero.mpr h)
    have heq : r.hh = s.hh := (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hfactor.ne')).symm
    obtain ⟨hr0,hr1,hr2⟩ := marginal_reconstruct hp hq hrt
    obtain ⟨hs0,hs1,hs2⟩ := marginal_reconstruct hsp hsq hst
    have e0 : r.ll=s.ll := hr0.trans (heq ▸ hs0).symm
    have e1 : r.lh=s.lh := hr1.trans (heq ▸ hs1).symm
    have e2 : r.hl=s.hl := hr2.trans (heq ▸ hs2).symm
    exact row_ext r s e0 e1 e2 heq
  · intro h
    rw [h]

private theorem loss_bounded (a b c d x : ℝ) (r : Row) (h : feasible a b c d x r) :
    ‖loss a b c d r‖ ≤ (a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2 := by
  obtain ⟨h0,h1,h2,h3,hsum,-,-⟩ := h
  have hnn : 0 ≤ loss a b c d r := by unfold loss; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have h0' := mul_le_mul_of_nonneg_right (show r.ll ≤ 1 by linarith) (sq_nonneg (a-c))
  have h1' := mul_le_mul_of_nonneg_right (show r.lh ≤ 1 by linarith) (sq_nonneg (a-d))
  have h2' := mul_le_mul_of_nonneg_right (show r.hl ≤ 1 by linarith) (sq_nonneg (b-c))
  have h3' := mul_le_mul_of_nonneg_right (show r.hh ≤ 1 by linarith) (sq_nonneg (b-d))
  unfold loss
  linarith only [h0',h1',h2',h3']

private theorem measurable_loss (a b c d : ℝ) (r : ℝ → Row)
    (h0 : Measurable (fun x => (r x).ll)) (h1 : Measurable (fun x => (r x).lh))
    (h2 : Measurable (fun x => (r x).hl)) (h3 : Measurable (fun x => (r x).hh)) :
    Measurable (fun x => loss a b c d (r x)) :=
  (((h0.mul_const _).add (h1.mul_const _)).add (h2.mul_const _)).add (h3.mul_const _)

private theorem integrated_binary (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b c d : ℝ)
    (hab : a < b) (hcd : c < d) (hx : ∀ᵐ x ∂μ, x ∈ Icc a b ∧ x ∈ Icc c d)
    (r : ℝ → Row) (h0 : Measurable (fun x => (r x).ll)) (h1 : Measurable (fun x => (r x).lh))
    (h2 : Measurable (fun x => (r x).hl)) (h3 : Measurable (fun x => (r x).hh))
    (hr : ∀ᵐ x ∂μ, feasible a b c d x (r x)) :
    (∫ x, loss a b c d (comonotone a b c d x) ∂μ) ≤ ∫ x, loss a b c d (r x) ∂μ := by
  let p (x : ℝ) := (x-a)/(b-a)
  let q (x : ℝ) := (x-c)/(d-c)
  have hp : Measurable p := (measurable_id.sub measurable_const).div_const _
  have hq : Measurable q := (measurable_id.sub measurable_const).div_const _
  have ht : Measurable (fun x => min (p x) (q x)) := hp.min hq
  have hop : Measurable (fun x => loss a b c d (comonotone a b c d x)) :=
    measurable_loss a b c d _
      (((measurable_const.sub hp).sub hq).add ht) (hq.sub ht) (hp.sub ht) ht
  let B := (a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2
  have hleft : Integrable (fun x => loss a b c d (comonotone a b c d x)) μ :=
    Integrable.of_bound hop.aestronglyMeasurable B
      (hx.mono fun x h => loss_bounded a b c d x _ (candidate_feasible a b c d x hab hcd h.1 h.2))
  have hright : Integrable (fun x => loss a b c d (r x)) μ :=
    Integrable.of_bound (measurable_loss a b c d r h0 h1 h2 h3).aestronglyMeasurable B
      (hr.mono fun x h => loss_bounded a b c d x _ h)
  apply integral_mono_ae hleft hright
  filter_upwards [hx, hr] with x hx' hfeas
  exact ((binary a b c d x hab hcd hx'.1 hx'.2).2 (r x) hfeas).1

private theorem symmetric_cost (A B x : ℝ) (hA : 0 < A) (hAB : A ≤ B) :
    loss (-A) A (-B) B (comonotone (-A) A (-B) B x) =
      (B-A)^2 + 2*(B-A)*|x| := by
  have hB : 0 < B := hA.trans_le hAB
  let p := (x+A)/(2*A)
  let q := (x+B)/(2*B)
  have hbase (t : ℝ) :
      loss (-A) A (-B) B ⟨1-p-q+t,q-t,p-t,t⟩ =
        (B-A)^2 + 4*A*B*(p+q-2*t) := by
    unfold loss
    dsimp only
    ring
  have hdifference : 4*A*B*(p-q) = 2*(B-A)*x := by
    dsimp [p, q]
    field_simp [hA.ne', hB.ne']
    ring
  have hfactor : 0 < 4*A*B := mul_pos (mul_pos (by norm_num) hA) hB
  unfold comonotone
  simp only [sub_neg_eq_add, ← two_mul]
  change loss (-A) A (-B) B ⟨1-p-q+min p q,q-min p q,p-min p q,min p q⟩ = _
  rw [hbase]
  by_cases hx : 0 ≤ x
  · have hdiff : 0 ≤ 2*(B-A)*x := by positivity
    have hpq : q ≤ p := by
      have hproduct : 0 ≤ 4*A*B*(p-q) := by rwa [hdifference]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hproduct hfactor)
    rw [min_eq_right hpq, abs_of_nonneg hx,
      show p+q-2*q=p-q by ring, hdifference]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    have hdiff : 2*(B-A)*x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hx'
    have hpq : p ≤ q := by
      have hproduct : 4*A*B*(p-q) ≤ 0 := by rwa [hdifference]
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hproduct hfactor)
    rw [min_eq_left hpq, abs_of_nonpos hx',
      show p+q-2*p=-(p-q) by ring, mul_neg, hdifference, mul_neg]

private theorem cross_second {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m₀) {X Y : Ω → ℝ}
    (hXm : AEStronglyMeasurable[m] X μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hcond : μ[Y | m] =ᵐ[μ] X) :
    (∫ ω, X ω * Y ω ∂μ) = second μ X := by
  have hXY : Integrable (X * Y) μ := hX.integrable_mul hY
  calc
    (∫ ω, X ω * Y ω ∂μ) = ∫ ω, (μ[X * Y | m]) ω ∂μ := (integral_condExp hm).symm
    _ = second μ X := by
      unfold second
      apply integral_congr_ae
      filter_upwards [condExp_mul_of_aestronglyMeasurable_left hXm hXY
        (hY.integrable (by norm_num)), hcond] with ω h₁ h₂
      simpa only [Pi.mul_apply, h₂, pow_two] using h₁

private theorem residual_second {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m₀) {X Y : Ω → ℝ}
    (hXm : AEStronglyMeasurable[m] X μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hcond : μ[Y | m] =ᵐ[μ] X) :
    second μ (Y-X) = second μ Y - second μ X := by
  have hXY : Integrable (fun ω => X ω * Y ω) μ := hX.integrable_mul hY
  have hsX := hX.integrable_sq
  have hsY := hY.integrable_sq
  have hmul := hXY.const_mul (2 : ℝ)
  have hid : (fun ω => ((Y-X) ω)^2) =
      (fun ω => ((Y ω)^2 - 2 * (X ω * Y ω)) + (X ω)^2) := by
    funext ω
    simp only [Pi.sub_apply]
    ring
  have hadd : (∫ ω, (Y ω)^2 - 2 * (X ω * Y ω) + (X ω)^2 ∂μ) =
      (∫ ω, (Y ω)^2 - 2 * (X ω * Y ω) ∂μ) + second μ X := by
    simpa only [Pi.sub_apply, second] using integral_add (hsY.sub hmul) hsX
  rw [show second μ (Y-X) = ∫ ω, ((Y-X) ω)^2 ∂μ from rfl, hid, hadd,
    integral_sub hsY hmul, integral_const_mul, cross_second μ hm hXm hX hY hcond]
  unfold second
  ring

private theorem norm_sq_l2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖^2 = second μ f := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  unfold second
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hω
  simp [hω, pow_two]

private theorem general {Ω : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Y Z : Ω → ℝ)
    (hm : m ≤ m₀) (hXm : AEStronglyMeasurable[m] X μ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ)
    (hcY : μ[Y | m] =ᵐ[μ] X) (hcZ : μ[Z | m] =ᵐ[μ] X) :
    varianceBound μ X Y Z ≤ second μ (Y-Z) ∧
      (∀ (W : Ω → ℝ) (a b : ℝ), MemLp W 2 μ → 0 ≤ a → 0 ≤ b →
        (Y-X) =ᵐ[μ] (a • W) → (Z-X) =ᵐ[μ] (b • W) →
        second μ (Y-Z) = varianceBound μ X Y Z) := by
  let D := (hY.sub hX).toLp (Y-X)
  let F := (hZ.sub hX).toLp (Z-X)
  have hD : ‖D‖ = Real.sqrt (second μ Y - second μ X) := by
    rw [← residual_second μ hm hXm hX hY hcY, ← norm_sq_l2 (hY.sub hX), Real.sqrt_sq (norm_nonneg _)]
  have hF : ‖F‖ = Real.sqrt (second μ Z - second μ X) := by
    rw [← residual_second μ hm hXm hX hZ hcZ, ← norm_sq_l2 (hZ.sub hX), Real.sqrt_sq (norm_nonneg _)]
  have hGap : ‖D-F‖^2 = second μ (Y-Z) := by
    change ‖(hY.sub hX).toLp (Y-X) - (hZ.sub hX).toLp (Z-X)‖^2 = _
    rw [← MemLp.toLp_sub, norm_sq_l2, sub_sub_sub_cancel_right]
  constructor
  · have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le D F) 2
    rwa [sq_abs, hD, hF, hGap] at h
  · intro W a b hW ha hb hy hz
    let U := hW.toLp W
    have hda : D = a • U := by
      apply Lp.ext
      filter_upwards [(hY.sub hX).coeFn_toLp, hW.coeFn_toLp, Lp.coeFn_smul a U, hy]
        with ω h₁ h₂ h₃ h₄
      change D ω = (a • U) ω
      calc
        _ = _ := h₁
        _ = _ := h₄
        _ = a • U ω := congrArg (a • ·) h₂.symm
        _ = _ := h₃.symm
    have hfb : F = b • U := by
      apply Lp.ext
      filter_upwards [(hZ.sub hX).coeFn_toLp, hW.coeFn_toLp, Lp.coeFn_smul b U, hz]
        with ω h₁ h₂ h₃ h₄
      change F ω = (b • U) ω
      calc
        _ = _ := h₁
        _ = _ := h₄
        _ = b • U ω := congrArg (b • ·) h₂.symm
        _ = _ := h₃.symm
    unfold varianceBound
    rw [← hGap, ← hD, ← hF, hda, hfb, ← sub_smul]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    rw [show a*‖U‖-b*‖U‖=(a-b)*‖U‖ by ring, mul_pow, mul_pow, sq_abs]

end SharedMeanTransport

theorem OMA.solution : type_of% @OMA.S_mo_307910.main :=
  ⟨SharedMeanTransport.binary, SharedMeanTransport.integrated_binary,
    SharedMeanTransport.symmetric_cost, SharedMeanTransport.general⟩
