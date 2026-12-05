import OMAStatements.S_mo_492126

open MeasureTheory
open OMA.S_mo_492126

namespace OMA.P_mo_492126

section Part1

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
variable {ν : Measure X} {μ : Measure Y}

private lemma nonneg_ae_of_nonneg {f : Lp ℝ 1 ν} (hf : 0 ≤ f) : ∀ᵐ x ∂ν, 0 ≤ f x := by
  have hle : (0 : Lp ℝ 1 ν) ≤ᵐ[ν] f := (Lp.coeFn_le _ _).mpr hf
  filter_upwards [hle, Lp.coeFn_zero ℝ 1 ν] with x hx h0
  rw [h0] at hx
  exact hx

private lemma nonneg_of_nonneg_ae {f : Lp ℝ 1 ν} (hf : ∀ᵐ x ∂ν, 0 ≤ f x) : 0 ≤ f := by
  rw [← Lp.coeFn_le]
  filter_upwards [hf, Lp.coeFn_zero ℝ 1 ν] with x hx h0
  rw [h0]
  exact hx

private lemma norm_eq_integral_of_nonneg {f : Lp ℝ 1 ν} (hf : 0 ≤ f) : ‖f‖ = ∫ x, f x ∂ν := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [nonneg_ae_of_nonneg hf] with x hx
  exact Real.norm_of_nonneg hx

private noncomputable def absLp (f : Lp ℝ 1 ν) : Lp ℝ 1 ν :=
  (memLp_one_iff_integrable.mpr (L1.integrable_coeFn f).abs).toLp (fun x => |f x|)

private lemma absLp_coeFn (f : Lp ℝ 1 ν) : absLp f =ᵐ[ν] fun x => |f x| :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (L1.integrable_coeFn f).abs)

private noncomputable def posLp (f : Lp ℝ 1 ν) : Lp ℝ 1 ν :=
  (memLp_one_iff_integrable.mpr (L1.integrable_coeFn f).pos_part).toLp (fun x => max (f x) 0)

private lemma posLp_coeFn (f : Lp ℝ 1 ν) : posLp f =ᵐ[ν] fun x => max (f x) 0 :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (L1.integrable_coeFn f).pos_part)

private noncomputable def negLp (f : Lp ℝ 1 ν) : Lp ℝ 1 ν :=
  (memLp_one_iff_integrable.mpr (L1.integrable_coeFn f).neg.pos_part).toLp (fun x => max (-f x) 0)

private lemma negLp_coeFn (f : Lp ℝ 1 ν) : negLp f =ᵐ[ν] fun x => max (-f x) 0 :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (L1.integrable_coeFn f).neg.pos_part)

private lemma posLp_nonneg (f : Lp ℝ 1 ν) : 0 ≤ posLp f := by
  apply nonneg_of_nonneg_ae
  filter_upwards [posLp_coeFn f] with x hx
  rw [hx]
  exact le_max_right _ _

private lemma negLp_nonneg (f : Lp ℝ 1 ν) : 0 ≤ negLp f := by
  apply nonneg_of_nonneg_ae
  filter_upwards [negLp_coeFn f] with x hx
  rw [hx]
  exact le_max_right _ _

private lemma posLp_sub_negLp (f : Lp ℝ 1 ν) : posLp f - negLp f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (posLp f) (negLp f), posLp_coeFn f, negLp_coeFn f] with x hsub hp hn
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hp, hn]
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

private lemma integral_posLp_add_negLp (f : Lp ℝ 1 ν) :
    (∫ x, posLp f x ∂ν) + (∫ x, negLp f x ∂ν) = ‖f‖ := by
  rw [← integral_add (L1.integrable_coeFn (posLp f)) (L1.integrable_coeFn (negLp f)),
    L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [posLp_coeFn f, negLp_coeFn f] with x hp hn
  rw [hp, hn, Real.norm_eq_abs]
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
    ring

private lemma markov_mono [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {T : Lp ℝ 1 ν →ₗ[ℝ] Lp ℝ 1 μ} (hT : IsMarkovOperator ν μ T)
    {f g : Lp ℝ 1 ν} (hfg : f ≤ g) : T f ≤ T g := by
  have hsub : 0 ≤ g - f := sub_nonneg.mpr hfg
  have hTsub : 0 ≤ T (g - f) := hT.1 _ hsub
  rw [map_sub] at hTsub
  exact sub_nonneg.mp hTsub

private lemma markov_contraction [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {T : Lp ℝ 1 ν →ₗ[ℝ] Lp ℝ 1 μ} (hT : IsMarkovOperator ν μ T) (g : Lp ℝ 1 ν) :
    ‖T g‖ ≤ ‖g‖ := by
  have hle1 : g ≤ absLp g := by
    rw [← Lp.coeFn_le]
    filter_upwards [absLp_coeFn g] with x hx
    rw [hx]
    exact le_abs_self (g x)
  have hle2 : -absLp g ≤ g := by
    rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_neg (absLp g), absLp_coeFn g] with x hneg hx
    simp only [Pi.neg_apply] at hneg
    rw [hneg, hx]
    exact neg_abs_le (g x)
  have hT1 : T g ≤ T (absLp g) := markov_mono hT hle1
  have hT2 : -T (absLp g) ≤ T g := by
    simpa [map_neg] using markov_mono hT hle2
  have hae : ∀ᵐ y ∂μ, ‖T g y‖ ≤ T (absLp g) y := by
    have h1 : T g ≤ᵐ[μ] T (absLp g) := (Lp.coeFn_le _ _).mpr hT1
    have h2 : (-T (absLp g) : Lp ℝ 1 μ) ≤ᵐ[μ] T g := (Lp.coeFn_le _ _).mpr hT2
    filter_upwards [h1, h2, Lp.coeFn_neg (T (absLp g))] with y hy1 hy2 hneg
    simp only [Pi.neg_apply] at hneg
    rw [hneg] at hy2
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hy2, hy1⟩
  calc
    ‖T g‖ = ∫ y, ‖T g y‖ ∂μ := L1.norm_eq_integral_norm (T g)
    _ ≤ ∫ y, T (absLp g) y ∂μ :=
      integral_mono_ae (L1.integrable_coeFn (T g)).norm (L1.integrable_coeFn (T (absLp g))) hae
    _ = ∫ x, absLp g x ∂ν := hT.2.2 (absLp g)
    _ = ∫ x, ‖g x‖ ∂ν := by
      apply integral_congr_ae
      filter_upwards [absLp_coeFn g] with x hx
      rw [hx, Real.norm_eq_abs]
    _ = ‖g‖ := (L1.norm_eq_integral_norm g).symm

private lemma part1 [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (T : Lp ℝ 1 ν →ₗ[ℝ] Lp ℝ 1 μ) (hT : IsMarkovOperator ν μ T) :
    (∀ f : Lp ℝ 1 μ, ∃ g : Lp ℝ 1 ν, T g = f ∧ ‖g‖ = ‖f‖) ↔
      (∀ f : Lp ℝ 1 μ, 0 ≤ f → ∃ g : Lp ℝ 1 ν, 0 ≤ g ∧ T g = f) := by
  constructor
  · intro hlift f hf
    obtain ⟨g, hTg, hnorm⟩ := hlift f
    refine ⟨g, ?_, hTg⟩
    have hnonneg : ∀ᵐ x ∂ν, 0 ≤ |g x| - g x :=
      Filter.Eventually.of_forall fun x => sub_nonneg.mpr (le_abs_self (g x))
    have hint : Integrable (fun x => |g x| - g x) ν :=
      (L1.integrable_coeFn g).abs.sub (L1.integrable_coeFn g)
    have hzero : ∫ x, (|g x| - g x) ∂ν = 0 := by
      rw [integral_sub (L1.integrable_coeFn g).abs (L1.integrable_coeFn g)]
      have habs : ∫ x, |g x| ∂ν = ‖g‖ := by
        rw [L1.norm_eq_integral_norm]
        simp_rw [Real.norm_eq_abs]
      rw [habs, hnorm, ← hT.2.2 g, hTg, norm_eq_integral_of_nonneg hf, sub_self]
    have hae0 : (fun x => |g x| - g x) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero
    apply nonneg_of_nonneg_ae
    filter_upwards [hae0] with x hx
    simp only [Pi.zero_apply] at hx
    have hgx : g x = |g x| := by linarith
    rw [hgx]
    exact abs_nonneg _
  · intro hpos f
    obtain ⟨g₁, hg₁, hTg₁⟩ := hpos (posLp f) (posLp_nonneg f)
    obtain ⟨g₂, hg₂, hTg₂⟩ := hpos (negLp f) (negLp_nonneg f)
    refine ⟨g₁ - g₂, ?_, ?_⟩
    · rw [map_sub, hTg₁, hTg₂, posLp_sub_negLp]
    · apply le_antisymm
      · calc
          ‖g₁ - g₂‖ ≤ ‖g₁‖ + ‖g₂‖ := norm_sub_le g₁ g₂
          _ = (∫ x, g₁ x ∂ν) + (∫ x, g₂ x ∂ν) := by
            rw [norm_eq_integral_of_nonneg hg₁, norm_eq_integral_of_nonneg hg₂]
          _ = (∫ y, T g₁ y ∂μ) + (∫ y, T g₂ y ∂μ) := by
            rw [hT.2.2 g₁, hT.2.2 g₂]
          _ = (∫ y, posLp f y ∂μ) + (∫ y, negLp f y ∂μ) := by
            rw [hTg₁, hTg₂]
          _ = ‖f‖ := integral_posLp_add_negLp f
      · have hle := markov_contraction hT (g₁ - g₂)
        rw [map_sub, hTg₁, hTg₂, posLp_sub_negLp] at hle
        exact hle

end Part1

section Part2

private noncomputable def ν₀ : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure ν₀ := by
  constructor
  simp [ν₀, Real.volume_Icc]

private noncomputable def μ₀ : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true

private instance : IsProbabilityMeasure μ₀ := by
  constructor
  simp only [μ₀, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private lemma ae_μ₀_iff (P : Bool → Prop) : (∀ᵐ y ∂μ₀, P y) ↔ P false ∧ P true := by
  rw [ae_iff]
  simp only [μ₀, Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  simp

private lemma integrable_μ₀ (f : Bool → ℝ) : Integrable f μ₀ :=
  Integrable.of_finite

private lemma integral_μ₀ (f : Bool → ℝ) :
    ∫ y, f y ∂μ₀ = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  have htop : (1 / 2 : ENNReal) ≠ ⊤ := by norm_num
  have hf_f : Integrable f ((1 / 2 : ENNReal) • Measure.dirac false) :=
    Integrable.smul_measure Integrable.of_finite htop
  have hf_t : Integrable f ((1 / 2 : ENNReal) • Measure.dirac true) :=
    Integrable.smul_measure Integrable.of_finite htop
  simp only [μ₀]
  rw [integral_add_measure hf_f hf_t, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [smul_eq_mul]

private noncomputable def mkBool (a b : ℝ) : Lp ℝ 1 μ₀ :=
  (memLp_one_iff_integrable.mpr (integrable_μ₀ (fun y => if y then b else a))).toLp
    (fun y => if y then b else a)

private lemma mkBool_apply (a b : ℝ) :
    mkBool a b false = a ∧ mkBool a b true = b := by
  have h := MemLp.coeFn_toLp
    (memLp_one_iff_integrable.mpr (integrable_μ₀ (fun y => if y then b else a)))
  change (∀ᵐ y ∂μ₀, mkBool a b y = if y then b else a) at h
  rw [ae_μ₀_iff] at h
  simpa using h

private lemma mkBool_false (a b : ℝ) : mkBool a b false = a := (mkBool_apply a b).1
private lemma mkBool_true (a b : ℝ) : mkBool a b true = b := (mkBool_apply a b).2

private lemma lp_μ₀_ext {f g : Lp ℝ 1 μ₀} (hf : f false = g false) (ht : f true = g true) :
    f = g := by
  apply Lp.ext
  change ∀ᵐ y ∂μ₀, f y = g y
  rw [ae_μ₀_iff]
  exact ⟨hf, ht⟩

private lemma mkBool_eq_self (f : Lp ℝ 1 μ₀) : mkBool (f false) (f true) = f :=
  lp_μ₀_ext (mkBool_false _ _) (mkBool_true _ _)

private lemma mkBool_add (a₁ b₁ a₂ b₂ : ℝ) :
    mkBool a₁ b₁ + mkBool a₂ b₂ = mkBool (a₁ + a₂) (b₁ + b₂) := by
  have hadd := Lp.coeFn_add (mkBool a₁ b₁) (mkBool a₂ b₂)
  change ∀ᵐ y ∂μ₀, (mkBool a₁ b₁ + mkBool a₂ b₂) y = mkBool a₁ b₁ y + mkBool a₂ b₂ y at hadd
  rw [ae_μ₀_iff] at hadd
  apply lp_μ₀_ext
  · rw [hadd.1, mkBool_false, mkBool_false, mkBool_false]
  · rw [hadd.2, mkBool_true, mkBool_true, mkBool_true]

private lemma mkBool_smul (c a b : ℝ) :
    c • mkBool a b = mkBool (c * a) (c * b) := by
  have hsmul := Lp.coeFn_smul c (mkBool a b)
  change ∀ᵐ y ∂μ₀, (c • mkBool a b) y = c * mkBool a b y at hsmul
  rw [ae_μ₀_iff] at hsmul
  apply lp_μ₀_ext
  · rw [hsmul.1, mkBool_false, mkBool_false]
  · rw [hsmul.2, mkBool_true, mkBool_true]

private lemma mkBool_norm (a b : ℝ) :
    ‖mkBool a b‖ = (1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b| := by
  rw [L1.norm_eq_integral_norm, integral_μ₀]
  simp only [mkBool_false, mkBool_true, Real.norm_eq_abs]

private lemma mkBool_integral (a b : ℝ) :
    ∫ y, mkBool a b y ∂μ₀ = (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b := by
  rw [integral_μ₀, mkBool_false, mkBool_true]

private lemma mkBool_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mkBool a b := by
  apply nonneg_of_nonneg_ae
  rw [ae_μ₀_iff, mkBool_false, mkBool_true]
  exact ⟨ha, hb⟩

private lemma oneLp_μ₀_eq : oneLp μ₀ = mkBool 1 1 := by
  have h := MemLp.coeFn_toLp (memLp_const (p := 1) (μ := μ₀) (1 : ℝ))
  change ∀ᵐ y ∂μ₀, oneLp μ₀ y = 1 at h
  rw [ae_μ₀_iff] at h
  apply lp_μ₀_ext
  · rw [h.1, mkBool_false]
  · rw [h.2, mkBool_true]

private lemma ae_mem_Icc_ν₀ : ∀ᵐ x ∂ν₀, x ∈ Set.Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private lemma integrable_mul_x (g : Lp ℝ 1 ν₀) : Integrable (fun x => x * g x) ν₀ := by
  refine (L1.integrable_coeFn g).bdd_mul (c := 1) continuous_id.aestronglyMeasurable ?_
  filter_upwards [ae_mem_Icc_ν₀] with x hx
  rw [Real.norm_of_nonneg hx.1]
  exact hx.2

private lemma integrable_mul_one_sub_x (g : Lp ℝ 1 ν₀) :
    Integrable (fun x => (1 - x) * g x) ν₀ := by
  refine (L1.integrable_coeFn g).bdd_mul (c := 1)
    (continuous_const.sub continuous_id).aestronglyMeasurable ?_
  filter_upwards [ae_mem_Icc_ν₀] with x hx
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hx.2)]
  linarith [hx.1]

private noncomputable def T₀ : Lp ℝ 1 ν₀ →ₗ[ℝ] Lp ℝ 1 μ₀ where
  toFun g := mkBool (2 * ∫ x, x * g x ∂ν₀) (2 * ∫ x, (1 - x) * g x ∂ν₀)
  map_add' g₁ g₂ := by
    rw [mkBool_add]
    have h1 : ∫ x, x * (g₁ + g₂) x ∂ν₀ = (∫ x, x * g₁ x ∂ν₀) + (∫ x, x * g₂ x ∂ν₀) := by
      rw [← integral_add (integrable_mul_x g₁) (integrable_mul_x g₂)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
      simp only [Pi.add_apply] at hx
      rw [hx]; ring
    have h2 : ∫ x, (1 - x) * (g₁ + g₂) x ∂ν₀ =
        (∫ x, (1 - x) * g₁ x ∂ν₀) + (∫ x, (1 - x) * g₂ x ∂ν₀) := by
      rw [← integral_add (integrable_mul_one_sub_x g₁) (integrable_mul_one_sub_x g₂)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
      simp only [Pi.add_apply] at hx
      rw [hx]; ring
    rw [h1, h2]
    congr 1 <;> ring
  map_smul' c g := by
    simp only [RingHom.id_apply]
    rw [mkBool_smul]
    have h1 : ∫ x, x * (c • g) x ∂ν₀ = c * ∫ x, x * g x ∂ν₀ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c g] with x hx
      simp only [Pi.smul_apply, smul_eq_mul] at hx
      rw [hx]; ring
    have h2 : ∫ x, (1 - x) * (c • g) x ∂ν₀ = c * ∫ x, (1 - x) * g x ∂ν₀ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c g] with x hx
      simp only [Pi.smul_apply, smul_eq_mul] at hx
      rw [hx]; ring
    rw [h1, h2]
    congr 1 <;> ring

private lemma intervalIntegral_one_sub (a b : ℝ) :
    ∫ x in a..b, (1 - x) = (b - a) - (b ^ 2 - a ^ 2) / 2 := by
  have hid : IntervalIntegrable (fun x : ℝ => x) volume a b :=
    (continuous_id : Continuous fun x : ℝ => x).intervalIntegrable a b
  rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
    intervalIntegral.integral_const, integral_id, smul_eq_mul, mul_one]

private lemma T₀_isMarkov : IsMarkovOperator ν₀ μ₀ T₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    apply mkBool_nonneg
    · apply mul_nonneg (by norm_num)
      apply integral_nonneg_of_ae
      filter_upwards [ae_mem_Icc_ν₀, nonneg_ae_of_nonneg hg] with x hx hgx
      exact mul_nonneg hx.1 hgx
    · apply mul_nonneg (by norm_num)
      apply integral_nonneg_of_ae
      filter_upwards [ae_mem_Icc_ν₀, nonneg_ae_of_nonneg hg] with x hx hgx
      exact mul_nonneg (sub_nonneg.mpr hx.2) hgx
  · rw [oneLp_μ₀_eq]
    have hone : oneLp ν₀ =ᵐ[ν₀] fun _ => (1 : ℝ) :=
      MemLp.coeFn_toLp (memLp_const (μ := ν₀) (1 : ℝ))
    have h1 : ∫ x, x * oneLp ν₀ x ∂ν₀ = 1 / 2 := by
      have hc : ∫ x, x * oneLp ν₀ x ∂ν₀ = ∫ x, x ∂ν₀ := by
        apply integral_congr_ae
        filter_upwards [hone] with x hx
        rw [hx, mul_one]
      rw [hc, ν₀, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      simp [integral_id]
    have h2 : ∫ x, (1 - x) * oneLp ν₀ x ∂ν₀ = 1 / 2 := by
      have hc : ∫ x, (1 - x) * oneLp ν₀ x ∂ν₀ = ∫ x, (1 - x) ∂ν₀ := by
        apply integral_congr_ae
        filter_upwards [hone] with x hx
        rw [hx, mul_one]
      rw [hc, ν₀, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral_one_sub]
      norm_num
    change mkBool (2 * ∫ x, x * oneLp ν₀ x ∂ν₀) (2 * ∫ x, (1 - x) * oneLp ν₀ x ∂ν₀) = mkBool 1 1
    rw [h1, h2]
    norm_num
  · intro g
    change ∫ y, mkBool (2 * ∫ x, x * g x ∂ν₀) (2 * ∫ x, (1 - x) * g x ∂ν₀) y ∂μ₀ = ∫ x, g x ∂ν₀
    rw [mkBool_integral]
    have hsum : (1 / 2 : ℝ) * (2 * ∫ x, x * g x ∂ν₀) +
        (1 / 2 : ℝ) * (2 * ∫ x, (1 - x) * g x ∂ν₀) =
        (∫ x, x * g x ∂ν₀) + (∫ x, (1 - x) * g x ∂ν₀) := by ring
    rw [hsum, ← integral_add (integrable_mul_x g) (integrable_mul_one_sub_x g)]
    congr 1
    ext x
    ring

private lemma indicator_integrable_ν₀ {a b : ℝ} (c : ℝ) :
    Integrable ((Set.Icc a b).indicator (fun _ : ℝ => c)) ν₀ :=
  (integrable_const c).indicator measurableSet_Icc

private noncomputable def bumpLp (a b c : ℝ) : Lp ℝ 1 ν₀ :=
  (memLp_one_iff_integrable.mpr (indicator_integrable_ν₀ c)).toLp
    ((Set.Icc a b).indicator (fun _ : ℝ => c))

private lemma bumpLp_coeFn (a b c : ℝ) :
    bumpLp a b c =ᵐ[ν₀] (Set.Icc a b).indicator (fun _ : ℝ => c) :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (indicator_integrable_ν₀ c))

private lemma integral_mul_bumpLp {a b c : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (φ : ℝ → ℝ) :
    ∫ x, φ x * bumpLp a b c x ∂ν₀ = c * ∫ x in a..b, φ x := by
  have h1 : ∫ x, φ x * bumpLp a b c x ∂ν₀ =
      ∫ x, (Set.Icc a b).indicator (fun x => c * φ x) x ∂ν₀ := by
    apply integral_congr_ae
    filter_upwards [bumpLp_coeFn a b c] with x hx
    rw [hx]
    by_cases hmem : x ∈ Set.Icc a b
    · simp [hmem, mul_comm]
    · simp [hmem]
  rw [h1, integral_indicator measurableSet_Icc, ν₀, Measure.restrict_restrict measurableSet_Icc]
  have hinter : Set.Icc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc a b :=
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha0 hb1)
  rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]

private lemma norm_bumpLp {a b c : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c) :
    ‖bumpLp a b c‖ = c * (b - a) := by
  rw [L1.norm_eq_integral_norm]
  have h1 : ∫ x, ‖bumpLp a b c x‖ ∂ν₀ =
      ∫ x, (Set.Icc a b).indicator (fun _ : ℝ => c) x ∂ν₀ := by
    apply integral_congr_ae
    filter_upwards [bumpLp_coeFn a b c] with x hx
    rw [hx]
    by_cases hmem : x ∈ Set.Icc a b
    · simp [hmem, Real.norm_of_nonneg hc]
    · simp [hmem]
  rw [h1, integral_indicator measurableSet_Icc, ν₀, Measure.restrict_restrict measurableSet_Icc]
  have hinter : Set.Icc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc a b :=
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha0 hb1)
  rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma T₀_image_ball :
    T₀ '' Metric.ball (0 : Lp ℝ 1 ν₀) 1 = Metric.ball (0 : Lp ℝ 1 μ₀) 1 := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    simp only [Metric.mem_ball, dist_zero_right] at hg ⊢
    exact (markov_contraction T₀_isMarkov g).trans_lt hg
  · intro hf
    simp only [Metric.mem_ball, dist_zero_right] at hf
    set a : ℝ := f false
    set b : ℝ := f true
    have hfnorm : ‖f‖ = (1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b| := by
      rw [← mkBool_eq_self f, mkBool_norm]
    set r : ℝ := (|a| + |b|) / 2
    have hr_eq : r = ‖f‖ := by
      rw [hfnorm]; ring
    have hr_lt : r < 1 := hr_eq ▸ hf
    have hr_nonneg : 0 ≤ r := by positivity
    set δ : ℝ := min (1 / 4 : ℝ) ((1 - r) / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_le_half : δ ≤ (1 - r) / 2 := min_le_right _ _
    have h1mδ_pos : 0 < 1 - δ := by linarith
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
    have h1mδ_ne : 1 - δ ≠ 0 := ne_of_gt h1mδ_pos
    set e₀ : Lp ℝ 1 ν₀ := bumpLp (1 - δ) 1 (1 / δ)
    set e₁ : Lp ℝ 1 ν₀ := bumpLp 0 δ (1 / δ)
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [norm_bumpLp (by linarith) (by linarith) le_rfl (by positivity)]
      field_simp
      ring
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [norm_bumpLp le_rfl (le_of_lt hδ_pos) (by linarith) (by positivity)]
      field_simp
      ring
    have he₀_x : ∫ x, x * e₀ x ∂ν₀ = 1 - δ / 2 := by
      rw [integral_mul_bumpLp (by linarith) (by linarith) le_rfl (fun x => x), integral_id]
      field_simp
      ring
    have he₀_1mx : ∫ x, (1 - x) * e₀ x ∂ν₀ = δ / 2 := by
      rw [integral_mul_bumpLp (by linarith) (by linarith) le_rfl (fun x => 1 - x),
        intervalIntegral_one_sub]
      field_simp
      ring
    have he₁_x : ∫ x, x * e₁ x ∂ν₀ = δ / 2 := by
      rw [integral_mul_bumpLp le_rfl (le_of_lt hδ_pos) (by linarith) (fun x => x), integral_id]
      field_simp
      ring
    have he₁_1mx : ∫ x, (1 - x) * e₁ x ∂ν₀ = 1 - δ / 2 := by
      rw [integral_mul_bumpLp le_rfl (le_of_lt hδ_pos) (by linarith) (fun x => 1 - x),
        intervalIntegral_one_sub]
      field_simp
      ring
    set c₀ : ℝ := ((1 - δ / 2) * a - (δ / 2) * b) / (2 * (1 - δ))
    set c₁ : ℝ := ((1 - δ / 2) * b - (δ / 2) * a) / (2 * (1 - δ))
    refine ⟨c₀ • e₀ + c₁ • e₁, ?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right]
      have htri : ‖c₀ • e₀ + c₁ • e₁‖ ≤ |c₀| + |c₁| := by
        calc
          ‖c₀ • e₀ + c₁ • e₁‖ ≤ ‖c₀ • e₀‖ + ‖c₁ • e₁‖ := norm_add_le _ _
          _ = ‖c₀‖ * ‖e₀‖ + ‖c₁‖ * ‖e₁‖ := by rw [norm_smul, norm_smul]
          _ = |c₀| + |c₁| := by rw [he₀_norm, he₁_norm, Real.norm_eq_abs, Real.norm_eq_abs]; ring
      have hc₀_le : |c₀| ≤ ((1 - δ / 2) * |a| + (δ / 2) * |b|) / (2 * (1 - δ)) := by
        rw [show c₀ = ((1 - δ / 2) * a - (δ / 2) * b) / (2 * (1 - δ)) from rfl,
          abs_div, abs_of_pos (by linarith : 0 < 2 * (1 - δ))]
        apply div_le_div_of_nonneg_right _ (by linarith)
        calc
          |(1 - δ / 2) * a - (δ / 2) * b| ≤ |(1 - δ / 2) * a| + |(δ / 2) * b| := abs_sub _ _
          _ = (1 - δ / 2) * |a| + (δ / 2) * |b| := by
            rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - δ / 2),
              abs_of_pos (by linarith : 0 < δ / 2)]
      have hc₁_le : |c₁| ≤ ((1 - δ / 2) * |b| + (δ / 2) * |a|) / (2 * (1 - δ)) := by
        rw [show c₁ = ((1 - δ / 2) * b - (δ / 2) * a) / (2 * (1 - δ)) from rfl,
          abs_div, abs_of_pos (by linarith : 0 < 2 * (1 - δ))]
        apply div_le_div_of_nonneg_right _ (by linarith)
        calc
          |(1 - δ / 2) * b - (δ / 2) * a| ≤ |(1 - δ / 2) * b| + |(δ / 2) * a| := abs_sub _ _
          _ = (1 - δ / 2) * |b| + (δ / 2) * |a| := by
            rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - δ / 2),
              abs_of_pos (by linarith : 0 < δ / 2)]
      have hsum_le : |c₀| + |c₁| ≤ r / (1 - δ) := by
        have hcomb : ((1 - δ / 2) * |a| + (δ / 2) * |b|) / (2 * (1 - δ)) +
            ((1 - δ / 2) * |b| + (δ / 2) * |a|) / (2 * (1 - δ)) = r / (1 - δ) := by
          dsimp only [r]
          field_simp
          ring
        linarith
      have hr_div_lt : r / (1 - δ) < 1 := by
        rw [div_lt_one h1mδ_pos]
        linarith
      linarith
    · rw [map_add, map_smul, map_smul]
      have hTe₀ : T₀ e₀ = mkBool (2 * (1 - δ / 2)) (2 * (δ / 2)) := by
        change mkBool (2 * ∫ x, x * e₀ x ∂ν₀) (2 * ∫ x, (1 - x) * e₀ x ∂ν₀) = _
        rw [he₀_x, he₀_1mx]
      have hTe₁ : T₀ e₁ = mkBool (2 * (δ / 2)) (2 * (1 - δ / 2)) := by
        change mkBool (2 * ∫ x, x * e₁ x ∂ν₀) (2 * ∫ x, (1 - x) * e₁ x ∂ν₀) = _
        rw [he₁_x, he₁_1mx]
      rw [hTe₀, hTe₁, mkBool_smul, mkBool_smul, mkBool_add, ← mkBool_eq_self f]
      have ha_eq : c₀ * (2 * (1 - δ / 2)) + c₁ * (2 * (δ / 2)) = a := by
        dsimp only [c₀, c₁]
        field_simp
        ring
      have hb_eq : c₀ * (2 * (δ / 2)) + c₁ * (2 * (1 - δ / 2)) = b := by
        dsimp only [c₀, c₁]
        field_simp
        ring
      rw [ha_eq, hb_eq]

private lemma T₀_not_norm_preserving :
    ¬ (∀ f : Lp ℝ 1 μ₀, ∃ g : Lp ℝ 1 ν₀, T₀ g = f ∧ ‖g‖ = ‖f‖) := by
  intro hlift
  have hpos_lift := (part1 T₀ T₀_isMarkov).mp hlift
  obtain ⟨g, hg_nonneg, hTg⟩ := hpos_lift (mkBool 2 0) (mkBool_nonneg (by norm_num) le_rfl)
  have htrue : (T₀ g) true = (mkBool 2 0) true := congrArg (fun u : Lp ℝ 1 μ₀ => u true) hTg
  have hfalse : (T₀ g) false = (mkBool 2 0) false := congrArg (fun u : Lp ℝ 1 μ₀ => u false) hTg
  change (mkBool (2 * ∫ x, x * g x ∂ν₀) (2 * ∫ x, (1 - x) * g x ∂ν₀)) true = _ at htrue
  change (mkBool (2 * ∫ x, x * g x ∂ν₀) (2 * ∫ x, (1 - x) * g x ∂ν₀)) false = _ at hfalse
  rw [mkBool_true, mkBool_true] at htrue
  rw [mkBool_false, mkBool_false] at hfalse
  have hint0 : ∫ x, (1 - x) * g x ∂ν₀ = 0 := by linarith
  have hnonneg : ∀ᵐ x ∂ν₀, 0 ≤ (1 - x) * g x := by
    filter_upwards [ae_mem_Icc_ν₀, nonneg_ae_of_nonneg hg_nonneg] with x hx hgx
    exact mul_nonneg (sub_nonneg.mpr hx.2) hgx
  have hae0 : (fun x => (1 - x) * g x) =ᵐ[ν₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg (integrable_mul_one_sub_x g)).mp hint0
  have hae_ne1 : ∀ᵐ x ∂ν₀, x ≠ (1 : ℝ) := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ x ≠ (1 : ℝ)} ⊆ {(1 : ℝ)} := by
      intro x hx
      simpa using hx
    refine measure_mono_null hsub ?_
    rw [ν₀, Measure.restrict_apply (measurableSet_singleton (1 : ℝ))]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have hg0 : ∀ᵐ x ∂ν₀, g x = 0 := by
    filter_upwards [hae0, hae_ne1] with x hx hne
    simp only [Pi.zero_apply] at hx
    rcases mul_eq_zero.mp hx with h1x | hgx
    · exfalso; exact hne (by linarith)
    · exact hgx
  have hint_x0 : ∫ x, x * g x ∂ν₀ = 0 := by
    have : ∫ x, x * g x ∂ν₀ = ∫ _x, (0 : ℝ) ∂ν₀ := by
      apply integral_congr_ae
      filter_upwards [hg0] with x hx
      rw [hx, mul_zero]
    rw [this, integral_zero]
  linarith

end Part2

end OMA.P_mo_492126

theorem OMA.solution : type_of% @OMA.S_mo_492126.main := by
  refine ⟨?_, ?_⟩
  · intro X Y _ _ ν μ _ _ T hT
    exact OMA.P_mo_492126.part1 T hT
  · exact ⟨ℝ, Bool, inferInstance, inferInstance, OMA.P_mo_492126.ν₀, OMA.P_mo_492126.μ₀,
      inferInstance, inferInstance, OMA.P_mo_492126.T₀, OMA.P_mo_492126.T₀_isMarkov,
      OMA.P_mo_492126.T₀_image_ball, OMA.P_mo_492126.T₀_not_norm_preserving⟩
