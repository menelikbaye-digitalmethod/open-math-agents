-- Credit: @zhibuzhibu
import OMAStatements.S_mo_447679

open MeasureTheory Set

namespace OMA.Work

open OMA.S_mo_447679

section Simplex

variable {F : Type} [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
  [T2Space F] [LocallyConvexSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

private theorem dirac_barycenter (x : F) : HasBarycenter (Measure.dirac x) x := by
  intro φ
  exact ⟨integrable_dirac (by simp), integral_dirac _ _⟩

private theorem mix_representation {D : Set F} {a b : F} {μ ν : Measure F}
    (hμ : IsProbabilityMeasure μ ∧ HasBarycenter μ a ∧ IsSupportedOnExtreme μ D)
    (hν : IsProbabilityMeasure ν ∧ HasBarycenter ν b ∧ IsSupportedOnExtreme ν D)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    IsProbabilityMeasure (ENNReal.ofReal s • μ + ENNReal.ofReal t • ν) ∧
      HasBarycenter (ENNReal.ofReal s • μ + ENNReal.ofReal t • ν) (s • a + t • b) ∧
      IsSupportedOnExtreme (ENNReal.ofReal s • μ + ENNReal.ofReal t • ν) D := by
  let _ := hμ.1
  let _ := hν.1
  have hsum : ENNReal.ofReal s + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add hs ht, hst, ENNReal.ofReal_one]
  refine ⟨⟨by simpa using hsum⟩, ?_, ?_⟩
  · intro φ
    have hiμ := (hμ.2.1 φ).1.smul_measure (c := ENNReal.ofReal s) (by simp)
    have hiν := (hν.2.1 φ).1.smul_measure (c := ENNReal.ofReal t) (by simp)
    refine ⟨hiμ.add_measure hiν, ?_⟩
    rw [integral_add_measure hiμ hiν]
    simp only [integral_smul_measure, ENNReal.toReal_ofReal hs,
      ENNReal.toReal_ofReal ht, (hμ.2.1 φ).2, (hν.2.1 φ).2,
      map_add, map_smul]
  · intro C hC hDC
    simpa only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      hμ.2.2 C hC hDC, hν.2.2 C hC hDC, mul_one] using hsum

private theorem simplex_extreme_closed {D : Set F} (hD : IsChoquetSimplex D) :
    IsClosed (D.extremePoints ℝ) := by
  apply isClosed_of_closure_subset
  intro y hy
  have hyD : y ∈ D := closure_minimal extremePoints_subset hD.1.isClosed hy
  have hd : IsProbabilityMeasure (Measure.dirac y) ∧
      HasBarycenter (Measure.dirac y) y ∧ IsSupportedOnExtreme (Measure.dirac y) D := by
    refine ⟨inferInstance, dirac_barycenter y, ?_⟩
    intro C hC hDC
    exact Measure.dirac_apply_of_mem (closure_minimal hDC hC hy)
  refine ⟨hyD, ?_⟩
  intro a ha b hb hab
  obtain ⟨s, t, hs, ht, hst, he⟩ := hab
  obtain ⟨μ, hμ, _⟩ := hD.2.2 a ha
  obtain ⟨ν, hν, _⟩ := hD.2.2 b hb
  obtain ⟨ρ, _, hρ⟩ := hD.2.2 y hyD
  have hm := mix_representation hμ hν hs.le ht.le hst
  rw [he] at hm
  have heq : ENNReal.ofReal s • μ + ENNReal.ofReal t • ν = Measure.dirac y :=
    (hρ _ hm).trans (hρ _ hd).symm
  have hae : ∀ᵐ z ∂(ENNReal.ofReal s • μ + ENNReal.ofReal t • ν), z = y := by
    rw [heq]
    exact ae_eq_dirac (fun z => z)
  have haeμ : ∀ᵐ z ∂μ, z = y :=
    (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr hs)).mp
      (ae_add_measure_iff.mp hae).1
  let _ := hμ.1
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro φ
  calc
    φ a = ∫ z, φ z ∂μ := (hμ.2.1 φ).2.symm
    _ = ∫ _, φ y ∂μ := integral_congr_ae (haeμ.mono fun z hz => congrArg φ hz)
    _ = φ y := by simp

end Simplex

abbrev V := ℝ × ℝ × ℝ

def base : Set V := Icc (-1, 0, 0) (1, 1, 0) ∩ {p | p.1 ^ 2 ≤ p.2.1}

def vertical : Set V := Icc (0, 0, -1) (0, 0, 1)

def body : Set V := convexJoin ℝ base vertical

def curve (t : ℝ) : V := (t, t ^ 2, 0)

private theorem base_compact : IsCompact base := by
  exact isCompact_Icc.inter_right (isClosed_le (by fun_prop) (by fun_prop))

private theorem base_convex : Convex ℝ base := by
  apply (convex_Icc _ _).inter
  intro x hx y hy a b ha hb hab
  have hb' : b = 1 - a := by linarith
  change (a * x.1 + b * y.1) ^ 2 ≤ a * x.2.1 + b * y.2.1
  have h1 := mul_nonneg ha (sub_nonneg.mpr hx)
  have h2 := mul_nonneg hb (sub_nonneg.mpr hy)
  have h3 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.1 - y.1))
  rw [hb'] at h2 h3 ⊢
  nlinarith [sq_nonneg (a * x.1 + b * y.1)]

private theorem body_convex : Convex ℝ body := base_convex.convexJoin (convex_Icc _ _)

private theorem body_compact : IsCompact body := by
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (base_compact.prod (isCompact_Icc (a := ((0, 0, -1) : V)) (b := (0, 0, 1))))
  have he : body = (fun q : ℝ × V × V => (1 - q.1) • q.2.1 + q.1 • q.2.2) ''
      (Icc (0 : ℝ) 1 ×ˢ (base ×ˢ vertical)) := by
    ext p
    simp only [body, mem_convexJoin, segment_eq_image, mem_image, mem_prod]
    constructor
    · rintro ⟨x, hx, y, hy, t, ht, rfl⟩
      exact ⟨(t, x, y), ⟨ht, hx, hy⟩, rfl⟩
    · rintro ⟨⟨t, x, y⟩, ⟨ht, hx, hy⟩, rfl⟩
      exact ⟨x, hx, y, hy, t, ht, rfl⟩
  rw [he]
  exact hc.image (by fun_prop)

private theorem curve_base {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : curve t ∈ base := by
  simp only [base, curve, mem_inter_iff, mem_Icc, Prod.le_def, mem_ofPred_eq]
  constructor
  · constructor
    · exact ⟨by linarith [ht.1], sq_nonneg t, le_rfl⟩
    · exact ⟨ht.2, by nlinarith [ht.1, ht.2], le_rfl⟩
  · exact le_rfl

private theorem vertical_zero : (0 : V) ∈ vertical := by
  norm_num [vertical, Prod.le_def]

private theorem curve_body {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : curve t ∈ body :=
  subset_convexJoin_left ⟨0, vertical_zero⟩ (curve_base ht)

def score (t : ℝ) (p : V) : ℝ := 2 * t * p.1 - p.2.1

private theorem score_combo (t a b : ℝ) (x y : V) :
    score t (a • x + b • y) = a * score t x + b * score t y := by
  change 2 * t * (a * x.1 + b * y.1) - (a * x.2.1 + b * y.2.1) =
    a * (2 * t * x.1 - x.2.1) + b * (2 * t * y.1 - y.2.1)
  ring

private theorem base_score (t : ℝ) {p : V} (hp : p ∈ base) : score t p ≤ t ^ 2 := by
  have h : p.1 ^ 2 ≤ p.2.1 := hp.2
  dsimp only [score]
  nlinarith [sq_nonneg (p.1 - t)]

private theorem base_score_eq (t : ℝ) {p : V} (hp : p ∈ base)
    (he : score t p = t ^ 2) : p = curve t := by
  have h1 : p.1 = t := by
    have h : p.1 ^ 2 ≤ p.2.1 := hp.2
    dsimp only [score] at he
    nlinarith [sq_nonneg (p.1 - t)]
  have h2 : p.2.1 = t ^ 2 := by
    dsimp only [score] at he
    rw [h1] at he
    nlinarith
  have h3 : p.2.2 = 0 := le_antisymm hp.1.2.2.2 hp.1.1.2.2
  exact Prod.ext h1 (Prod.ext h2 h3)

private theorem vertical_score (t : ℝ) {p : V} (hp : p ∈ vertical) : score t p = 0 := by
  have h1 : p.1 = 0 := le_antisymm hp.2.1 hp.1.1
  have h2 : p.2.1 = 0 := le_antisymm hp.2.2.1 hp.1.2.1
  simp [score, h1, h2]

private theorem body_score (t : ℝ) {p : V} (hp : p ∈ body) : score t p ≤ t ^ 2 := by
  obtain ⟨x, hx, y, hy, a, b, ha, hb, hab, rfl⟩ := mem_convexJoin.mp hp
  rw [score_combo, vertical_score t hy, mul_zero, add_zero]
  have h := mul_le_mul_of_nonneg_left (base_score t hx) ha
  have hb' := mul_nonneg hb (sq_nonneg t)
  nlinarith

private theorem body_score_eq {t : ℝ} (ht : 0 < t) {p : V} (hp : p ∈ body)
    (he : score t p = t ^ 2) : p = curve t := by
  obtain ⟨x, hx, y, hy, a, b, ha, hb, hab, rfl⟩ := mem_convexJoin.mp hp
  rw [score_combo, vertical_score t hy, mul_zero, add_zero] at he
  have h := mul_le_mul_of_nonneg_left (base_score t hx) ha
  have hb0 : b = 0 := by
    have hsq : 0 < t ^ 2 := sq_pos_of_pos ht
    have : b * t ^ 2 ≤ 0 := by nlinarith
    nlinarith
  have ha1 : a = 1 := by linarith
  simp only [ha1, hb0, one_smul, zero_smul, add_zero]
  apply base_score_eq t hx
  simpa [ha1] using he

private theorem curve_extreme {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    curve t ∈ body.extremePoints ℝ := by
  refine ⟨curve_body ⟨ht.1.le, ht.2⟩, ?_⟩
  intro x hx y hy hxy
  obtain ⟨a, b, ha, hb, hab, he⟩ := hxy
  have hs := congrArg (score t) he
  rw [score_combo] at hs
  have hc : score t (curve t) = t ^ 2 := by dsimp [score, curve]; ring
  rw [hc] at hs
  apply body_score_eq ht.1 hx
  have h1 := body_score t hx
  have h2 := mul_le_mul_of_nonneg_left (body_score t hy) hb.le
  have : a * (t ^ 2 - score t x) ≤ 0 := by nlinarith
  nlinarith

private theorem zero_not_extreme : curve 0 ∉ body.extremePoints ℝ := by
  intro h
  have hu : ((0, 0, 1) : V) ∈ body := by
    apply subset_convexJoin_right ⟨curve 0, curve_base (by norm_num)⟩
    norm_num [vertical, Prod.le_def]
  have hv : ((0, 0, -1) : V) ∈ body := by
    apply subset_convexJoin_right ⟨curve 0, curve_base (by norm_num)⟩
    norm_num [vertical, Prod.le_def]
  have hs : curve 0 ∈ openSegment ℝ ((0, 0, 1) : V) ((0, 0, -1) : V) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num [curve, Prod.smul_mk, Prod.mk_add_mk]
  have hh := h.2 hu hv hs
  have := congrArg (fun p : V => p.2.2) hh
  norm_num [curve] at this

private theorem body_extreme_not_closed : ¬ IsClosed (body.extremePoints ℝ) := by
  intro hc
  apply zero_not_extreme
  apply hc.closure_subset
  apply map_mem_closure (show Continuous curve by unfold curve; fun_prop)
    (s := Ioc (0 : ℝ) 1)
  · rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  · intro t ht
    exact curve_extreme ht

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447679.main) := by
  intro h
  rcases h OMA.Work.V OMA.Work.body OMA.Work.body_compact OMA.Work.body_convex with
    ⟨F, i1, i2, i3, i4, i5, i6, i7, i8, i9, D, hD, f, hf, ⟨e, he⟩⟩
  let _ := i1
  let _ := i2
  let _ := i3
  let _ := i4
  let _ := i5
  let _ := i6
  let _ := i7
  let _ := i8
  let _ := i9
  have hc : IsCompact (D.extremePoints ℝ) :=
    hD.1.of_isClosed_subset (OMA.Work.simplex_extreme_closed hD) extremePoints_subset
  let _ : CompactSpace (D.extremePoints ℝ) := isCompact_iff_compactSpace.mp hc
  let _ : CompactSpace (OMA.Work.body.extremePoints ℝ) :=
    e.surjective.compactSpace e.continuous
  exact OMA.Work.body_extreme_not_closed (isCompact_iff_compactSpace.mpr inferInstance).isClosed
