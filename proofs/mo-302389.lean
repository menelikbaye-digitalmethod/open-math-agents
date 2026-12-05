import OMAStatements.S_mo_302389

namespace OMA.W302389
open OMA.S_mo_302389 MeasureTheory

lemma mem_body_iff (R r : ℝ) (_hr : 0 < r) (_hrR : r < R) (p : ℝ × ℂ) :
    p ∈ body R r ↔ ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 + p.1 ^ 2 ≤ r ^ 2 ∧ |p.2.re - R| ≤ s ∧ ‖p.2‖ ≤ R + s := by
  constructor
  · rintro ⟨h1, h2⟩
    simp only [torus, Set.mem_ofPred_eq] at h1 h2
    have hz : 0 ≤ r ^ 2 - p.1 ^ 2 := by nlinarith [sq_nonneg (p.2.re - R)]
    have hs2 : Real.sqrt (r ^ 2 - p.1 ^ 2) ^ 2 = r ^ 2 - p.1 ^ 2 := Real.sq_sqrt hz
    have hs0 : 0 ≤ Real.sqrt (r ^ 2 - p.1 ^ 2) := Real.sqrt_nonneg _
    refine ⟨Real.sqrt (r ^ 2 - p.1 ^ 2), hs0, by linarith, ?_, ?_⟩
    · rw [abs_le]; constructor <;> nlinarith
    · nlinarith
  · rintro ⟨s, hs0, h1, h2, h3⟩
    rw [abs_le] at h2
    have h4 : p.2.re ≤ ‖p.2‖ := Complex.re_le_norm _
    constructor
    · simp only [torus, Set.mem_ofPred_eq]
      nlinarith
    · simp only [Set.mem_ofPred_eq]
      nlinarith

lemma body_convex (R r : ℝ) (hr : 0 < r) (hrR : r < R) : Convex ℝ (body R r) := by
  intro p hp q hq a b ha hb hab
  rw [mem_body_iff R r hr hrR] at hp hq ⊢
  obtain ⟨s1, h10, h11, h12, h13⟩ := hp
  obtain ⟨s2, h20, h21, h22, h23⟩ := hq
  have hb' : b = 1 - a := by linarith
  refine ⟨a * s1 + b * s2, by positivity, ?_, ?_, ?_⟩
  · have e1 := mul_nonneg (mul_nonneg ha ha) (sub_nonneg.2 h11)
    have e2 := mul_nonneg (mul_nonneg hb hb) (sub_nonneg.2 h21)
    have e3 : 0 ≤ a * b * (2 * r ^ 2 - 2 * s1 * s2 - 2 * p.1 * q.1) :=
      mul_nonneg (mul_nonneg ha hb) (by nlinarith [sq_nonneg (s1 - s2), sq_nonneg (p.1 - q.1)])
    have : r ^ 2 - ((a * s1 + b * s2) ^ 2 + (a * p.1 + b * q.1) ^ 2) =
        a * a * (r ^ 2 - (s1 ^ 2 + p.1 ^ 2)) + b * b * (r ^ 2 - (s2 ^ 2 + q.1 ^ 2)) +
          a * b * (2 * r ^ 2 - 2 * s1 * s2 - 2 * p.1 * q.1) := by
      subst hb'; ring
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linarith
  · rw [abs_le] at h12 h22 ⊢
    have f1 := mul_le_mul_of_nonneg_left h12.1 ha
    have f2 := mul_le_mul_of_nonneg_left h12.2 ha
    have f3 := mul_le_mul_of_nonneg_left h22.1 hb
    have f4 := mul_le_mul_of_nonneg_left h22.2 hb
    simp only [Prod.snd_add, Prod.smul_snd, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    subst hb'
    constructor <;> nlinarith
  · have g1 : ‖(a • p + b • q).2‖ ≤ a * ‖p.2‖ + b * ‖q.2‖ := by
      simp only [Prod.snd_add, Prod.smul_snd]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have f1 := mul_le_mul_of_nonneg_left h13 ha
    have f2 := mul_le_mul_of_nonneg_left h23 hb
    subst hb'
    nlinarith

lemma body_closed (R r : ℝ) : IsClosed (body R r) := by
  apply IsClosed.inter
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)

lemma body_compact (R r : ℝ) (hr : 0 < r) (hrR : r < R) : IsCompact (body R r) := by
  apply Metric.isCompact_of_isClosed_isBounded (body_closed R r)
  apply (Metric.isBounded_closedBall (x := (0 : ℝ × ℂ)) (r := R + r)).subset
  rintro p ⟨h1, -⟩
  simp only [torus, Set.mem_ofPred_eq] at h1
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  apply max_le
  · rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg (‖p.2‖ - R)]
  · nlinarith [sq_nonneg p.1]

lemma body_interior (R r : ℝ) (hr : 0 < r) (hrR : r < R) : (interior (body R r)).Nonempty := by
  refine ⟨((0 : ℝ), (R : ℂ)), ?_⟩
  have hsub : Metric.ball ((0 : ℝ), (R : ℂ)) (r / 2) ⊆ body R r := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    obtain ⟨hp1, hp2⟩ := hp
    simp only [Real.dist_eq, sub_zero] at hp1
    rw [dist_eq_norm] at hp2
    have h3 : |p.2.re - R| ≤ ‖p.2 - (R : ℂ)‖ := by
      have := Complex.abs_re_le_norm (p.2 - (R : ℂ))
      simpa using this
    have h4 : |‖p.2‖ - R| ≤ ‖p.2 - (R : ℂ)‖ := by
      have := abs_norm_sub_norm_le p.2 (R : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
      exact this
    have h5 : p.1 ^ 2 < (r / 2) ^ 2 := by
      rw [abs_lt] at hp1; nlinarith
    have h6 : ∀ t : ℝ, |t| ≤ ‖p.2 - (R : ℂ)‖ → t ^ 2 < (r / 2) ^ 2 := by
      intro t ht
      have := abs_le.1 (ht.trans hp2.le)
      have h7 := abs_lt.1 (lt_of_le_of_lt ht hp2)
      nlinarith
    have h8 := h6 _ h3
    have h9 := h6 _ h4
    constructor
    · simp only [torus, Set.mem_ofPred_eq]; nlinarith
    · simp only [Set.mem_ofPred_eq]; nlinarith
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (by linarith))

lemma planar (S : Set ℂ) (hS : Convex ℝ S) (ρ : ℝ) (hρ : 0 < ρ) (h : ∀ w ∈ S, ρ ≤ ‖w‖) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ w ∈ S, ρ ≤ (a * w).re := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨w0, hw0⟩
  · exact ⟨1, by simp, by simp⟩
  have hdisj : Disjoint (Metric.ball (0 : ℂ) ρ) S := by
    rw [Set.disjoint_left]
    intro w hw hwS
    rw [mem_ball_zero_iff] at hw
    linarith [h w hwS]
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_open (convex_ball (0 : ℂ) ρ) Metric.isOpen_ball
    hS hdisj
  have hf : ∀ w : ℂ, f w = f 1 * w.re + f Complex.I * w.im := by
    intro w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
    simp [mul_comm]
  set c := f 1
  set d := f Complex.I
  have hu : 0 < u := by
    have := hf1 0 (Metric.mem_ball_self hρ)
    simpa using this
  have hcd : 0 < c ^ 2 + d ^ 2 := by
    by_contra hneg
    have h0 : c ^ 2 + d ^ 2 = 0 := le_antisymm (not_lt.1 hneg) (by positivity)
    have hc : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have := hf2 w0 hw0
    rw [hf, hc, hd] at this
    linarith
  set n := Real.sqrt (c ^ 2 + d ^ 2)
  have hn2 : n ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt hcd.le
  have hn : 0 < n := Real.sqrt_pos.2 hcd
  have key : n * ρ ≤ u := by
    by_contra hneg
    push Not at hneg
    have hv : ‖(⟨u * c / n ^ 2, u * d / n ^ 2⟩ : ℂ)‖ < ρ := by
      have e : ‖(⟨u * c / n ^ 2, u * d / n ^ 2⟩ : ℂ)‖ ^ 2 = (u / n) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only
        field_simp
        rw [hn2]
      have hun : u / n < ρ := by rw [div_lt_iff₀ hn]; linarith
      have hun0 : 0 < u / n := div_pos hu hn
      nlinarith [norm_nonneg (⟨u * c / n ^ 2, u * d / n ^ 2⟩ : ℂ)]
    have := hf1 _ (mem_ball_zero_iff.2 hv)
    rw [hf] at this
    simp only at this
    have e2 : c * (u * c / n ^ 2) + d * (u * d / n ^ 2) = u := by
      rw [hn2]; field_simp
    linarith
  refine ⟨⟨c / n, -d / n⟩, ?_, ?_⟩
  · have e : ‖(⟨c / n, -d / n⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only
      field_simp
      rw [hn2]
    rw [← Real.sqrt_sq (norm_nonneg _), e, Real.sqrt_one]
  · intro w hw
    have h1 := hf2 w hw
    rw [hf] at h1
    simp only [Complex.mul_re]
    have : c / n * w.re - -d / n * w.im = (c * w.re + d * w.im) / n := by ring
    rw [this, le_div_iff₀ hn]
    nlinarith

lemma slice_le (R r : ℝ) (hr : 0 < r) (hrR : r < R) (B : Set (ℝ × ℂ)) (hconv : Convex ℝ B)
    (hsub : B ⊆ torus R r) (z : ℝ) :
    volume (Prod.mk z ⁻¹' B) ≤ volume (Prod.mk z ⁻¹' body R r) := by
  rcases (Prod.mk z ⁻¹' B).eq_empty_or_nonempty with he | ⟨w0, hw0⟩
  · rw [he]; simp
  have hT : ∀ w ∈ Prod.mk z ⁻¹' B, (‖w‖ - R) ^ 2 + z ^ 2 ≤ r ^ 2 := fun w hw => hsub hw
  have hz : 0 ≤ r ^ 2 - z ^ 2 := by nlinarith [hT w0 hw0, sq_nonneg (‖w0‖ - R)]
  set s := Real.sqrt (r ^ 2 - z ^ 2)
  have hs2 : s ^ 2 = r ^ 2 - z ^ 2 := Real.sq_sqrt hz
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsR : s < R := by nlinarith [sq_nonneg z]
  have hS : Convex ℝ (Prod.mk z ⁻¹' B) := by
    intro w1 h1 w2 h2 a b ha hb hab
    have := hconv h1 h2 ha hb hab
    have e : a • (z, w1) + b • (z, w2) = (z, a • w1 + b • w2) := by
      ext <;> simp [← add_mul, hab]
    rw [e] at this
    exact this
  obtain ⟨a, ha1, ha2⟩ := planar _ hS (R - s) (by linarith) (fun w hw => by
    nlinarith [hT w hw, norm_nonneg w])
  let A : Circle := ⟨a, mem_sphere_zero_iff_norm.2 ha1⟩
  have hsubset : Prod.mk z ⁻¹' B ⊆ (rotation A) ⁻¹' (Prod.mk z ⁻¹' body R r) := by
    intro w hw
    have h1 := hT w hw
    have h2 := ha2 w hw
    have h3 : ‖a * w‖ = ‖w‖ := by rw [norm_mul, ha1, one_mul]
    have h4 : (a * w).re ≤ ‖a * w‖ := Complex.re_le_norm _
    have h5 : ‖w‖ ≤ R + s := by nlinarith [norm_nonneg w]
    show (z, rotation A w) ∈ body R r
    rw [rotation_apply]
    show (z, a * w) ∈ body R r
    constructor
    · simp only [torus, Set.mem_ofPred_eq]; rw [h3]; exact h1
    · simp only [Set.mem_ofPred_eq]; nlinarith
  have hmeas : MeasurableSet (Prod.mk z ⁻¹' body R r) :=
    measurable_prodMk_left (body_closed R r).measurableSet
  calc volume (Prod.mk z ⁻¹' B) ≤ volume ((rotation A) ⁻¹' (Prod.mk z ⁻¹' body R r)) :=
        measure_mono hsubset
    _ = volume (Prod.mk z ⁻¹' body R r) :=
        (LinearIsometryEquiv.measurePreserving (rotation A)).measure_preimage
          hmeas.nullMeasurableSet

end OMA.W302389

theorem OMA.solution : type_of% @OMA.S_mo_302389.main := by
  intro R r hr hrR
  refine ⟨OMA.W302389.body_compact R r hr hrR, OMA.W302389.body_convex R r hr hrR,
    OMA.W302389.body_interior R r hr hrR, ?_⟩
  intro B hB hconv _ hsub
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_apply hB.isClosed.measurableSet,
    MeasureTheory.Measure.prod_apply (OMA.W302389.body_closed R r).measurableSet]
  exact MeasureTheory.lintegral_mono (fun z => OMA.W302389.slice_le R r hr hrR B hconv hsub z)

