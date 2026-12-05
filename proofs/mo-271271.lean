import OMAStatements.S_mo_271271

open OMA.S_mo_271271
open scoped Topology NNReal

private noncomputable def toComplex (q : ℕ →₀ ℚ × ℚ) : ℕ →₀ ℂ :=
  q.mapRange (fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) (by simp)

private lemma exists_rat_complex_near (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ p : ℚ × ℚ, ‖((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - z‖ < r := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - r / 2 < z.re + r / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - r / 2 < z.im + r / 2 by linarith)
  refine ⟨(a, b), ?_⟩
  have hre : |((a : ℝ) - z.re)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have him : |((b : ℝ) - z.im)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdecomp : ((a : ℂ) + (b : ℂ) * Complex.I) - z =
      (((a : ℝ) - z.re : ℝ) : ℂ) + (((b : ℝ) - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hdecomp]
  calc
    ‖(((a : ℝ) - z.re : ℝ) : ℂ) + (((b : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖
      ≤ ‖(((a : ℝ) - z.re : ℝ) : ℂ)‖ + ‖(((b : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |((a : ℝ) - z.re)| + |((b : ℝ) - z.im)| := by
        simp [-Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
    _ < r / 2 + r / 2 := add_lt_add hre him
    _ = r := add_halves r

private lemma exists_rat_approx (f : ℕ →₀ ℂ) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ q : ℕ →₀ ℚ × ℚ, ∀ n, ‖toComplex q n - f n‖ < ε n := by
  classical
  let g : ℕ → ℚ × ℚ := fun n =>
    if h : n ∈ f.support then Classical.choose (exists_rat_complex_near (f n) (hε n))
    else (0, 0)
  have hg : ∀ n, g n ≠ (0, 0) → n ∈ f.support := by
    intro n hn
    by_contra hmem
    have hg0 : g n = (0, 0) := dif_neg hmem
    exact hn hg0
  refine ⟨Finsupp.onFinset f.support g hg, fun n => ?_⟩
  simp only [toComplex, Finsupp.mapRange_apply, Finsupp.onFinset_apply]
  by_cases hn : n ∈ f.support
  · simp only [g, dif_pos hn]
    exact Classical.choose_spec (exists_rat_complex_near (f n) (hε n))
  · have hfn : f n = 0 := Finsupp.notMem_support_iff.mp hn
    have hg0 : g n = (0, 0) := dif_neg hn
    simp [hg0, hfn, hε n]

private def V₁ := ℕ →₀ ℂ

private def toF₁ (f : V₁) : ℕ →₀ ℂ := f
private def ofF₁ (f : ℕ →₀ ℂ) : V₁ := f

private noncomputable instance : AddCommGroup V₁ := inferInstanceAs (AddCommGroup (ℕ →₀ ℂ))
private noncomputable instance : Module ℂ V₁ := inferInstanceAs (Module ℂ (ℕ →₀ ℂ))

private noncomputable instance : Norm V₁ :=
  ⟨fun f => (((toF₁ f).support.sup (fun n => ‖toF₁ f n‖₊) : ℝ≥0) : ℝ)⟩

private lemma v1_norm_apply_le (f : V₁) (n : ℕ) : ‖toF₁ f n‖ ≤ ‖f‖ := by
  by_cases hn : n ∈ (toF₁ f).support
  · exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k => ‖toF₁ f k‖₊) hn)
  · have h0 : toF₁ f n = 0 := Finsupp.notMem_support_iff.mp hn
    rw [h0, norm_zero]
    exact NNReal.coe_nonneg _

private lemma v1_norm_le_iff (f : V₁) {c : ℝ} (hc : 0 ≤ c) :
    ‖f‖ ≤ c ↔ ∀ n, ‖toF₁ f n‖ ≤ c := by
  constructor
  · intro h n
    exact (v1_norm_apply_le f n).trans h
  · intro h
    have hsup : (toF₁ f).support.sup (fun n => ‖toF₁ f n‖₊) ≤ ⟨c, hc⟩ :=
      Finset.sup_le fun n _ => NNReal.coe_le_coe.mp (h n)
    exact NNReal.coe_le_coe.mpr hsup

private lemma v1Core : NormedSpace.Core ℂ V₁ where
  norm_nonneg f := NNReal.coe_nonneg _
  norm_smul c f := by
    apply le_antisymm
    · refine (v1_norm_le_iff (c • f) (mul_nonneg (norm_nonneg c) (NNReal.coe_nonneg _))).mpr ?_
      intro n
      change ‖c * toF₁ f n‖ ≤ ‖c‖ * ‖f‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (v1_norm_apply_le f n) (norm_nonneg c)
    · by_cases hc : c = 0
      · subst hc
        simp only [zero_smul, norm_zero, zero_mul]
        change (((0 : ℕ →₀ ℂ).support.sup (fun n => ‖(0 : ℕ →₀ ℂ) n‖₊) : ℝ≥0) : ℝ) ≤ 0
        simp
      · have hinv : ‖f‖ ≤ ‖c⁻¹‖ * ‖c • f‖ := by
          have hf : f = c⁻¹ • (c • f) := by simp [smul_smul, hc]
          conv_lhs => rw [hf]
          refine (v1_norm_le_iff (c⁻¹ • (c • f))
            (mul_nonneg (norm_nonneg c⁻¹) (NNReal.coe_nonneg _))).mpr ?_
          intro n
          change ‖c⁻¹ * toF₁ (c • f) n‖ ≤ ‖c⁻¹‖ * ‖c • f‖
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (v1_norm_apply_le (c • f) n) (norm_nonneg c⁻¹)
        rw [norm_inv] at hinv
        have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        calc
          ‖c‖ * ‖f‖ ≤ ‖c‖ * (‖c‖⁻¹ * ‖c • f‖) :=
            mul_le_mul_of_nonneg_left hinv hcpos.le
          _ = ‖c • f‖ := by field_simp
  norm_triangle f g := by
    refine (v1_norm_le_iff (f + g) (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))).mpr ?_
    intro n
    change ‖toF₁ f n + toF₁ g n‖ ≤ ‖f‖ + ‖g‖
    exact (norm_add_le _ _).trans (add_le_add (v1_norm_apply_le f n) (v1_norm_apply_le g n))
  norm_eq_zero_iff f := by
    constructor
    · intro hf
      change toF₁ f = 0
      ext n
      have hn : ‖toF₁ f n‖ ≤ 0 := (v1_norm_apply_le f n).trans hf.le
      exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    · intro hf
      subst hf
      change (((0 : ℕ →₀ ℂ).support.sup (fun n => ‖(0 : ℕ →₀ ℂ) n‖₊) : ℝ≥0) : ℝ) = 0
      simp

private noncomputable instance : NormedAddCommGroup V₁ := NormedAddCommGroup.ofCore v1Core
private noncomputable instance : NormedSpace ℂ V₁ := NormedSpace.ofCore v1Core

private instance : TopologicalSpace.SeparableSpace V₁ := by
  refine ⟨⟨Set.range (fun q : ℕ →₀ ℚ × ℚ => ofF₁ (toComplex q)), Set.countable_range _, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hU ⟨f, hfU⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU f hfU
  obtain ⟨q, hq⟩ := exists_rat_approx (toF₁ f) (fun _ => r) (fun _ => hr)
  refine ⟨ofF₁ (toComplex q), hball ?_, ⟨q, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hsup : (toF₁ (ofF₁ (toComplex q) - f)).support.sup
      (fun n => ‖toF₁ (ofF₁ (toComplex q) - f) n‖₊) < ⟨r, hr.le⟩ :=
    (Finset.sup_lt_iff (show (⊥ : ℝ≥0) < ⟨r, hr.le⟩ from hr)).mpr fun n _ =>
      NNReal.coe_lt_coe.mp (hq n)
  exact NNReal.coe_lt_coe.mpr hsup

private noncomputable def b₁ : Module.Basis ℕ ℂ V₁ := Finsupp.basisSingleOne

private lemma v1_induced_eq_bot :
    TopologicalSpace.induced b₁ inferInstance = ⊥ := by
  let _inst : TopologicalSpace ℕ := TopologicalSpace.induced b₁ inferInstance
  suffices h : DiscreteTopology ℕ from h.eq_bot
  rw [discreteTopology_iff_isOpen_singleton]
  intro n
  refine ⟨Metric.ball (b₁ n) 1, Metric.isOpen_ball, ?_⟩
  ext m
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_singleton_iff]
  constructor
  · intro hm
    by_contra hne
    have h1 : (1 : ℝ) ≤ ‖b₁ m - b₁ n‖ := by
      have hval := v1_norm_apply_le (b₁ m - b₁ n) m
      have hbm : toF₁ (b₁ m) = Finsupp.single m (1 : ℂ) := by
        change (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ)) m = Finsupp.single m 1
        simp
      have hbn : toF₁ (b₁ n) = Finsupp.single n (1 : ℂ) := by
        change (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ)) n = Finsupp.single n 1
        simp
      change ‖toF₁ (b₁ m) m - toF₁ (b₁ n) m‖ ≤ ‖b₁ m - b₁ n‖ at hval
      rw [hbm, hbn] at hval
      simpa [Finsupp.single_apply, hne] using hval
    linarith
  · intro hm
    subst hm
    simp

private def V₂ := ℕ →₀ ℂ

private def toF₂ (f : V₂) : ℕ →₀ ℂ := f
private def ofF₂ (f : ℕ →₀ ℂ) : V₂ := f

private noncomputable instance : AddCommGroup V₂ := inferInstanceAs (AddCommGroup (ℕ →₀ ℂ))
private noncomputable instance : Module ℂ V₂ := inferInstanceAs (Module ℂ (ℕ →₀ ℂ))

private def boxOpen (s : Set V₂) : Prop :=
  ∀ f ∈ s, ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧
    ∀ g : V₂, (∀ n, ‖toF₂ g n - toF₂ f n‖ < ε n) → g ∈ s

private instance : TopologicalSpace V₂ :=
  TopologicalSpace.mk boxOpen
    (fun _ _ => ⟨fun _ => 1, fun _ => zero_lt_one, fun _ _ => trivial⟩)
    (fun s t hs ht f ⟨hfs, hft⟩ => by
      obtain ⟨ε₁, hε₁, hs₁⟩ := hs f hfs
      obtain ⟨ε₂, hε₂, ht₂⟩ := ht f hft
      exact ⟨fun n => min (ε₁ n) (ε₂ n), fun n => lt_min (hε₁ n) (hε₂ n),
        fun g hg => ⟨hs₁ g fun n => (hg n).trans_le (min_le_left _ _),
          ht₂ g fun n => (hg n).trans_le (min_le_right _ _)⟩⟩)
    (fun S hS f ⟨s, hsS, hfs⟩ => by
      obtain ⟨ε, hε, hs⟩ := hS s hsS f hfs
      exact ⟨ε, hε, fun g hg => ⟨s, hsS, hs g hg⟩⟩)

private lemma boxOpen_ball (f : V₂) (ε : ℕ → ℝ) (_hε : ∀ n, 0 < ε n) :
    IsOpen {g : V₂ | ∀ n, ‖toF₂ g n - toF₂ f n‖ < ε n} := by
  intro h hh
  refine ⟨fun n => ε n - ‖toF₂ h n - toF₂ f n‖,
    fun n => sub_pos.mpr (hh n), fun g hg n => ?_⟩
  have hgn : ‖toF₂ g n - toF₂ h n‖ < ε n - ‖toF₂ h n - toF₂ f n‖ := hg n
  calc
    ‖toF₂ g n - toF₂ f n‖
      = ‖(toF₂ g n - toF₂ h n) + (toF₂ h n - toF₂ f n)‖ := by ring_nf
    _ ≤ ‖toF₂ g n - toF₂ h n‖ + ‖toF₂ h n - toF₂ f n‖ :=
      norm_add_le _ _
    _ < (ε n - ‖toF₂ h n - toF₂ f n‖) + ‖toF₂ h n - toF₂ f n‖ :=
      add_lt_add_left hgn _
    _ = ε n := sub_add_cancel _ _

private lemma mem_nhds_v2 (f : V₂) (s : Set V₂) :
    s ∈ 𝓝 f ↔ ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧
      ∀ g : V₂, (∀ n, ‖toF₂ g n - toF₂ f n‖ < ε n) → g ∈ s := by
  constructor
  · intro hs
    rw [mem_nhds_iff] at hs
    obtain ⟨t, hts, htopen, hft⟩ := hs
    obtain ⟨ε, hε, ht⟩ := htopen f hft
    exact ⟨ε, hε, fun g hg => hts (ht g hg)⟩
  · rintro ⟨ε, hε, hs⟩
    rw [mem_nhds_iff]
    exact ⟨{g : V₂ | ∀ n, ‖toF₂ g n - toF₂ f n‖ < ε n},
      fun g hg => hs g hg, boxOpen_ball f ε hε, fun n => by simpa using hε n⟩

private instance : IsTopologicalAddGroup V₂ where
  continuous_add := by
    rw [continuous_iff_continuousAt]
    rintro ⟨f₁, f₂⟩ s hs
    rw [mem_nhds_v2] at hs
    obtain ⟨ε, hε, hs⟩ := hs
    rw [Filter.mem_map, nhds_prod_eq, Filter.mem_prod_iff]
    refine ⟨{g₁ : V₂ | ∀ n, ‖toF₂ g₁ n - toF₂ f₁ n‖ < ε n / 2},
      (mem_nhds_v2 f₁ _).mpr ⟨fun n => ε n / 2, fun n => half_pos (hε n), fun g hg => hg⟩,
      {g₂ : V₂ | ∀ n, ‖toF₂ g₂ n - toF₂ f₂ n‖ < ε n / 2},
      (mem_nhds_v2 f₂ _).mpr ⟨fun n => ε n / 2, fun n => half_pos (hε n), fun g hg => hg⟩, ?_⟩
    rintro ⟨g₁, g₂⟩ ⟨hg₁, hg₂⟩
    apply hs
    intro n
    change ‖(toF₂ g₁ n + toF₂ g₂ n) - (toF₂ f₁ n + toF₂ f₂ n)‖ < ε n
    calc
      ‖(toF₂ g₁ n + toF₂ g₂ n) - (toF₂ f₁ n + toF₂ f₂ n)‖
        = ‖(toF₂ g₁ n - toF₂ f₁ n) + (toF₂ g₂ n - toF₂ f₂ n)‖ := by ring_nf
      _ ≤ ‖toF₂ g₁ n - toF₂ f₁ n‖ + ‖toF₂ g₂ n - toF₂ f₂ n‖ :=
        norm_add_le _ _
      _ < ε n / 2 + ε n / 2 := add_lt_add (hg₁ n) (hg₂ n)
      _ = ε n := add_halves _
  continuous_neg := by
    rw [continuous_iff_continuousAt]
    intro f s hs
    rw [mem_nhds_v2] at hs
    obtain ⟨ε, hε, hs⟩ := hs
    rw [Filter.mem_map, mem_nhds_v2]
    refine ⟨ε, hε, fun g hg => hs (-g) fun n => ?_⟩
    change ‖-toF₂ g n - -toF₂ f n‖ < ε n
    rw [show -toF₂ g n - -toF₂ f n = -(toF₂ g n - toF₂ f n) by ring, norm_neg]
    exact hg n

private instance : ContinuousSMul ℂ V₂ where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨c₀, f₀⟩ s hs
    rw [mem_nhds_v2] at hs
    obtain ⟨ε, hε, hs⟩ := hs
    have hδ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        ∀ n ∈ (toF₂ f₀).support, δ * (‖toF₂ f₀ n‖ + 1) ≤ ε n / 3 := by
      by_cases hne : (toF₂ f₀).support.Nonempty
      · let m := (toF₂ f₀).support.inf' hne (fun n => ε n / (3 * (‖toF₂ f₀ n‖ + 1)))
        have hm : 0 < m := by
          rw [Finset.lt_inf'_iff]
          intro n _
          exact div_pos (hε n) (by positivity)
        refine ⟨min 1 m, lt_min zero_lt_one hm, min_le_left _ _, fun n hn => ?_⟩
        have hle : min 1 m ≤ ε n / (3 * (‖toF₂ f₀ n‖ + 1)) :=
          (min_le_right _ _).trans (Finset.inf'_le _ hn)
        have hpos : 0 < ‖toF₂ f₀ n‖ + 1 := by positivity
        calc
          min 1 m * (‖toF₂ f₀ n‖ + 1)
            ≤ (ε n / (3 * (‖toF₂ f₀ n‖ + 1))) * (‖toF₂ f₀ n‖ + 1) :=
              mul_le_mul_of_nonneg_right hle hpos.le
          _ = ε n / 3 := by field_simp
      · refine ⟨1, zero_lt_one, le_rfl, fun n hn => ?_⟩
        exact absurd ⟨n, hn⟩ hne
    obtain ⟨δ, hδ_pos, hδ_le, hδ_bound⟩ := hδ
    rw [Filter.mem_map, nhds_prod_eq, Filter.mem_prod_iff]
    refine ⟨Metric.ball c₀ δ, Metric.ball_mem_nhds c₀ hδ_pos,
      {g : V₂ | ∀ n, ‖toF₂ g n - toF₂ f₀ n‖ < ε n / (2 * (‖c₀‖ + 1))},
      (mem_nhds_v2 f₀ _).mpr ⟨fun n => ε n / (2 * (‖c₀‖ + 1)),
        fun n => div_pos (hε n) (by positivity), fun g hg => hg⟩, ?_⟩
    rintro ⟨c, g⟩ ⟨hc, hg⟩
    apply hs
    intro n
    rw [Metric.mem_ball, dist_eq_norm] at hc
    have hcn : ‖c‖ ≤ ‖c₀‖ + 1 := by
      have htri : ‖c‖ ≤ ‖c - c₀‖ + ‖c₀‖ := by
        calc
          ‖c‖ = ‖(c - c₀) + c₀‖ := by ring_nf
          _ ≤ ‖c - c₀‖ + ‖c₀‖ := norm_add_le _ _
      linarith [hc, hδ_le]
    have h1 : ‖c‖ * ‖toF₂ g n - toF₂ f₀ n‖ < ε n / 2 := by
      have hgn := hg n
      have hpos : 0 < ‖c₀‖ + 1 := by positivity
      calc
        ‖c‖ * ‖toF₂ g n - toF₂ f₀ n‖
          ≤ (‖c₀‖ + 1) * ‖toF₂ g n - toF₂ f₀ n‖ :=
            mul_le_mul_of_nonneg_right hcn (norm_nonneg _)
        _ < (‖c₀‖ + 1) * (ε n / (2 * (‖c₀‖ + 1))) :=
            mul_lt_mul_of_pos_left hgn hpos
        _ = ε n / 2 := by field_simp
    have h2 : ‖c - c₀‖ * ‖toF₂ f₀ n‖ < ε n / 2 := by
      by_cases hn : n ∈ (toF₂ f₀).support
      · calc
          ‖c - c₀‖ * ‖toF₂ f₀ n‖
            ≤ δ * (‖toF₂ f₀ n‖ + 1) :=
              mul_le_mul hc.le (by linarith) (norm_nonneg _) hδ_pos.le
          _ ≤ ε n / 3 := hδ_bound n hn
          _ < ε n / 2 := by linarith [hε n]
      · have hf0 : toF₂ f₀ n = 0 := Finsupp.notMem_support_iff.mp hn
        simp [hf0, hε n]
    change ‖c * toF₂ g n - c₀ * toF₂ f₀ n‖ < ε n
    calc
      ‖c * toF₂ g n - c₀ * toF₂ f₀ n‖
        = ‖c * (toF₂ g n - toF₂ f₀ n) + (c - c₀) * toF₂ f₀ n‖ := by ring_nf
      _ ≤ ‖c * (toF₂ g n - toF₂ f₀ n)‖ + ‖(c - c₀) * toF₂ f₀ n‖ :=
        norm_add_le _ _
      _ = ‖c‖ * ‖toF₂ g n - toF₂ f₀ n‖ + ‖c - c₀‖ * ‖toF₂ f₀ n‖ := by
        simp
      _ < ε n / 2 + ε n / 2 := add_lt_add h1 h2
      _ = ε n := add_halves _

private instance : T2Space V₂ where
  t2 f g hfg := by
    have hne : ∃ n, toF₂ f n ≠ toF₂ g n := by
      by_contra hall
      push Not at hall
      exact hfg (DFunLike.ext (toF₂ f) (toF₂ g) hall)
    obtain ⟨n, hn⟩ := hne
    let ε : ℕ → ℝ := fun k => if k = n then ‖toF₂ f n - toF₂ g n‖ / 2 else 1
    have hε : ∀ k, 0 < ε k := fun k => by
      by_cases hk : k = n
      · simp [ε, hk, norm_pos_iff.mpr (sub_ne_zero.mpr hn)]
      · simp [ε, hk]
    refine ⟨{h : V₂ | ∀ k, ‖toF₂ h k - toF₂ f k‖ < ε k},
      {h : V₂ | ∀ k, ‖toF₂ h k - toF₂ g k‖ < ε k},
      boxOpen_ball f ε hε, boxOpen_ball g ε hε,
      fun k => by simpa using hε k, fun k => by simpa using hε k, ?_⟩
    rw [Set.disjoint_iff]
    rintro h ⟨hf, hg⟩
    have hfn := hf n
    have hgn := hg n
    simp only [ε, ↓reduceIte] at hfn hgn
    have htri : ‖toF₂ f n - toF₂ g n‖ ≤
        ‖toF₂ h n - toF₂ f n‖ + ‖toF₂ h n - toF₂ g n‖ := by
      calc
        ‖toF₂ f n - toF₂ g n‖
          = ‖(toF₂ h n - toF₂ g n) - (toF₂ h n - toF₂ f n)‖ := by ring_nf
        _ ≤ ‖toF₂ h n - toF₂ g n‖ + ‖toF₂ h n - toF₂ f n‖ :=
          norm_sub_le _ _
        _ = ‖toF₂ h n - toF₂ f n‖ + ‖toF₂ h n - toF₂ g n‖ :=
          add_comm _ _
    linarith

private instance : TopologicalSpace.SeparableSpace V₂ := by
  refine ⟨⟨Set.range (fun q : ℕ →₀ ℚ × ℚ => ofF₂ (toComplex q)), Set.countable_range _, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hU ⟨f, hfU⟩
  obtain ⟨ε, hε, hball⟩ := hU f hfU
  obtain ⟨q, hq⟩ := exists_rat_approx (toF₂ f) ε hε
  exact ⟨ofF₂ (toComplex q), hball _ hq, ⟨q, rfl⟩⟩

private noncomputable def b₂ : Module.Basis ℕ ℂ V₂ := Finsupp.basisSingleOne

private lemma v2_induced_eq_bot :
    TopologicalSpace.induced b₂ inferInstance = ⊥ := by
  let _inst : TopologicalSpace ℕ := TopologicalSpace.induced b₂ inferInstance
  suffices h : DiscreteTopology ℕ from h.eq_bot
  rw [discreteTopology_iff_isOpen_singleton]
  intro n
  refine ⟨{g : V₂ | ∀ k, ‖toF₂ g k - toF₂ (b₂ n) k‖ < 1 / 2},
    boxOpen_ball (b₂ n) (fun _ => 1 / 2) (fun _ => by norm_num), ?_⟩
  ext m
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hm
    by_contra hne
    have h1 := hm m
    have hbm : toF₂ (b₂ m) = Finsupp.single m (1 : ℂ) := by
      change (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ)) m = Finsupp.single m 1
      simp
    have hbn : toF₂ (b₂ n) = Finsupp.single n (1 : ℂ) := by
      change (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ)) n = Finsupp.single n 1
      simp
    rw [hbm, hbn] at h1
    simp [hne] at h1
    norm_num at h1
  · intro hm
    subst hm
    intro k
    simp

private lemma v2_not_firstCountable : ¬ FirstCountableTopology V₂ := by
  intro hfc
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (𝓝 (0 : V₂))
  have h0 : toF₂ 0 = 0 := rfl
  have hBmem : ∀ k, ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧
      ∀ g : V₂, (∀ n, ‖toF₂ g n‖ < ε n) → g ∈ B k := by
    intro k
    have hk : B k ∈ 𝓝 (0 : V₂) := hB.toHasBasis.mem_of_mem trivial
    rw [mem_nhds_v2] at hk
    simpa [h0] using hk
  choose εk hεk_pos hεk_mem using hBmem
  let ε : ℕ → ℝ := fun n => εk n n / 2
  have hε_pos : ∀ n, 0 < ε n := fun n => half_pos (hεk_pos n n)
  have hU : {g : V₂ | ∀ n, ‖toF₂ g n‖ < ε n} ∈ 𝓝 (0 : V₂) := by
    rw [mem_nhds_v2]
    exact ⟨ε, hε_pos, fun g hg => by simpa [h0] using hg⟩
  obtain ⟨k, _, hkU⟩ := hB.toHasBasis.mem_iff.mp hU
  let g : V₂ := ofF₂ (Finsupp.single k (((3 / 4 : ℝ) * εk k k : ℝ) : ℂ))
  have hgB : g ∈ B k := by
    apply hεk_mem k g
    intro n
    by_cases hn : n = k
    · subst hn
      simp only [g, toF₂, ofF₂, Finsupp.single_eq_same, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (mul_pos (by norm_num) (hεk_pos n n))]
      linarith [hεk_pos n n]
    · simp [g, toF₂, ofF₂, Finsupp.single_eq_of_ne hn, hεk_pos k n]
  have hgU := hkU hgB k
  simp only [g, toF₂, ofF₂, Finsupp.single_eq_same, Complex.norm_real, Real.norm_eq_abs, ε] at hgU
  rw [abs_of_pos (mul_pos (by norm_num) (hεk_pos k k))] at hgU
  linarith [hεk_pos k k]

theorem OMA.solution : type_of% @OMA.S_mo_271271.main := by
  rintro ⟨T, hT⟩
  have h1 := hT V₁ ℕ b₁
  have h2 := hT V₂ ℕ b₂
  rw [v1_induced_eq_bot] at h1
  rw [v2_induced_eq_bot] at h2
  obtain ⟨e₁⟩ := h1
  obtain ⟨e₂⟩ := h2
  let h12 : V₂ ≃ₜ V₁ := e₂.toHomeomorph.symm.trans e₁.toHomeomorph
  have hfc2 : FirstCountableTopology V₂ := h12.isInducing.firstCountableTopology
  exact v2_not_firstCountable hfc2
