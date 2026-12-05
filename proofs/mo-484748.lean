import OMAStatements.S_mo_484748

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

noncomputable section

namespace IntegralGeometry

/-! A. Toolkit: Brunn–Minkowski, Prékopa–Leindler, Ball's theorem, polar coordinates -/

namespace BMAux

/-- Brunn–Minkowski when `S` has a largest point `α` and `T` a smallest point `β`. -/
theorem key_bm {S T : Set ℝ} {α β : ℝ} (hα : α ∈ S) (hβ : β ∈ T) (hS : ∀ x ∈ S, x ≤ α)
    (hT : ∀ y ∈ T, β ≤ y) : volume S + volume T ≤ volume (S + T) := by
  have h1 : volume S = volume (S + {β}) := by
    rw [Set.add_singleton, Set.image_add_right, measure_preimage_add_right]
  have h2 : volume T = volume (({α} + T) \ {α + β}) := by
    rw [measure_sdiff_null (measure_singleton _), Set.singleton_add, Set.image_add_left,
      measure_preimage_add]
  rw [h1, h2, ← measure_inter_add_sdiff (μ := volume) (S + T) (measurableSet_Iic (a := α + β))]
  refine add_le_add (measure_mono ?_) (measure_mono ?_)
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨⟨x, hx, y, hβ, rfl⟩, ?_⟩
    rw [Set.mem_Iic]
    linarith [hS x hx]
  · rintro _ ⟨⟨x, hx, y, hy, rfl⟩, hne⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨⟨x, hα, y, hy, rfl⟩, ?_⟩
    rw [Set.mem_Iic, not_le]
    rw [Set.mem_singleton_iff] at hne
    have h3 := hT y hy
    have h4 : y ≠ β := fun h => hne (by rw [h])
    have h5 : β < y := lt_of_le_of_ne h3 (Ne.symm h4)
    linarith

/-- Brunn–Minkowski for nonempty compact sets. -/
theorem key_compact {K₁ K₂ : Set ℝ} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (h₁0 : K₁.Nonempty) (h₂0 : K₂.Nonempty) : volume K₁ + volume K₂ ≤ volume (K₁ + K₂) :=
  key_bm (h₁.sSup_mem h₁0) (h₂.sInf_mem h₂0) (fun _ hx => le_csSup h₁.bddAbove hx)
    (fun _ hy => csInf_le h₂.bddBelow hy)

end BMAux

/-- A1. One-dimensional Brunn–Minkowski for measurable nonempty sets
(the right side is the outer measure of the Minkowski sum). -/
theorem bm1d {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  obtain ⟨a₀, ha₀⟩ := hA0
  obtain ⟨b₀, hb₀⟩ := hB0
  rw [hA.measure_eq_iSup_isCompact, hB.measure_eq_iSup_isCompact]
  simp_rw [iSup_and']
  refine ENNReal.biSup_add_biSup_le' ⟨∅, empty_subset _, isCompact_empty⟩
    ⟨∅, empty_subset _, isCompact_empty⟩ ?_
  rintro K₁ ⟨hK₁A, hK₁⟩ K₂ ⟨hK₂B, hK₂⟩
  calc volume K₁ + volume K₂ ≤ volume (insert a₀ K₁) + volume (insert b₀ K₂) :=
        add_le_add (measure_mono (subset_insert _ _)) (measure_mono (subset_insert _ _))
    _ ≤ volume (insert a₀ K₁ + insert b₀ K₂) :=
        BMAux.key_compact (hK₁.insert a₀) (hK₂.insert b₀) (insert_nonempty _ _)
          (insert_nonempty _ _)
    _ ≤ volume (A + B) :=
        measure_mono (add_subset_add (insert_subset ha₀ hK₁A) (insert_subset hb₀ hK₂B))

/-- A1'. Weighted form of one-dimensional Brunn–Minkowski. -/
theorem bm1d_smul {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    ENNReal.ofReal l * volume A + ENNReal.ofReal (1 - l) * volume B ≤
      volume (l • A + (1 - l) • B) := by
  have hl1' : 0 < 1 - l := by linarith
  have h := bm1d (hA.const_smul_of_ne_zero hl0.ne') (hB.const_smul_of_ne_zero hl1'.ne')
    hA0.smul_set hB0.smul_set
  rw [Measure.addHaar_smul, Measure.addHaar_smul, Module.finrank_self, pow_one, pow_one,
    abs_of_pos hl0, abs_of_pos hl1'] at h
  exact h

namespace BMAux

/-- Substitution `τ = c * t` on `(0, ∞)`. -/
theorem lintegral_Ioi_scale (g : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    ∫⁻ τ in Ioi (0:ℝ), g τ = ENNReal.ofReal c * ∫⁻ t in Ioi (0:ℝ), g (c * t) := by
  have himg : (fun t => c * t) '' Ioi (0:ℝ) = Ioi 0 := by
    rw [Set.image_mul_left_Ioi hc, mul_zero]
  have hder : ∀ x ∈ Ioi (0:ℝ),
      HasDerivWithinAt (fun t => c * t) ((fun _ => c) x) (Ioi 0) x := by
    intro x _
    have h1 := (hasDerivAt_id' x).const_mul c
    rw [mul_one] at h1
    exact h1.hasDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder
    (mul_right_injective₀ hc.ne').injOn g
  rw [himg] at h
  rw [h, abs_of_pos hc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Rescaled layer cake for `0 ≤ f ≤ c`. -/
theorem layer_lt {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ u, 0 ≤ f u) {c : ℝ} (hc : 0 < c)
    (hfc : ∀ u, f u ≤ c) :
    ∫⁻ u, ENNReal.ofReal (f u) =
      ENNReal.ofReal c * ∫⁻ t in Ioo (0:ℝ) 1, volume {u | t * c < f u} := by
  rw [lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall h0) hf.aemeasurable,
    lintegral_Ioi_scale _ hc]
  congr 1
  have hfun : (fun t => volume {u | c * t < f u}) =
      (Iio (1:ℝ)).indicator (fun t => volume {u | t * c < f u}) := by
    funext t
    by_cases ht : t < 1
    · rw [indicator_of_mem (show t ∈ Iio (1:ℝ) from ht), mul_comm]
    · rw [indicator_of_notMem (show t ∉ Iio (1:ℝ) from ht)]
      have hemp : {u | c * t < f u} = ∅ := by
        ext u
        rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have h1 : 1 ≤ t := not_lt.mp ht
        nlinarith [hfc u]
      rw [hemp, measure_empty]
  rw [hfun, setLIntegral_indicator measurableSet_Iio, Set.Iio_inter_Ioi]

/-- Lower bound for the integral of an `ℝ≥0∞`-valued function by its level sets below `c`. -/
theorem layer_ennreal {F : ℝ → ℝ≥0∞} (hF : Measurable F) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c * ∫⁻ t in Ioo (0:ℝ) 1, volume {w | ENNReal.ofReal (t * c) ≤ F w} ≤
      ∫⁻ w, F w := by
  set g : ℝ → ℝ := fun w => (min (F w) (ENNReal.ofReal c)).toReal with hg
  have hne : ∀ w, min (F w) (ENNReal.ofReal c) ≠ ∞ := fun w =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have hgm : Measurable g := (hF.min measurable_const).ennreal_toReal
  have hg0 : ∀ w, 0 ≤ g w := fun w => ENNReal.toReal_nonneg
  have hgF : ∀ w, ENNReal.ofReal (g w) ≤ F w := fun w => by
    simp only [hg]
    rw [ENNReal.ofReal_toReal (hne w)]
    exact min_le_left _ _
  have hset : ∀ t ∈ Ioo (0:ℝ) 1,
      volume {w | ENNReal.ofReal (t * c) ≤ F w} = volume {w | c * t ≤ g w} := by
    intro t ht
    congr 1
    ext w
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    simp only [hg]
    rw [← ENNReal.ofReal_le_iff_le_toReal (hne w), le_min_iff, mul_comm c t]
    constructor
    · intro h
      exact ⟨h, ENNReal.ofReal_le_ofReal (by nlinarith [ht.1, ht.2])⟩
    · intro h
      exact h.1
  calc ENNReal.ofReal c * ∫⁻ t in Ioo (0:ℝ) 1, volume {w | ENNReal.ofReal (t * c) ≤ F w}
      = ENNReal.ofReal c * ∫⁻ t in Ioo (0:ℝ) 1, volume {w | c * t ≤ g w} := by
        rw [setLIntegral_congr_fun measurableSet_Ioo hset]
    _ ≤ ENNReal.ofReal c * ∫⁻ t in Ioi (0:ℝ), volume {w | c * t ≤ g w} :=
        mul_le_mul_right (lintegral_mono_set Ioo_subset_Ioi_self) _
    _ = ∫⁻ τ in Ioi (0:ℝ), volume {w | τ ≤ g w} :=
        (lintegral_Ioi_scale (fun τ => volume {w | τ ≤ g w}) hc).symm
    _ = ∫⁻ w, ENNReal.ofReal (g w) :=
        (lintegral_eq_lintegral_meas_le volume (Filter.Eventually.of_forall hg0)
          hgm.aemeasurable).symm
    _ ≤ ∫⁻ w, F w := lintegral_mono hgF

/-- `levelset_ineq` with both integrals on the left parenthesized (the intended reading). -/
theorem levelset_ineq_fixed (f₁ f₂ : ℝ → ℝ) (f₃ : ℝ → ℝ≥0∞) (hf₁ : Measurable f₁)
    (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) (h₁0 : ∀ u, 0 ≤ f₁ u) (h₂0 : ∀ v, 0 ≤ f₂ v)
    {a b m l : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hl0 : 0 < l) (hl1 : l < 1)
    (h₁a : ∀ u, f₁ u ≤ a) (h₂b : ∀ v, f₂ v ≤ b)
    (h₁s : ∀ t < a, ∃ u, t < f₁ u) (h₂s : ∀ t < b, ∃ v, t < f₂ v)
    (hyp : ∀ t : ℝ, 0 < t → t < 1 → ∀ u v, t * a < f₁ u → t * b < f₂ v →
      ENNReal.ofReal (t * m) ≤ f₃ (l * u + (1 - l) * v)) :
    ENNReal.ofReal m * (ENNReal.ofReal (l / a) * (∫⁻ u, ENNReal.ofReal (f₁ u)) +
      ENNReal.ofReal ((1 - l) / b) * (∫⁻ v, ENNReal.ofReal (f₂ v))) ≤ ∫⁻ w, f₃ w := by
  have key : ∀ t ∈ Ioo (0:ℝ) 1,
      ENNReal.ofReal l * volume {u | t * a < f₁ u} +
        ENNReal.ofReal (1 - l) * volume {v | t * b < f₂ v} ≤
          volume {w | ENNReal.ofReal (t * m) ≤ f₃ w} := by
    intro t ht
    have hAm : MeasurableSet {u | t * a < f₁ u} := measurableSet_lt measurable_const hf₁
    have hBm : MeasurableSet {v | t * b < f₂ v} := measurableSet_lt measurable_const hf₂
    have hA0 : {u | t * a < f₁ u}.Nonempty := h₁s (t * a) (by nlinarith [ht.2])
    have hB0 : {v | t * b < f₂ v}.Nonempty := h₂s (t * b) (by nlinarith [ht.2])
    refine (bm1d_smul hAm hBm hA0 hB0 hl0 hl1).trans (measure_mono ?_)
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact hyp t ht.1 ht.2 u v hu hv
  have I₁ := BMAux.layer_lt hf₁ h₁0 ha h₁a
  have I₂ := BMAux.layer_lt hf₂ h₂0 hb h₂b
  have I₃ := BMAux.layer_ennreal hf₃ hm
  have hint : ENNReal.ofReal l * (∫⁻ t in Ioo (0:ℝ) 1, volume {u | t * a < f₁ u}) +
      ENNReal.ofReal (1 - l) * (∫⁻ t in Ioo (0:ℝ) 1, volume {v | t * b < f₂ v}) ≤
        ∫⁻ t in Ioo (0:ℝ) 1, volume {w | ENNReal.ofReal (t * m) ≤ f₃ w} := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (le_lintegral_add _ _).trans (setLIntegral_mono' measurableSet_Ioo key)
  have e₁ : ∀ X : ℝ≥0∞, ENNReal.ofReal (l / a) * (ENNReal.ofReal a * X) =
      ENNReal.ofReal l * X := by
    intro X
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hl0.le ha.le), div_mul_cancel₀ _ ha.ne']
  have e₂ : ∀ X : ℝ≥0∞, ENNReal.ofReal ((1 - l) / b) * (ENNReal.ofReal b * X) =
      ENNReal.ofReal (1 - l) * X := by
    intro X
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (by linarith) hb.le),
      div_mul_cancel₀ _ hb.ne']
  rw [I₁, I₂, e₁, e₂]
  exact (mul_le_mul_right hint _).trans I₃

end BMAux

/-- A2. Level-set inequality: the engine of one-dimensional Prékopa–Leindler and
Borell–Brascamp–Lieb. `a`, `b` are the suprema of `f₁`, `f₂`. -/
theorem levelset_ineq (f₁ f₂ : ℝ → ℝ) (f₃ : ℝ → ℝ≥0∞) (hf₁ : Measurable f₁)
    (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) (h₁0 : ∀ u, 0 ≤ f₁ u) (h₂0 : ∀ v, 0 ≤ f₂ v)
    {a b m l : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hl0 : 0 < l) (hl1 : l < 1)
    (h₁a : ∀ u, f₁ u ≤ a) (h₂b : ∀ v, f₂ v ≤ b)
    (h₁s : ∀ t < a, ∃ u, t < f₁ u) (h₂s : ∀ t < b, ∃ v, t < f₂ v)
    (hyp : ∀ t : ℝ, 0 < t → t < 1 → ∀ u v, t * a < f₁ u → t * b < f₂ v →
      ENNReal.ofReal (t * m) ≤ f₃ (l * u + (1 - l) * v)) :
    ENNReal.ofReal m * (ENNReal.ofReal (l / a) * (∫⁻ u, ENNReal.ofReal (f₁ u)) +
      ENNReal.ofReal ((1 - l) / b) * (∫⁻ v, ENNReal.ofReal (f₂ v))) ≤ ∫⁻ w, f₃ w :=
  BMAux.levelset_ineq_fixed f₁ f₂ f₃ hf₁ hf₂ hf₃ h₁0 h₂0 ha hb hm hl0 hl1 h₁a h₂b h₁s h₂s hyp

namespace PLAux

/-- Truncations at the natural numbers recover a value of `ℝ≥0∞`. -/
theorem iSup_min_natCast (a : ℝ≥0∞) : ⨆ N : ℕ, min a (N : ℝ≥0∞) = a := by
  refine le_antisymm (iSup_le fun N => min_le_left _ _) ?_
  rcases eq_or_ne a ⊤ with ha | ha
  · calc a = ⨆ N : ℕ, (N : ℝ≥0∞) := by rw [ha, ENNReal.iSup_natCast]
      _ ≤ ⨆ N : ℕ, min a (N : ℝ≥0∞) :=
          iSup_mono fun N => le_min (by rw [ha]; exact le_top) le_rfl
  · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt ha
    exact le_iSup_of_le N (le_min le_rfl hN.le)

/-- Monotone convergence for the truncations `min f N`. -/
theorem lintegral_eq_iSup_min (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x = ⨆ N : ℕ, ∫⁻ x, min (f x) (N : ℝ≥0∞) := by
  calc ∫⁻ x, f x = ∫⁻ x, ⨆ N : ℕ, min (f x) (N : ℝ≥0∞) :=
        lintegral_congr fun x => (iSup_min_natCast (f x)).symm
    _ = ⨆ N : ℕ, ∫⁻ x, min (f x) (N : ℝ≥0∞) :=
        lintegral_iSup (f := fun N x => min (f x) (N : ℝ≥0∞)) (fun N => hf.min measurable_const)
          (fun i j hij x => min_le_min_left (f x) (Nat.cast_le.2 hij))

/-- A positive power commutes with suprema in `ℝ≥0∞`. -/
theorem iSup_rpow (u : ℕ → ℝ≥0∞) {p : ℝ} (hp : 0 < p) : (⨆ i, u i) ^ p = ⨆ i, u i ^ p := by
  have := map_iSup (ENNReal.orderIsoRpow p hp) u
  simpa only [ENNReal.orderIsoRpow_apply] using this

/-- One-dimensional Prékopa–Leindler for bounded `F`, `G`. -/
theorem pl1d_bdd (F G h : ℝ → ℝ≥0∞) (hF : Measurable F) (hG : Measurable G)
    (hh : Measurable h) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) {NF NG : ℝ≥0∞} (hNF : NF ≠ ⊤)
    (hNG : NG ≠ ⊤) (hFN : ∀ x, F x ≤ NF) (hGN : ∀ x, G x ≤ NG)
    (hyp : ∀ x y, F x ^ l * G y ^ (1 - l) ≤ h (l * x + (1 - l) * y)) :
    (∫⁻ x, F x) ^ l * (∫⁻ y, G y) ^ (1 - l) ≤ ∫⁻ z, h z := by
  have hl1' : 0 < 1 - l := sub_pos.2 hl1
  have hFeq : ∀ x, ENNReal.ofReal (F x).toReal = F x := fun x =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hNF (hFN x))
  have hGeq : ∀ x, ENNReal.ofReal (G x).toReal = G x := fun x =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hNG (hGN x))
  have hFb : BddAbove (range fun x => (F x).toReal) := by
    refine ⟨NF.toReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ENNReal.toReal_mono hNF (hFN x)
  have hGb : BddAbove (range fun x => (G x).toReal) := by
    refine ⟨NG.toReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ENNReal.toReal_mono hNG (hGN x)
  obtain ⟨a, ha_def⟩ : ∃ a, a = ⨆ x, (F x).toReal := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = ⨆ x, (G x).toReal := ⟨_, rfl⟩
  have hFa : ∀ x, (F x).toReal ≤ a := fun x => by
    rw [ha_def]
    exact le_ciSup hFb x
  have hGb' : ∀ x, (G x).toReal ≤ b := fun x => by
    rw [hb_def]
    exact le_ciSup hGb x
  have ha0 : 0 ≤ a := by
    rw [ha_def]
    exact Real.iSup_nonneg fun x => ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := by
    rw [hb_def]
    exact Real.iSup_nonneg fun x => ENNReal.toReal_nonneg
  rcases ha0.eq_or_lt with ha | ha
  · have h0 : ∀ x, F x = 0 := fun x => by
      rw [← hFeq x, le_antisymm ((hFa x).trans ha.symm.le) ENNReal.toReal_nonneg,
        ENNReal.ofReal_zero]
    simp [h0, ENNReal.zero_rpow_of_pos hl0]
  rcases hb0.eq_or_lt with hb | hb
  · have h0 : ∀ x, G x = 0 := fun x => by
      rw [← hGeq x, le_antisymm ((hGb' x).trans hb.symm.le) ENNReal.toReal_nonneg,
        ENNReal.ofReal_zero]
    simp [h0, ENNReal.zero_rpow_of_pos hl1']
  have hm : 0 < a ^ l * b ^ (1 - l) :=
    mul_pos (Real.rpow_pos_of_pos ha l) (Real.rpow_pos_of_pos hb _)
  have hyp' : ∀ t : ℝ, 0 < t → t < 1 → ∀ u v, t * a < (F u).toReal → t * b < (G v).toReal →
      ENNReal.ofReal (t * (a ^ l * b ^ (1 - l))) ≤ h (l * u + (1 - l) * v) := by
    intro t ht0 _ u v hu hv
    have hta : 0 ≤ t * a := (mul_pos ht0 ha).le
    have htb : 0 ≤ t * b := (mul_pos ht0 hb).le
    have htt : t ^ l * t ^ (1 - l) = t := by
      rw [← Real.rpow_add ht0]
      simp
    have e2 : (t * a) ^ l * (t * b) ^ (1 - l) = t * (a ^ l * b ^ (1 - l)) := by
      rw [Real.mul_rpow ht0.le ha.le, Real.mul_rpow ht0.le hb.le]
      calc t ^ l * a ^ l * (t ^ (1 - l) * b ^ (1 - l))
          = (t ^ l * t ^ (1 - l)) * (a ^ l * b ^ (1 - l)) := by ring
        _ = t * (a ^ l * b ^ (1 - l)) := by rw [htt]
    calc ENNReal.ofReal (t * (a ^ l * b ^ (1 - l)))
        = ENNReal.ofReal (t * a) ^ l * ENNReal.ofReal (t * b) ^ (1 - l) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hta hl0.le, ENNReal.ofReal_rpow_of_nonneg htb hl1'.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hta _), e2]
      _ ≤ F u ^ l * G v ^ (1 - l) := by
          refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ hl0.le) (ENNReal.rpow_le_rpow ?_ hl1'.le)
          · rw [← hFeq u]
            exact ENNReal.ofReal_le_ofReal hu.le
          · rw [← hGeq v]
            exact ENNReal.ofReal_le_ofReal hv.le
      _ ≤ h (l * u + (1 - l) * v) := hyp u v
  have key := levelset_ineq (fun x => (F x).toReal) (fun x => (G x).toReal) h hF.ennreal_toReal
    hG.ennreal_toReal hh (fun x => ENNReal.toReal_nonneg) (fun x => ENNReal.toReal_nonneg) ha hb hm
    hl0 hl1 hFa hGb'
    (fun t ht => exists_lt_of_lt_ciSup (by rwa [ha_def] at ht))
    (fun t ht => exists_lt_of_lt_ciSup (by rwa [hb_def] at ht)) hyp'
  simp only [hFeq, hGeq] at key
  have hca : ENNReal.ofReal (l / a) ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos hl0 ha)).ne'
  have hcb : ENNReal.ofReal ((1 - l) / b) ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos hl1' hb)).ne'
  have hcm : ENNReal.ofReal (a ^ l * b ^ (1 - l)) ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  have key2 : ENNReal.ofReal (a ^ l * b ^ (1 - l)) * (ENNReal.ofReal (l / a) * (∫⁻ u, F u) +
      ENNReal.ofReal ((1 - l) / b) * ∫⁻ v, G v) ≤ ∫⁻ w, h w := by
    exact key
  by_cases hIF : ∫⁻ x, F x = ⊤
  · have htop : ∫⁻ z, h z = ⊤ := by
      refine top_le_iff.1 (le_trans (le_of_eq ?_) (le_trans (mul_le_mul' le_rfl le_self_add) key2))
      rw [hIF, ENNReal.mul_top hca, ENNReal.mul_top hcm]
    rw [htop]
    exact le_top
  by_cases hIG : ∫⁻ y, G y = ⊤
  · have htop : ∫⁻ z, h z = ⊤ := by
      refine top_le_iff.1 (le_trans (le_of_eq ?_) (le_trans (mul_le_mul' le_rfl le_add_self) key2))
      rw [hIG, ENNReal.mul_top hcb, ENNReal.mul_top hcm]
    rw [htop]
    exact le_top
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℝ, 0 ≤ p ∧ ∫⁻ x, F x = ENNReal.ofReal p :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hIF).symm⟩
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ ∫⁻ y, G y = ENNReal.ofReal q :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hIG).symm⟩
  rw [hp, hq] at key2
  rw [hp, hq]
  rw [← ENNReal.ofReal_mul (div_pos hl0 ha).le, ← ENNReal.ofReal_mul (div_pos hl1' hb).le,
    ← ENNReal.ofReal_add (mul_nonneg (div_pos hl0 ha).le hp0)
      (mul_nonneg (div_pos hl1' hb).le hq0), ← ENNReal.ofReal_mul hm.le] at key2
  rw [ENNReal.ofReal_rpow_of_nonneg hp0 hl0.le, ENNReal.ofReal_rpow_of_nonneg hq0 hl1'.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0 _)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) key2
  have hX : 0 ≤ p / a := div_nonneg hp0 ha.le
  have hY : 0 ≤ q / b := div_nonneg hq0 hb.le
  have amgm := Real.geom_mean_le_arith_mean2_weighted hl0.le hl1'.le hX hY (by ring)
  have e1 : a ^ l * b ^ (1 - l) * ((p / a) ^ l * (q / b) ^ (1 - l)) = p ^ l * q ^ (1 - l) := by
    rw [mul_mul_mul_comm, ← Real.mul_rpow ha.le hX, ← Real.mul_rpow hb.le hY,
      mul_div_cancel₀ p ha.ne', mul_div_cancel₀ q hb.ne']
  calc p ^ l * q ^ (1 - l) = a ^ l * b ^ (1 - l) * ((p / a) ^ l * (q / b) ^ (1 - l)) := e1.symm
    _ ≤ a ^ l * b ^ (1 - l) * (l * (p / a) + (1 - l) * (q / b)) :=
        mul_le_mul_of_nonneg_left amgm hm.le
    _ = a ^ l * b ^ (1 - l) * (l / a * p + (1 - l) / b * q) := by ring

/-- The splitting `ℝ^(n+1) ≃ ℝ × ℝ^n` along the first coordinate. -/
def sp (n : ℕ) : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0

theorem sp_mp (n : ℕ) :
    MeasurePreserving (sp n).symm ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm

theorem sp_symm_apply (n : ℕ) (a : ℝ) (x : Fin n → ℝ) :
    (sp n).symm (a, x) = Fin.cons a x := by
  simp [sp, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

theorem sp_symm_lin (n : ℕ) (s t a b : ℝ) (x y : Fin n → ℝ) :
    (sp n).symm (s * a + t * b, s • x + t • y) = s • (sp n).symm (a, x) + t • (sp n).symm (b, y) := by
  rw [sp_symm_apply, sp_symm_apply, sp_symm_apply]
  funext j
  induction j using Fin.cases with
  | zero => simp
  | succ k => simp

theorem lintegral_sp (n : ℕ) (φ : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x, φ x = ∫⁻ x₀ : ℝ, ∫⁻ x' : Fin n → ℝ, φ ((sp n).symm (x₀, x')) := by
  rw [← (sp_mp n).lintegral_comp_emb (sp n).symm.measurableEmbedding φ]
  exact lintegral_prod _ (hφ.comp (sp n).symm.measurable).aemeasurable

theorem meas_sec (n : ℕ) (φ : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    Measurable fun x₀ : ℝ => ∫⁻ x' : Fin n → ℝ, φ ((sp n).symm (x₀, x')) :=
  (hφ.comp (sp n).symm.measurable).lintegral_prod_right'

end PLAux

/-- A3. One-dimensional Prékopa–Leindler inequality. -/
theorem pl1d (f g h : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hyp : ∀ x y, f x ^ l * g y ^ (1 - l) ≤ h (l * x + (1 - l) * y)) :
    (∫⁻ x, f x) ^ l * (∫⁻ y, g y) ^ (1 - l) ≤ ∫⁻ z, h z := by
  have hl1' : 0 < 1 - l := sub_pos.2 hl1
  have hbound : ∀ i j : ℕ, (∫⁻ x, min (f x) (i : ℝ≥0∞)) ^ l *
      (∫⁻ y, min (g y) (j : ℝ≥0∞)) ^ (1 - l) ≤ ∫⁻ z, h z := by
    intro i j
    refine PLAux.pl1d_bdd (fun x => min (f x) (i : ℝ≥0∞)) (fun y => min (g y) (j : ℝ≥0∞)) h
      (hf.min measurable_const) (hg.min measurable_const) hh hl0 hl1 (ENNReal.natCast_ne_top i)
      (ENNReal.natCast_ne_top j) (fun x => min_le_right _ _) (fun y => min_le_right _ _) ?_
    intro x y
    exact (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) hl0.le)
      (ENNReal.rpow_le_rpow (min_le_left _ _) hl1'.le)).trans (hyp x y)
  rw [PLAux.lintegral_eq_iSup_min f hf, PLAux.lintegral_eq_iSup_min g hg, PLAux.iSup_rpow _ hl0,
    PLAux.iSup_rpow _ hl1', ENNReal.iSup_mul]
  refine iSup_le fun i => ?_
  rw [ENNReal.mul_iSup]
  exact iSup_le fun j => hbound i j

/-- A4. Prékopa–Leindler inequality on `Fin n → ℝ`. -/
theorem pl_pi (n : ℕ) (f g h : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hyp : ∀ x y, f x ^ l * g y ^ (1 - l) ≤ h (l • x + (1 - l) • y)) :
    (∫⁻ x, f x) ^ l * (∫⁻ y, g y) ^ (1 - l) ≤ ∫⁻ z, h z := by
  induction n with
  | zero =>
    have e0 : ∀ φ : (Fin 0 → ℝ) → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x = φ 0 := fun φ hφ => by
      rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ), lintegral_dirac' _ hφ]
    rw [e0 f hf, e0 g hg, e0 h hh]
    simpa only [smul_zero, add_zero] using hyp 0 0
  | succ n ih =>
    rw [PLAux.lintegral_sp n f hf, PLAux.lintegral_sp n g hg, PLAux.lintegral_sp n h hh]
    refine pl1d _ _ _ (PLAux.meas_sec n f hf) (PLAux.meas_sec n g hg) (PLAux.meas_sec n h hh) hl0 hl1 ?_
    intro x₀ y₀
    refine ih (fun x' => f ((PLAux.sp n).symm (x₀, x'))) (fun y' => g ((PLAux.sp n).symm (y₀, y')))
      (fun z' => h ((PLAux.sp n).symm (l * x₀ + (1 - l) * y₀, z')))
      (hf.comp ((PLAux.sp n).symm.measurable.comp measurable_prodMk_left))
      (hg.comp ((PLAux.sp n).symm.measurable.comp measurable_prodMk_left))
      (hh.comp ((PLAux.sp n).symm.measurable.comp measurable_prodMk_left)) ?_
    intro x' y'
    have := hyp ((PLAux.sp n).symm (x₀, x')) ((PLAux.sp n).symm (y₀, y'))
    rw [← PLAux.sp_symm_lin] at this
    exact this

/-- A4'. Prékopa–Leindler inequality on `EuclideanSpace ℝ (Fin n)`. -/
theorem pl_euclid (n : ℕ) (f g h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hyp : ∀ x y, f x ^ l * g y ^ (1 - l) ≤ h (l • x + (1 - l) • y)) :
    (∫⁻ x, f x) ^ l * (∫⁻ y, g y) ^ (1 - l) ≤ ∫⁻ z, h z := by
  have T : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      ∫⁻ x, φ x = ∫⁻ y : Fin n → ℝ, φ (WithLp.toLp 2 y) := fun φ =>
    ((PiLp.volume_preserving_toLp (Fin n)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding φ).symm
  rw [T f, T g, T h]
  refine pl_pi n _ _ _ (hf.comp (WithLp.measurable_toLp 2 _))
    (hg.comp (WithLp.measurable_toLp 2 _)) (hh.comp (WithLp.measurable_toLp 2 _)) hl0 hl1 ?_
  intro x y
  exact hyp (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- A5. Multiplicative Brunn–Minkowski inequality. -/
theorem bm_mult {n : ℕ} {A B C : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hsub : ∀ x ∈ A, ∀ y ∈ B, l • x + (1 - l) • y ∈ C) :
    volume A ^ l * volume B ^ (1 - l) ≤ volume C := by
  have hl1' : 0 < 1 - l := sub_pos.2 hl1
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hB, ← lintegral_indicator_one hC]
  refine pl_euclid n _ _ _ (measurable_one.indicator hA) (measurable_one.indicator hB)
    (measurable_one.indicator hC) hl0 hl1 ?_
  intro x y
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · simp [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem (hsub x hx y hy)]
    · simp [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hl1']
  · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hl0]


end IntegralGeometry

namespace IsoDiamAux

open IntegralGeometry

/-- Planar isodiametric inequality, from multiplicative Brunn–Minkowski with `B = -S`. -/
theorem isodiam {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) {D : ℝ}
    (hD : 0 ≤ D) (hdist : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    volume S ≤ ENNReal.ofReal ((D / 2) ^ 2 * Real.pi) := by
  have hB : MeasurableSet ((-1:ℝ) • S) := hS.const_smul_of_ne_zero (by norm_num)
  have hvolB : volume ((-1:ℝ) • S) = volume S := by
    rw [Measure.addHaar_smul]
    simp
  have key := bm_mult hS hB (measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
    (ε := D / 2)) (l := 1 / 2) (by norm_num) (by norm_num) ?_
  · rw [hvolB, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)] at key
    rw [EuclideanSpace.volume_closedBall_fin_two] at key
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
    norm_num at key
    exact key
  · intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [mem_closedBall, dist_zero_right]
    have h1 := hdist x hx z hz
    have e : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • ((-1 : ℝ) • z) = (1 / 2 : ℝ) • (x - z) := by
      module
    rw [e, norm_smul, ← dist_eq_norm, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith

/-- A point of `R` at distance `r` from the frontier has its open `r`-ball inside `R`. -/
theorem ball_sub {R : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ R) : ball x (infDist x (frontier R)) ⊆ R := by
  set r := infDist x (frontier R) with hr_def
  by_cases hr : r ≤ 0
  · intro z hz
    exact absurd (lt_of_le_of_lt dist_nonneg hz) (not_lt.2 hr)
  push Not at hr
  have hdisj : ∀ z ∈ ball x r, z ∉ frontier R := by
    intro z hz hzf
    have h1 := infDist_le_dist_of_mem (x := x) hzf
    rw [mem_ball, dist_comm] at hz
    linarith
  have hxint : x ∈ interior R := by
    have hxf : x ∉ frontier R := fun h => by
      have h2 := infDist_zero_of_mem h
      linarith
    by_contra hni
    exact hxf ⟨subset_closure hx, hni⟩
  have hsub : ball x r ⊆ interior R ∪ (closure R)ᶜ := by
    intro z hz
    by_cases hzc : z ∈ closure R
    · left
      by_contra hzi
      exact hdisj z hz ⟨hzc, hzi⟩
    · right
      exact hzc
  have hdj : Disjoint (interior R) (closure R)ᶜ :=
    Set.disjoint_compl_right_iff_subset.2 (interior_subset.trans subset_closure)
  have := (convex_ball x r).isPreconnected.subset_left_of_subset_union isOpen_interior
    isClosed_closure.isOpen_compl hdj hsub ⟨x, mem_ball_self hr, hxint⟩
  exact this.trans interior_subset

/-- Two points deeper than `t` in `R` are at distance at most `diam R - 2 t`. -/
theorem layer_dist {R : Set (EuclideanSpace ℝ (Fin 2))} (hbdd : Bornology.IsBounded R) {t : ℝ}
    (ht : 0 ≤ t) {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ R) (hy : y ∈ R)
    (hxt : t < infDist x (frontier R)) (hyt : t < infDist y (frontier R)) :
    dist x y + 2 * t ≤ diam R := by
  obtain ⟨u, hu1, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ x - y = ‖x - y‖ • u := by
    by_cases hxy : x = y
    · refine ⟨EuclideanSpace.single 0 1, by simp, by simp [hxy]⟩
    · have hn : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)
      refine ⟨‖x - y‖⁻¹ • (x - y), ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have h1 : x + t • u ∈ R := by
    apply ball_sub hx
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one,
      Real.norm_eq_abs, abs_of_nonneg ht]
    exact hxt
  have h2 : y - t • u ∈ R := by
    apply ball_sub hy
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu1, mul_one,
      Real.norm_eq_abs, abs_of_nonneg ht]
    exact hyt
  have h3 := dist_le_diam_of_mem hbdd h1 h2
  rw [dist_eq_norm] at h3
  have e : x + t • u - (y - t • u) = (‖x - y‖ + 2 * t) • u := by
    rw [add_smul, ← hu]
    module
  rw [e, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h3
  rw [dist_eq_norm]
  exact h3

/-- The integral `∫_0^{1/2} (1/2 - t)^2 π dt = π / 24`. -/
theorem lint_profile :
    ∫⁻ t in Ioc (0:ℝ) (1 / 2), ENNReal.ofReal ((1 / 2 - t) ^ 2 * Real.pi) =
      ENNReal.ofReal (Real.pi / 24) := by
  have hc : Continuous fun t : ℝ => (1 / 2 - t) ^ 2 * Real.pi := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall fun t => by positivity)]
  congr 1
  rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2), integral_pow]
  norm_num
  ring

end IsoDiamAux

open IsoDiamAux

theorem OMA.solution : type_of% @OMA.S_mo_484748.main := by
  intro R hR hbdd hdiam
  unfold OMA.S_mo_484748.weightedArea
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => infDist x (frontier R) with hf
  have fcont : Continuous f := continuous_infDist_pt _
  have fnn : ∀ x, 0 ≤ f x := fun x => infDist_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fnn)
    fcont.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall fnn)
    fcont.measurable.aemeasurable]
  have hbound : ∀ t ∈ Ioi (0:ℝ), (volume.restrict R) {a | t < f a} ≤
      (Ioc 0 (1 / 2)).indicator (fun t => ENNReal.ofReal ((1 / 2 - t) ^ 2 * Real.pi)) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hmeas : MeasurableSet {a | t < f a} := measurableSet_lt measurable_const fcont.measurable
    rw [Measure.restrict_apply hmeas]
    by_cases ht2 : t ≤ 1 / 2
    · rw [Set.indicator_of_mem (show t ∈ Ioc (0:ℝ) (1 / 2) from ⟨ht0, ht2⟩)]
      have hiso := isodiam (hmeas.inter hR) (D := 1 - 2 * t) (by linarith) ?_
      · have e : (1 - 2 * t) / 2 = 1 / 2 - t := by ring
        rw [e] at hiso
        exact hiso
      · intro x hx y hy
        have := layer_dist hbdd ht0.le hx.2 hy.2 hx.1 hy.1
        linarith
    · rw [Set.indicator_of_notMem (show t ∉ Ioc (0:ℝ) (1 / 2) from fun h => ht2 h.2)]
      have hempty : {a | t < f a} ∩ R = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hxt hxR
        have := layer_dist hbdd ht0.le hxR hxR hxt hxt
        rw [dist_self] at this
        linarith
      rw [hempty, measure_empty]
  calc ∫⁻ t in Ioi 0, (volume.restrict R) {a | t < f a}
      ≤ ∫⁻ t in Ioi 0,
          (Ioc 0 (1 / 2)).indicator (fun t => ENNReal.ofReal ((1 / 2 - t) ^ 2 * Real.pi)) t :=
        setLIntegral_mono' measurableSet_Ioi hbound
    _ = ∫⁻ t in Ioc (0:ℝ) (1 / 2), ENNReal.ofReal ((1 / 2 - t) ^ 2 * Real.pi) := by
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.2 Ioc_subset_Ioi_self]
    _ = ENNReal.ofReal (Real.pi / 24) := lint_profile
