import OMAStatements.S_mo_286718

open OMA.S_mo_286718 MeasureTheory Set
open scoped BigOperators

private theorem normalized_bounds (a b : Bool) :
    |(normalized a b).1| ≤ 1 ∧ |(normalized a b).2| ≤ 1 := by
  cases a <;> cases b <;> norm_num [normalized, bit]

private theorem normalized_sum (a b : Bool) :
    (normalized a b).1 + (normalized a b).2 = bit (a || b) := by
  cases a <;> cases b <;> norm_num [normalized, bit]

private theorem normalized_diff (a b : Bool) :
    (normalized a b).1 - (normalized a b).2 = bit a - bit b := by
  cases a <;> cases b <;> norm_num [normalized, bit]

private theorem pair_norm_bound (a b ε : ℝ)
    (hplus : |a+b| < ε) (hminus : |a-b| < ε) : |a|+|b| < ε := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hplus
  obtain ⟨hl',hu'⟩ := abs_lt.mp hminus
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · simpa only [abs_of_nonneg ha, abs_of_nonneg hb] using hu
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    linarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    linarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    linarith

section

variable {X : Type*} [MeasurableSpace X] {m : ℕ} (μ : Measure X) (x : Fin m → X)

private theorem dev_add {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    deviation μ x (f+g) = deviation μ x f + deviation μ x g := by
  simp only [deviation, Pi.add_apply, integral_add hf hg, Finset.sum_add_distrib, add_div]
  ring

private theorem dev_sub {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    deviation μ x (f-g) = deviation μ x f - deviation μ x g := by
  simp only [deviation, Pi.sub_apply, integral_sub hf hg, Finset.sum_sub_distrib, sub_div]
  ring

private theorem integrable_of_abs_le_one [IsProbabilityMeasure μ] (f : X → ℝ)
    (hf : Measurable f) (h : ∀ x, |f x| ≤ 1) : Integrable f μ := by
  exact (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs] using h x))

end

private theorem count_or {X : Type*} {m : ℕ} (H : Set (X → Bool)) (x : Fin m → X) :
    (traces (orClosure H) x).card ≤ (traces H x).card^2 := by
  classical
  have hsub : traces (orClosure H) x ⊆
      ((traces H x).product (traces H x)).image (fun p => p.1 ∪ p.2) := by
    intro t ht
    obtain ⟨h,hh,rfl⟩ : ∃ h ∈ orClosure H, trace x h = t := by
      simpa [traces] using ht
    obtain ⟨f,hf,g,hg,rfl⟩ := hh
    refine Finset.mem_image.mpr ⟨(trace x f, trace x g), ?_, ?_⟩
    · apply Finset.mem_product.mpr
      constructor
      · simpa [traces] using (show ∃ a ∈ H, trace x a = trace x f from ⟨f, hf, rfl⟩)
      · simpa [traces] using (show ∃ a ∈ H, trace x a = trace x g from ⟨g, hg, rfl⟩)
    · ext i
      simp [trace]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [pow_two]
  exact (Finset.card_product (traces H x) (traces H x)).le

theorem OMA.solution : type_of% @OMA.S_mo_286718.main := by
  constructor
  · intro X _ μ _ m x H ε hm hscalar hor h hh k hk
    let f₁ (y : X) := (normalized (h y) (k y)).1
    let f₂ (y : X) := (normalized (h y) (k y)).2
    have hh₁ : Integrable f₁ μ :=
      integrable_of_abs_le_one μ f₁
        ((measurable_of_countable (fun p : Bool × Bool => (normalized p.1 p.2).1)).comp
          ((hm h hh).prodMk (hm k hk))) (fun y => (normalized_bounds (h y) (k y)).1)
    have hh₂ : Integrable f₂ μ :=
      integrable_of_abs_le_one μ f₂
        ((measurable_of_countable (fun p : Bool × Bool => (normalized p.1 p.2).2)).comp
          ((hm h hh).prodMk (hm k hk))) (fun y => (normalized_bounds (h y) (k y)).2)
    have hb (g : X → Bool) (hg : Measurable g) :
        Integrable (fun y => bit (g y)) μ :=
      integrable_of_abs_le_one μ _ ((measurable_of_countable bit).comp hg)
        (fun y => by cases g y <;> norm_num [bit])
    have he₁ : f₁ + f₂ = fun y => bit (h y || k y) := funext fun y => normalized_sum _ _
    have he₂ : f₁ - f₂ = (fun y => bit (h y)) - (fun y => bit (k y)) :=
      funext fun y => normalized_diff _ _
    change |deviation μ x f₁| + |deviation μ x f₂| < ε
    apply pair_norm_bound
    · rw [← dev_add μ x hh₁ hh₂, he₁]
      exact hor _ ⟨h, hh, k, hk, rfl⟩
    · rw [← dev_sub μ x hh₁ hh₂, he₂, dev_sub μ x (hb h (hm h hh)) (hb k (hm k hk))]
      have ht : |deviation μ x (fun y => bit (h y)) - deviation μ x (fun y => bit (k y))| ≤
          |deviation μ x (fun y => bit (h y))| + |deviation μ x (fun y => bit (k y))| := by
        simpa [sub_eq_add_neg, abs_neg] using
          abs_add_le (deviation μ x (fun y => bit (h y))) (-(deviation μ x (fun y => bit (k y))))
      exact ht.trans_lt (by linarith [hscalar h hh,hscalar k hk])
  · intro X m H x d hd
    have hs : (traces H x).card ≤ ∑ k ∈ Finset.Iic d, m.choose k := by
      refine (Finset.card_le_card_shatterer _).trans ((Finset.card_shatterer_le_sum_vcDim).trans ?_)
      simp only [Fintype.card_fin]
      exact Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hd)
    exact (count_or H x).trans (Nat.pow_le_pow_left hs _)
