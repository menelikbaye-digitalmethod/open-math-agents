import OMAStatements.S_arxiv_2307_01561

open scoped Manifold ContDiff
open Bundle Manifold Filter

lemma OMA.contact_local_section {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    ∃ s : ∀ y : M, TangentSpace 𝓘(ℝ, E) y, s x = v ∧
      ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (s y)) x := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x
  let w := (e ⟨x, v⟩).2
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  refine ⟨fun y ↦ e.symm y w, e.symm_apply_apply_mk hx v, ?_⟩
  apply (e.contMDiffAt_section_iff hx).2
  have hconst : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun _ : M ↦ w) x :=
    contMDiffAt_const
  apply hconst.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  have he := congrArg (Prod.snd : M × E → E) (e.apply_mk_symm hy w)
  exact he

lemma OMA.contact_covector_ratio {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E →L[ℝ] ℝ) (ha : a ≠ 0) (h : ∀ v, a v = 0 ↔ b v = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ c • a = b := by
  obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
    by_contra! hz
    apply ha
    ext w
    exact hz w
  refine ⟨b v / a v, div_ne_zero (fun hz ↦ hv ((h v).2 hz)) hv, ?_⟩
  ext w
  have hw : a (w - (a w / a v) • v) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
  have hb := (h _).1 hw
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hb
  change b v / a v * a w = b w
  rw [hb]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_01561.main := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ α β i hi hker
  let b : M → E →L[ℝ] ℝ := fun x ↦
    (β.covector (i x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i x)
  have hpoint (x : M) : ∃ c : ℝ, c ≠ 0 ∧ c • α.covector x = b x :=
    OMA.contact_covector_ratio (α.covector x) (b x) (α.nonzero x) (hker x)
  choose f hf using hpoint
  refine ⟨f, ?_, fun x ↦ (hf x).1, fun x ↦ (hf x).2⟩
  have hb : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : TangentBundle 𝓘(ℝ, E) M ↦ b p.proj p.snd) :=
    β.smooth.comp (hi.contMDiff.contMDiff_tangentMap (m := ∞) (by simp))
  intro x
  obtain ⟨v, hv⟩ : ∃ v, α.covector x v ≠ 0 := by
    by_contra! hz
    apply α.nonzero x
    ext w
    exact hz w
  obtain ⟨s, hsx, hs⟩ := OMA.contact_local_section x v
  have ha_s : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ α.covector y (s y)) x :=
    α.smooth.contMDiffAt.comp x hs
  have hb_s : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ b y (s y)) x :=
    hb.contMDiffAt.comp x hs
  have hx : α.covector x (s x) ≠ 0 := by simpa only [hsx] using hv
  apply (hb_s.div₀ ha_s hx).congr_of_eventuallyEq
  filter_upwards [ha_s.continuousAt.eventually_ne hx] with y hy
  have he : f y * α.covector y (s y) = b y (s y) :=
    DFunLike.congr_fun (hf y).2 (s y)
  exact (eq_div_iff hy).2 he

