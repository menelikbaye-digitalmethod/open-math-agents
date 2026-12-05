import OMAStatements.S_arxiv_2312_14711

open OMA.S_arxiv_2312_14711

private lemma incl {X A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (a : X → A →L[ℝ] ℝ) (b : X → B →L[ℝ] ℝ) (hb : Function.Injective (values b))
    (h : Set.range (values a) ⊆ Set.range (values b)) :
    ∃ T : A →L[ℝ] B, ∀ v, values b (T v) = values a v := by
  choose t ht using fun v => h ⟨v, rfl⟩
  have ev v x : b x (t v) = a x v := congrFun (ht v) x
  let L : A →ₗ[ℝ] B := ⟨⟨t, fun x y => hb (funext fun j => by simp [values, ev])⟩,
    fun c x => hb (funext fun j => by simp [values, ev])⟩
  refine ⟨⟨L, L.continuous_of_seq_closed_graph fun s x y hs hLs => hb (funext fun j => ?_)⟩, ht⟩
  exact (tendsto_nhds_unique ((((b j).continuous.tendsto y).comp hLs).congr fun n => ev (s n) j)
    (((a j).continuous.tendsto x).comp hs)).trans (ev x j).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_14711.main := by
  intro X E F _ _ _ _ _ _ _ e f i _ hf hi
  refine ⟨?_, fun ⟨H, h, hh, eh, hf', _⟩ => ?_⟩
  · rintro ⟨G, U, V, hVU⟩
    let K := V.ker
    have := K.isClosed_orthogonal.completeSpace_coe
    let W : Kᗮ →L[ℝ] F := V.comp Kᗮ.subtypeL
    have hvw : Function.Injective W := (injective_iff_map_eq_zero W).2 fun x hx =>
      Subtype.ext <| Submodule.disjoint_def.mp K.orthogonal_disjoint x.1 hx x.2
    refine ⟨{carrier := Kᗮ}, fun x => (f x).comp W, fun _ _ hx => hvw (hf hx), ?_,
      fun _ ⟨v, hv⟩ => ⟨W v, hv⟩, ‖W‖, norm_nonneg W, fun x => by simpa [mul_comm] using (f x).opNorm_comp_le W⟩
    rintro _ ⟨v, rfl⟩
    refine ⟨Kᗮ.orthogonalProjectionOnto (U v), ?_⟩
    have hk := Kᗮ.sub_starProjection_mem_orthogonal (U v)
    rw [K.orthogonal_orthogonal] at hk
    have hv : V (Kᗮ.starProjection (U v)) = V (U v) :=
      (sub_eq_zero.mp (by rw [← map_sub]; exact hk)).symm
    exact (congrArg (values f) (hv.trans (DFunLike.congr_fun hVU v))).trans (hi v)
  · obtain ⟨U, hU⟩ := incl e h hh eh
    obtain ⟨V, hV⟩ := incl h f hf hf'
    exact ⟨H, U, V, ContinuousLinearMap.ext fun v => hf ((hV (U v)).trans ((hU v).trans (hi v).symm))⟩
