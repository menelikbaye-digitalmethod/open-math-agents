import OMAStatements.S_mo_250775

theorem OMA.solution : type_of% @OMA.S_mo_250775.main := by
  classical
  intro R _ hj
  have det (x : R) (hx : ∀ m : MaximalSpectrum R, x ∈ m.asIdeal) : x = 0 := by
    apply Ideal.mem_bot.mp
    rw [← hj, ← Ideal.jacobson_bot]
    exact Submodule.mem_sInf.mpr fun J hJ => hx ⟨J, hJ.2⟩
  refine ⟨fun cmp => ?_, fun h ι I _ hi => by
    let _ := h; obtain ⟨s, hs⟩ := Finset.exists_inf_le I
    exact ⟨s, le_bot_iff.mp (hi ▸ le_iInf hs)⟩⟩
  have sep (m : MaximalSpectrum R) :
      ∃ y : R, y ∉ m.asIdeal ∧ ∀ j : MaximalSpectrum R, j ≠ m → y ∈ j.asIdeal := by
    let T := m.asIdeal.primeCompl
    let I (z : T) : Ideal R := Ideal.span {(z : R)}
    have hn : iInf I ≠ ⊥ := fun h => by
      obtain ⟨s, hs⟩ := cmp T I (fun _ => Submodule.fg_span_singleton _) h
      let u : T := ∏ z ∈ s, z
      have hu : (u : R) ∈ s.inf I := Submodule.mem_finsetInf.mpr fun i hi =>
        Ideal.mem_span_singleton.mpr (by change (i : R) ∣ T.subtype _; rw [map_prod]; exact Finset.dvd_prod_of_mem _ hi)
      exact u.2 (Ideal.mem_bot.mp (hs ▸ hu) ▸ m.asIdeal.zero_mem)
    obtain ⟨y, hy, hny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have hoth (j : MaximalSpectrum R) (hjm : j ≠ m) : y ∈ j.asIdeal := by
      have hle : ¬ j.asIdeal ≤ m.asIdeal := fun hh =>
        hjm (MaximalSpectrum.ext (j.isMaximal.eq_of_le m.isMaximal.ne_top hh))
      obtain ⟨x, hxj, hxm⟩ := Set.not_subset.mp hle
      exact (Ideal.span_singleton_le_iff_mem j.asIdeal).mpr hxj ((Submodule.mem_iInf I).mp hy ⟨x, hxm⟩)
    exact ⟨y, fun hym => hny (det y fun j => if h : j = m then h ▸ hym else hoth j h), hoth⟩
  choose y hy hoth using sep
  have hg : Ideal.span (Set.range y) = ⊤ := by
    by_contra hn
    obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ hn
    let m : MaximalSpectrum R := ⟨J, hJ⟩
    exact hy m (hle (Ideal.subset_span (Set.mem_range_self m)))
  obtain ⟨s, hs, h1s⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).mp hg)
  choose idx hidx using fun z : s => hs z.2
  have : Finite (MaximalSpectrum R) := Finite.of_surjective idx fun m => by
    by_contra! hm
    refine m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr (Submodule.span_le.mpr (fun z hz => ?_) h1s))
    change (⟨z, hz⟩ : s).1 ∈ m.asIdeal
    rw [← hidx ⟨z, hz⟩]; exact hoth _ m (hm ⟨z, hz⟩).symm
  let φ : R →+* ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal := RingHom.pi fun m => Ideal.Quotient.mk m.asIdeal
  let (m : MaximalSpectrum R) : Field (R ⧸ m.asIdeal) := @Ideal.Quotient.field _ _ _ m.isMaximal
  exact (RingEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).mpr fun x hx =>
    det x fun m => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx m), fun x => by
      obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective (I := MaximalSpectrum.asIdeal)
        (fun _ _ => MaximalSpectrum.isCoprime_of_ne) x
      exact ⟨r, funext hr⟩⟩).symm.isArtinianRing
