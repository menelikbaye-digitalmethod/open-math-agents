import OMAStatements.S_mo_433894

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_433894.main := by
  let X : Scheme.{0} := Spec (CommRingCat.of ℂ)
  let Y : Scheme.{0} := Spec (CommRingCat.of ℝ)
  let f : X ⟶ Y := Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
  have hY_sub : Subsingleton Y := by
    refine ⟨fun p q => PrimeSpectrum.ext ?_⟩
    have hp : p.asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top
    have hq : q.asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
    rw [hp, hq]
  have hX_ne : Nonempty X := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  have hY_ne : Nonempty Y := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  have hf_flat : Flat f := by
    rw [Flat.SpecMap_iff]
    change (algebraMap ℝ ℂ).Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  have hf_surj : Surjective f := ⟨fun _ => by
    obtain ⟨x⟩ := hX_ne
    exact ⟨x, Subsingleton.elim _ _⟩⟩
  refine ⟨X, Y, f, Flat.epi_of_flat_of_surjective f, ?_⟩
  intro h
  obtain ⟨t⟩ := hY_ne
  obtain ⟨U, j, u, s, _, hj_open, _, _⟩ := h Y (isAffine_Spec _) (𝟙 Y) t
  have hj_epi : Epi j.base := (TopCat.epi_iff_surjective j.base).mpr (fun _ => ⟨u, Subsingleton.elim _ _⟩)
  have hj_iso : IsIso j := IsOpenImmersion.isIso j
  let s' : Y ⟶ X := inv j ≫ s
  let φ : ℂ →+* ℝ := (Spec.preimage s').hom
  have h1 : (φ Complex.I) ^ 2 = -1 := by
    calc (φ Complex.I) ^ 2 = φ (Complex.I ^ 2) := (map_pow φ Complex.I 2).symm
      _ = φ (-1) := by rw [Complex.I_sq]
      _ = -1 := by rw [map_neg, map_one]
  have h2 : (0 : ℝ) ≤ (φ Complex.I) ^ 2 := sq_nonneg (φ Complex.I)
  linarith
