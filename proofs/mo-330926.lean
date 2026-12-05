import OMAStatements.S_mo_330926

-- Problem: Reduced Noetherian ring is the intersection of its localizations at primes associated to a nonzero-divisor
-- Upstream: formal-conjectures statements/mo-330926.lean:0 (declaration OMA.S_mo_330926.main)
-- Credit: @jonradoff (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_330926.main := by
  intro R _ _ x
  constructor
  · rintro ⟨r, rfl⟩ d _ P _ _
    refine ⟨LocalizedModule.mkLinearMap P.primeCompl R r, ?_⟩
    rw [IsLocalizedModule.map_apply]
    rfl
  · intro h
    obtain ⟨⟨a, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x
    by_cases ha : a ∈ Ideal.span {(d : R)}
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      exact ⟨c, (IsLocalization.mk'_mul_cancel_right c d).symm⟩
    · exfalso
      set abar : R ⧸ Ideal.span {(d : R)} := Ideal.Quotient.mk _ a with habar
      have hne : abar ≠ 0 := by
        rw [habar, Ne, Ideal.Quotient.eq_zero_iff_mem]
        exact ha
      obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R abar hne
      have : P.IsPrime := hP.isPrime
      obtain ⟨y, hy⟩ := h d d.2 P hP
      obtain ⟨⟨r, s⟩, rfl⟩ :=
        IsLocalizedModule.mk'_surjective P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl R) y
      simp only [Function.uncurry_apply_pair, IsLocalizedModule.map_mk'] at hy
      rw [← IsLocalizedModule.mk'_one P.primeCompl
        (LocalizedModule.mkLinearMap P.primeCompl (FractionRing R))] at hy
      rw [IsLocalizedModule.mk'_eq_mk'_iff] at hy
      obtain ⟨u, hu⟩ := hy
      have key : algebraMap R (FractionRing R) ((u : R) * s * a) =
          algebraMap R (FractionRing R) ((u : R) * r * d) := by
        simp only [Submonoid.smul_def, Algebra.smul_def, one_smul, Algebra.linearMap_apply] at hu
        have hu' := congrArg (· * algebraMap R (FractionRing R) (d : R)) hu
        rw [mul_assoc, mul_assoc, IsLocalization.mk'_spec] at hu'
        simp only [map_mul]
        rw [← hu']
        ring
      have heq := IsFractionRing.injective R (FractionRing R) key
      have hmem : (u : R) * s ∈ (⊥ : Submodule R (R ⧸ Ideal.span {(d : R)})).colon {abar} := by
        rw [Submodule.mem_colon_singleton, Submodule.mem_bot, habar, Algebra.smul_def,
          Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, heq]
        exact Ideal.mem_span_singleton'.mpr ⟨(u : R) * r, rfl⟩
      rcases this.mem_or_mem (hle hmem) with hu1 | hs1
      · exact u.2 hu1
      · exact s.2 hs1

