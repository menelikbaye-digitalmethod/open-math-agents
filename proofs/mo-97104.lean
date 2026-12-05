import OMAStatements.S_mo_97104

namespace OMA.P_mo_97104

open OMA.S_mo_97104

open scoped Pointwise

theorem main :
    ∀ (A : Type*) [CommRing A] [IsDomain A] (m : ℕ) (f g : Fin m → A),
      let I := Ideal.span (Set.range f)
      let J := Ideal.span (Set.range g)
      (∀ i, f i - g i ∈ I ^ 2) →
      ∃ r : A, r - 1 ∈ I ∧ (I ≠ ⊤ ∨ J ≠ ⊥ → r ≠ 0) ∧
        I.map (algebraMap A (Localization.Away r)) =
          J.map (algebraMap A (Localization.Away r)) := by
  intro A _ _ m f g I J hd
  have fi (i) : f i ∈ I := Ideal.subset_span (Set.mem_range_self i)
  have gi (i) : g i ∈ J := Ideal.subset_span (Set.mem_range_self i)
  have hJI : J ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have h := I.sub_mem (fi i) (Ideal.pow_le_self (by decide : 2 ≠ 0) (hd i))
    simpa using h
  have hgen : I ≤ J ⊔ I • I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have h : f i - g i ∈ I • I := by simpa [Ideal.smul_eq_mul, pow_two] using hd i
    simpa using (J ⊔ I • I).add_mem ((show I • I ≤ J ⊔ I • I from le_sup_right) h) ((show J ≤ J ⊔ I • I from le_sup_left) (gi i))
  obtain ⟨r, hr, hmul⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (N' := I) (Submodule.fg_span (Set.finite_range f)) le_rfl hgen
  by_cases exc : I = ⊤ ∧ J ≠ ⊥
  · obtain ⟨z, hz, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot exc.2
    refine ⟨z, by simp [exc.1], fun _ => hn, ?_⟩
    have hunit : IsUnit (algebraMap A (Localization.Away z) z) :=
      IsLocalization.Away.algebraMap_isUnit z
    have htop : J.map (algebraMap A (Localization.Away z)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hz) hunit
    rw [htop, exc.1, Ideal.map_top]
  refine ⟨r, hr, ?_, le_antisymm ?_ (Ideal.map_mono hJI)⟩
  · intro h hzero
    subst r
    have ht : I = ⊤ := (Ideal.eq_top_iff_one I).mpr (by simpa using I.neg_mem hr)
    exact h.elim (fun hn => hn ht) (fun hn => exc ⟨ht, hn⟩)
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    rw [Ideal.mem_comap]
    apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.Away.algebraMap_isUnit r)).mp
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (hmul (Submodule.smul_mem_pointwise_smul x r I hx))

end OMA.P_mo_97104

theorem OMA.solution : type_of% @OMA.S_mo_97104.main := OMA.P_mo_97104.main
