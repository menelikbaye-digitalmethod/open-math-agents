import OMAStatements.S_mo_433241

open Set

theorem OMA.solution : type_of% @OMA.S_mo_433241.main := by
  intro n γ
  dsimp only
  let S := range γ
  let H := convexHull ℝ S
  have sub : S ⊆ H := subset_convexHull ℝ S
  have hcv : Convex ℝ H := convex_convexHull ℝ S
  let P := ∃ K : Set (Fin n → ℝ), Convex ℝ K ∧
    (interior K).Nonempty ∧ S ⊆ frontier K
  let Q := ∀ x ∈ S, ∃ f : (Fin n → ℝ) →L[ℝ] ℝ, f ≠ 0 ∧ ∀ y ∈ S, f y ≤ f x
  change (P ↔ S ⊆ frontier H) ∧ (P ↔ Q)
  have pq : P → Q := by
    rintro ⟨K, hK, hi, hSK⟩ x hx
    obtain ⟨f, hf, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point
      hK (hSK hx).2 hi
    refine ⟨f, hf, fun y hy => ?_⟩
    have hcl : closure K ⊆ {z | f z ≤ f x} :=
      closure_minimal (fun z hz => hmax z hz) (isClosed_le f.continuous continuous_const)
    exact hcl (hSK hy).1
  have qh : Q → S ⊆ frontier H := by
    intro h x hx
    obtain ⟨f, hf, hmax⟩ := h x hx
    have sur : Function.Surjective f := f.toLinearMap.surjective
      (fun he => hf (ContinuousLinearMap.ext fun z => LinearMap.congr_fun he z))
    have hhalf : H ⊆ f ⁻¹' Iic (f x) :=
      convexHull_min (fun y hy => hmax y hy) ((convex_Iic _).linear_preimage f.toLinearMap)
    refine ⟨subset_closure (sub hx), fun hi => ?_⟩
    have hlt := interior_mono hhalf hi
    rw [f.interior_preimage sur, interior_Iic] at hlt
    exact (lt_irrefl (f x)) hlt
  have hp : S ⊆ frontier H → P := by
    intro h
    by_cases hi : (interior H).Nonempty
    · exact ⟨H, hcv, hi, h⟩
    let A := affineSpan ℝ S
    let x := γ (1 : Circle)
    have hx : x ∈ A := subset_affineSpan ℝ S ⟨_, rfl⟩
    have hA : A ≠ ⊤ := fun he => hi (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr he)
    have hdir : A.direction < ⊤ := lt_top_iff_ne_top.mpr fun he =>
      hA ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x, hx⟩).mp he)
    obtain ⟨l, hl, hker⟩ := A.direction.exists_le_ker_of_lt_top hdir
    let f : (Fin n → ℝ) →L[ℝ] ℝ := ⟨l, l.continuous_of_finiteDimensional⟩
    have sur : Function.Surjective f := l.surjective hl
    refine ⟨f ⁻¹' Iic (f x), (convex_Iic _).linear_preimage l, ?_, ?_⟩
    · rw [f.interior_preimage sur, interior_Iic]
      obtain ⟨z, hz⟩ := sur (f x - 1)
      exact ⟨z, show f z < f x by rw [hz]; linarith⟩
    · intro y hy
      have hmem := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hy) hx
      have hdiff : l (y - x) = 0 := hker hmem
      have he : f y = f x := sub_eq_zero.mp ((map_sub l y x) ▸ hdiff)
      rw [f.frontier_preimage sur, frontier_Iic]
      exact he
  exact ⟨⟨fun p => qh (pq p), hp⟩, ⟨pq, fun q => hp (qh q)⟩⟩
