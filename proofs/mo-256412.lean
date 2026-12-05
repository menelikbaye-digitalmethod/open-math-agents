import OMAStatements.S_mo_256412
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_256412.main := by
  refine ⟨?_, ?_⟩
  · intro K M _ _ _ F hF hex hN φ i
    let N : Submodule K (F i) := (LinearMap.range φ).comap (F i).subtype
    obtain ⟨s, hs⟩ := (isNoetherian_def.mp (hN i)) N
    have hpre : ∀ g : F i, g ∈ N → ∃ j, ∃ x ∈ F j, φ x = (g : M) := by
      intro g hg
      obtain ⟨x, hx⟩ := hg
      obtain ⟨j, hj⟩ := hex x
      exact ⟨j, x, hj, hx⟩
    classical
    choose! J X hJX using hpre
    refine ⟨s.sup J, ?_⟩
    let P : Submodule K (F i) := ((F (s.sup J)).map φ).comap (F i).subtype
    have hNP : N ≤ P := by
      rw [← hs, Submodule.span_le]
      intro g hg
      have hgN : g ∈ N := by rw [← hs]; exact Submodule.subset_span hg
      obtain ⟨hx, hφ⟩ := hJX g hgN
      exact ⟨X g, hF (Finset.le_sup hg) hx, hφ⟩
    intro m hm hmr
    have : (⟨m, hm⟩ : F i) ∈ N := hmr
    obtain ⟨x, hx, hφ⟩ := hNP this
    exact ⟨x, hx, hφ⟩
  · refine ⟨inferInstance, inferInstance, ?_⟩
    let c0 : Polynomial (Polynomial ℚ) →ₗ[ℚ] Polynomial ℚ :=
      (Polynomial.lcoeff (Polynomial ℚ) 0).restrictScalars ℚ
    let F : ℕ → Submodule ℚ (Polynomial (Polynomial ℚ)) := fun i =>
      if i = 0 then Submodule.span ℚ {1} else (Polynomial.degreeLE ℚ (i : WithBot ℕ)).comap c0
    have hF0 : ∀ x, x ∈ F 0 ↔ ∃ c : ℚ, x = Polynomial.C (Polynomial.C c) := by
      intro x
      show x ∈ Submodule.span ℚ {1} ↔ _
      rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a, by rw [Algebra.smul_def, mul_one, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨c, by rw [Algebra.smul_def, mul_one, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]⟩
    have hFi : ∀ i, i ≠ 0 → ∀ x, x ∈ F i ↔ (x.coeff 0).degree ≤ i := by
      intro i hi x
      simp only [F, if_neg hi, Submodule.mem_comap, Polynomial.mem_degreeLE]
      rfl
    have h0sub : ∀ i x, x ∈ F 0 → x ∈ F i := by
      intro i x hx
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact hx
      obtain ⟨c, rfl⟩ := (hF0 x).1 hx
      rw [hFi i hi.ne']
      simp only [Polynomial.coeff_C_zero]
      exact (Polynomial.degree_C_le).trans (by exact_mod_cast Nat.zero_le i)
    refine ⟨F, ?_, ?_, hF0, ?_, ?_⟩
    · intro i j hij x hx
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact h0sub j x hx
      rw [hFi i hi.ne'] at hx
      rw [hFi j (by omega)]
      exact hx.trans (by exact_mod_cast hij)
    · intro x
      refine ⟨(x.coeff 0).natDegree + 1, ?_⟩
      rw [hFi _ (by omega)]
      exact (Polynomial.degree_le_natDegree).trans (by exact_mod_cast Nat.le_succ _)
    · intro i j x hx y hy
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · obtain ⟨c, rfl⟩ := (hF0 x).1 hx
        rw [zero_add]
        have : Polynomial.C (Polynomial.C c) * y = c • y := by
          rw [Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]
        rw [this]; exact (F j).smul_mem c hy
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · obtain ⟨c, rfl⟩ := (hF0 y).1 hy
        rw [add_zero]
        have : x * Polynomial.C (Polynomial.C c) = c • x := by
          rw [mul_comm]; rw [Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]
        rw [this]; exact (F i).smul_mem c hx
      rw [hFi i hi.ne'] at hx
      rw [hFi j hj.ne'] at hy
      rw [hFi (i+j) (by omega), Polynomial.mul_coeff_zero]
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have := add_le_add hx hy
      exact this.trans (by push_cast; exact le_rfl)
    · intro j
      refine ⟨Polynomial.X * Polynomial.C (Polynomial.X ^ (j+1)), ?_, ⟨_, rfl⟩, ?_⟩
      · rw [hFi 1 one_ne_zero]
        simp
      · intro x hx hX
        have hx' : x = Polynomial.C (Polynomial.X ^ (j+1)) :=
          mul_left_cancel₀ Polynomial.X_ne_zero hX
        subst hx'
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · obtain ⟨c, hc⟩ := (hF0 _).1 hx
          have := congrArg (fun q : Polynomial (Polynomial ℚ) => (q.coeff 0).natDegree) hc
          simp only [Polynomial.coeff_C_zero, Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at this
          omega
        · rw [hFi j hj.ne'] at hx
          simp only [Polynomial.coeff_C_zero, Polynomial.degree_X_pow] at hx
          exact absurd hx (by exact_mod_cast (show ¬ (j+1 ≤ j) by omega))
