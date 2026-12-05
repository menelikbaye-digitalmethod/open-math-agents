import OMAStatements.S_mo_282560

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_282560.main := by
  intro A _ _ _
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, hxy⟩ C hC hmul
    -- positive elements pairwise commute
    have hpos : ∀ a b : A, 0 ≤ a → 0 ≤ b → a * b = b * a := by
      intro a b ha hb
      have h0 : 0 ≤ a * b := by
        have := hmul (a ⊗ₜ[ℂ] b) (hC a b ha hb)
        rwa [LinearMap.mul'_apply] at this
      have hsa : IsSelfAdjoint (a * b) := IsSelfAdjoint.of_nonneg h0
      have hs := hsa.star_eq
      rw [star_mul, (IsSelfAdjoint.of_nonneg ha).star_eq,
        (IsSelfAdjoint.of_nonneg hb).star_eq] at hs
      exact hs.symm
    -- every element commutes with every positive element
    have h1 : ∀ z b : A, 0 ≤ b → z * b = b * z := by
      intro z b hb
      have hz : z ∈ Submodule.span ℂ {a : A | 0 ≤ a} := by
        rw [CStarAlgebra.span_nonneg]; exact Submodule.mem_top
      induction hz using Submodule.span_induction with
      | mem a ha => exact hpos a b ha hb
      | zero => simp
      | add u v _ _ hu hv => rw [add_mul, mul_add, hu, hv]
      | smul c u _ hu => rw [smul_mul_assoc, mul_smul_comm, hu]
    -- hence everything commutes
    have h2 : ∀ z w : A, z * w = w * z := by
      intro z w
      have hw : w ∈ Submodule.span ℂ {a : A | 0 ≤ a} := by
        rw [CStarAlgebra.span_nonneg]; exact Submodule.mem_top
      induction hw using Submodule.span_induction with
      | mem a ha => exact h1 z a ha
      | zero => simp
      | add u v _ _ hu hv => rw [add_mul, mul_add, hu, hv]
      | smul c u _ hu => rw [smul_mul_assoc, mul_smul_comm, hu]
    exact hxy (h2 x y)
  · intro hcomm t ht
    induction ht using AddSubmonoid.closure_induction with
    | mem t ht =>
      obtain ⟨a, b, ha, hb, rfl⟩ := ht
      rw [LinearMap.mul'_apply]
      have hc := star_left_conjugate_nonneg hb (CFC.sqrt a)
      rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)).star_eq, mul_assoc,
        hcomm b (CFC.sqrt a), ← mul_assoc, CFC.sqrt_mul_sqrt_self a ha] at hc
      exact hc
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact add_nonneg hu hv
