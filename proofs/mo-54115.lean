import OMAStatements.S_mo_54115

open PowerSeries Algebra.TensorProduct

noncomputable instance : Algebra ℝ⟦X⟧ ℂ⟦X⟧ := (map Complex.ofRealHom).toAlgebra

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_54115.main) := by
  intro h
  have l := map.isLocalHom Complex.ofRealHom
  have := h ℝ⟦X⟧ ℂ⟦X⟧ ℂ⟦X⟧ l l
  let i : ℂ⟦X⟧ := C Complex.I
  let σ : ℂ⟦X⟧ →ₐ[ℝ⟦X⟧] ℂ⟦X⟧ :=
    { map (starRingEnd ℂ) with commutes' := fun r => by ext; simp [RingHom.algebraMap_toAlgebra] }
  have n (f : TensorProduct ℝ⟦X⟧ ℂ⟦X⟧ ℂ⟦X⟧ →ₐ[ℝ⟦X⟧] ℂ⟦X⟧) x (hx : f x = 0) : x ∈ nonunits _ :=
    fun hu => by simpa [hx] using hu.map f
  refine IsLocalRing.nonunits_add (n (lmul' _) (1 + i ⊗ₜ i) ?_) (n (productMap (.id _ _) σ) (1 - i ⊗ₜ i) ?_) ?_
  · simp [i, ← map_mul]
  · simp [σ, i, ← map_mul]
  · rw [add_add_sub_cancel, one_add_one_eq_two, ← map_ofNat (algebraMap ℝ⟦X⟧ (TensorProduct ℝ⟦X⟧ ℂ⟦X⟧ ℂ⟦X⟧))]
    exact (isUnit_iff_constantCoeff.2 (by rw [map_ofNat]; norm_num)).map _
