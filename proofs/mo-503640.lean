import OMAStatements.S_mo_503640

/-!
Proof. (1) If `q v ≠ 0` then `ι v` and `ι (a • v)` are generators of `P(V,q)` (they are units since
`ι w · ι w = q w`), and `ι (a • v) · (ι v)⁻¹ = a`, so every scalar unit lies in `P(V,q)`.
(2) Over `𝔽₃` (a spin field: its units are `±1 = ±1²`) with `V` a point and `q = 0`, the group
`P(V,q)` is trivial, so `k₀ˣ = {1}`; this meets every pair `{a, -a}` but is not all of `𝔽₃ˣ`
(the lift `Cl(V,0) → 𝔽₃` of the zero map separates `-1` from `1`).
-/

open OMA.S_mo_503640

theorem OMA.solution : type_of% @OMA.S_mo_503640.main := by
  refine ⟨?_, ?_⟩
  · intro k V _ _ _ q ⟨v, hv⟩
    ext a
    simp only [Set.mem_univ, iff_true]
    -- units from anisotropic vectors
    have hunit : ∀ w : V, q w ≠ 0 → ∃ u : (CliffordAlgebra q)ˣ, (u : CliffordAlgebra q) =
        CliffordAlgebra.ι q w := by
      intro w hw
      refine ⟨⟨CliffordAlgebra.ι q w, algebraMap k _ (q w)⁻¹ * CliffordAlgebra.ι q w, ?_, ?_⟩, rfl⟩
      · rw [← mul_assoc, ← Algebra.commutes, mul_assoc, CliffordAlgebra.ι_sq_scalar, ← map_mul,
          inv_mul_cancel₀ hw, map_one]
      · rw [mul_assoc, CliffordAlgebra.ι_sq_scalar, ← map_mul, inv_mul_cancel₀ hw, map_one]
    obtain ⟨u, hu⟩ := hunit v hv
    have hav : q ((a : k) • v) ≠ 0 := by
      rw [QuadraticMap.map_smul]
      exact mul_ne_zero (mul_ne_zero a.ne_zero a.ne_zero) hv
    obtain ⟨w, hw⟩ := hunit ((a : k) • v) hav
    have hu_mem : u ∈ P q := Subgroup.subset_closure ⟨v, hv, hu⟩
    have hw_mem : w ∈ P q := Subgroup.subset_closure ⟨(a : k) • v, hav, hw⟩
    have heq : scalarUnit q a = w * u⁻¹ := by
      apply Units.ext
      rw [Units.val_mul]
      have h1 : (w : CliffordAlgebra q) = algebraMap k _ (a : k) * (u : CliffordAlgebra q) := by
        rw [hw, hu, map_smul, Algebra.smul_def]
      rw [h1, mul_assoc, Units.mul_inv, mul_one]
      rfl
    show scalarUnit q a ∈ P q
    rw [heq]
    exact (P q).mul_mem hw_mem ((P q).inv_mem hu_mem)
  · refine ⟨ZMod 3, PUnit, inferInstance, inferInstance, inferInstance, 0, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [ZMod.ringChar_zmod_n]; decide
      · decide
    · -- P is trivial
      have hP : P (0 : QuadraticForm (ZMod 3) PUnit) = ⊥ := by
        rw [P, Subgroup.closure_eq_bot_iff]
        rintro u ⟨v, hv, -⟩
        exact absurd rfl hv
      have h1 : (1 : (ZMod 3)ˣ) ∈ kZero (0 : QuadraticForm (ZMod 3) PUnit) := by
        show scalarUnit _ 1 ∈ P _
        rw [scalarUnit, map_one]; exact (P _).one_mem
      have hu : ∀ a : (ZMod 3)ˣ, a = 1 ∨ a = -1 := by decide
      intro a
      rcases hu a with rfl | rfl
      · exact Or.inl h1
      · right; simpa using h1
    · intro hall
      have hm : (-1 : (ZMod 3)ˣ) ∈ kZero (0 : QuadraticForm (ZMod 3) PUnit) := by
        rw [hall]; trivial
      have hP : P (0 : QuadraticForm (ZMod 3) PUnit) = ⊥ := by
        rw [P, Subgroup.closure_eq_bot_iff]
        rintro u ⟨v, hv, -⟩
        exact absurd rfl hv
      have h2 : scalarUnit (0 : QuadraticForm (ZMod 3) PUnit) (-1) = 1 := by
        have := hm
        change scalarUnit _ _ ∈ P _ at this
        rw [hP] at this
        exact Subgroup.mem_bot.1 this
      let L := CliffordAlgebra.lift (0 : QuadraticForm (ZMod 3) PUnit)
        ⟨(0 : PUnit →ₗ[ZMod 3] ZMod 3), fun m => by simp⟩
      have h3 := congrArg (fun u : (CliffordAlgebra (0 : QuadraticForm (ZMod 3) PUnit))ˣ =>
        L (u : CliffordAlgebra _)) h2
      simp only [scalarUnit, Units.coe_map, MonoidHom.coe_coe, Units.val_one, map_one,
        Units.val_neg, map_neg, RingHom.toMonoidHom_eq_coe, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply] at h3
      revert h3
      decide
