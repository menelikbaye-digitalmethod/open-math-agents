import OMAStatements.S_mo_512823

open NumberField Module OMA.S_mo_512823

namespace OMA.X_mo_512823

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable (b : Basis (Fin 2) F K)

theorem coefficient_one (hb : b 0 = 1) : coefficient b 1 = 0 := by
  change b.repr (1 : K) 1 = 0
  rw [← hb, b.repr_self]
  simp

theorem coefficient_kernel (hb : b 0 = 1) {x : 𝓞 K} (hx : coefficient b x = 0) :
    ∃ a : 𝓞 F, a • (1 : 𝓞 K) = x := by
  change b.repr (x : K) 1 = 0 at hx
  let c := b.repr (x : K) 0
  have hc : algebraMap F K c = (x : K) := by
    simpa [Fin.sum_univ_two, hx, hb, Algebra.smul_def, c] using b.sum_repr (x : K)
  have hi : IsIntegral ℤ c := (isIntegral_algebraMap_iff (algebraMap F K).injective).mp
    (hc.symm ▸ x.isIntegral_coe)
  refine ⟨⟨c, hi⟩, RingOfIntegers.ext ?_⟩
  change algebraMap F K c * 1 = (x : K)
  simpa only [mul_one] using hc

variable [NumberField F] [NumberField K]

theorem coefficient_nonzero : ∃ x : 𝓞 K, coefficient b x ≠ 0 := by
  by_contra! h
  have hmap : (b.coord 1).restrictScalars ℚ = 0 := by
    apply (integralBasis K).ext
    intro i
    rw [integralBasis_apply]
    exact h (RingOfIntegers.basis K i)
  have hzero := LinearMap.congr_fun hmap (b 1)
  simp [Basis.coord_apply] at hzero

theorem principal_of_basis (hb : b 0 = 1) (e : Basis (Fin 2) (𝓞 F) (𝓞 K)) :
    (LinearMap.range (coefficient b)).IsPrincipal := by
  let a := e.repr 1 0
  let d := e.repr 1 1
  let u := e.repr (e 0 * e 0) 0
  let v := e.repr (e 1 * e 0) 0
  have he (x : 𝓞 K) : e.repr x 0 • e 0 + e.repr x 1 • e 1 = x := by
    simpa only [Fin.sum_univ_two] using e.sum_repr x
  have hone : a • e 0 + d • e 1 = 1 := he 1
  have hun : a * u + d * v = 1 := by
    have hh : a • (e 0 * e 0) + d • (e 1 * e 0) = e 0 := by
      rw [← smul_mul_assoc, ← smul_mul_assoc, ← add_mul, hone, one_mul]
    simpa [u, v, Basis.coord_apply] using congrArg (e.coord 0) hh
  let p := coefficient b (e 0)
  let q := coefficient b (e 1)
  have hlin : (a : F) * p + (d : F) * q = 0 := by
    have hz := congrArg (coefficient b) hone
    simp only [map_add, map_smul, coefficient_one b hb] at hz
    exact hz
  have hunit : (a : F) * (u : F) + (d : F) * (v : F) = 1 := by
    exact_mod_cast congrArg (algebraMap (𝓞 F) F) hun
  let g := u • q - v • p
  have hg : g ∈ LinearMap.range (coefficient b) :=
    ⟨u • e 1 - v • e 0, by simp [g, p, q]⟩
  have hp : p ∈ Submodule.span (𝓞 F) {g} := by
    apply Submodule.mem_span_singleton.mpr
    refine ⟨-d, ?_⟩
    simp only [g, Algebra.smul_def, map_neg]
    linear_combination p * hunit - (u : F) * hlin
  have hq : q ∈ Submodule.span (𝓞 F) {g} := by
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a, ?_⟩
    simp only [g, Algebra.smul_def]
    linear_combination q * hunit - (v : F) * hlin
  refine ⟨g, le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg))⟩
  rintro _ ⟨x, rfl⟩
  rw [← he x, map_add, map_smul, map_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hp) (Submodule.smul_mem _ _ hq)

theorem basis_of_principal (hb : b 0 = 1) (h : (LinearMap.range (coefficient b)).IsPrincipal) :
    Nonempty (Basis (Fin 2) (𝓞 F) (𝓞 K)) := by
  obtain ⟨g, hg⟩ := h.principal
  have hmem : g ∈ LinearMap.range (coefficient b) := hg ▸ Submodule.mem_span_singleton_self g
  obtain ⟨y, hy⟩ := hmem
  have hne : g ≠ 0 := by
    intro hzero
    obtain ⟨x, hx⟩ := coefficient_nonzero b
    have hx' : coefficient b x ∈ LinearMap.range (coefficient b) := ⟨x, rfl⟩
    simp [hg, hzero, hx] at hx'
  let w : Fin 2 → 𝓞 K := ![1, y]
  have hli : LinearIndependent (𝓞 F) w := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    change ∑ j, f j • w j = 0 at hf
    simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one] at hf
    have hz := congrArg (coefficient b) hf
    have hf1 : f 1 = 0 := by
      simp only [map_add, map_smul, map_zero, coefficient_one b hb, smul_zero, zero_add, hy] at hz
      simpa [Algebra.smul_def, hne] using hz
    rw [hf1, zero_smul, add_zero] at hf
    have hf0 : f 0 = 0 := by
      have hh : algebraMap F K (f 0 : F) = 0 := by
        simpa [Algebra.smul_def] using congrArg (algebraMap (𝓞 K) K) hf
      simpa using hh
    fin_cases i <;> assumption
  refine ⟨Basis.mk hli ?_⟩
  intro x _
  have hx : coefficient b x ∈ Submodule.span (𝓞 F) {g} := hg ▸ ⟨x, rfl⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
  have hk : coefficient b (x - r • y) = 0 := by simp [hy, hr]
  obtain ⟨s, hs⟩ := coefficient_kernel b hb hk
  rw [sub_eq_iff_eq_add.mp hs.symm]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

end OMA.X_mo_512823

theorem OMA.solution : type_of% @OMA.S_mo_512823.main := by
  intro K _ _ _ _ _ F _ b hb
  exact ⟨fun ⟨e⟩ => X_mo_512823.principal_of_basis b hb e, X_mo_512823.basis_of_principal b hb⟩
