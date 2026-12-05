import OMAStatements.S_mo_334839

open scoped TensorProduct

namespace OMAProof334839

abbrev F2 := ZMod 2
abbrev A2 := DualNumber (ZMod 2)
abbrev K4 := GaloisField 2 2

instance : Module.Finite F2 A2 := inferInstanceAs (Module.Finite (ZMod 2) (ZMod 2 × ZMod 2))

/-- The map sending eps to c times eps, as an F2-algebra map into the base change. -/
noncomputable def epsMap (c : K4) : A2 →ₐ[F2] K4 ⊗[F2] A2 :=
  DualNumber.lift ⟨(Algebra.ofId F2 (K4 ⊗[F2] A2), c ⊗ₜ DualNumber.eps), by
    refine ⟨?_, fun a => (Algebra.commutes a (c ⊗ₜ[F2] DualNumber.eps)).symm⟩
    show (c ⊗ₜ[F2] DualNumber.eps) * (c ⊗ₜ[F2] DualNumber.eps) = (0 : K4 ⊗[F2] A2)
    rw [Algebra.TensorProduct.tmul_mul_tmul, DualNumber.eps_mul_eps, TensorProduct.tmul_zero]⟩

/-- Its K4-linear extension. -/
noncomputable def psi (c : K4) : K4 ⊗[F2] A2 →ₐ[K4] K4 ⊗[F2] A2 :=
  AlgHom.liftEquiv F2 K4 A2 (K4 ⊗[F2] A2) (epsMap c)

lemma psi_tmul_eps (c k : K4) :
    psi c (k ⊗ₜ DualNumber.eps) = (k * c) ⊗ₜ DualNumber.eps := by
  simp only [psi, AlgHom.liftEquiv_tmul, epsMap, DualNumber.lift_apply_eps]
  rw [TensorProduct.smul_tmul', smul_eq_mul]

lemma psi_comp (c d : K4) (h : c * d = 1) : (psi d).comp (psi c) = AlgHom.id K4 _ := by
  apply Algebra.TensorProduct.ext_ring
  apply DualNumber.algHom_ext
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply, AlgHom.coe_id, id_eq]
  rw [psi_tmul_eps, psi_tmul_eps, one_mul, h]

noncomputable def psiEquiv (c : K4) (hc : c ≠ 0) : K4 ⊗[F2] A2 ≃ₐ[K4] K4 ⊗[F2] A2 :=
  AlgEquiv.ofAlgHom (psi c) (psi c⁻¹) (psi_comp c⁻¹ c (inv_mul_cancel₀ hc))
    (psi_comp c c⁻¹ (mul_inv_cancel₀ hc))

lemma psiEquiv_apply (c : K4) (hc : c ≠ 0) (x : K4 ⊗[F2] A2) :
    psiEquiv c hc x = psi c x := rfl

/-- The linear map s(a + b eps) = b. -/
def s : A2 →ₗ[F2] F2 := TrivSqZeroExt.sndHom (ZMod 2) (ZMod 2)

lemma s_apply (x : A2) : s x = x.snd := rfl

lemma nondegL : ∀ x : A2, (∀ y : A2, s (x * y) = 0) → x = 0 := by
  intro x hx
  have h1 := hx 1
  have h2 := hx DualNumber.eps
  simp only [s_apply, mul_one] at h1
  simp only [s_apply, TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps] at h2
  simp at h2
  exact TrivSqZeroExt.ext h2 h1

lemma nondegR : ∀ y : A2, (∀ x : A2, s (x * y) = 0) → y = 0 := by
  intro y hy
  exact nondegL y (fun x => by rw [mul_comm]; exact hy x)

lemma inv : ∀ φ : A2 ≃ₐ[F2] A2, s.comp φ.toLinearMap = s := by
  intro φ
  have he : φ DualNumber.eps = DualNumber.eps := by
    set e := φ DualNumber.eps with he_def
    have h2 : e * e = 0 := by
      rw [he_def, ← map_mul, DualNumber.eps_mul_eps, map_zero]
    have hne : e ≠ 0 := by
      rw [he_def]
      intro h0
      have h3 : (DualNumber.eps : A2) = 0 := φ.injective (by rw [h0, map_zero])
      have h4 := congrArg TrivSqZeroExt.snd h3
      simp only [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h4
      exact one_ne_zero h4
    have hf : e.fst = 0 := by
      have h5 := congrArg TrivSqZeroExt.fst h2
      simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_zero] at h5
      exact mul_self_eq_zero.mp h5
    have hs : e.snd = 1 := by
      have h6 : e.snd ≠ 0 := fun h0 => hne (TrivSqZeroExt.ext hf h0)
      have key : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
      exact key _ h6
    exact TrivSqZeroExt.ext (by rw [hf, DualNumber.fst_eps]) (by rw [hs, DualNumber.snd_eps])
  have hφ : (φ : A2 →ₐ[F2] A2) = AlgHom.id F2 A2 := DualNumber.algHom_ext (by simpa using he)
  have hx : ∀ x, φ x = x := fun x => by
    have h7 := AlgHom.congr_fun hφ x
    simpa using h7
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply, hx]

lemma exists_c : ∃ c : K4, c ≠ 0 ∧ c ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have hsurj : Function.Surjective (fun b : Bool => if b then (1 : K4) else 0) := by
    intro c
    by_cases h0 : c = 0
    · exact ⟨false, by simp [h0]⟩
    · exact ⟨true, by simp [hcon c h0]⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  rw [GaloisField.card 2 2 (by norm_num)] at hle
  simp at hle

end OMAProof334839

open OMAProof334839 in
theorem OMA.solution : type_of% @OMA.S_mo_334839.main := by
  intro h
  obtain ⟨c, hc0, hc1⟩ := exists_c
  have hψ := h F2 A2 s nondegL nondegR inv K4 (psiEquiv c hc0)
  have h1 := LinearMap.congr_fun hψ ((1 : K4) ⊗ₜ DualNumber.eps)
  have h2 : psiEquiv c hc0 ((1 : K4) ⊗ₜ[F2] DualNumber.eps) = c ⊗ₜ DualNumber.eps := by
    rw [psiEquiv_apply, psi_tmul_eps, one_mul]
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply, h2,
    LinearMap.baseChange_tmul, s_apply, DualNumber.snd_eps] at h1
  have h3 := congrArg (TensorProduct.rid F2 K4) h1
  simp only [TensorProduct.rid_tmul, one_smul] at h3
  exact hc1 h3
