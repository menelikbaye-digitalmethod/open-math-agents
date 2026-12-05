import OMAStatements.S_mo_253989
import Mathlib

namespace OMA.MO253989

open Topology

theorem sol : type_of% @OMA.S_mo_253989.main := by
  intro 𝕜 _ X _ _ _ A U b x₀ _hA hU hb hx₀ _hinj ⟨S, hS⟩
  set L : X →L[𝕜] X := fderiv 𝕜 b (x₀ : X) with hL
  -- the conjugated map
  set G : X → X := fun y => (A x₀ + y - L (S y)) + b ((x₀ : X) + S y) with hG
  have hbx : AnalyticAt 𝕜 b ((x₀ : X) + S 0) := by simpa using hb _ hx₀
  have hGan : AnalyticAt 𝕜 G 0 := by
    have h1 : AnalyticAt 𝕜 (fun y : X => A x₀ + y - L (S y)) 0 :=
      (analyticAt_const.add analyticAt_id).sub ((L.comp S).analyticAt 0)
    have h2 : AnalyticAt 𝕜 (fun y : X => (x₀ : X) + S y) 0 :=
      analyticAt_const.add (S.analyticAt 0)
    have h3 : AnalyticAt 𝕜 (fun y : X => b ((x₀ : X) + S y)) 0 :=
      AnalyticAt.comp (f := fun y : X => (x₀ : X) + S y) (g := b) hbx h2
    exact h1.add h3
  have hbd : HasFDerivAt b L ((x₀ : X) + S 0) := by
    simpa [hL] using (hb _ hx₀).differentiableAt.hasFDerivAt
  have hGd : HasFDerivAt G (ContinuousLinearMap.id 𝕜 X) 0 := by
    have h2 : HasFDerivAt (fun y : X => (x₀ : X) + S y) S 0 :=
      (S.hasFDerivAt).const_add _
    have h3 : HasFDerivAt (fun y : X => b ((x₀ : X) + S y)) (L.comp S) 0 :=
      HasFDerivAt.comp (g := b) 0 hbd h2
    have h1 : HasFDerivAt (fun y : X => A x₀ + y - L (S y))
        (ContinuousLinearMap.id 𝕜 X - L.comp S) 0 :=
      ((hasFDerivAt_id (𝕜 := 𝕜) (0 : X)).const_add _).sub ((L.comp S).hasFDerivAt)
    have h4 : HasFDerivAt G (ContinuousLinearMap.id 𝕜 X - L.comp S + L.comp S) 0 := h1.fun_add h3
    simpa using h4
  have hGfd : fderiv 𝕜 G 0 = ((ContinuousLinearEquiv.refl 𝕜 X : X ≃L[𝕜] X) : X →L[𝕜] X) := by
    rw [hGd.fderiv]; rfl
  have hstrict : HasStrictFDerivAt G
      ((ContinuousLinearEquiv.refl 𝕜 X : X ≃L[𝕜] X) : X →L[𝕜] X) 0 := by
    have := hGan.hasStrictFDerivAt
    rwa [hGfd] at this
  set R : OpenPartialHomeomorph X X := hstrict.toOpenPartialHomeomorph G with hR
  have hRcoe : (R : X → X) = G := rfl
  have h0src : (0 : X) ∈ R.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hG0 : G 0 = A x₀ + b (x₀ : X) := by simp [hG]
  have hsymm_an : AnalyticAt 𝕜 R.symm (G 0) :=
    R.analyticAt_symm' (i := ContinuousLinearEquiv.refl 𝕜 X) h0src hGan hGfd
  have hsymm0 : R.symm (G 0) = 0 := R.left_inv h0src
  set Ψ : X → X := fun z => (x₀ : X) + S (R.symm z) with hΨ
  have hΨan : AnalyticAt 𝕜 Ψ (G 0) :=
    analyticAt_const.add ((S.analyticAt _).comp hsymm_an)
  have hΨ0 : Ψ (G 0) = x₀ := by simp [hΨ, hsymm0]
  have hnhds : {z | AnalyticAt 𝕜 Ψ z ∧ z ∈ R.target ∧ Ψ z ∈ U} ∈ 𝓝 (G 0) := by
    have e1 : ∀ᶠ z in 𝓝 (G 0), AnalyticAt 𝕜 Ψ z := hΨan.eventually_analyticAt
    have e2 : ∀ᶠ z in 𝓝 (G 0), z ∈ R.target :=
      R.open_target.mem_nhds (R.map_source h0src)
    have e3 : ∀ᶠ z in 𝓝 (G 0), Ψ z ∈ U := by
      have : U ∈ 𝓝 (Ψ (G 0)) := by rw [hΨ0]; exact hU.mem_nhds hx₀
      exact hΨan.continuousAt this
    filter_upwards [e1, e2, e3] with z h1 h2 h3 using ⟨h1, h2, h3⟩
  refine ⟨interior {z | AnalyticAt 𝕜 Ψ z ∧ z ∈ R.target ∧ Ψ z ∈ U}, Ψ, isOpen_interior, ?_, ?_, ?_⟩
  · rw [← hG0]; exact mem_interior_iff_mem_nhds.mpr hnhds
  · intro z hz
    exact (interior_subset hz).1
  · intro z hz
    obtain ⟨_, hzt, hzU⟩ := interior_subset hz
    obtain ⟨hmem, hSw⟩ := hS (R.symm z)
    have hdom : Ψ z ∈ A.domain := A.domain.add_mem x₀.2 hmem
    refine ⟨hdom, hzU, ?_⟩
    have hsplit : (⟨Ψ z, hdom⟩ : A.domain) = x₀ + ⟨S (R.symm z), hmem⟩ := by
      apply Subtype.ext; simp [hΨ]
    have hAadd : A ⟨Ψ z, hdom⟩ = A x₀ + A ⟨S (R.symm z), hmem⟩ := by
      rw [hsplit, A.map_add]
    have hAS : A ⟨S (R.symm z), hmem⟩ = R.symm z - L (S (R.symm z)) := by
      rw [eq_sub_iff_add_eq]; exact hSw
    have hGz : G (R.symm z) = z := R.right_inv hzt
    rw [hAadd, hAS]
    conv_rhs => rw [← hGz]
    simp only [hG, hΨ]
    abel

end OMA.MO253989

theorem OMA.solution : type_of% @OMA.S_mo_253989.main := OMA.MO253989.sol
