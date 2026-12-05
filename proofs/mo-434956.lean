import OMAStatements.S_mo_434956

namespace OMA.P_mo_434956

open OMA.S_mo_434956

universe u v

/-- A `C¹` straightening map `Ψ : E → E` with derivative the identity at `a`, such that `Ψ x`
lies in the kernel of `f'` exactly when `f x = f a`. -/
theorem key {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (a : E) (f' : E →L[ℝ] F) (hf' : HasFDerivAt f f' a)
    (hsurj : Function.Surjective f')
    (hker : (LinearMap.ker (f' : E →ₗ[ℝ] F)).ClosedComplemented) :
    ∃ Ψ : E → E, ContDiff ℝ 1 Ψ ∧ HasFDerivAt Ψ (ContinuousLinearMap.id ℝ E) a ∧ Ψ a = 0 ∧
      ∀ x, (Ψ x ∈ LinearMap.ker (f' : E →ₗ[ℝ] F) ↔ f x = f a) := by
  obtain ⟨P, hP⟩ := hker
  have hrange : LinearMap.range (f' : E →ₗ[ℝ] F) = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hPr : LinearMap.range (P : E →ₗ[ℝ] LinearMap.ker (f' : E →ₗ[ℝ] F)) = ⊤ :=
    LinearMap.range_eq_of_proj hP
  have hc : IsCompl (LinearMap.ker (f' : E →ₗ[ℝ] F))
      (LinearMap.ker (P : E →ₗ[ℝ] LinearMap.ker (f' : E →ₗ[ℝ] F))) :=
    LinearMap.isCompl_of_proj hP
  let e : E ≃L[ℝ] F × LinearMap.ker (f' : E →ₗ[ℝ] F) :=
    ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl f' P hrange hPr hc
  have he : ∀ x, e x = (f' x, P x) := fun x =>
    ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl_apply hrange hPr hc x
  have hy : ∀ y : F × LinearMap.ker (f' : E →ₗ[ℝ] F), f' (e.symm y) = y.1 := by
    intro y
    have := congrArg Prod.fst (he (e.symm y))
    rw [ContinuousLinearEquiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨fun x => e.symm (f x - f a, P (x - a)), ?_, ?_, ?_, ?_⟩
  · exact e.symm.contDiff.comp
      ((hf.sub contDiff_const).prodMk (P.contDiff.comp (contDiff_id.sub contDiff_const)))
  · have h2 : HasFDerivAt (fun x => f x - f a) f' a := hf'.sub_const (f a)
    have h3 : HasFDerivAt (fun x => P (x - a)) P a := by
      have h := (P.hasFDerivAt (x := a)).sub_const (P a)
      simpa [map_sub] using h
    have h4 := e.symm.hasFDerivAt.comp a (h2.prodMk h3)
    have hder : (e.symm : F × LinearMap.ker (f' : E →ₗ[ℝ] F) →L[ℝ] E).comp (f'.prod P) =
        ContinuousLinearMap.id ℝ E := by
      ext x
      have := e.symm_apply_apply x
      rw [he] at this
      simpa using this
    rw [hder] at h4
    exact h4
  · simp
  · intro x
    constructor
    · intro h
      have h0 : f' (e.symm (f x - f a, P (x - a))) = 0 := LinearMap.mem_ker.1 h
      rw [hy] at h0
      exact sub_eq_zero.1 h0
    · intro h
      have h1 : e.symm (f x - f a, P (x - a)) =
          ((P (x - a) : LinearMap.ker (f' : E →ₗ[ℝ] F)) : E) := by
        rw [h, sub_self]
        apply e.symm_apply_eq.2
        rw [he]
        have hk : f' ((P (x - a) : LinearMap.ker (f' : E →ₗ[ℝ] F)) : E) = 0 :=
          LinearMap.mem_ker.1 (P (x - a)).2
        rw [hk, hP]
      show e.symm (f x - f a, P (x - a)) ∈ _
      rw [h1]
      exact (P (x - a)).2

/-- Turn a `C¹` map with derivative the identity at `a` into a `C¹` chart. -/
theorem chart {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Ψ : E → E) (hΨ : ContDiff ℝ 1 Ψ) (a : E)
    (hΨ' : HasFDerivAt Ψ (ContinuousLinearMap.id ℝ E) a) :
    ∃ φ : OpenPartialHomeomorph E E, (⇑φ = Ψ) ∧ a ∈ φ.source ∧ ContDiffOn ℝ 1 φ φ.source ∧
      ContDiffOn ℝ 1 φ.symm φ.target ∧ φ a ∈ φ.target ∧
      HasFDerivAt φ.symm (ContinuousLinearMap.id ℝ E) (φ a) := by
  have h1 : (1 : WithTop ℕ∞) ≠ 0 := by simp
  have h2 : (1 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  have hΨ'' : HasFDerivAt Ψ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) a := hΨ'
  let φ₀ : OpenPartialHomeomorph E E :=
    (hΨ.contDiffAt (x := a)).toOpenPartialHomeomorph Ψ hΨ'' h1
  have ha0 : a ∈ φ₀.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ h1
  have ha0' : φ₀ a ∈ φ₀.target := φ₀.map_source ha0
  have hsymm_a : φ₀.symm (φ₀ a) = a := φ₀.left_inv ha0
  have hΨφ : (φ₀ : E → E) = Ψ := rfl
  have hd0 : HasFDerivAt φ₀ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      (φ₀.symm (φ₀ a)) := by rw [hsymm_a]; exact hΨ''
  have hsymm_cd : ContDiffAt ℝ 1 φ₀.symm (φ₀ a) :=
    φ₀.contDiffAt_symm ha0' hd0 (by rw [hsymm_a]; exact hΨ.contDiffAt)
  refine ⟨φ₀.restrContDiff ℝ 1 h2, hΨφ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrContDiff_source]
    exact ⟨ha0, hΨ.contDiffAt, hsymm_cd⟩
  · exact φ₀.contDiffOn_restrContDiff_source ℝ h2
  · exact φ₀.contDiffOn_restrContDiff_target ℝ h2
  · rw [OpenPartialHomeomorph.restrContDiff_target]
    refine ⟨ha0', hsymm_cd, ?_⟩
    show ContDiffAt ℝ 1 φ₀ (φ₀.symm (φ₀ a))
    rw [hsymm_a]
    exact hΨ.contDiffAt
  · exact φ₀.hasFDerivAt_symm ha0' hd0

/-! Controls for the definitions of the statement. -/

end OMA.P_mo_434956

theorem OMA.solution : type_of% @OMA.S_mo_434956.main := by
  intro E _ _ _ F _ _ _ f a hf hsurj hker
  have hfa : HasFDerivAt f (fderiv ℝ f a) a := (hf.differentiable (by simp) a).hasFDerivAt
  obtain ⟨Ψ, hΨ, hΨ', hΨa, hΨK⟩ :=
    OMA.P_mo_434956.key f hf a (fderiv ℝ f a) hfa hsurj hker
  obtain ⟨φ, hφΨ, haφ, hφ1, hφ2, hφt, hφ3⟩ := OMA.P_mo_434956.chart Ψ hΨ a hΨ'
  have hS : ∀ x, x ∈ f ⁻¹' {f a} ↔ φ x ∈ LinearMap.ker (fderiv ℝ f a : E →ₗ[ℝ] F) := by
    intro x
    rw [hφΨ]
    exact (hΨK x).symm
  have hφa : φ a = 0 := by rw [hφΨ]; exact hΨa
  refine ⟨⟨(hS a).2 (by rw [hφa]; exact Submodule.zero_mem _), φ,
    LinearMap.ker (fderiv ℝ f a : E →ₗ[ℝ] F), haφ, hφ1, hφ2, hker, fun x _ => hS x, ?_⟩, ?_⟩
  · have hfd : fderiv ℝ φ a = ContinuousLinearMap.id ℝ E := by
      rw [hφΨ]; exact hΨ'.fderiv
    rw [hfd]
    rfl
  · ext v
    constructor
    · rintro ⟨ε, γ, hε, hγ, hγS, hγ0, hγd⟩
      have h1 : HasFDerivAt f (fderiv ℝ f a) (γ 0) := by rw [hγ0]; exact hfa
      have h2 : HasDerivAt (f ∘ γ) (fderiv ℝ f a v) 0 := h1.comp_hasDerivAt 0 hγd
      have h3 : HasDerivAt (f ∘ γ) 0 0 := by
        have hev : (f ∘ γ) =ᶠ[nhds 0] fun _ => f a := by
          filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with t ht
          exact hγS t ht
        exact (hasDerivAt_const (0 : ℝ) (f a)).congr_of_eventuallyEq hev
      exact LinearMap.mem_ker.2 (h2.unique h3)
    · intro hv
      obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.ball (φ a) r ⊆ φ.target :=
        Metric.isOpen_iff.1 φ.open_target _ hφt
      have hε : 0 < r / (‖v‖ + 1) := by positivity
      have hmaps : Set.MapsTo (fun t : ℝ => φ a + t • v)
          (Set.Ioo (-(r / (‖v‖ + 1))) (r / (‖v‖ + 1))) φ.target := by
        intro t ht
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have h1 : |t| < r / (‖v‖ + 1) := abs_lt.2 ⟨ht.1, ht.2⟩
        have h2 : |t| * (‖v‖ + 1) < r := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖v‖ + 1)).1 h1
          exact this
        nlinarith [abs_nonneg t, norm_nonneg v]
      refine ⟨r / (‖v‖ + 1), fun t => φ.symm (φ a + t • v), hε, ?_, ?_, ?_, ?_⟩
      · exact hφ2.comp ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn) hmaps
      · intro t ht
        have h1 : φ (φ.symm (φ a + t • v)) = φ a + t • v := φ.right_inv (hmaps ht)
        show φ.symm (φ a + t • v) ∈ f ⁻¹' {f a}
        rw [hS, h1, hφa, zero_add]
        exact Submodule.smul_mem _ t hv
      · show φ.symm (φ a + (0 : ℝ) • v) = a
        rw [zero_smul, add_zero]
        exact φ.left_inv haφ
      · have hg : HasDerivAt (fun t : ℝ => φ a + t • v) v 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (φ a)
        have hl : HasFDerivAt φ.symm (ContinuousLinearMap.id ℝ E)
            ((fun t : ℝ => φ a + t • v) 0) := by simpa using hφ3
        exact hl.comp_hasDerivAt (0 : ℝ) hg
