import OMAStatements.S_mo_301291

open Set OMA.S_mo_301291

namespace OMA.Mo301291

abbrev E := Fin 3 → ℂ
abbrev A := MvPolynomial (Fin 3) ℂ

theorem real_diffeo : ∃ f : E → (Fin (2*3) → ℝ), diffeoOn ℝ univ univ f := by
  obtain ⟨e⟩ : Nonempty (E ≃ₗ[ℝ] (Fin (2*3) → ℝ)) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
    simp [E,Module.finrank_pi_fintype,Complex.finrank_real_complex])
  let h := e.toContinuousLinearEquiv
  exact ⟨h,h.symm,fun _ _ => mem_univ _,fun _ _ => mem_univ _,
    fun x _ => h.symm_apply_apply x,fun x _ => h.apply_symm_apply x,
    fun _ => h.contDiff.contDiffOn,fun _ => h.symm.contDiff.contDiffOn⟩

def U : Set E := univ.pi (fun _ => ({0}ᶜ : Set ℂ))

theorem openU : IsOpen U := isOpen_set_pi finite_univ (fun _ _ => isOpen_compl_singleton)

theorem denseU : Dense U := dense_pi univ (fun _ _ => dense_compl_singleton (0:ℂ))

noncomputable def invCoords (z : E) : E := fun j => (z j)⁻¹

theorem hol : diffeoOn ℂ U U invCoords := by
  have maps : MapsTo invCoords U U := by
    intro z hz i _
    exact inv_ne_zero (hz i (mem_univ i))
  have li : LeftInvOn invCoords invCoords U := fun z _ => by funext i; simp [invCoords]
  have sm (k : ℕ) : ContDiffOn ℂ k invCoords U := by
    apply contDiffOn_pi.mpr
    intro i
    exact (contDiff_apply ℂ ℂ i).contDiffOn.inv (fun z hz => hz i (mem_univ i))
  exact ⟨invCoords,maps,maps,li,li,sm,sm⟩

theorem zeroSet : {z : E | ∀ p ∈ (⊥ : Ideal A), MvPolynomial.eval z p = 0} = univ := by
  ext; simp

end OMA.Mo301291

open OMA.Mo301291

theorem OMA.solution : type_of% @OMA.S_mo_301291.main := by
  intro h
  letI : Algebra.Smooth ℂ A := ⟨inferInstance, inferInstance⟩
  have hs : Algebra.Smooth ℂ (A ⧸ (⊥ : Ideal A)) := Algebra.Smooth.of_equiv (AlgEquiv.quotientBot ℂ A).symm
  have hh := h 3 3 3 (⊥ : Ideal A) ⊥ (by decide) inferInstance inferInstance hs hs
  dsimp only at hh
  rw [zeroSet] at hh
  have sub : (univ : Set E) ⊆ closure U := denseU.closure_eq ▸ subset_rfl
  obtain ⟨H,hH,he⟩ := hh real_diffeo real_diffeo U U invCoords (subset_univ _) (subset_univ _)
    (openU.preimage continuous_subtype_val) (openU.preimage continuous_subtype_val) sub sub hol
  obtain ⟨_,_,_,_,_,sm,_⟩ := hH
  have cont : Continuous H := continuousOn_univ.mp (sm 0).continuousOn
  let F (z : E) := z 0 * H z 0
  have eq : F = fun _ => 1 := Continuous.ext_on denseU (by dsimp [F]; fun_prop) continuous_const (by
    intro z hz; dsimp [F]; rw [he hz]; exact mul_inv_cancel₀ (hz 0 (mem_univ _)))
  have bad := congrFun eq (0:E)
  simpa [F] using bad
