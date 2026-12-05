import OMAStatements.S_mo_392856
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392856.main) := by
  classical
  intro h
  let _ : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  let x := AlgHom.id ℝ ℂ
  let g := Complex.conjAe
  have hn : g.toAlgHom.comp x ≠ x := by
    intro he
    have hi := DFunLike.congr_fun he Complex.I
    change (starRingEnd ℂ) Complex.I = Complex.I at hi
    rw [Complex.conj_I] at hi
    have := congrArg Complex.im hi
    norm_num at this
  let F : (ℂ →ₐ[ℝ] ℂ) → AddCommGrpCat := fun y => if y = x then AddCommGrpCat.of ℤ else AddCommGrpCat.of (ZMod 1)
  obtain ⟨T, a, b⟩ := h ℝ ℂ ℂ F
  let e := ((a x).some.trans (b g x).some).trans (a (g.toAlgHom.comp x)).some.symm
  have ee : Nonempty (F x ≃+ F (g.toAlgHom.comp x)) := ⟨e⟩
  have hx : F x = AddCommGrpCat.of ℤ := if_pos rfl
  have hy : F (g.toAlgHom.comp x) = AddCommGrpCat.of (ZMod 1) := if_neg hn
  rw [hx, hy] at ee
  obtain ⟨f⟩ := ee
  change ℤ ≃+ ZMod 1 at f
  have hz : (0 : ℤ) = 1 := f.injective (Subsingleton.elim _ _)
  omega
