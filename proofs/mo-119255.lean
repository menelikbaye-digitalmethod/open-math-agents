import OMAStatements.S_mo_119255
import Mathlib

open OMA.S_mo_119255

theorem OMA.solution : type_of% @OMA.S_mo_119255.main := by
  intro G H _ _ hiso ⟨f, hf⟩ ⟨g, hg⟩ ⟨i, hi⟩ ⟨j, hj⟩
  refine ⟨fun hG => ?_, fun hG => ?_, fun hH => ?_, fun hH => ?_⟩
  · have h1 := hG (g.comp f) (by rw [MonoidHom.coe_comp]; exact hg.comp hf)
    rw [MonoidHom.coe_comp] at h1
    exact hiso.false (MulEquiv.ofBijective f ⟨h1.of_comp, hf⟩)
  · have h1 := hG (j.comp i) (by rw [MonoidHom.coe_comp]; exact hj.comp hi)
    rw [MonoidHom.coe_comp] at h1
    exact hiso.false (MulEquiv.ofBijective j ⟨hj, h1.of_comp⟩).symm
  · have h1 := hH (f.comp g) (by rw [MonoidHom.coe_comp]; exact hf.comp hg)
    rw [MonoidHom.coe_comp] at h1
    exact hiso.false (MulEquiv.ofBijective g ⟨h1.of_comp, hg⟩).symm
  · have h1 := hH (i.comp j) (by rw [MonoidHom.coe_comp]; exact hi.comp hj)
    rw [MonoidHom.coe_comp] at h1
    exact hiso.false (MulEquiv.ofBijective i ⟨hi, h1.of_comp⟩)
