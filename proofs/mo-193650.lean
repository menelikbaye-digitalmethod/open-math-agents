import OMAStatements.S_mo_193650
import Mathlib
open OMA.S_mo_193650
private noncomputable def e (i : Fin 4) : E := Pi.single i 1
private noncomputable def coord (i : Fin 4) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i
private noncomputable def shear (i j : Fin 4) : E →L[ℝ] E := (coord i).smulRight (e j)
private lemma entry (i j : Fin 4) (p : E) (k : Fin 4) : shear i j p k = p i * (if j = k then 1 else 0) := by
  simp [shear, coord, e, Pi.single_apply, eq_comm]
private lemma om (p : E) : omega (e 0) p = p 1 := by
  norm_num [omega, e, Pi.single_apply, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
private lemma div0 (p : E) : divergence (fun _ : E => e 0) p = 0 := by
  simp [divergence]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_193650.main) := by
  intro h
  let X : E → E := fun _ => e 0
  have a : InS X (shear 0 2) := by
    refine ⟨(shear 0 2).contDiff, ?_⟩
    intro x
    simp [X, om, entry, div0]
  have b : InS X (shear 2 1) := by
    refine ⟨(shear 2 1).contDiff, ?_⟩
    have hb : (fun p : E => omega (X p) ((shear 2 1) p)) = coord 2 := by
      funext p
      simp [X, omega, shear, coord, e]
    intro x
    rw [hb, (coord 2).fderiv, show divergence X x = 0 from div0 x]
    norm_num [X, coord, e, Pi.single_apply, show (2 : Fin 4) ≠ 0 by decide]
  have c := (h X contDiff_const _ _ a b).2 (0 : E)
  have g : (fun p => omega (X p) (VectorField.lieBracket ℝ (shear 0 2) (shear 2 1) p)) = (coord 0 : E → ℝ) := by
    funext p
    simp [X, om, VectorField.lieBracket, ContinuousLinearMap.fderiv, Pi.sub_apply, entry, coord]
  have hg := congrFun g (0 : E)
  rw [g, (coord 0).fderiv, hg] at c
  norm_num [X, coord, e, Pi.single_apply] at c
