import OMAStatements.S_mo_104258
import Mathlib
open OMA.S_mo_104258
theorem OMA.solution : type_of% @OMA.S_mo_104258.main := by
  intro G _ _ _ K P h inv f x y z
  dsimp only [dTwo, dOne]
  simp only [neg_neg, sub_neg_eq_add, ← map_add]
  congr 1
  let q := P.projectionOnto K.toSubmodule h
  have term (a b c : P) : B K P h (B K P h a b) c = q ⁅⁅(a:G),(b:G)⁆,(c:G)⁆ + (⟨⁅(curvature K P h a b : G),(c:G)⁆, inv _ _⟩ : P) := by
    rw [← Submodule.linearProjOfIsCompl_apply_left h (⟨⁅(curvature K P h a b : G),(c:G)⁆, inv _ _⟩ : P), ← map_add]
    change q _ = q _
    congr 1
    simp [curvature, sub_lie]
  rw [term x y z, term y z x, term z x y]
  have J : ⁅⁅(x:G),(y:G)⁆,(z:G)⁆ + ⁅⁅(y:G),(z:G)⁆,(x:G)⁆ + ⁅⁅(z:G),(x:G)⁆,(y:G)⁆ = 0 := by
    rw [lie_lie, ← lie_skew (⁅(y:G),(z:G)⁆) (x:G), ← lie_skew (⁅(z:G),(x:G)⁆) (y:G), ← lie_skew (z:G) (x:G), lie_neg]
    abel
  have t := congrArg q J
  simp only [map_add, map_zero] at t
  linear_combination (norm := abel) t
