import OMAStatements.S_mo_288981
import Mathlib

open OMA.S_mo_288981

theorem OMA.solution : type_of% @OMA.S_mo_288981.main := by
  intro G X Y _ _ _ _ _ _ _ _ f he x
  let q (g : G) : Path x (g • x) := (PathConnectedSpace.joined x (g • x)).somePath
  let p (g : G) := ((q g).map f.continuous).cast rfl (he g x).symm
  refine ⟨p, ?_, ?_⟩
  · let r := (Path.refl x).cast rfl (one_smul G x)
    have H := (SimplyConnectedSpace.paths_homotopic (q 1) r).map f
    exact H.pathCast rfl (he 1 x).symm
  · intro g h
    have H := (SimplyConnectedSpace.paths_homotopic (orbitProduct q g h) (q (g*h))).map f
    have HH := H.pathCast rfl (he (g*h) x).symm
    have e : (((orbitProduct q g h).map f.continuous).cast rfl (he (g*h) x).symm) = orbitProduct p g h := by
      apply Path.ext
      funext t
      simp only [orbitProduct, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, p]
      split <;> simp [he]
    rw [← e]
    exact HH
