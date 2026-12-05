import OMAStatements.S_mo_454259
import Mathlib

open OMA.S_mo_454259
private def repOf {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (D : Datum k G V) : Representation k G V where
  toFun g := (D.tr g).toLinearMap
  map_one' := LinearMap.ext D.unit_tr
  map_mul' g h := LinearMap.ext (D.cocycle g h)

private def datumOf {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (r : Representation k G V) : Datum k G V where
  tr g := LinearEquiv.ofLinearMap (r g) (r g⁻¹)
    (by change r g * r g⁻¹ = 1; rw [← map_mul]; simp)
    (by change r g⁻¹ * r g = 1; rw [← map_mul]; simp)
  unit_tr v := by change r 1 v = v; simp
  cocycle g h v := by change r (g*h) v = _; rw [map_mul]; rfl

private theorem datumExt {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A B : Datum k G V} (h : A.tr = B.tr) : A = B := by
  cases A; cases B; cases h; rfl

theorem OMA.solution : type_of% @OMA.S_mo_454259.main := by
  intro k G V _ _ _ _ _
  let E : Datum k G V ≃ Representation k G V :=
    { toFun := repOf
      invFun := datumOf
      left_inv := by intro D; apply datumExt; funext g; apply LinearEquiv.ext; intro x; rfl
      right_inv := by intro r; apply MonoidHom.ext; intro g; rfl }
  refine ⟨E, fun _ _ _ => rfl, ?_⟩
  intro W _ _ D f
  constructor
  · intro h
    refine ⟨f.codRestrict _ (fun w => ?_), rfl, ?_⟩
    · exact fun g => h g w
    · intro y hy
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      exact DFunLike.congr_fun hy w
  · rintro ⟨l, hl, -⟩ g w
    have he : (l w : V) = f w := DFunLike.congr_fun hl w
    rw [← he]
    exact (l w).property g
