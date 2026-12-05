import OMAStatements.S_mo_343669

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_343669

theorem OMA.solution : type_of% @OMA.S_mo_343669.main := by
  intro R _ A _ _ L g _ _
  let Z : LieSubalgebra R (A 0) :=
    { LinearMap.ker (L.d 0) with
      lie_mem' := by
        intro x y hx hy
        change L.d 0 x = 0 at hx
        change L.d 0 y = 0 at hy
        change L.d 0 ⁅x,y⁆ = 0
        have bracket : L.bracket 0 0 x y = ⁅x,y⁆ := L.bracket_zero x y
        rw [← bracket]
        have deriv := L.leibniz 0 0 x y
        change L.d 0 (L.bracket 0 0 x y) =
          (show A 1 from L.bracket 1 0 (L.d 0 x) y) +
          koszul R 0 1 • (show A 1 from L.bracket 0 1 x (L.d 0 y)) at deriv
        simpa only [hx, hy, map_zero, LinearMap.zero_apply, smul_zero, add_zero] using deriv }
  let restrict (f : g →ₗ⁅R⁆ A 0) (hf : ∀ x, L.d 0 (f x) = 0) : g →ₗ⁅R⁆ Z :=
    { f.toLinearMap.codRestrict Z.toSubmodule hf with
      map_lie' := fun {x y} => Subtype.ext (f.map_lie x y) }
  refine ⟨Z, fun _ => Iff.rfl, ⟨{
    toFun := fun f => restrict f.val f.property
    invFun := fun h => ⟨Z.incl.comp h, fun x => (h x).property⟩
    left_inv := fun _ => Subtype.ext (by ext; rfl)
    right_inv := fun _ => by ext; rfl }, fun _ _ => rfl⟩⟩
