import OMAStatements.S_mo_351439

private noncomputable def OMA.letter351439 (K : Type*) [Field K] (i : Fin 4) :
    MonoidAlgebra K (FreeMonoid (Fin 4)) := MonoidAlgebra.single (FreeMonoid.of i) 1

local instance : DecidableEq (FreeMonoid (Fin 4)) := fun a b =>
  decidable_of_iff (FreeMonoid.toList a = FreeMonoid.toList b)
    ⟨fun h => FreeMonoid.toList.injective h, fun h => congrArg FreeMonoid.toList h⟩

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_351439.main := by
  intro K _
  dsimp only
  rw [LinearIndependent.pair_iff]
  intro s t h
  letI : LieRing (MonoidAlgebra K (FreeMonoid (Fin 4))) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (MonoidAlgebra K (FreeMonoid (Fin 4))) := LieAlgebra.ofAssociativeAlgebra
  let L := FreeLieAlgebra.lift K (OMA.letter351439 K)
  have he := congrArg L h
  dsimp only [L] at he
  simp only [map_add, map_smul, LieHom.map_lie, FreeLieAlgebra.lift_of_apply,
    map_zero] at he
  have coeffA := congrArg (fun (v : MonoidAlgebra K (FreeMonoid (Fin 4))) =>
    v.coeff (FreeMonoid.ofList [0, 0, 3, 2, 1])) he
  have coeffB := congrArg (fun (v : MonoidAlgebra K (FreeMonoid (Fin 4))) =>
    v.coeff (FreeMonoid.ofList [0, 3, 0, 1, 2])) he
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_zero,
    Finsupp.sub_apply, Finsupp.add_apply, Finsupp.zero_apply, OMA.letter351439, Ring.lie_def, mul_sub, sub_mul,
    MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.coeff_single] at coeffA coeffB
  simp (disch := decide +kernel) [mul_assoc] at coeffA coeffB
  exact ⟨coeffA, coeffB⟩
