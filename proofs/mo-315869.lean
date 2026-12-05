import OMAStatements.S_mo_315869

-- Counterexample from @AkiRA-COM-FP (#15803).
open scoped TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315869.main) := fun h => by
  have e := congrArg (TensorProduct.lid ℤ _) (h ℤ ℤ (ℤ × ZMod 2) ((2 : ℤ) • LinearMap.inl ℤ ℤ _)
    (fun a b e => by simpa using congrArg Prod.fst e) (a₁ := 1 ⊗ₜ (0, 1)) (a₂ := 0)
    (by rw [TensorProduct.map_tmul, map_zero, LinearMap.smul_apply, TensorProduct.smul_tmul,
      LinearMap.id_apply, show (2 : ℤ) • ((0, 1) : ℤ × ZMod 2) = 0 by decide,
      TensorProduct.tmul_zero]))
  simp at e
