import OMAStatements.S_mo_380963

theorem OMA.solution : type_of% @OMA.S_mo_380963.main := by
  intro F L _ _ _ _ pb hd x
  have : FiniteDimensional F L := Module.Finite.of_basis pb.basis
  let i : Fin pb.dim := ⟨pb.dim - 1, by omega⟩
  let ℓ : L →ₗ[F] F := pb.basis.coord i
  have rank := LinearMap.finrank_range_add_finrank_ker ℓ
  have hr : Module.finrank F (LinearMap.range ℓ) ≤ 1 := by
    simpa using (LinearMap.range ℓ).finrank_le
  have hdim := pb.finrank
  let g := (ℓ.comp (LinearMap.mulLeft F x)).domRestrict (LinearMap.ker ℓ)
  have hlt : Module.finrank F F < Module.finrank F (LinearMap.ker ℓ) := by
    rw [Module.finrank_self]
    omega
  obtain ⟨s, hs, hs0⟩ := (Submodule.ne_bot_iff _).mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := g) hlt)
  have coord (w : L) (hw : ℓ w = 0) :
      ∀ j : Fin pb.dim, j.val = pb.dim - 1 → pb.basis.repr w j = 0 := by
    intro j hj
    rw [show j = i from Fin.ext hj]
    exact hw
  exact ⟨x * s, s, fun hz => hs0 (Subtype.ext hz), coord _ hs, coord _ s.2, rfl⟩
