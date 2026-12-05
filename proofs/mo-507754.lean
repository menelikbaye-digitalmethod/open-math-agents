import OMAStatements.S_mo_507754

/-- Power sums are character sums on the cyclic subgroup. -/
theorem OMA.solution : type_of% @OMA.S_mo_507754.main := by
  intro F _ G _
  classical
  obtain ⟨t, ht⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic G)
  rw [Nat.card_eq_fintype_card] at ht
  refine ⟨t, ht, fun i => ?_⟩
  let χ : G →* F := ((Units.coeHom F).comp G.subtype) ^ i
  change (∑ g, χ g) = _
  rw [sum_hom_units]
  have trivial : χ = 1 ↔ Fintype.card G ∣ i := by
    constructor
    · intro h
      rw [← ht, orderOf_dvd_iff_pow_eq_one]
      exact Subtype.ext (Units.ext (DFunLike.congr_fun h t))
    · intro h
      ext g
      exact congrArg (fun x : G => x.val.val)
        (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_card (x := g)).trans h))
  simp [trivial, apply_ite Nat.cast]
