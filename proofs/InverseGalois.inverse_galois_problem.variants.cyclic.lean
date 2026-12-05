import FormalConjectures.Wikipedia.InverseGalois

open IsCyclotomicExtension IntermediateField IsCyclic Nat

theorem OMA.solution : type_of% @InverseGalois.inverse_galois_problem.variants.cyclic := by
  intro G _ _ _
  obtain ⟨p, hp, -, hmod⟩ := exists_prime_gt_modEq_one 0 (Nat.card_pos (α := G)).ne'
  have : Fact p.Prime := ⟨hp⟩
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have e := autEquivPow K (Polynomial.cyclotomic.irreducible_rat hp.pos)
  have := isGalois {p} ℚ K
  have := finiteDimensional {p} ℚ K
  have : IsCyclic (K ≃ₐ[ℚ] K) := e.isCyclic.2 inferInstance
  let _ := commGroup (α := K ≃ₐ[ℚ] K)
  let H := (powMonoidHom (Nat.card G) : (K ≃ₐ[ℚ] K) →* _).range
  have : IsCyclic ((K ≃ₐ[ℚ] K) ⧸ H) := isCyclic_of_surjective _ (QuotientGroup.mk'_surjective H)
  refine ⟨⟨⟨fixedField H, _, (fixedField H).algebra', inferInstance,
    (mulEquivOfCyclicCardEq ?_).trans (IsGalois.normalAutEquivQuotient H)⟩⟩⟩
  rw [← Subgroup.index_eq_card, index_powMonoidHom_range, card_congr e.toEquiv,
    card_units, card_zmod, gcd_eq_right ((modEq_iff_dvd' hp.one_le).1 hmod.symm)]
