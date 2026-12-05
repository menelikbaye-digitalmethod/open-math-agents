import OMAStatements.S_mo_131170

/- The irrelevant ideal is a prime in this grading, and no relevant prime contains it. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131170.main) := by
  intro h
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) ℤ
  let _ : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
  let A := HomogeneousIdeal.irrelevant 𝒜
  have hp : A.toIdeal.IsPrime := RingHom.ker_isPrime (GradedRing.projZeroRingHom 𝒜)
  apply hp.ne_top
  rw [← h _ 𝒜 A hp.radical]
  apply (Ideal.eq_top_iff_one _).mpr
  apply Ideal.subset_span
  refine ⟨⟨0, SetLike.GradedOne.one_mem⟩, ?_⟩
  rintro P _ ⟨i, y, hi, hy, hout⟩ hAP
  exact (hout (hAP (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hy))).elim
