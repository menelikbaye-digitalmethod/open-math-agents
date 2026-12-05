import OMAStatements.S_oeis_a070251

open OMA.S_oeis_a070251 Nat in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a070251.main) := fun h => by
  have e : a 35 = 18522000000 := rfl
  refine absurd (h.1 35 (by norm_num[e]) ⟨by norm_num[e], fun p hp hd => ?_⟩) (by norm_num[e])
  rw [e] at hd ⊢
  have := mem_primeFactors.2 ⟨hp, hd, by decide⟩
  simp [primeFactors, primeFactorsList_ofNat] at this
  rcases this with rfl | rfl | rfl | rfl <;> decide
