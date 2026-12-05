import OMAStatements.S_arxiv_2409_17454

open OMA.S_arxiv_2409_17454 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_17454.main := by
  intro G _ p i _ hp hs
  constructor
  · intro H
    refine ⟨hp.to_subgroup H, fun a b => ?_⟩
    constructor
    · intro he
      apply Subtype.coe_injective
      exact (hs (a : G) (b : G)).mp (congrArg Subtype.val he)
    · intro he
      apply Subtype.coe_injective
      exact (hs (a : G) (b : G)).mpr (congrArg Subtype.val he)
  · intro a b
    have hc : (b⁻¹ * a * b)^(p^i) = b⁻¹ * a^(p^i) * b := by
      simpa only [inv_inv] using (conj_pow (a := b⁻¹) (b := a) (i := p^i))
    have he := hs a⁻¹ (b⁻¹ * a * b)
    rw [inv_pow, hc] at he
    exact he.symm
