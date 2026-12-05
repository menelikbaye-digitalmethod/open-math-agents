import OMAStatements.S_mo_207666

open OMA.S_mo_207666

-- Apply the pairing formula to the two relevant pairs of basis divisors.
theorem OMA.solution : type_of% @OMA.S_mo_207666.main := by
  intro DivS _ inter pull C₃ C₄ E hp h₃ h₄ he
  have h := hp (basisDiv 0 - basisDiv 4) (basisDiv 4)
  rw [h₄, he, map_nsmul] at h
  change 5 * inter C₄ E = 25 at h
  refine ⟨?_, by omega⟩
  rw [← h₃, ← h₄]
  exact (hp _ _).trans (by decide)
