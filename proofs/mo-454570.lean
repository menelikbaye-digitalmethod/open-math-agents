import OMAStatements.S_mo_454570
import Mathlib
open OMA.S_mo_454570
 theorem OMA.solution : type_of% @OMA.S_mo_454570.main := by
  intro E _ _ _ M _ _ _ P _ f
  rw [continuous_induced_rng, continuous_induced_rng, continuous_pi_iff]
  constructor
  · intro h c k
    letI : LocallyCompactSpace (chartAt E c).target := (chartAt E c).open_target.locallyCompactSpace
    exact (ContinuousMap.uncurry ⟨_, h (c,k)⟩).continuous
  · intro h p
    exact ContinuousMap.continuous_of_continuous_uncurry _ (h p.1 p.2)
