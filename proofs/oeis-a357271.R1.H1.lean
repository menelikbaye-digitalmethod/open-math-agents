import OMAReductions.R_oeis_a357271_R1

open OMA.S_oeis_a357271

namespace OMA.StableSix

/-- The Latin square used in the original S₃ construction. Each column,
read in reverse preference order, also supplies the other side's rankings. -/
def ranks : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 3, 2, 4, 5], ![1, 0, 4, 5, 3, 2],
    ![3, 2, 0, 1, 5, 4], ![4, 5, 1, 0, 2, 3],
    ![2, 3, 5, 4, 0, 1], ![5, 4, 2, 3, 1, 0]]

noncomputable def preferences : Instance 6 :=
  (fun m => Equiv.ofBijective (ranks m) (by decide +revert),
   fun w => Equiv.ofBijective (fun m => (ranks m w).rev) (by decide +revert))

end OMA.StableSix

open OMA.StableSix in
theorem OMA.solution : OMA.R_oeis_a357271_R1.H1 := by
  refine ⟨preferences, ?_⟩
  let : DecidablePred (IsStable preferences) := fun μ => by unfold IsStable; infer_instance
  rw [numStable, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel
