import OMAStatements.S_mo_376870
open OMA.S_mo_376870

private def tiles : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,89,27), (0,27,28,88), (89,0,34,82), (123,0,13,103),
   (136,0,5,111), (141,0,2,114), (28,27,61,55), (28,82,95,21),
   (28,103,108,8), (28,111,113,3), (28,114,115,1)]

set_option maxHeartbeats 3500000 in
theorem OMA.solution : type_of% @OMA.S_mo_376870.main := by
  refine ⟨143,115,tiles,⟨?_,?_⟩,?_,?_,by decide,by decide⟩
  · simp [tiles]
  · intro i hi j hj
    have hicases : (i < 28 ∧ i < 89 ∧ i < 123 ∧ i < 136 ∧ i < 141) ∨
        (¬ i < 28 ∧ i < 89 ∧ i < 123 ∧ i < 136 ∧ i < 141) ∨
        (¬ i < 28 ∧ ¬ i < 89 ∧ i < 123 ∧ i < 136 ∧ i < 141) ∨
        (¬ i < 28 ∧ ¬ i < 89 ∧ ¬ i < 123 ∧ i < 136 ∧ i < 141) ∨
        (¬ i < 28 ∧ ¬ i < 89 ∧ ¬ i < 123 ∧ ¬ i < 136 ∧ i < 141) ∨
        (¬ i < 28 ∧ ¬ i < 89 ∧ ¬ i < 123 ∧ ¬ i < 136 ∧ ¬ i < 141) := by omega
    have hjcases : (j < 27 ∧ j < 82 ∧ j < 103 ∧ j < 111 ∧ j < 114) ∨
        (¬ j < 27 ∧ j < 82 ∧ j < 103 ∧ j < 111 ∧ j < 114) ∨
        (¬ j < 27 ∧ ¬ j < 82 ∧ j < 103 ∧ j < 111 ∧ j < 114) ∨
        (¬ j < 27 ∧ ¬ j < 82 ∧ ¬ j < 103 ∧ j < 111 ∧ j < 114) ∨
        (¬ j < 27 ∧ ¬ j < 82 ∧ ¬ j < 103 ∧ ¬ j < 111 ∧ j < 114) ∨
        (¬ j < 27 ∧ ¬ j < 82 ∧ ¬ j < 103 ∧ ¬ j < 111 ∧ ¬ j < 114) := by omega
    rcases hicases with ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩
    all_goals rcases hjcases with ⟨k1,k2,k3,k4,k5⟩ | ⟨k1,k2,k3,k4,k5⟩ | ⟨k1,k2,k3,k4,k5⟩ | ⟨k1,k2,k3,k4,k5⟩ | ⟨k1,k2,k3,k4,k5⟩ | ⟨k1,k2,k3,k4,k5⟩
    all_goals simp only [tiles,List.filter,Covers,Nat.reduceAdd,Prod.fst,Prod.snd,show ∀ a b : ℕ, (a ≤ b) ↔ ¬ b < a from fun _ _ => not_lt.symm]
    all_goals simp [h1,h2,h3,h4,h5,k1,k2,k3,k4,k5,hi,hj]
  · unfold tiles TileCongruent; decide
  · simp [tiles]

