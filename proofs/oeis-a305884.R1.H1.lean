import OMAReductions.R_oeis_a305884_R1

open OMA.S_oeis_a305884
open OMA.R_oeis_a305884_R1

private theorem next_eq (L : List ℕ) (m : ℕ)
    (good : 0 < m ∧ IsSquare m ∧ ∀ T ∈ (L : Multiset ℕ).powerset,
      T ≠ 0 → ¬ IsSquare (T.sum + m))
    (minimal : ∀ k : Fin m, ¬ (0 < k.val ∧ IsSquare k.val ∧
      ∀ T ∈ (L : Multiset ℕ).powerset, T ≠ 0 → ¬ IsSquare (T.sum + k.val))) : next L = m := by
  let S : Set ℕ := {k | 0 < k ∧ IsSquare k ∧ ∀ T ∈ (L : Multiset ℕ).powerset,
    T ≠ 0 → ¬ IsSquare (T.sum + k)}
  have h : m ∈ S := good
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨m,h⟩
  change sInf S = m
  exact le_antisymm (Nat.sInf_le h) (le_of_not_gt (fun lt => minimal ⟨_,lt⟩ hm))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a305884_R1.H1 := by
  have h1 : next [] = 1 := next_eq _ _ (by decide +kernel) (by decide +kernel)
  have h2 : next [1] = 1 := next_eq _ _ (by decide +kernel) (by decide +kernel)
  have h3 : next [1,1] = 1 := next_eq _ _ (by decide +kernel) (by decide +kernel)
  have h4 : next [1,1,1] = 4 := next_eq _ _ (by decide +kernel) (by decide +kernel)
  have h5 : next [1,1,1,4] = 16 := next_eq _ _ (by decide +kernel) (by decide +kernel)
  have h6 : next [1,1,1,4,16] = 25 := next_eq _ _ (by decide +kernel) (by decide +kernel)
  have h7 : next [1,1,1,4,16,25] = 25 := next_eq _ _ (by decide +kernel) (by decide +kernel)
  simp [H1, a, terms, List.getLastD, h1, h2, h3, h4, h5, h6, h7]

