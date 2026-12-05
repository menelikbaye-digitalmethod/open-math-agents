import OMAReductions.R_OeisA253187_conjecture_1_R1

theorem OMA.k {n : ℕ} (x y s t : ℕ)
    (hs : Nat.polygonalNumber 5 x + Nat.generalizedPolygonalNumber 5 (-(y : ℤ)) = s := by
      norm_num [Nat.polygonalNumber, Nat.generalizedPolygonalNumber] <;> rfl)
    (h : x ≤ n ∧ y ≤ n ∧ s ≤ n ∧ 16 * (n - s) + 9 = t * t := by norm_num) :
    0 < OeisA253187.a n := by
  unfold OeisA253187.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨x, Finset.mem_range.2 (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨y, Finset.mem_range.2 (by omega), ?_⟩
  dsimp only
  rw [hs, if_pos h.2.2.1]
  unfold OeisA253187.countGeneralizedDecagonalIndex
  rw [h.2.2.2, Nat.sqrt_eq, if_pos rfl]
  norm_num

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R1.H1 := by
  intro n _
  interval_cases n
  exacts [OMA.k 0 0 0 3, OMA.k 0 0 0 5, OMA.k 0 1 2 3, OMA.k 0 1 2 5, OMA.k 1 1 3 5, OMA.k 2 0 5 3, OMA.k 2 0 5 5, OMA.k 0 0 0 11, OMA.k 0 2 7 5, OMA.k 0 1 2 11, OMA.k 0 0 0 13, OMA.k 1 0 1 13, OMA.k 0 1 2 13, OMA.k 1 1 3 13, OMA.k 0 2 7 11, OMA.k 0 3 15 3, OMA.k 0 3 15 5, OMA.k 0 2 7 13, OMA.k 1 2 8 13, OMA.k 2 2 12 11, OMA.k 2 3 20 3, OMA.k 2 3 20 5, OMA.k 0 0 0 19, OMA.k 1 0 1 19, OMA.k 0 1 2 19, OMA.k 0 3 15 13, OMA.k 0 4 26 3, OMA.k 0 0 0 21, OMA.k 1 0 1 21, OMA.k 0 1 2 21, OMA.k 1 1 3 21, OMA.k 2 4 31 3, OMA.k 2 0 5 21, OMA.k 0 4 26 11, OMA.k 0 2 7 21, OMA.k 1 2 8 21, OMA.k 0 4 26 13, OMA.k 0 3 15 19, OMA.k 1 3 16 19, OMA.k 2 2 12 21, OMA.k 0 5 40 3, OMA.k 0 5 40 5, OMA.k 0 3 15 21, OMA.k 1 3 16 21, OMA.k 4 0 22 19, OMA.k 0 0 0 27, OMA.k 1 0 1 27, OMA.k 0 1 2 27, OMA.k 0 4 26 19, OMA.k 1 4 27 19, OMA.k 0 5 40 13, OMA.k 1 5 41 13, OMA.k 0 0 0 29, OMA.k 0 4 26 21, OMA.k 0 1 2 29, OMA.k 1 1 3 29, OMA.k 4 2 29 21, OMA.k 0 6 57 3, OMA.k 0 6 57 5, OMA.k 0 2 7 29, OMA.k 0 3 15 27, OMA.k 1 3 16 27, OMA.k 0 5 40 19, OMA.k 1 5 41 19, OMA.k 0 6 57 11, OMA.k 1 6 58 11, OMA.k 3 1 14 29, OMA.k 0 3 15 29, OMA.k 1 3 16 29, OMA.k 2 6 62 11, OMA.k 3 6 69 5, OMA.k 0 4 26 27, OMA.k 1 4 27 27, OMA.k 6 0 51 19, OMA.k 3 5 52 19, OMA.k 4 4 48 21, OMA.k 0 0 0 35, OMA.k 0 7 77 3, OMA.k 0 1 2 35, OMA.k 0 6 57 19, OMA.k 1 6 58 19, OMA.k 2 0 5 35, OMA.k 2 7 82 3, OMA.k 0 2 7 35, OMA.k 0 6 57 21, OMA.k 0 0 0 37, OMA.k 1 0 1 37, OMA.k 0 1 2 37, OMA.k 1 1 3 37, OMA.k 2 6 62 21, OMA.k 2 0 5 37, OMA.k 0 3 15 35, OMA.k 0 2 7 37, OMA.k 1 2 8 37, OMA.k 5 2 42 29, OMA.k 3 2 19 35, OMA.k 2 3 20 35, OMA.k 2 2 12 37, OMA.k 4 0 22 35, OMA.k 0 7 77 19, OMA.k 0 3 15 37, OMA.k 0 8 100 5, OMA.k 0 4 26 35, OMA.k 1 4 27 35, OMA.k 0 7 77 21, OMA.k 1 7 78 21, OMA.k 2 8 105 5, OMA.k 0 8 100 11, OMA.k 1 8 101 11, OMA.k 0 6 57 29, OMA.k 0 8 100 13, OMA.k 0 4 26 37, OMA.k 1 4 27 37, OMA.k 3 8 112 5, OMA.k 2 6 62 29, OMA.k 0 0 0 43, OMA.k 0 5 40 35, OMA.k 0 1 2 43, OMA.k 1 1 3 43, OMA.k 3 8 112 11, OMA.k 2 0 5 43, OMA.k 2 5 45 35, OMA.k 0 2 7 43, OMA.k 1 2 8 43, OMA.k 4 4 48 35, OMA.k 0 5 40 37, OMA.k 0 0 0 45, OMA.k 0 8 100 21, OMA.k 0 1 2 45, OMA.k 0 7 77 29, OMA.k 0 3 15 43, OMA.k 1 3 16 43, OMA.k 2 8 105 21, OMA.k 0 2 7 45, OMA.k 1 2 8 45, OMA.k 2 3 20 43, OMA.k 0 9 126 13, OMA.k 1 9 127 13, OMA.k 2 2 12 45, OMA.k 3 8 112 21, OMA.k 3 1 14 45, OMA.k 0 3 15 45, OMA.k 0 6 57 37, OMA.k 1 6 58 37, OMA.k 4 2 29 43, OMA.k 0 8 100 27, OMA.k 1 8 101 27, OMA.k 2 6 62 37, OMA.k 0 9 126 19, OMA.k 1 9 127 19, OMA.k 2 8 105 27]
