import OMAStatements.S_oeis_a125792
open OMA.S_oeis_a125792

-- N n (x + 1) = T (n + 1) x, by recursion: both sides satisfy the same recurrence in x.
theorem L : ∀ n x, N n (x + 1) = T (n + 1) x
  | 0, 0 => by rw [T]; rfl
  | 0, x + 1 => by rw [T, ← L 0 x, T]; rfl
  | n + 1, 0 => by simp [N, T, L n 0]
  | n + 1, x + 1 => by rw [N, Finset.sum_Icc_succ_top (by simp), T, ← L _ x, ← L n]; rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a125792.main := fun n _ => (L n 2).symm
