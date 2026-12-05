import OMAStatements.S_oeis_a386969
import Mathlib

open OMA.S_oeis_a386969 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386969.main := by
  intro a h0 hs
  have h1 : a 1 = 4 := by simp [hs, nextValue, h0]
  have F : ∀ n, a n = if n = 0 then 0 else if n = 1 then 4 else if n = 2 then 2 else
      if n % 2 = 0 then 2 * n + 7 else n + 5 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · simpa
      rw [hs, nextValue]
      split <;> rename_i h <;> simp only [ih n (by omega)] at h ⊢ <;> split_ifs at h ⊢ <;> try first | contradiction | omega
      all_goals first
        | (have := h.2 ⟨1, by omega⟩; dsimp at this; omega)
        | exact (h ⟨by omega, fun ⟨i, hi⟩ => by
            have := ih i (by omega); dsimp; split_ifs at this <;> omega⟩).elim
  refine ⟨fun n hn => by rw [F]; split_ifs <;> omega, fun n => ?_⟩
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [lag, F, numerator]
  split_ifs <;> omega
