import OMAStatements.S_oeis_a337097

open OMA.S_oeis_a337097

theorem OMA.solution : type_of% @OMA.S_oeis_a337097.main := by
  have hv (s : ℕ) (u : List ℕ) : 2 ≤ nextLength s u ∧ blockSum s (nextLength s u) ∉ u :=
    Nat.sInf_mem (⟨u.sum + 2, by omega, fun h => by
      have h1 := List.le_sum_of_mem h
      unfold blockSum at h1
      have h2 := Nat.le_mul_of_pos_right (u.sum + 2) (by omega : 0 < 2 * s + (u.sum + 2))
      omega⟩ : Set.Nonempty {l | 2 ≤ l ∧ blockSum s l ∉ u})
  have hs (n : ℕ) : n ≤ (state n).1 := by
    induction n with
    | zero => simp [state]
    | succ n ih =>
      have := (hv (state n).1 (state n).2).1
      change n + 1 ≤ (state n).1 + nextLength _ _
      omega
  refine ⟨fun n => hv _ _, fun i => ?_⟩
  have hex : ∃ j, i < (state j).1 := ⟨i + 1, by have := hs (i + 1); omega⟩
  have hj := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero => simp [he, state] at hj
  | succ n =>
    exact ⟨n, Nat.le_of_not_gt (Nat.find_min hex (by omega : n < Nat.find hex)),
      by simpa [he] using hj⟩
