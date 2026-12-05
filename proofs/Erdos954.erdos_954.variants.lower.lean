import FormalConjectures.ErdosProblems.«954»

/-! If there were fewer than `x` solutions, each `a_j` with `1 ≤ j ≤ x` would be at most `x` by
its defining `sInf`, so the `x` pairs `(0, j)` would already be solutions. -/
open Erdos954 Finset

theorem OMA.solution : type_of% @Erdos954.erdos_954.variants.lower := by
  have st (k i : ℕ) (h : i ≤ k + 1) : rosenAux k i = rosen i := by
    induction k generalizing i with
    | zero => interval_cases i <;> rfl
    | succ k ih =>
      by_cases e : i = k + 2
      · subst e; simp [rosen, rosenAux]
      · simp [rosenAux, e, ih i (by omega)]
  intro x
  by_contra! hx
  refine hx.not_ge (le_trans (by simp)
    (card_le_card_of_injOn (fun j => (0, j)) (s := Icc 1 x) ?_ (by simp [Set.InjOn])))
  intro j hj
  simp [rosen_zero] at hj ⊢
  refine ⟨by omega, hj.1, ?_⟩
  rcases j with _ | _ | k
  · omega
  · rw [rosen_one]; omega
  rw [← st (k + 1) (k + 2) (by omega)]
  simp only [rosenAux, if_pos]
  apply Nat.sInf_le
  refine lt_of_le_of_lt (card_le_card fun p hp => ?_) hx
  simp at hp ⊢
  rw [st k _ (by omega), st k _ (by omega)] at hp
  omega
