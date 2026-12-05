import OMAReductions.R_Erdos409_erdos_409_parts_ii_R1

/-! A repeated value in the backward totient chain forces a repetition one step earlier. -/

theorem OMA.solution : OMA.R_Erdos409_erdos_409_parts_ii_R1.H1 := by
  rintro ⟨a, hp, h01, h⟩
  have growth (k : ℕ) : 2 ≤ a k ∧ a k < a (k+1) := by
    induction k with
    | zero => exact ⟨hp.two_le, h01⟩
    | succ k ih =>
      change 2 ≤ a (k+1) ∧ a (k+1) < a (k+2)
      have step : (a (k+2)).totient + 1 = a (k+1) := h (k+1)
      have bound := Nat.totient_le (a (k+2))
      have strict := Nat.totient_lt (a (k+2)) (by omega)
      have ne : a (k+2) ≠ a (k+1) := by
        intro eqn
        rw [eqn, h k] at step
        omega
      exact ⟨by omega, by omega⟩
  refine ⟨a 0, hp, Set.infinite_of_injective_forall_mem
    (strictMono_nat_of_lt_succ (fun k => (growth k).2)).injective ?_⟩
  intro k
  refine ⟨k, ?_⟩
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply, h k] using ih
