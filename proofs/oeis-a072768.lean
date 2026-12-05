import OMAStatements.S_oeis_a072768

namespace OMA.A072768Aux

open OMA.S_oeis_a072768

theorem coord_le (n : ℕ) : A025581 n ≤ n ∧ A002262 n ≤ n := by
  have h1 : Nat.sqrt (8 * n + 1) ≤ 2 * n + 1 := by
    calc Nat.sqrt (8 * n + 1) ≤ Nat.sqrt ((2 * n + 1) * (2 * n + 1)) :=
          Nat.sqrt_le_sqrt (by nlinarith [Nat.le_mul_self n])
      _ = 2 * n + 1 := Nat.sqrt_eq (2 * n + 1)
  simp only [A025581, A002262, triRow]
  omega

theorem fixed : rastxx A071673 = A071673 := by
  funext n
  cases n with
  | zero => simp [rastxx, A071673]
  | succ k => simp [rastxx, A071673]

theorem agree (f : ℕ → ℕ) : ∀ m n : ℕ, n < m → (rastxx^[m] f) n = A071673 n := by
  intro m
  induction m with
  | zero => intro n h; omega
  | succ m ih =>
    intro n hn
    rw [Function.iterate_succ_apply']
    cases n with
    | zero => simp [rastxx, A071673]
    | succ k =>
      obtain ⟨h1, h2⟩ := coord_le k
      rw [show rastxx (rastxx^[m] f) (k + 1)
          = 1 + (rastxx^[m] f) (A025581 k) + (rastxx^[m] f) (A002262 k) from rfl,
        ih _ (by omega), ih _ (by omega)]
      rw [A071673]

end OMA.A072768Aux

open OMA.S_oeis_a072768 in
theorem OMA.solution : type_of% @OMA.S_oeis_a072768.main := by
  refine ⟨OMA.A072768Aux.fixed, fun n => ⟨n + 1, fun m hm => ?_⟩⟩
  exact OMA.A072768Aux.agree _ m n (by omega)

-- The statement statements/oeis-a072768.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
