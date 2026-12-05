import OMAStatements.S_oeis_a299741

open Polynomial OMA.S_oeis_a299741 in
lemma OMA.a299741_pair (i : ℕ) : ∀ j : ℕ,
    a i j = (p j).eval (i : ℤ) ∧ a i (j + 1) = (p (j + 1)).eval (i : ℤ) := by
  intro j
  induction j with
  | zero => simp [a, p]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [a, p, eval_sub, eval_mul, ← ih.1, ← ih.2]
    simp
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a299741.main :=
  fun i j => (OMA.a299741_pair i j).1
