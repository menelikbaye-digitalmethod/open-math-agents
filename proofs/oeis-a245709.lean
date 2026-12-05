import OMAStatements.S_oeis_a245709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a245709.main := by
  intro n hn
  obtain ⟨hn0, -, o, ho, hpo, hon⟩ := hn
  unfold OMA.S_oeis_a245709.evenHalf OMA.S_oeis_a245709.oddHalf at *
  have h2 : 1 ≤ OMA.S_oeis_a245709.perm (2 * n) := by
    rw [OMA.S_oeis_a245709.perm]
    have h1 : ¬ (2 * n ≤ 1) := by omega
    have h3 : 2 * n % 2 = 0 := by omega
    simp only [h1, h3, dite_false, if_true]
    omega
  rcases (show o = 2 * n - 1 ∨ o = 2 * n by omega) with h | h
  · subst h
    omega
  · subst h
    omega
