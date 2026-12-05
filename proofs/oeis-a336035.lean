import OMAStatements.S_oeis_a336035
import Mathlib.Tactic.IntervalCases

namespace A336035

open OMA.S_oeis_a336035

theorem excludes (f : ℕ → ℕ) (hf : Admissible f) (i : ℕ) :
    f i ≠ 10000000000 := by
  intro hi
  obtain ⟨hd, hd10, hmatch⟩ := hf.2.2.2 (i + 1) (Nat.zero_lt_succ i)
  let d := (Nat.digits 10 (f (i + 1))).getLastD 0
  change 0 < d at hd
  change d < 10 at hd10
  change (history f (i + 1))[d]? = some d at hmatch
  have hdigs : Nat.digits 10 10000000000 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
    decide
  rw [history, hi, hdigs] at hmatch
  interval_cases d <;> simp at hmatch

theorem disproof : ¬ (∃ f, IsA336035 f ∧ ∀ x : ℕ, 0 < x → ∃ i, f i = x) := by
  rintro ⟨f, hf, honto⟩
  obtain ⟨i, hi⟩ := honto 10000000000 (by decide)
  exact excludes f hf.1 i hi

end A336035

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a336035.main) := A336035.disproof
