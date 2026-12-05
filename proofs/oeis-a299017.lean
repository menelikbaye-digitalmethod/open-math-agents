import OMAStatements.S_oeis_a299017
import Mathlib.Tactic

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299017.main) := by
  rintro ⟨_, _, i, _, _, f, r⟩
  have x := i (by decide : (1 : ℕ) < 2)
  have a := f 4 (by decide)
  have b := f 5 (by decide)
  have c := f 6 (by decide)
  have d := r 5 (by decide)
  have e := r 6 (by decide)
  norm_num at a b c d e
  omega
