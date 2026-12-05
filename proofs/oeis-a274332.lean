import OMAStatements.S_oeis_a274332
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A274332Disproof

/-- Players are cells of a 3x3 grid; in match m, player m rests, players sharing
a row or column with m form team 1, the rest form team 2. -/
def role (m p : Fin 9) : Option Bool :=
  if p = m then none
  else if (p.val / 3 + 3 - m.val / 3) % 3 = 0 ∨ (p.val % 3 + 3 - m.val % 3) % 3 = 0
    then some true else some false

set_option maxRecDepth 100000 in
theorem balanced4 : OMA.S_oeis_a274332.HasBalancedTournament 4 :=
  ⟨role, by decide, by decide⟩

end OMA.A274332Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a274332.main) := by
  intro h
  have h9 := h 4 (by decide)
  exact (by norm_num : ¬ Nat.Prime 9) (h9.mp OMA.A274332Disproof.balanced4)
