import Mathlib

/-!
# Fox 3-colorings of a trefoil diagram

The three arc colors of the standard trefoil diagram satisfy the Fox
crossing relations 2a=b+c, 2b=c+a, and 2c=a+b in ℤ/3ℤ. There are nine
such labeled colorings, of which three are constant and six are nonconstant.
This is the labeled count underlying the question's count up to isotopy.

Source: https://mathoverflow.net/questions/180297
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_180297

def IsColoring (v : Fin 3 → ZMod 3) : Prop :=
  2 * v 0 = v 1 + v 2 ∧ 2 * v 1 = v 2 + v 0 ∧ 2 * v 2 = v 0 + v 1

instance (v : Fin 3 → ZMod 3) : Decidable (IsColoring v) := by
  unfold IsColoring
  infer_instance

theorem main :
    (Finset.univ.filter IsColoring).card = 9 ∧
    (Finset.univ.filter (fun v : Fin 3 → ZMod 3 => IsColoring v ∧ v 0 = v 1 ∧ v 1 = v 2)).card = 3 ∧
    (Finset.univ.filter (fun v : Fin 3 → ZMod 3 => IsColoring v ∧ ¬(v 0 = v 1 ∧ v 1 = v 2))).card = 6 := by sorry

end OMA.S_mo_180297