import Mathlib

/-!
# Can you describe all rational solutions to these simple-looking equations?

Source: https://mathoverflow.net/questions/452461
Credit: @bry789123-star

The post says about its third equation `y^2 + x^2 y + z^2 + 1 = 0`:
the last equation has no integer solutions, but has rational ones.
Exactly this fact is stated here: there is no integer solution, and there
is a rational solution. The wider question of the post (to describe all
rational solutions of the three equations) is not what is stated.
-/

namespace OMA.S_mo_452461

theorem main :
    (¬ ∃ x y z : ℤ, y ^ 2 + x ^ 2 * y + z ^ 2 + 1 = 0) ∧
      (∃ x y z : ℚ, y ^ 2 + x ^ 2 * y + z ^ 2 + 1 = 0) := by
  sorry

end OMA.S_mo_452461
