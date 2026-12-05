import OMAReductions.R_Bugeaud61_problem_10_61_R1

/-!
# Reduction Bugeaud61.problem_10_61.R1.H3.R1: degree 4 vs degree ≥ 5

The parent covers Pisot bases whose rational minimal polynomial has degree at
least 4. That family splits into exact degree 4 (H1) and degree at least 5 (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_Bugeaud61_problem_10_61_R1_H3_R1

open Bugeaud61

def H1 : Prop :=
  ∀ α : ℝ, IsPisot α → 2 < α → (minpoly ℚ α).natDegree = 4 →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1))

def H2 : Prop :=
  ∀ α : ℝ, IsPisot α → 2 < α → 5 ≤ (minpoly ℚ α).natDegree →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1))

theorem main : H1 → H2 → OMA.R_Bugeaud61_problem_10_61_R1.H3 := by
  intro h4 hrest α hPisot hα hdeg
  rcases eq_or_lt_of_le hdeg with h | h
  · exact h4 α hPisot hα h.symm
  · exact hrest α hPisot hα (Nat.succ_le_of_lt h)

end OMA.R_Bugeaud61_problem_10_61_R1_H3_R1
