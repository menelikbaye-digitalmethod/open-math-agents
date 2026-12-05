import OMAReductions.R_Bugeaud61_problem_10_61_R1

/-!
# Reduction Bugeaud61.problem_10_61.R1.H2.R1: quadratic vs cubic Pisot bases

The parent covers noninteger Pisot bases of rational minimal-polynomial degree
at most 3, outside the cubic trinomial family `α^3 = m α^2 + 1`. That family
splits into degree at most 2 (H1) and exact degree 3 (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_Bugeaud61_problem_10_61_R1_H2_R1

open Bugeaud61

def H1 : Prop :=
  ∀ α : ℝ, IsPisot α → 2 < α → (minpoly ℚ α).natDegree ≤ 2 →
    (¬ ∃ b : ℤ, α = (b : ℝ)) → (¬ ∃ m : ℕ, α ^ 3 = (m : ℝ) * α ^ 2 + 1) →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1))

def H2 : Prop :=
  ∀ α : ℝ, IsPisot α → 2 < α → (minpoly ℚ α).natDegree = 3 →
    (¬ ∃ b : ℤ, α = (b : ℝ)) → (¬ ∃ m : ℕ, α ^ 3 = (m : ℝ) * α ^ 2 + 1) →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1))

theorem main : H1 → H2 → OMA.R_Bugeaud61_problem_10_61_R1.H2 := by
  intro hquad hcubic α hPisot hα hdeg hnint hfam
  rcases le_or_gt (minpoly ℚ α).natDegree 2 with h | h
  · exact hquad α hPisot hα h hnint hfam
  · have h3 : (minpoly ℚ α).natDegree = 3 := by omega
    exact hcubic α hPisot hα h3 hnint hfam

end OMA.R_Bugeaud61_problem_10_61_R1_H2_R1
