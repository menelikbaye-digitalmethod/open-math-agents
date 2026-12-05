import OMAReductions.R_Bugeaud61_problem_10_61_R1_H1_R1

/-!
# Reduction Bugeaud61.problem_10_61.R1.H1.R1.H1.R1: even vs odd small coefficients

The parent covers the four cubic coefficients `2 ≤ m ≤ 5`. That family splits
into even `m` (H1) and odd `m` (H2).
-/

-- Credit: @josephabickel

open Bugeaud61

namespace OMA.R_Bugeaud61_problem_10_61_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (m : ℕ) (a : ℝ), Even m → 2 ≤ m → m ≤ 5 → IsPisot a → 2 < a →
    a ^ 3 = (m : ℝ) * a ^ 2 + 1 → ∀ x ∈ pisotCantorSet a,
    ¬ IsEquidistributedModuloOne (fun n : ℕ => x * a ^ (n + 1))

def H2 : Prop :=
  ∀ (m : ℕ) (a : ℝ), Odd m → 2 ≤ m → m ≤ 5 → IsPisot a → 2 < a →
    a ^ 3 = (m : ℝ) * a ^ 2 + 1 → ∀ x ∈ pisotCantorSet a,
    ¬ IsEquidistributedModuloOne (fun n : ℕ => x * a ^ (n + 1))

theorem main : H1 → H2 → OMA.R_Bugeaud61_problem_10_61_R1_H1_R1.H1 := by
  intro heven hodd m a hm2 hm5 hPisot ha root x hx
  rcases Nat.even_or_odd m with h | h
  · exact heven m a h hm2 hm5 hPisot ha root x hx
  · exact hodd m a h hm2 hm5 hPisot ha root x hx

end OMA.R_Bugeaud61_problem_10_61_R1_H1_R1_H1_R1
