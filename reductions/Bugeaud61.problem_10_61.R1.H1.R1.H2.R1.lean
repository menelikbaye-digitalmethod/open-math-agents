import OMAReductions.R_Bugeaud61_problem_10_61_R1_H1_R1

/-!
# Reduction Bugeaud61.problem_10_61.R1.H1.R1.H2.R1: even vs odd mid-range coefficients

The parent asks for a uniform integer approximation of Cantor orbits for
cubic coefficients `8 ≤ m < 100`. That family splits into even `m` (H1)
and odd `m` (H2).
-/

-- Credit: @josephabickel

open Bugeaud61

namespace OMA.R_Bugeaud61_problem_10_61_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (m : ℕ) (a : ℝ), Even m → 8 ≤ m → m < 100 → 2 < a →
    a ^ 3 = (m : ℝ) * a ^ 2 + 1 →
    ∀ x ∈ pisotCantorSet a, ∀ n : ℕ, ∃ z : ℤ, |x * a ^ (n + 1) - (z : ℝ)| ≤ 11 / 24

def H2 : Prop :=
  ∀ (m : ℕ) (a : ℝ), Odd m → 8 ≤ m → m < 100 → 2 < a →
    a ^ 3 = (m : ℝ) * a ^ 2 + 1 →
    ∀ x ∈ pisotCantorSet a, ∀ n : ℕ, ∃ z : ℤ, |x * a ^ (n + 1) - (z : ℝ)| ≤ 11 / 24

theorem main : H1 → H2 → OMA.R_Bugeaud61_problem_10_61_R1_H1_R1.H2 := by
  intro heven hodd m a hm8 hm100 ha root x hx n
  rcases Nat.even_or_odd m with h | h
  · exact heven m a h hm8 hm100 ha root x hx n
  · exact hodd m a h hm8 hm100 ha root x hx n

end OMA.R_Bugeaud61_problem_10_61_R1_H1_R1_H2_R1
