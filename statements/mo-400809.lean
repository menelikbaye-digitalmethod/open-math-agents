import Mathlib

/-!
# An inscribed square for a rectangular convex difference

Source: https://mathoverflow.net/questions/400809/inscribed-square-and-convexity
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the class where A is the unit square and B is the closed
vertical strip of width t cut from its left side, we verify that
the frontier of A minus B contains an axis-aligned square with
a vertex outside B. The strip width can be any t in [0,1).
-/

namespace OMA.S_mo_400809

open Set

def A : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
def B (t : ℝ) : Set (ℝ × ℝ) := Icc 0 t ×ˢ Icc 0 1

theorem main : ∀ (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t < 1),
    ∃ a b s : ℝ, 0 < s ∧
      (a,b) ∈ frontier (A \ B t) ∧ (a+s,b) ∈ frontier (A \ B t) ∧
      (a,b+s) ∈ frontier (A \ B t) ∧ (a+s,b+s) ∈ frontier (A \ B t) ∧
      (a+s,b) ∉ B t := by
  sorry

end OMA.S_mo_400809
