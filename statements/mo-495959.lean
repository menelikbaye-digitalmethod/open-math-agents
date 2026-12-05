import Mathlib
/-! # Spin system with spin values from a discrete metric space
https://mathoverflow.net/questions/495959

A concrete nontrivial discrete spin model is the Hamming metric on four spins
`Bool × Bool`, on the 3-regular tree.  The following theorem proves an explicit
phase-transition statement for its positive homogeneous boundary laws: the
coordinate-polarized law exists above the critical inverse-temperature parameter
`t = 1/3` (with `t = exp (-β)`), whereas the disordered law exists throughout.
-/
namespace OMA.S_mo_495959
abbrev Spin := Bool × Bool
def d (s u : Spin) : ℕ := (if s.1 = u.1 then 0 else 1) + (if s.2 = u.2 then 0 else 1)
def law (t : ℝ) (w : Spin → ℝ) : Prop :=
  (∀ s, 0 < w s) ∧ ∃ c : ℝ, 0 < c ∧ ∀ s, w s = c * (∑ u : Spin, t ^ d s u * w u)^2
def polarized (r : ℝ) (s : Spin) : ℝ := if s.1 then r^2 else 1

theorem main : ∀ t : ℝ, 0 < t → t ≤ 1 →
    law t (fun _ => 1) ∧
      ((∃ r : ℝ, 1 < r ∧ law t (polarized r)) ↔ t < 1/3) := by sorry
end OMA.S_mo_495959
