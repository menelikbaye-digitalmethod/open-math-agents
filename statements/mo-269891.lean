import Mathlib

/-! Source: https://mathoverflow.net/questions/269891 -/

namespace OMA.S_mo_269891

open Polynomial

/-- Powers evaluated by the relation xⁿ = xˢ + 1. -/
def trinomialPower (n s : ℕ) (hs : s < n) (a : ℂ) (k : ℕ) : ℂ :=
  if _hk : n ≤ k then
    trinomialPower n s hs a (k - n + s) + trinomialPower n s hs a (k - n)
  else a ^ k
termination_by k
decreasing_by all_goals omega

/-- A root product for the two trinomials using their sparse power recurrence. -/
theorem main : ∀ (n s i j : ℕ) (hs : s < n) (hj : j < i),
    let f : ℂ[X] := X ^ n - X ^ s - 1
    let g : ℂ[X] := X ^ i - X ^ j - 1
    f.resultant g n i =
      (f.roots.map fun a => trinomialPower n s hs a i - trinomialPower n s hs a j - 1).prod := by sorry

end OMA.S_mo_269891
