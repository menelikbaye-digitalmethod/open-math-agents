import Mathlib

/-!
# Number of distinct normalized vectors from the center of a hexagon in a hexagonal grid

Source: https://mathoverflow.net/questions/403849
Credit: @marcusbuffett

Question: in an infinite grid of regular hexagons, fix an origin hexagon. For n a natural number, find
an expression in n for the number of distinct normalized vectors from the center of the origin hexagon to
the centers of the hexagons at distance at most n (distance measured in hexagons). The asker computed
6, 12, 24, 36, 60, 72, 108, ... for n = 1, 2, 3, ....

Reading: the plane is the complex plane, and the hexagon centers are a + b w for integers a, b, where
w = 1/2 + i sqrt(3)/2 (any other placement of the grid is similar to this one and has the same count).
The hexagon distance of a + b w from the origin is max(|a|, |b|, |a + b|). The origin itself has no
normalized vector, so it is left out. The normalized vector of z is z / |z|.

The statement records the answer: 6 * (totient 1 + ... + totient n).
-/

namespace OMA.S_mo_403849

noncomputable def hexCenter (a b : ℤ) : ℂ := ⟨a + b / 2, b * Real.sqrt 3 / 2⟩

def hexDist (a b : ℤ) : ℤ := max (max |a| |b|) |a + b|

def directions (n : ℕ) : Set ℂ :=
  {v | ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ hexDist a b ≤ n ∧ v = (‖hexCenter a b‖ : ℂ)⁻¹ * hexCenter a b}

theorem main : ∀ n : ℕ, (directions n).ncard = 6 * ∑ k ∈ Finset.Icc 1 n, k.totient := by
  sorry

end OMA.S_mo_403849
