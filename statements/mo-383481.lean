import Mathlib

/-!
# Positive relative density of primes with small order of two

Source: https://mathoverflow.net/questions/383481
Author: KhashF

The specific question asks whether some exponent strictly between zero
and one and some positive constant give a set of positive density
among the primes. The prime 2 is omitted because 2 is not a unit modulo 2.
-/

namespace OMA.S_mo_383481

open Filter Finset
open scoped Topology

noncomputable def smallOrderCount (C ε : ℝ) (x : ℕ) : ℕ := by
  classical
  exact ((range (x + 1)).filter fun p =>
    2 < p ∧ p.Prime ∧ (orderOf (2 : ZMod p) : ℝ) ≤ C * (p : ℝ) ^ ε).card

theorem main :
    ∃ ε C δ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < C ∧ 0 < δ ∧
      Tendsto (fun x : ℕ => (smallOrderCount C ε x : ℝ) / (x.primeCounting : ℝ))
        atTop (𝓝 δ) := by
  sorry

end OMA.S_mo_383481
