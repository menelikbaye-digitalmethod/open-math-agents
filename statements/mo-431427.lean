import Mathlib

/-! # 3-term recurrence relation including integral or differential operator for polynomials
Source: https://mathoverflow.net/questions/431427

A classical example for the existence question is the probabilists' Hermite
family. Its consecutive members satisfy a three-term differential recurrence.
-/

namespace OMA.S_mo_431427

open Polynomial

theorem main : ∀ n : ℕ,
    derivative (hermite (n + 2)) = hermite (n + 1) +
      X * derivative (hermite (n + 1)) - (n + 1) • derivative (hermite n) := by
  sorry

end OMA.S_mo_431427
