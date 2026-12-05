import Mathlib

namespace OMA.S_mo_374265

open Complex Set

def F : ℂ → ℂ := fun z => z ^ 2

def u : ℂ → ℝ := fun z => (F z).re

def S : Set ℂ := {z | z.re = 0 ∧ (1 + z ^ 2).re > 0}

theorem main :
    IsOpen (Set.univ : Set ℂ) ∧
    Differentiable ℂ F ∧
    S = {z : ℂ | z.re = 0 ∧ |z.im| < 1} ∧
    closure S = {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} ∧
    IsCompact (closure S) ∧
    closure S ⊆ (Set.univ : Set ℂ) ∧
    (0 : ℂ) ∈ S ∧
    u 0 = 0 ∧
    (∀ z ∈ closure S, u z ≤ u 0) ∧
    (∃ z ∈ S, u z ≠ u 0) := by
  sorry

end OMA.S_mo_374265
