import Mathlib

/-!
Existence of a finitely additive Lebesgue extension with no interval-half splitter
Source: https://mathoverflow.net/questions/204409
Credit: @jaredwilder

READING CHOICES:
- Identify a measure on the powerset of [0,1] with a nonnegative charge
  on all subsets of R, supported in [0,1].
- A charge is finitely additive on disjoint sets and normalized to mass 1.
- It agrees with the restricted Lebesgue measure on every Lebesgue-measurable set.
- Intervals I are closed [a,b] with 0<=a<=b<=1. This is equivalent to all
  subinterval conventions because finite additivity and zero singleton mass
  imply endpoints do not matter.
- The source asks if every extension has an X splitting all interval masses.
  We disprove by asserting existence of an extension for which no such X exists.
-/

open MeasureTheory Set
namespace OMA.S_mo_204409

abbrev Charge : Type := Set ℝ → ℝ

noncomputable def refMass (A : Set ℝ) : ℝ :=
  (volume (A ∩ Set.Icc (0:ℝ) 1)).toReal

def IsExtension (m : Charge) : Prop :=
  (∀ A : Set ℝ, 0 ≤ m A) ∧
  m ∅ = 0 ∧ m Set.univ = 1 ∧
  (∀ A B : Set ℝ, Disjoint A B → m (A ∪ B) = m A + m B) ∧
  (∀ A : Set ℝ, MeasurableSet A → m A = refMass A)

def IsHalfSplitter (m : Charge) : Prop :=
  ∃ X : Set ℝ, X ⊆ Set.Icc (0:ℝ) 1 ∧
    ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      m (X ∩ Set.Icc a b) = (b-a)/2

theorem main : ∃ m : Charge, IsExtension m ∧ ¬ IsHalfSplitter m := by
  sorry

end OMA.S_mo_204409
