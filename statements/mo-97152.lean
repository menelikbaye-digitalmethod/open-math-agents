import Mathlib

/-!
# An algorithm for checking if a nonlinear function is always positive

Source: https://mathoverflow.net/questions/97152
Credit: @marcusbuffett

A program for a continuous function provides a rational approximation
at each rational input and requested precision. The tester is required
to terminate on valid programs only. The interval [0,1] suffices to
refute the proposed algorithm for bounded intervals.
-/

namespace OMA.S_mo_97152

open Nat.Partrec (Code)

noncomputable def rationalValue (v : ℕ) : ℝ :=
  ((Denumerable.ofNat ℤ v.unpair.1 : ℤ) : ℝ) / (v.unpair.2 + 1)

def Represents (c : Code) (f : ℝ → ℝ) : Prop :=
  ∀ (x : ℚ) (k : ℕ), (x : ℝ) ∈ Set.Icc 0 1 →
    ∃ v ∈ c.eval (Nat.pair (Encodable.encode x) k),
      |rationalValue v - f x| ≤ 1 / ((k : ℝ) + 1)

theorem main : ¬ ∃ tester : Code, ∀ c : Code, ∀ f : ℝ → ℝ,
    ContinuousOn f (Set.Icc 0 1) → Represents c f →
    (1 ∈ tester.eval (Encodable.encode c) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x) ∨
    (0 ∈ tester.eval (Encodable.encode c) ∧
      ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x) := by
  sorry

end OMA.S_mo_97152
