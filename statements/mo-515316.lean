import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Average residual index of two multiplicatively independent integers

Source: https://mathoverflow.net/questions/515316 (Emanuel)
Credit: @OriRune

This is the existence of the bounded-error asymptotic in the first question.
The coefficient is allowed to depend on the pair, as in that question. No
universal value of the coefficient or limit of the error is asserted.
-/

namespace OMA.S_mo_515316

open Filter

def MultiplicativelyIndependent (a b : ℤ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧
    ∀ i j : ℤ, (a : ℚ) ^ i * (b : ℚ) ^ j = 1 → i = 0 ∧ j = 0

/-- Used only at primes not dividing `a * b`, where both residues are units.
The two orders have least common multiple equal to the order of the subgroup
they generate in the cyclic multiplicative group. -/
noncomputable def residualIndex (a b : ℤ) (p : ℕ) : ℕ :=
  (p - 1) / Nat.lcm (orderOf (a : ZMod p)) (orderOf (b : ZMod p))

noncomputable def indexSum (a b : ℤ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (Nat.floor x + 1)).filter
      (fun p : ℕ => Nat.Prime p ∧ ¬ ((p : ℤ) ∣ a * b)),
    (residualIndex a b p : ℝ) / (p : ℝ)

theorem main :
    ∀ a b : ℤ, MultiplicativelyIndependent a b →
      ∃ A C : ℝ, ∀ᶠ x : ℝ in atTop,
        |indexSum a b x - A * Real.log (Real.log x)| ≤ C := by
  sorry

end OMA.S_mo_515316
