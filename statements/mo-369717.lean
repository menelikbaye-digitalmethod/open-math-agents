import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An oscillation lower bound for a truncated Mertens sum

Source: https://mathoverflow.net/questions/369717. The lower bound uses the
absolute value on an unbounded set of inputs, with a constant that may
depend on the weights and ε. The zero supremum is over nontrivial zeros.
Credit: @OriRune
-/

namespace OMA.S_mo_369717

open Filter
open scoped BigOperators Topology

noncomputable section
open scoped Classical

def mertens (y : ℝ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.moebius n

def weightSum (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

def truncated (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Real.sqrt x < (n : ℝ) ∧ (n : ℝ) < x),
    a n * (mertens (x / (n : ℝ)) : ℝ)

def zeroSupremum : ℝ :=
  sSup {r : ℝ | ∃ s : ℂ, riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ r = s.re}

theorem main :
    ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        c * Real.sqrt x / Real.log x ≤ weightSum a x) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1 < x ∧
          C * x ^ (zeroSupremum - ε) ≤ |truncated a x| := by
  sorry

end

end OMA.S_mo_369717
