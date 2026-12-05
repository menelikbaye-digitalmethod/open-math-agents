import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# The parameter in an asymptotic to the inverse Riemann counting function
Source: https://oeis.org/A397443 (Alain Rocchelli, 2026)
Credit: @NOELOO6

Use the conventional ratio-one meaning of asymptotic equivalence. The
parameter c is the integration cutoff in the source's PARI code. The result
holds for every cutoff and in fact for every target sequence. The last
identity distinguishes the parameters at the finer error scale n/log n.
-/
namespace OMA.S_oeis_a397443
open Finset Filter Asymptotics
open scoped Topology
noncomputable section

def expansion (A : ℝ) (n : ℕ) : ℝ :=
  n*(Real.log n+Real.log (Real.log n)-1+(Real.log (Real.log n)-A)/Real.log n)

def count (c x : ℝ) : ℝ :=
  ∑ m∈Icc 1 ⌊Real.log x/Real.log c⌋₊,
    (ArithmeticFunction.moebius m:ℝ)/m * ∫ t in c..x^((m:ℝ)⁻¹), (Real.log t)⁻¹

def source (c : ℝ) (n : ℕ) : ℝ := (sInf {k : ℕ | 2≤k ∧ ⌊count c k⌋=(n:ℤ)} : ℕ)

theorem main : (∀ c : ℝ, ¬ (∀ A : ℝ, (expansion A ~[atTop] source c) ↔ A=2)) ∧
    (∀ a : ℕ → ℝ, ¬ (∀ A : ℝ, (expansion A ~[atTop] a) ↔ A=2)) ∧
    (∀ A B : ℝ, expansion A ~[atTop] expansion B) ∧
    (∀ A B : ℝ, ∀ n : ℕ, 2≤n → (expansion A n-expansion B n)/((n:ℝ)/Real.log n)=B-A) := by
  sorry

end
end OMA.S_oeis_a397443
