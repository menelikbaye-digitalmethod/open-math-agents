import Mathlib

/-!
# Borel rank of certain automorphism orbits in $L_p$ lattices

Source: https://mathoverflow.net/questions/311336
Credit: @Aryan-Poonacha

Assuming I'm right that they are Borel sets, what are their ranks?

The real Banach lattice uses Lebesgue measure restricted to the unit interval.
A is the positive part of the unit sphere. B consists of its elements disjoint
from another element of A, and C is its relative complement. A set is Fσ
exactly when its complement is Gδ. All four assertions use the norm topology.
There was no accepted answer on 2026-11-29. The question and comments discuss
analyticity. The exact ranks and their proof here are this submission's own.
-/

namespace OMA.S_mo_311336

open MeasureTheory Set
open scoped ENNReal

noncomputable def μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

noncomputable abbrev X (p : ℝ≥0∞) := Lp ℝ p μ

def A (p : ℝ≥0∞) [Fact (1 ≤ p)] : Set (X p) := {f : X p | ‖f‖ = 1 ∧ (0 : X p) ≤ f}

def B (p : ℝ≥0∞) [Fact (1 ≤ p)] : Set (X p) := {f | f ∈ A p ∧ ∃ g ∈ A p, f ⊓ g = 0}

theorem main : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
    IsGδ ((B p)ᶜ) ∧ ¬ IsGδ (B p) ∧
    IsGδ (A p \ B p) ∧ ¬ IsGδ ((A p \ B p)ᶜ) := by
  sorry

end OMA.S_mo_311336
