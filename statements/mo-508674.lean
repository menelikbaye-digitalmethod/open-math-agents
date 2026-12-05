import Mathlib

/-!
# Equi-integrable absolutely convex sets in L_p (1 < p < 2) contain no copy of the ℓ_p basis

Source: https://mathoverflow.net/questions/508674
Credit: Sudharsan Rajendiran

A bounded subset C of L_p is equi-integrable if lim_{μ(A) → 0} sup_{f ∈ C} ‖f χ_A‖_p = 0.
For p = 1 the Dunford-Pettis theorem says that a bounded C ⊆ L_1 is equi-integrable iff it
contains no sequence equivalent to the unit vector basis of ℓ_1. For bounded absolutely convex
C ⊆ L_p with 1 < p < 2 the asker notes that C is equi-integrable whenever it contains no
sequence equivalent to the ℓ_p basis, and suspects the converse, so that
C equi-integrable ⟺ C contains no sequence equivalent to the unit vector basis of ℓ_p
(known for balls of closed subspaces). This file states the suspected (open) direction:
a bounded, absolutely convex, equi-integrable C ⊆ L_p contains no such sequence.

Conventions: L_p is the real space L_p[0,1] (Lebesgue measure restricted to [0,1]).
Equi-integrability: for every ε > 0 there is δ > 0 such that ‖1_A f‖_p ≤ ε for every
measurable A with μ(A) < δ and every f ∈ C. A sequence (f_n) is equivalent to the unit vector
basis of ℓ_p if there is c > 0 with
c (∑_{i<n} |a_i|^p)^(1/p) ≤ ‖∑_{i<n} a_i f_i‖_p ≤ c⁻¹ (∑_{i<n} |a_i|^p)^(1/p)
for all n and all real scalars a. The instance Fact (1 ≤ p) (implied by 1 < p) supplies the
normed space structure on L_p.
-/

namespace OMA.S_mo_508674

open MeasureTheory

/-- Lebesgue measure on [0,1]. -/
noncomputable abbrev μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Equi-integrability of a subset of L_p[0,1]. -/
def EquiInt (p : ℝ) (C : Set (Lp ℝ (ENNReal.ofReal p) μ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set ℝ, MeasurableSet A → μ A < ENNReal.ofReal δ →
    ∀ f ∈ C, eLpNorm (A.indicator (f : ℝ → ℝ)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ε

/-- The sequence f is equivalent to the unit vector basis of ℓ_p. -/
def EquivEllP (p : ℝ) (f : ℕ → Lp ℝ (ENNReal.ofReal p) μ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (a : ℕ → ℝ),
    c * (∑ i ∈ Finset.range n, |a i| ^ p) ^ (1 / p) ≤ ‖∑ i ∈ Finset.range n, a i • f i‖ ∧
    ‖∑ i ∈ Finset.range n, a i • f i‖ ≤ c⁻¹ * (∑ i ∈ Finset.range n, |a i| ^ p) ^ (1 / p)

theorem main :
    ∀ p : ℝ, 1 < p → p < 2 → ∀ [Fact (1 ≤ ENNReal.ofReal p)] (C : Set (Lp ℝ (ENNReal.ofReal p) μ)),
      Bornology.IsBounded C → AbsConvex ℝ C → EquiInt p C →
      ¬ ∃ f : ℕ → Lp ℝ (ENNReal.ofReal p) μ, (∀ n, f n ∈ C) ∧ EquivEllP p f := by
  sorry

end OMA.S_mo_508674
