import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# A resultant bound for self-intersections of a Laurent polynomial curve

MathOverflow 199855 asks for an estimate in terms of the Laurent coefficients.
https://mathoverflow.net/questions/199855

The coefficient at index i represents the exponent i minus D. On the unit
circle, a Laurent polynomial and its complex conjugate have ordinary polynomial
numerators over the same denominator. Removing the diagonal factor from the
two equality equations gives a resultant bound on distinct self-intersection
values. A zero resultant gives the infinite bound.
-/

namespace OMA.S_mo_199855

open Polynomial
open scoped BigOperators ComplexConjugate

noncomputable def numerator (D : ℕ) (p : Fin (2 * D + 1) → ℂ) : ℂ[X] :=
  ∑ i, C (p i) * X ^ i.val

noncomputable def conjugateNumerator (D : ℕ) (p : Fin (2 * D + 1) → ℂ) : ℂ[X] :=
  ∑ i, C (conj (p i)) * X ^ (2 * D - i.val)

noncomputable def curve (D : ℕ) (p : Fin (2 * D + 1) → ℂ) (z : ℂ) : ℂ :=
  (numerator D p).eval z / z ^ D

noncomputable def difference (D : ℕ) (q : ℂ[X]) : Polynomial (ℂ[X]) :=
  (C (X ^ D) * q.map C - C q * X ^ D) /ₘ (X - C X)

noncomputable def crossingResultant (D : ℕ) (p : Fin (2 * D + 1) → ℂ) : ℂ[X] :=
  let f := difference D (numerator D p)
  let g := difference D (conjugateNumerator D p)
  f.resultant g (max 1 f.natDegree) (max 1 g.natDegree)

def crossingValues (D : ℕ) (p : Fin (2 * D + 1) → ℂ) : Set ℂ :=
  {v | ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ z ≠ w ∧ curve D p z = v ∧ curve D p w = v}

theorem main : ∀ (D : ℕ) (p : Fin (2 * D + 1) → ℂ),
    (∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → z ≠ w →
      (curve D p z = curve D p w ↔
        (difference D (numerator D p)).eval₂ (evalRingHom z) w = 0 ∧
        (difference D (conjugateNumerator D p)).eval₂ (evalRingHom z) w = 0)) ∧
    (crossingValues D p).encard ≤
      (if crossingResultant D p = 0 then ⊤ else ((crossingResultant D p).natDegree : ℕ∞)) := by
  sorry

end OMA.S_mo_199855
