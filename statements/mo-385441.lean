import Mathlib

/-!
# About definition of NTA domain

Source: https://mathoverflow.net/questions/385441
Credit: @harryxo

Does replacing the exterior corkscrew condition by a uniform lower bound on the
relative volume of the complement change the definition of an NTA domain?

Formalization notes
* A corkscrew ball at a boundary point is contained in the ball of radius `r`
  around that point and has radius `a * r` for a uniform positive `a`.
  Rescaling the test radius gives the equivalent convention in Definition 3.2
  of De Silva and Savin, https://arxiv.org/abs/1909.00062.
* The test is at every boundary point and every positive radius up to a
  uniform cutoff. Volume is Euclidean Lebesgue measure.
* The two versions have a common interior corkscrew and Harnack-chain
  requirement. The equivalence of their exterior requirements is stated under
  the common interior corkscrew hypothesis. It applies in particular with
  the same Harnack-chain, boundedness and connectedness hypotheses on both sides.
-/

open Set Metric MeasureTheory

namespace OMA.S_mo_385441

def Corkscrew {n : ℕ} (D S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
    ∀ x ∈ frontier D, ∀ r : ℝ, 0 < r → r ≤ R →
      ∃ y, ball y (a * r) ⊆ ball x r ∩ S

def ExteriorDensity {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ c R : ℝ, 0 < c ∧ 0 < R ∧
    ∀ x ∈ frontier D, ∀ r : ℝ, 0 < r → r ≤ R →
      ENNReal.ofReal c * volume (ball x r) ≤ volume (ball x r \ D)

theorem main : ∀ (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))),
    IsOpen D → Corkscrew D D → (Corkscrew D Dᶜ ↔ ExteriorDensity D) := by
  sorry

end OMA.S_mo_385441
