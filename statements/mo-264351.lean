import Mathlib

open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_264351

abbrev Coupling := ℝ × ℝ × ℝ

def max4 (a b c d : ℝ) : ℝ := max a (max b (max c d))

def second4 (a b c d : ℝ) : ℝ :=
  max (min a b) (max (min a c) (max (min a d) (max (min b c) (max (min b d) (min c d)))))

def gap4 (a b c d : ℝ) : ℝ := max4 a b c d - second4 a b c d

/-- The gap between the two best energies after identifying simultaneous spin reversal. -/
def gap (x y z : ℝ) : ℝ :=
  gap4 (x+y+z) (x+(-y)+(-z)) ((-x)+y+(-z)) ((-x)+(-y)+z)

def spinValue (b : Bool) : ℝ := if b then 1 else -1

def energy (x y z : ℝ) (s : Fin 3 → Bool) : ℝ :=
  -(x*spinValue (s 0)*spinValue (s 1) + y*spinValue (s 0)*spinValue (s 2) +
    z*spinValue (s 1)*spinValue (s 2))

noncomputable def energyLevels (x y z : ℝ) : Finset ℝ :=
  {-(x+y+z), -(x+(-y)+(-z)), -((-x)+y+(-z)), -((-x)+(-y)+z)}


def squareSum (q : Coupling) : ℝ := q.1^2 + q.2.1^2 + q.2.2^2

def exponent (q : Coupling) : ℝ := (gap q.1 q.2.1 q.2.2)^2

noncomputable def target (μ : Measure ℝ) : Measure Coupling :=
  (μ.prod (μ.prod μ)).withDensity (fun q ↦ ENNReal.ofReal (Real.exp (exponent q)))

noncomputable def boundedAccept (M : ℝ) (q : Coupling) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (exponent q - 16*M^2))

noncomputable def squareTilt (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((16/3)*t^2))

noncomputable def tilted (μ : Measure ℝ) : Measure ℝ := μ.withDensity squareTilt

noncomputable def tiltAccept (q : Coupling) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (exponent q - (16/3)*squareSum q))

theorem main :
    (∀ x y z (s : Fin 3 → Bool), (fun i ↦ !(s i)) ≠ s ∧
      energy x y z (fun i ↦ !(s i)) = energy x y z s) ∧
    (∀ x y z, Finset.univ.image (energy x y z) = energyLevels x y z) ∧
    (∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c →
      gap a b c = 2*(a+b) ∧ gap a b (-c) = 2*(b-a)) ∧
    (∀ q : Coupling, exponent q ≤ (16/3)*squareSum q) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (M : ℝ), 0 ≤ M →
      (∀ᵐ x ∂μ, |x| ≤ M) →
      (∀ᵐ q ∂(μ.prod (μ.prod μ)), ENNReal.ofReal (Real.exp (-16*M^2)) ≤ boundedAccept M q ∧
        boundedAccept M q ≤ 1) ∧
      (μ.prod (μ.prod μ)).withDensity (boundedAccept M) =
        ENNReal.ofReal (Real.exp (-16*M^2)) • target μ) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [IsFiniteMeasure (tilted μ)],
      (∀ q, tiltAccept q ≤ 1) ∧
      ((tilted μ).prod ((tilted μ).prod (tilted μ))).withDensity tiltAccept = target μ) ∧
    target (gaussianReal 0 1) Set.univ = ⊤ := by
  sorry

end OMA.S_mo_264351

