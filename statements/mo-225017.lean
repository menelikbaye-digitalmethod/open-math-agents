import Mathlib
/-! # Memorylessness of residence times for a Markov process
https://mathoverflow.stackexchange.com/questions/225017 -/
namespace OMA.S_mo_225017
open MeasureTheory Set
/-- A finite collection of state observations, at offsets from `a`. -/
def cyl {Ω E : Type*} (X : ℝ → Ω → E) (a : ℝ) (F : Finset ℝ) (f : ℝ → E) : Set Ω := {w | ∀ u ∈ F, X (a+u) w = f u}
/-- Survival of the first holding time through `d`. -/
def stay {Ω E : Type*} (X : ℝ → Ω → E) (i : E) (d : ℝ) : Set Ω := {w | ∀ u ∈ Icc 0 d, X u w = i}
/-- `q j B g` is the future cylinder probability given current state `j`.
The Markov identity is written without division so null histories cause no problem.
The path assumption is right continuity in a finite discrete state space. -/
theorem main : ∀ {Ω E : Type*} [MeasurableSpace Ω] [Fintype E] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Ω → E) (i : E),
 (∀ᵐ w ∂P, X 0 w = i) → (∀ u ≥ 0, ∀ j, MeasurableSet {w | X u w = j}) →
 (∀ w u, 0 ≤ u → ∃ b > u, ∀ v ∈ Ico u b, X v w = X u w) →
 ∀ (q : E → Finset ℝ → (ℝ → E) → ENNReal),
   (∀ s ≥ 0, ∀ (A B : Finset ℝ) (f g : ℝ → E), s ∈ A →
     (∀ u ∈ A, u ∈ Icc 0 s) → (∀ v ∈ B, 0 ≤ v) →
     P (cyl X 0 A f ∩ cyl X s B g) = P (cyl X 0 A f) * q (f s) B g) →
   ∀ s ≥ 0, ∀ t ≥ 0, P (stay X i (s+t)) = P (stay X i s) * P (stay X i t) := by sorry
end OMA.S_mo_225017
