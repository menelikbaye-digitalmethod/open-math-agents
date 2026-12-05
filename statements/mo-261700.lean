import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The sharp isoperimetric-invisibility product for Jordan regions
Left to Solve: https://lefttosolve.com/p/mo-261700
MathOverflow: https://mathoverflow.net/questions/261700/shape-that-balances-isoperimetric-ratio-with-invisibility

The original update suggests 1/4, approached by two disks with a
vanishing connector. We state the sharp supremum, not its attainment:
the two tangent disks are not themselves a Jordan region.
-/

open Set MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_261700

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Loop := ℝ → Plane

/-- All polygonal lengths in partitions of one traversal of a loop. -/
def partitionLengths (γ : Loop) : Set ℝ :=
  {l | ∃ (n : ℕ) (t : Fin (n+1) → ℝ),
    StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
    l = ∑ i : Fin n, dist (γ (t i.castSucc)) (γ (t i.succ))}

noncomputable def perimeter (γ : Loop) : ℝ := sSup (partitionLengths γ)

/-- Compact closed Jordan region with nonempty interior and rectifiable
boundary, together with a chosen parametrization of that boundary. -/
def IsJordanRegion (S : Set Plane) (γ : Loop) : Prop :=
  IsCompact S ∧ (interior S).Nonempty ∧ S = closure (interior S) ∧
  Continuous γ ∧ Function.Periodic γ 1 ∧ InjOn γ (Ico 0 1) ∧
  range γ = frontier S ∧ BddAbove (partitionLengths γ) ∧ 0 < perimeter γ

def invisiblePairs (S : Set Plane) : Set (Plane × Plane) :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧
    ∃ t ∈ Icc (0 : ℝ) 1, (1-t) • p.1 + t • p.2 ∉ S}

noncomputable def score (S : Set Plane) (γ : Loop) : ℝ :=
  let area := (volume S).toReal
  let inv := ((volume.prod volume) (invisiblePairs S)).toReal / area^2
  (4 * Real.pi * area / (perimeter γ)^2) * inv

def SharpProduct : Prop :=
  IsLUB {z : ℝ | ∃ (S : Set Plane) (γ : Loop),
    IsJordanRegion S γ ∧ z = score S γ} (1/4)

/-- Statement only; no proof is claimed. -/
theorem main : SharpProduct := by
  sorry

end OMA.S_mo_261700

