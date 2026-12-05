import Mathlib

/-!
# The lonely molecule in a reflecting cube

Source: https://mathoverflow.net/questions/177018/the-lonely-molecule
Credit: @romechenko

The rational-independence case is the torus argument from the source
discussion. The two-particle examples retain distinct speeds and distinct
irrational axis angles, with failure on positive-measure sets of starting points.
-/

namespace OMA.S_mo_177018

open MeasureTheory
open scoped BigOperators

abbrev Configuration (n d : ℕ) := Fin n → Fin d → ℝ

def unitCube (n d : ℕ) : Set (Configuration n d) :=
  {x | ∀ i j, x i j ∈ Set.Icc 0 1}

/-- Reflection in the two endpoints of the unit interval. -/
noncomputable def reflect (r : ℝ) : ℝ :=
  1 - |2 * Int.fract (r / 2) - 1|

noncomputable def position {n d : ℕ} (x v : Configuration n d) (t : ℝ) :
    Configuration n d :=
  fun i j => reflect (x i j + t * v i j)

noncomputable def separation {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ j, (a j - b j) ^ 2)

def NoIntegerRelation {n d : ℕ} (v : Configuration n d) : Prop :=
  ∀ c : Fin n → Fin d → ℤ, (∑ i, ∑ j, (c i j : ℝ) * v i j) = 0 → ∀ i j, c i j = 0

def VisitsEveryConfiguration {n d : ℕ} (x v : Configuration n d) : Prop :=
  ∀ y ∈ unitCube n d, ∀ ε : ℝ, 0 < ε →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i j, |position x v t i j - y i j| < ε

def FitsInSubcube {n d : ℕ} (x : Configuration n d) (side : ℝ) : Prop :=
  ∃ corner : Fin d → ℝ, ∀ j, 0 ≤ corner j ∧ corner j + side ≤ 1 ∧
    ∀ i, x i j ∈ Set.Icc (corner j) (corner j + side)

def CollisionFree {n d : ℕ} (x v : Configuration n d) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ i j, i ≠ j → position x v t i ≠ position x v t j

def exampleVelocity : Configuration 2 2 :=
  fun i j => if j = 0 then 1 else if i = 0 then 2 else 6

noncomputable def axisAngle (v : Configuration 2 2) (i j : Fin 2) : ℝ :=
  Real.arccos (v i j / separation (v i) 0)

def MeetsSpeedAndAngleConditions (v : Configuration 2 2) : Prop :=
  Function.Injective (fun i => separation (v i) 0) ∧
    Function.Injective (fun ij : Fin 2 × Fin 2 => axisAngle v ij.1 ij.2) ∧
    ∀ i j, Irrational (axisAngle v i j / Real.pi)

theorem main :
    (∀ (n d : ℕ) (x v : Configuration n d), x ∈ unitCube n d →
      (VisitsEveryConfiguration x v ↔ NoIntegerRelation v)) ∧
    (∀ (n d : ℕ), 2 ≤ n → 0 < d → ∀ (x v : Configuration n d),
      x ∈ unitCube n d → NoIntegerRelation v →
      (∀ i : Fin n, IsLUB {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
        ∀ j : Fin n, j ≠ i → r ≤ separation (position x v t i) (position x v t j)}
        (Real.sqrt d)) ∧
      IsGLB {vol : ℝ | ∃ t side : ℝ, 0 ≤ t ∧ 0 ≤ side ∧
        FitsInSubcube (position x v t) side ∧ vol = side ^ d} 0) ∧
    (∀ (x v : Configuration 2 2), x ∈ unitCube 2 2 →
      MeetsSpeedAndAngleConditions v → ∃ t : ℝ, 0 ≤ t ∧
        2 / 3 ≤ separation (position x v t 0) (position x v t 1)) ∧
    (MeetsSpeedAndAngleConditions exampleVelocity ∧
      (∀ ε : ℝ, 0 < ε → 0 < volume {x : Configuration 2 2 | x ∈ unitCube 2 2 ∧
        CollisionFree x exampleVelocity ∧ ∀ t : ℝ, 0 ≤ t →
          separation (position x exampleVelocity t 0) (position x exampleVelocity t 1) <
            2 / 3 + ε}) ∧
      0 < volume {x : Configuration 2 2 | x ∈ unitCube 2 2 ∧
        CollisionFree x exampleVelocity ∧ ∀ t : ℝ, 0 ≤ t →
          ¬ FitsInSubcube (position x exampleVelocity t) (1 / 20)}) := by
  sorry

end OMA.S_mo_177018
