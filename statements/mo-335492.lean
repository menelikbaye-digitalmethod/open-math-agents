import Mathlib

/-!
# Aperiodic tile with rational area

Source: https://mathoverflow.net/questions/335492
Credit: @romechenko
-/

namespace OMA.S_mo_335492

open MeasureTheory

abbrev Plane := UpperHalfPlane

def segment (x y : Plane) : Set Plane :=
  {z | dist x z + dist z y = dist x y}

def nextVertex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def previousVertex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def side {n : ℕ} (v : Fin n → Plane) (i : Fin n) : Set Plane :=
  segment (v i) (v (nextVertex i))

/-- The sides of a filled compact polygon trace a simple closed geodesic boundary. -/
def IsPolygon {n : ℕ} (v : Fin n → Plane) (P : Set Plane) : Prop :=
  3 ≤ n ∧ Function.Injective v ∧ IsCompact P ∧ (interior P).Nonempty ∧
  P = closure (interior P) ∧ frontier P = (⋃ i, side v i) ∧
  ∀ i j, i ≠ j → side v i ∩ side v j ⊆
    ({v i, v (nextVertex i)} : Set Plane) ∩ {v j, v (nextVertex j)}

/-- At a reflex corner, the interior angle is the complement of this angle in 2π.
Rationality in units of π is equivalent for the two angles. -/
noncomputable def smallerAngle (a b c : Plane) : ℝ :=
  Real.arccos
    ((Real.cosh (dist b a) * Real.cosh (dist b c) - Real.cosh (dist a c)) /
      (Real.sinh (dist b a) * Real.sinh (dist b c)))

def IsTiling (P : Set Plane) (T : Set (Set Plane)) : Prop :=
  (∀ A ∈ T, ∃ g : Plane ≃ᵢ Plane, A = g '' P) ∧
  ⋃₀ T = Set.univ ∧
  (∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint (interior A) (interior B)) ∧
  ∀ K : Set Plane, IsCompact K → {A ∈ T | (A ∩ K).Nonempty}.Finite

def PreservesTiling (T : Set (Set Plane)) (g : Plane ≃ᵢ Plane) : Prop :=
  ∀ A : Set Plane, A ∈ T ↔ g '' A ∈ T

def HasCocompactSymmetryGroup (T : Set (Set Plane)) : Prop :=
  ∃ K : Set Plane, IsCompact K ∧
    ∀ x : Plane, ∃ g : Plane ≃ᵢ Plane, PreservesTiling T g ∧ x ∈ g '' K

def IsAperiodicMonotile (P : Set Plane) : Prop :=
  (∃ T, IsTiling P T) ∧ ∀ T, IsTiling P T → ¬ HasCocompactSymmetryGroup T

def RationalInPi (r : ℝ) : Prop :=
  ∃ q : ℚ, r = (q : ℝ) * Real.pi

/-- Is there an aperiodic hyperbolic polygonal monotile of rational area in units of π?
The second existence question requires each interior angle to be rational in units of π. -/
theorem main :
    (∃ (n : ℕ) (v : Fin n → Plane) (P : Set Plane),
      IsPolygon v P ∧ IsAperiodicMonotile P ∧ RationalInPi (volume.real P)) ∧
    (∃ (n : ℕ) (v : Fin n → Plane) (P : Set Plane),
      IsPolygon v P ∧ IsAperiodicMonotile P ∧
        ∀ i, RationalInPi (smallerAngle (v (previousVertex i)) (v i) (v (nextVertex i)))) := by
  sorry

end OMA.S_mo_335492
