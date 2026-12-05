import Mathlib

/-! # Hypothesis: An injection from polygons into SO(2) × S_n
https://mathoverflow.net/questions/358657 -/

namespace OMA.S_mo_358657

abbrev Point := ℝ × ℝ

def edge {n : ℕ} [NeZero n] (p : Fin n → Point) (i : Fin n) : Set Point :=
  segment ℝ (p i) (p (i + 1))

def NonAdjacent {n : ℕ} [NeZero n] (i j : Fin n) : Prop :=
  i ≠ j ∧ j ≠ i + 1 ∧ i ≠ j + 1

def Simple {n : ℕ} [NeZero n] (p : Fin n → Point) : Prop :=
  Function.Injective p ∧ ∀ i j : Fin n, NonAdjacent i j → Disjoint (edge p i) (edge p j)

def Polygon (n : ℕ) [NeZero n] :=
  {p : Fin n → Point // Simple p ∧ Function.Injective (fun i => (p i).1)}

abbrev Rotation := {r : ℝ × ℝ // r.1 ^ 2 + r.2 ^ 2 = 1}

def proj (r : Rotation) (v : Point) : ℝ := r.val.1 * v.1 - r.val.2 * v.2

def rotationOrder {n : ℕ} [NeZero n] (p : Polygon n) : Rotation → Fin n → Fin n → Prop :=
  fun r i j => proj r (p.val i) ≤ proj r (p.val j)

theorem main : ∀ n : ℕ, ∀ h : 3 ≤ n, letI : NeZero n := ⟨by omega⟩; Function.Injective (@rotationOrder n _) := by sorry

end OMA.S_mo_358657
