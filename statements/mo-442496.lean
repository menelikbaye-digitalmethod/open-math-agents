import Mathlib

namespace OMA.S_mo_442496

abbrev Coord (n : ℕ) := Fin n → ℝ

/-- A finite closed triangulated surface, specified by its triangular facets and cyclic vertex links. -/
def ClosedSurface {n : ℕ} (T : Finset (Finset (Fin n))) : Prop :=
  T.Nonempty ∧ (∀ s ∈ T, s.card = 3) ∧
  ∀ v : Fin n, ∃ l : List (Fin n), l.Nodup ∧ 3 ≤ l.length ∧ v ∉ l ∧
    ∀ a b : Fin n, insert v ({a,b} : Finset (Fin n)) ∈ T ↔
      ∃ i : Fin l.length, (a = l.get i ∧ b = l.get ⟨(i.val+1) % l.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∨
        (b = l.get i ∧ a = l.get ⟨(i.val+1) % l.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

def simplex {n : ℕ} (s : Finset (Fin n)) : Set (Coord n) :=
  { x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i ∉ s, x i = 0 }

def carrier {n : ℕ} (T : Finset (Finset (Fin n))) : Set (Coord n) :=
  { x | ∃ s ∈ T, x ∈ simplex s }

def AffineScalar {n : ℕ} (f : Coord n → ℝ) : Prop :=
  ∀ x y r, f (fun j => r * x j + (1-r) * y j) = r * f x + (1-r) * f y

/-- The map is affine on a finite cover by closed polyhedral cells, restricted to the carrier. -/
def PiecewiseLinear {n : ℕ} (T : Finset (Finset (Fin n))) (f : Coord n → Coord 3) : Prop :=
  ∃ (k : ℕ) (m : Fin k → ℕ) (H : (i : Fin k) → Fin (m i) → Coord n → ℝ)
      (A : Fin k → Coord n → Coord 3),
    (∀ i j, AffineScalar (H i j)) ∧
    (∀ i j, AffineScalar (fun x => A i x j)) ∧
    (∀ x ∈ carrier T, ∃ i, ∀ j, H i j x ≤ 0) ∧
    ∀ x ∈ carrier T, ∀ i, (∀ j, H i j x ≤ 0) → f x = A i x

/-- Question 1: do disjoint original simplices having disjoint images force a PL map of a
triangulated surface into three-space to be an embedding? -/
theorem main : ∀ (n : ℕ) (T : Finset (Finset (Fin n))) (f : Coord n → Coord 3),
    ClosedSurface T → PiecewiseLinear T f →
    (∀ s t, (∃ u ∈ T, s ⊆ u) → (∃ v ∈ T, t ⊆ v) → Disjoint s t →
      Disjoint (f '' simplex s) (f '' simplex t)) →
    Set.InjOn f (carrier T) := by
  sorry

end OMA.S_mo_442496
