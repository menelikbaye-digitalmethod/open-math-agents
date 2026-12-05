import Mathlib

/-!
# Minimum cubic-lattice lengths of prime knots

Source: https://oeis.org/A366190.
For a tame knot, a connected sum can be displayed after ambient isotopy by
a plane that separates its two arcs. Closing each arc by the segment between
the intersection points gives the two summands.
-/

namespace OMA.S_oeis_a366190

open scoped BigOperators

abbrev Point := Fin 3 → ℝ
abbrev LatticePoint := Fin 3 → ℤ
abbrev Time := Set.Icc (0 : ℝ) 1

def nextIndex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def edge {n : ℕ} (v : Fin n → Point) (i : Fin n) : Set Point :=
  segment ℝ (v i) (v (nextIndex i))

def curve {n : ℕ} (v : Fin n → Point) : Set Point := ⋃ i, edge v i

def EmbeddedPolygon {n : ℕ} (v : Fin n → Point) : Prop :=
  3 ≤ n ∧ Function.Injective v ∧
    ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ edge v i ∩ edge v j,
      (x = v i ∨ x = v (nextIndex i)) ∧ (x = v j ∨ x = v (nextIndex j))

def AmbientIsotopic (K L : Set Point) : Prop :=
  ∃ H : Time → (Point ≃ₜ Point),
    Continuous (fun z : Time × Point => H z.1 z.2) ∧
    Continuous (fun z : Time × Point => (H z.1).symm z.2) ∧
    H ⟨0, by simp⟩ = Homeomorph.refl Point ∧
    H ⟨1, by simp⟩ '' K = L

def IsUnknot (K : Set Point) : Prop :=
  AmbientIsotopic K {x | x 0 = 0 ∧ (x 1)^2 + (x 2)^2 = 1}

/-- Primeness tests connected-sum cuts of every isotopic polygonal representative. -/
def IsPrimeKnot (K : Set Point) : Prop :=
  ¬ IsUnknot K ∧
    ∀ (m : ℕ) (v : Fin m → Point),
      EmbeddedPolygon v → AmbientIsotopic K (curve v) →
      ∀ p q : Point, p ≠ q →
        curve v ∩ {x | x 0 = 0} = ({p, q} : Set Point) →
        (curve v ∩ {x | x 0 < 0}).Nonempty →
        (curve v ∩ {x | 0 < x 0}).Nonempty →
        IsUnknot ((curve v ∩ {x | x 0 ≤ 0}) ∪ segment ℝ p q) ∨
        IsUnknot ((curve v ∩ {x | 0 ≤ x 0}) ∪ segment ℝ p q)

def latticeCurve {n : ℕ} (v : Fin n → LatticePoint) : Set Point :=
  curve (fun j i => (v j i : ℝ))

/-- Unit axis-parallel lattice edges can intersect only at common vertices. -/
def LatticePolygon {n : ℕ} (v : Fin n → LatticePoint) : Prop :=
  4 ≤ n ∧ Function.Injective v ∧
  ∀ j, (∑ i : Fin 3, (v (nextIndex j) i - v j i).natAbs) = 1

theorem main : ∀ n : ℕ, 40 ≤ n → Even n →
    ∃ v : Fin n → LatticePoint,
      LatticePolygon v ∧ IsPrimeKnot (latticeCurve v) ∧
      ∀ (m : ℕ) (w : Fin m → LatticePoint),
        LatticePolygon w → AmbientIsotopic (latticeCurve v) (latticeCurve w) → n ≤ m := by
  sorry

end OMA.S_oeis_a366190
