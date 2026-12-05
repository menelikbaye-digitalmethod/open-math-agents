import Mathlib

/-!
Lattice-point feasibility for an integer system Ax ≤ b in a bounded
polytope can be tested by exhaustive integer search in a certified box.
Every bounded feasible set has such a containing box. Nonnegative
linear combinations of the input inequalities that bound each coordinate
from above and below give an explicit certificate for a proposed box.

Source: https://mathoverflow.net/questions/137321
-/

namespace OMA.S_mo_137321

open Matrix

def feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (x : Fin n → ℤ) : Prop :=
  ∀ i, (A *ᵥ x) i ≤ b i

instance {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (x : Fin n → ℤ) :
    Decidable (feasible A b x) := by
  unfold feasible
  infer_instance

def latticePoint {n : ℕ} (B : ℕ) (w : Fin n → Fin (2 * B + 1)) : Fin n → ℤ :=
  fun i => ((w i).val : ℤ) - (B : ℤ)

def search {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ) : Bool :=
  decide (∃ w : Fin n → Fin (2 * B + 1), feasible A b (latticePoint B w))

def realPoints {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    Set (Fin n → ℝ) :=
  {x | ∀ i, (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤ (b i : ℝ)}

def bounds {n : ℕ} (S : Set (Fin n → ℝ)) (B : ℕ) : Prop :=
  ∀ x ∈ S, ∀ i, |x i| ≤ (B : ℝ)

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
    (∀ B : ℕ, bounds (realPoints A b) B →
      (search A b B = true ↔ ∃ x : Fin n → ℤ, feasible A b x)) ∧
    (Bornology.IsBounded (realPoints A b) → ∃ B : ℕ, bounds (realPoints A b) B) ∧
    (∀ (B : ℕ) (U V : Matrix (Fin n) (Fin m) ℝ),
      (∀ i j, 0 ≤ U i j ∧ 0 ≤ V i j) →
      U * A.map (Int.cast : ℤ → ℝ) = 1 →
      V * A.map (Int.cast : ℤ → ℝ) = -1 →
      (∀ i, (U *ᵥ (fun j => (b j : ℝ))) i ≤ (B : ℝ) ∧
        (V *ᵥ (fun j => (b j : ℝ))) i ≤ (B : ℝ)) →
      bounds (realPoints A b) B) := by sorry

end OMA.S_mo_137321
