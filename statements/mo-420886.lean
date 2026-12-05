import Mathlib

/-!
# Determinantal equations for dominance-triangular scalar products

Source: https://mathoverflow.net/questions/420886

In one homogeneous degree, index the partitions in lexicographic order, and
write the monomial basis in the power-sum basis. A positive diagonal scalar
product in the latter basis admits a dominance-triangular orthogonal basis
exactly when the specified Cramer determinants vanish. These are polynomial
equations in the diagonal weights. The normalized basis is unique. Degree
 two has no forbidden lower entries, so altering its weight at (1,1) gives
compatible scalar products that fail a Macdonald weight identity. The
identity is closed under limits of the weights.
-/

open Matrix

namespace OMA.S_mo_420886

abbrev Earlier {m : ℕ} (i : Fin m) := { j : Fin m // j < i }

def gram {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := Aᴴ * Matrix.diagonal w * A

def leading {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : Matrix (Earlier i) (Earlier i) ℝ :=
  G.submatrix Subtype.val Subtype.val

def leadingTarget {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (j : Earlier i) : ℝ := -G j i

def admissibleBasis {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (dom : Fin m → Fin m → Prop)
    (C : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsUnit C ∧ (∀ i, C i i = 1) ∧ (∀ i j, i < j → C i j = 0) ∧
  (∀ i j, j < i → ¬dom j i → C i j = 0) ∧
  (∀ i j, j < i → dotProduct (C j) (G *ᵥ C i) = 0)

def minorsVanish {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (dom : Fin m → Fin m → Prop) : Prop :=
  ∀ (i : Fin m) (j : Earlier i), ¬dom j i → ((leading G i).updateCol j (leadingTarget G i)).det = 0

def admissibleFamily (m : ℕ → ℕ) (A : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (dom : ∀ n, Fin (m n) → Fin (m n) → Prop) (w : ∀ n, Fin (m n) → ℝ) : Prop :=
  ∀ n, ∃ C, admissibleBasis (gram (A n) (w n)) (dom n) C

theorem main :
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) (dom : Fin m → Fin m → Prop),
      IsUnit A → (∀ i, 0 < w i) →
        ((∃! C, admissibleBasis (gram A w) dom C) ↔ minorsVanish (gram A w) dom)) ∧
    (∀ (m : ℕ → ℕ) (A : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
      (dom : ∀ n, Fin (m n) → Fin (m n) → Prop) (w : ∀ n, Fin (m n) → ℝ)
      (one : Fin (m 1)) (twoOnes : Fin (m 2)),
      (∀ n, IsUnit (A n)) → (∀ n i, 0 < w n i) → admissibleFamily m A dom w →
      (∀ i j, j < i → dom 2 j i) →
      ∃ v : ∀ n, Fin (m n) → ℝ,
        (∀ n i, 0 < v n i) ∧ admissibleFamily m A dom v ∧
        (∀ n, n ≠ 2 → v n = w n) ∧ v 2 twoOnes ≠ 2 * (v 1 one) ^ 2) ∧
    IsClosed {p : ℝ × ℝ | p.2 = 2 * p.1 ^ 2} := by
  sorry

end OMA.S_mo_420886
