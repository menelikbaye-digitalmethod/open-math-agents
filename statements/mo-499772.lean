import Mathlib

/-!
# Positive-orthant pruning in QR lattice enumeration

Source: https://mathoverflow.net/questions/499772

For a lattice basis factored as A = QR, assign the integer coefficient vector
from last to first. The assigned tail fixes the corresponding rows of Rz and
their squared norm cost. Bound the contribution from every unassigned row to
each ambient coordinate by Cauchy–Schwarz. If even that upper bound cannot make
an ambient coordinate positive, discard the whole branch.

The theorem proves that the rule depends only on the assigned tail, keeps every
positive-orthant vector within the norm budget, and accepts precisely those
vectors at the leaves. It also gives the finite interval of possible next
coefficients and an initial positive vector for any full-rank integer basis.
-/

namespace OMA.S_mo_499772

open scoped Matrix BigOperators

abbrev RMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def toRealVec {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ := fun i => z i

def early (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val < k)

def late (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => k ≤ i.val)

def tailCost {n : ℕ} (k : ℕ) (u : Fin n → ℝ) : ℝ :=
  ∑ j ∈ late n k, u j ^ 2

def tailDot {n : ℕ} (Q : RMatrix n) (k : ℕ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ late n k, Q i j * u j

noncomputable def upperBound {n : ℕ}
    (Q : RMatrix n) (k : ℕ) (ρ : ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  tailDot Q k u i +
    Real.sqrt (∑ j ∈ early n k, Q i j ^ 2) * Real.sqrt (ρ - tailCost k u)

def KeepTail {n : ℕ} (Q : RMatrix n) (k : ℕ) (ρ : ℝ) (u : Fin n → ℝ) : Prop :=
  tailCost k u ≤ ρ ∧ ∀ i, 0 < upperBound Q k ρ u i

def UpperTriangular {n : ℕ} (R : RMatrix n) : Prop :=
  ∀ i j, j < i → R i j = 0

theorem main :
    (∀ (n : ℕ) (Q R : RMatrix n) (ρ : ℝ) (z : Fin n → ℤ), Qᵀ * Q = 1 →
      ((∑ i, (((Q * R) *ᵥ toRealVec z) i) ^ 2) ≤ ρ ∧
        (∀ i, 0 < ((Q * R) *ᵥ toRealVec z) i) ↔
      ∀ k ≤ n, KeepTail Q k ρ (R *ᵥ toRealVec z))) ∧
    (∀ (n : ℕ) (Q R : RMatrix n) (ρ : ℝ) (k : ℕ) (z z' : Fin n → ℤ),
      UpperTriangular R → (∀ j : Fin n, k ≤ j.val → z j = z' j) →
      (KeepTail Q k ρ (R *ᵥ toRealVec z) ↔ KeepTail Q k ρ (R *ᵥ toRealVec z'))) ∧
    (∀ (n : ℕ) (R : RMatrix n) (ρ : ℝ) (k : Fin n) (z : Fin n → ℤ),
      UpperTriangular R → 0 < R k k →
      let u := R *ᵥ toRealVec z
      let c := tailDot R (k.val + 1) (toRealVec z) k
      let δ := Real.sqrt (ρ - tailCost (k.val + 1) u)
      (tailCost k.val u ≤ ρ ↔ tailCost (k.val + 1) u ≤ ρ ∧
        (-δ - c) / R k k ≤ (z k : ℝ) ∧ (z k : ℝ) ≤ (δ - c) / R k k)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 →
      ∃ z : Fin n → ℤ, ∀ i, 0 < (A *ᵥ z) i) := by
  sorry

end OMA.S_mo_499772
