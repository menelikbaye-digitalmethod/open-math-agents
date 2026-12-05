import Mathlib

namespace OMA.S_mo_209080

abbrev Samples (m d : ℕ) := Fin (m + 2) → Fin (d + 5) → ℝ

/-- Squared Euclidean differences of neighboring samples and of the fitted
samples from the given data. The last index of X supplies the final neighbor. -/
def objective {m d : ℕ} (Z : Fin (m + 1) → Fin (d + 5) → ℝ)
    (X : Samples m d) : ℝ :=
  (∑ i : Fin (m + 1), ∑ j : Fin (d + 5), (X i.castSucc j - X i.succ j)^2) +
  ∑ i : Fin (m + 1), ∑ j : Fin (d + 5), (X i.castSucc j - Z i j)^2

def firstDiff {m d : ℕ} (X : Samples m d) (i : Fin (m + 1)) : ℝ :=
  X i.castSucc 0 - X i.castSucc 1

def secondDiff {m d : ℕ} (X : Samples m d) (i : Fin (m + 1)) : ℝ :=
  X i.castSucc 3 - X i.castSucc 4

def feasible {m d : ℕ} (X : Samples m d) : Prop :=
  ∀ i j, firstDiff X i ^ 2 = firstDiff X j ^ 2 ∧
    secondDiff X i ^ 2 = secondDiff X j ^ 2

def sign (b : Bool) : ℝ := if b then 1 else -1

def signPiece {m d : ℕ} (σ τ : Fin (m + 1) → Bool) (X : Samples m d) : Prop :=
  ∀ i, firstDiff X i = sign (σ i) * firstDiff X 0 ∧
    secondDiff X i = sign (τ i) * secondDiff X 0

/-- Both sets of squared equalities reduce to finitely many choices of signed
linear equalities. The original optimal fits are exactly the feasible fits
whose cost is at most the cost on every one of these linear pieces. -/
theorem main :
    ∀ (m d : ℕ) (Z : Fin (m + 1) → Fin (d + 5) → ℝ) (X : Samples m d),
      (feasible X ∧ ∀ Y, feasible Y → objective Z X ≤ objective Z Y) ↔
      (∃ σ τ, signPiece σ τ X) ∧
        ∀ σ τ Y, signPiece σ τ Y → objective Z X ≤ objective Z Y := by
  sorry

end OMA.S_mo_209080
