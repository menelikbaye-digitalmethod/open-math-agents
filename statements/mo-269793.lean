import Mathlib

/-! Rigid regular objects of path algebras of tame quivers.
Source: https://mathoverflow.net/questions/269793 -/

namespace OMA.S_mo_269793

/-- Indecomposables of a rank `k` tube, indexed by socle and quasi-length. -/
abbrev Tube (k : ℕ) := ZMod k × ℕ+

/-- The interval Hom criterion for the uniserial indecomposables of a tube:
there is a common quotient of the source and subobject of the target. -/
def HasHom {k : ℕ} (X Y : Tube k) : Prop :=
  ∃ r : ℕ, 0 < r ∧ r ≤ (X.2 : ℕ) ∧ r ≤ (Y.2 : ℕ) ∧
    X.1 + ((X.2 : ℕ) : ZMod k) - (r : ZMod k) = Y.1

/-- Translation shifts the socle back one step. -/
def tau {k : ℕ} (X : Tube k) : Tube k := (X.1 - 1, X.2)

/-- By Auslander–Reiten duality, this is the nonvanishing Ext criterion. -/
def HasExt {k : ℕ} (X Y : Tube k) : Prop := HasHom Y (tau X)

/-- A basic rigid object of a tube of positive rank `k` has fewer than `k`
indecomposable summands, including the homogeneous case `k = 1`. -/
theorem main : ∀ (k : ℕ), 0 < k → ∀ S : Finset (Tube k),
    (∀ X ∈ S, ∀ Y ∈ S, ¬ HasExt X Y) → S.card < k := by sorry

end OMA.S_mo_269793
