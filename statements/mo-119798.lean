import Mathlib

/-!
# A lower bound for the spectral gap of large train tracks

Source: https://mathoverflow.net/questions/119798
Credit: @shingokmg

We use the rotation-system model of a connected, cellular, trivalent train track
on a closed orientable surface. Each switch has two incoming half-branches
(numbered 1 and 2) and one outgoing half-branch (numbered 0). The disk faces
are the boundary cycles of the rotation system, with at least three cusps each.
The question asks for an explicit genus-dependent bound. The candidate below uses
the Euler characteristic bound of (12g-12) on the number of switches.
-/

namespace OMA.S_mo_119798

abbrev HalfBranch (s : ℕ) := Fin s × Fin 3

/-- Cyclic order at a switch, in the orientation of the surface. -/
def rotate {s : ℕ} (h : HalfBranch s) : HalfBranch s :=
  (h.1, h.2 + 1)

/-- A rotation system with the switch smoothing and indexed disk faces. -/
structure LargeTrainTrack (g s b f : ℕ) where
  opposite : HalfBranch s → HalfBranch s
  opposite_involution : Function.Involutive opposite
  opposite_ne : ∀ h, opposite h ≠ h
  branch : HalfBranch s → Fin b
  branch_surjective : Function.Surjective branch
  branch_eq_iff : ∀ h k, branch h = branch k ↔ h = k ∨ opposite h = k
  connected : ∀ h k, Relation.EqvGen (fun x y => rotate x = y ∨ opposite x = y) h k
  face : HalfBranch s → Fin f
  face_eq_iff : ∀ h k, face h = face k ↔
    ∃ n : ℕ, (fun x => rotate (opposite x))^[n] h = k
  cusp_count : ∀ j : Fin f, 3 ≤
    (Finset.univ.filter (fun h : HalfBranch s => face h = j ∧ (opposite h).2 = 1)).card
  euler : (s : ℤ) - b + f = 2 - 2 * g

/-- Repeated branch labels are counted with their incidence multiplicity. -/
def switchMatrix {g s b f : ℕ} (τ : LargeTrainTrack g s b f) : Matrix (Fin s) (Fin b) ℝ :=
  fun i j =>
    (if τ.branch (i, 1) = j then 1 else 0) +
    (if τ.branch (i, 2) = j then 1 else 0) -
    (if τ.branch (i, 0) = j then 1 else 0)

/-- Explicit lower bound for every positive eigenvalue of the switch Gram matrix. -/
theorem main :
  ∀ (g s b f : ℕ), 2 ≤ g → ∀ (τ : LargeTrainTrack g s b f) (eigenvalue : ℝ), 0 < eigenvalue →
    ∀ (x : Fin s → ℝ), x ≠ 0 →
    Matrix.mulVec (switchMatrix τ * (switchMatrix τ).transpose) x = eigenvalue • x →
    1 / ((9 * (12 * g - 12) : ℕ) : ℝ) ^ (12 * g - 13) ≤ eigenvalue := by
  sorry

end OMA.S_mo_119798
