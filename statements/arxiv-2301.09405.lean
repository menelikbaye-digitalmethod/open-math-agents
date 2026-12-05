import Mathlib

/-!
# Convex Hulls of Curves: Volumes and Signatures

Source: https://arxiv.org/abs/2301.09405
Authors: Carlos Améndola, Darrick Lee, Chiara Meroni

Conjecture 3.11. A Lipschitz path is cyclic exactly when the volume of the convex
hull of each subpath agrees with its top-level alternating signature.
-/

open Set MeasureTheory

namespace OMA.S_arxiv_2301_09405

/-- Lipschitz continuity on the specified parameter interval. -/
def IsLipschitz {d : ℕ} (x : ℝ → Fin d → ℝ) : Prop :=
  ∃ K : NNReal, LipschitzOnWith K x (Icc 0 1)

/-- The positive augmented determinant condition (1) in Definition 2.3. -/
def IsOrderPath {d : ℕ} (x : ℝ → Fin d → ℝ) : Prop :=
  IsLipschitz x ∧
  ∀ t : Fin (d + 1) → ℝ, StrictMono t →
    (∀ j, t j ∈ Icc (0 : ℝ) 1) →
    (0 : ℝ) < (Matrix.of (fun (i j : Fin (d + 1)) => Fin.cases (1 : ℝ) (fun k => x (t j) k) i)).det

/-- Cyclic paths are uniform limits of order paths on the unit interval (Definition 2.6).
The norm on the finite coordinate space induces the usual uniform topology. -/
def IsCyclic {d : ℕ} (x : ℝ → Fin d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y : ℝ → Fin d → ℝ, IsOrderPath y ∧
    ∀ t ∈ Icc (0 : ℝ) 1, dist (x t) (y t) < ε

/-- Top-level alternating signature of the restriction to `[a,b]` (Definition 3.2).
The columns in the integrand are the velocities at increasing parameter times. -/
noncomputable def alternatingSignature {d : ℕ} (x : ℝ → Fin d → ℝ) (a b : ℝ) : ℝ :=
  (Nat.factorial d : ℝ)⁻¹ *
    ∫ t in {t : Fin d → ℝ | StrictMono t ∧ ∀ j, t j ∈ Icc a b},
      (Matrix.of (fun (i j : Fin d) => derivWithin (fun s => x s i) (Icc a b) (t j))).det

theorem main : ∀ (d : ℕ), 0 < d → ∀ (x : ℝ → Fin d → ℝ), IsLipschitz x →
    (IsCyclic x ↔ ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (volume (convexHull ℝ (x '' Icc a b))).toReal = alternatingSignature x a b) := by
  sorry

end OMA.S_arxiv_2301_09405
