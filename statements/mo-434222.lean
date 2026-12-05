import Mathlib

/-! # Has the nodal map been studied?
https://mathoverflow.net/questions/434222

We test the asserted continuity at zero in the planar unit disk. Only the
empty cycle and the straight diameter are needed, so the target can be any
Hausdorff realization with distinct values for these two cycles (in particular,
the relative mod-two flat cycle space). No topology on supports is assumed.
-/

namespace OMA.S_mo_434222

open Filter
open scoped Topology

def Disk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}
abbrev BoundaryCircle := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}

def HolderData (α : ℝ) (f : BoundaryCircle → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |f x - f y| ≤ C * dist x y ^ α

/-- Convergence to zero in the sup norm and Hölder seminorm. -/
def HolderNull (α : ℝ) (f : ℕ → BoundaryCircle → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    (∀ x, |f n x| ≤ ε) ∧ (∀ x y, |f n x - f n y| ≤ ε * dist x y ^ α)

def Harmonic (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Disk ∧ ∀ p ∈ Disk,
    deriv (deriv (fun x : ℝ => u (x, p.2))) p.1 +
      deriv (deriv (fun y : ℝ => u (p.1, y))) p.2 = 0

def Nodes (u : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) := {p ∈ Disk | u p = 0}
def Diameter : Set (ℝ × ℝ) := {p ∈ Disk | p.1 = 0}

theorem main :
    ∀ α : ℝ, 0 < α → α < 1 →
    ∀ (Z : Type) [TopologicalSpace Z] [T2Space Z]
      (empty diameter : Z), empty ≠ diameter →
    ∀ N : (BoundaryCircle → ℝ) → Z,
      (∀ (u : ℝ × ℝ → ℝ), Continuous u → Harmonic u →
        ∀ f : BoundaryCircle → ℝ, HolderData α f → (∃ x, f x ≠ 0) →
          (∀ x : BoundaryCircle, u x.val = f x) →
          (Nodes u = ∅ → N f = empty) ∧
            (Nodes u = Diameter → N f = diameter)) →
      ¬ (∀ f : ℕ → BoundaryCircle → ℝ, (∀ n, HolderData α (f n)) →
        HolderNull α f → Tendsto (fun n => N (f n)) atTop (𝓝 (N 0))) := by sorry

end OMA.S_mo_434222
