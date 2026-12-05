import Mathlib

/-!
# Cut locus of a vertex on the boundary of a hypercube

Source: https://mathoverflow.net/questions/264845

Two shortest paths are compared in constant-speed parametrization on the
unit interval. A path with speed bound L has length at most L, and every
rectifiable path admits an arclength parametrization with speed bound equal
to its length. Thus minimizing the speed bound gives the intrinsic distance.
The question defines the cut locus as the closure of points admitting two
distinct shortest paths. The cube boundary is closed, so ambient closure
agrees with relative closure in this statement.
-/

namespace OMA.S_mo_264845

open Set

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def InCube {d : ℕ} (x : E d) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def OnBoundary {d : ℕ} (x : E d) : Prop :=
  InCube x ∧ (∃ i, x i = 0) ∨ InCube x ∧ (∃ i, x i = 1)

def Admissible {d : ℕ} {x : E d} (g : Path 0 x) (L : ℝ) : Prop :=
  (∀ t, OnBoundary (g t)) ∧ ∀ s t : unitInterval, dist (g s) (g t) ≤ L * dist s t

def Minimizing {d : ℕ} {x : E d} (g : Path 0 x) : Prop :=
  ∃ L : ℝ, Admissible g L ∧ ∀ (q : Path 0 x) (V : ℝ), Admissible q V → L ≤ V

def Branch {d : ℕ} (x : E d) : Prop :=
  ∃ g q : Path 0 x, Minimizing g ∧ Minimizing q ∧ g ≠ q

def TiedMinimum {d : ℕ} (x : E d) : Prop :=
  ∃ i j : Fin d, i ≠ j ∧ x i = x j ∧ ∀ k, x i ≤ x k

def TiedTop {d : ℕ} (x : E d) : Prop :=
  ∃ i j : Fin d, i ≠ j ∧ x i = 1 ∧ x j = 1

theorem main : ∀ (d : ℕ), 2 ≤ d →
    closure {x : E d | Branch x} =
      {x | InCube x ∧ (∃ i, x i = 1) ∧ (TiedMinimum x ∨ TiedTop x)} := by
  sorry

end OMA.S_mo_264845
