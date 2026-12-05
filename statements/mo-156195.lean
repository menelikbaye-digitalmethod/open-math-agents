import Mathlib

/-!
# Checkerboard triangulations of generic plane configurations

Source: https://mathoverflow.net/questions/156195

We use the source's isotopy convention for combinatorial equivalence. A class consists of
generic configurations joined by a continuous motion through generic configurations, allowing
a relabeling of the vertices. A triangulation uses every given point and is encoded by its
three-element faces, with intersections given by their common faces. The checkerboard
condition is even incidence at each interior vertex.
-/

open Filter

namespace OMA.S_mo_156195

abbrev Plane := ℝ × ℝ

/-- Signed doubled area of the triangle with the indicated vertices. -/
def orientation (a b c : Plane) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- A generic configuration has distinct points and no collinear triple. -/
def Generic {n : ℕ} (p : Fin n → Plane) : Prop :=
  Function.Injective p ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    orientation (p i) (p j) (p k) ≠ 0

abbrev Configuration (n : ℕ) := {p : Fin n → Plane // Generic p}

/-- Generic configurations are identified by a generic motion after a relabeling. -/
def sameConfiguration {n : ℕ} (p q : Configuration n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), JoinedIn {r | Generic r} p.val (q.val ∘ σ)

abbrev ConfigurationClass (n : ℕ) := Quot (@sameConfiguration n)

/-- The closed convex face spanned by the given vertex indices. -/
def face {n : ℕ} (p : Fin n → Plane) (v : Finset (Fin n)) : Set Plane :=
  convexHull ℝ (p '' (v : Set (Fin n)))

/-- The configuration admits a triangulation with even incidence at interior vertices. -/
def AdmitsCheckerboard {n : ℕ} (p : Fin n → Plane) : Prop :=
  ∃ T : Finset (Finset (Fin n)),
    (∀ s ∈ T, s.card = 3) ∧
    (∀ i, ∃ s ∈ T, i ∈ s) ∧
    (⋃ s ∈ T, face p s) = convexHull ℝ (Set.range p) ∧
    (∀ s ∈ T, ∀ t ∈ T, face p s ∩ face p t = face p (s ∩ t)) ∧
    (∀ i, p i ∈ interior (convexHull ℝ (Set.range p)) →
      Even (T.filter (fun s => i ∈ s)).card)

/-- Classes represented by a configuration with a checkerboard triangulation. -/
def checkerboardClasses (n : ℕ) : Set (ConfigurationClass n) :=
  {c | ∃ p : Configuration n, Quot.mk sameConfiguration p = c ∧ AdmitsCheckerboard p.val}

theorem main :
    Tendsto (fun n : ℕ => (Nat.card (checkerboardClasses n) : ℝ) /
      (Nat.card (ConfigurationClass n) : ℝ)) atTop (nhds 1) := by
  sorry

end OMA.S_mo_156195
