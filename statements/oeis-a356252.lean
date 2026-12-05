import Mathlib

namespace OMA.S_oeis_a356252

abbrev Plane := ℝ × ℝ

def turn (a b c : Plane) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The tips are the vertices of a strictly convex pentagon in counterclockwise order. -/
def InConvexOrder (tips : Fin 5 → Plane) : Prop :=
  Function.Injective tips ∧
    ∀ i j : Fin 5, j ≠ i → j ≠ i + 1 → 0 < turn (tips i) (tips (i + 1)) (tips j)

def diagonal (tips : Fin 5 → Plane) (i : Fin 5) : Set Plane :=
  segment ℝ (tips i) (tips (i + 2))

/-- The filled figure in Avilov's drawings consists of the central pentagon and the
five triangles at the tips. The crossing indexed by i belongs to diagonals i and i+1. -/
def filledStar (tips crossings : Fin 5 → Plane) : Set Plane :=
  convexHull ℝ (Set.range crossings) ∪
    ⋃ i : Fin 5, convexHull ℝ ({tips i, crossings (i - 1), crossings (i - 2)} : Set Plane)

/-- Stars may share boundary points, as in the source drawings. -/
def CanDraw (n k : ℕ) : Prop :=
  ∃ (lines : Fin k → AffineSubspace ℝ Plane)
    (tips crossings : Fin n → Fin 5 → Plane),
    (∀ l, Module.finrank ℝ (lines l).direction = 1) ∧
    (∀ s, InConvexOrder (tips s)) ∧
    (∀ s i, crossings s i ∈ diagonal (tips s) i ∩ diagonal (tips s) (i + 1)) ∧
    (∀ s i, ∃ l, diagonal (tips s) i ⊆ (lines l : Set Plane)) ∧
    Pairwise (fun s t =>
      Disjoint (interior (filledStar (tips s) (crossings s)))
        (interior (filledStar (tips t) (crossings t))))

noncomputable def minLines (n : ℕ) : ℕ := sInf {k | CanDraw n k}

/-- OEIS A356252, Consiglio's conjecture on the minimum line count for
drawing interior-disjoint five-pointed stars. -/
theorem main : ∀ n : ℕ, 1 < n → minLines (n + 1) ≤ minLines n + 2 := by
  sorry

end OMA.S_oeis_a356252
