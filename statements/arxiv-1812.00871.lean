import Mathlib

namespace OMA.S_arxiv_1812_00871

/-- Number of arrows from a to b along the oriented cycle. -/
def distance {n : ℕ} (a b : Fin n) : ℕ :=
  if a ≤ b then b.val-a.val else n+b.val-a.val

/-- The indecomposable interval modules of the cyclic quiver with the cycle potential.
A path of n−1 arrows acts by zero. -/
abbrev Arc (n : ℕ) := {p : Fin n × Fin n // distance p.1 p.2 + 1 < n}

/-- A map out of a cyclic interval module is determined by the image of its top.
The target must contain that vertex and its remaining path must fit in the source. -/
def hasHom {n : ℕ} (x y : Arc n) : Prop :=
  let t := distance y.1.1 x.1.1
  t ≤ distance y.1.1 y.1.2 ∧ distance y.1.1 y.1.2 ≤ t + distance x.1.1 x.1.2

def forward {n m : ℕ} (s : Fin m → Arc n) : Prop := ∀ i j, i < j → ¬hasHom (s i) (s j)

/-- The complete forward hom-orthogonal description of maximal green sequences
(Igusa, Theorem 1.1), using their ordered interval modules. -/
def green {n m : ℕ} (s : Fin m → Arc n) : Prop :=
  forward s ∧ ∀ (k : ℕ) (t : Fin k → Arc n) (e : Fin m ↪o Fin k),
    forward t → (∀ i, t (e i) = s i) → k ≤ m

/-- Columns of the equioriented A diagram are ordered by the sum of the endpoints.
Within one column the lower rows correspond to shorter intervals. -/
def diagramOrder {n : ℕ} (x y : Arc n) : Prop :=
  x.1.1.val + x.1.2.val < y.1.1.val + y.1.2.val ∨
    (x.1.1.val + x.1.2.val = y.1.1.val + y.1.2.val ∧
    distance x.1.1 x.1.2 ≤ distance y.1.1 y.1.2)

theorem main : ∀ n : ℕ, 3 ≤ n →
    (∀ (m : ℕ) (s : Fin m → Arc n), green s → m ≤ (n+1).choose 2 - 1) ∧
    (∃ s : Fin ((n+1).choose 2 - 1) → Arc n, green s ∧
      (∀ x, (∃ i, s i = x) ↔ x.1.1 ≤ x.1.2) ∧
      ∀ i j, i < j → diagramOrder (s i) (s j)) := by sorry

end OMA.S_arxiv_1812_00871
