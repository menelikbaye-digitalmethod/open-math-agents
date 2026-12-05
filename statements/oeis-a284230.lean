import Mathlib

/-!
# The first-quadrant walks of A284230

Source: https://oeis.org/A284230. Recurrence conjectured by R. J. Mathar.
Credit: @darylmartis

On the layer of points with coordinate sum `k`, the vertex `x : Fin (k+1)`
stands for `(x, k-x)`. The two steps preserving this sum move along the
edges of the path graph. A walk on the layer is self-avoiding exactly when
it is a graph path. Every other allowed step strictly increases the layer,
so different layers cannot share a visited vertex.
-/

namespace OMA.S_oeis_a284230

/-- A north or east step, tagged with its starting point. -/
def Axial (k : ℕ) :=
  {x : Fin (k+1) // x.val ≤ k-x.val} ⊕ {x : Fin (k+1) // k-x.val ≤ x.val}

def departure {k : ℕ} (d : Axial k) : Fin (k+1) :=
  d.elim Subtype.val Subtype.val

def landing {k : ℕ} (d : Axial k) : Fin (k+2) :=
  d.elim (fun x => x.val.castSucc) (fun x => x.val.succ)

abbrev Segment (k : ℕ) (x z : Fin (k+1)) :=
  (SimpleGraph.pathGraph (k+1)).Path x z

/-- A walk from the origin to `(z,k-z)`, split at its first entry into layer
`k`. Its prefix ends at the departure point of a north, east or northeast
step. Its remaining steps are a self-avoiding segment on layer `k`.
For a northeast step leaving at horizontal coordinate `x`, the new
horizontal coordinate is `x+1` two layers later. -/
def WalkTo : (k : ℕ) → Fin (k+1) → Type
  | 0, z => Segment 0 0 z
  | 1, z => (d : Axial 0) × (WalkTo 0 (departure d) × Segment 1 (landing d) z)
  | k+2, z =>
    ((d : Axial (k+1)) × (WalkTo (k+1) (departure d) × Segment (k+2) (landing d) z)) ⊕
    ((x : Fin (k+1)) × (WalkTo k x × Segment (k+2) x.succ.castSucc z))

/-- The endpoint with horizontal coordinate `n` on layer `n` is `(n,0)`. -/
noncomputable def a (n : ℕ) : ℤ := Nat.card (WalkTo n (Fin.last n))

theorem main : ∀ n : ℕ, 4 ≤ n →
    a n - a (n-1) + (-(n : ℤ)^2 - n + 3) * a (n-2) +
      (-(n : ℤ) + 2) * a (n-3) + ((n : ℤ)-2) * ((n : ℤ)-3) * a (n-4) = 0 := by
  sorry

end OMA.S_oeis_a284230
