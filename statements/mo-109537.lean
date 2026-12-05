import Mathlib

/-!
# More positive pivotal edges than negative ones at critical bond percolation on Z²?

Source: https://mathoverflow.net/questions/109537

The rectangle contains lattice vertices with horizontal coordinate at most
`⌊a * n⌋₊` and vertical coordinate at most `n`. Interpret the expectation as
conditional on the left-to-right crossing event, where the source defines
the signed count. Orient each pivotal edge in the crossing direction.
-/

namespace OMA.S_mo_109537

open Filter

open scoped BigOperators

abbrev Vertex (w h : ℕ) := Fin (w + 1) × Fin (h + 1)

def grid (w h : ℕ) : SimpleGraph (Vertex w h) where
  Adj u v := Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1
  symm.symm := by
    intro u v huv
    simpa only [Nat.dist_comm v.1.val u.1.val, Nat.dist_comm v.2.val u.2.val] using huv
  loopless.irrefl := by
    intro u
    simp [Nat.dist_self]

abbrev Configuration (w h : ℕ) := Finset (Sym2 (Vertex w h))

def openGraph {w h : ℕ} (ω : Configuration w h) : SimpleGraph (Vertex w h) :=
  SimpleGraph.fromEdgeSet (ω : Set (Sym2 (Vertex w h)))

def Crosses {w h : ℕ} (ω : Configuration w h) : Prop :=
  ∃ u v : Vertex w h, u.1.val = 0 ∧ v.1.val = w ∧ (openGraph ω).Reachable u v

/-- Closing the open edge prevents a crossing, with its endpoints still
reachable from the left and right sides in the prescribed order. -/
def OrientedPivotal {w h : ℕ} (ω : Configuration w h) (u v : Vertex w h) : Prop := by
  classical
  exact s(u, v) ∈ ω ∧
    let remaining := ω.erase s(u, v)
    ¬ Crosses remaining ∧
      (∃ l : Vertex w h, l.1.val = 0 ∧ (openGraph remaining).Reachable l u) ∧
      (∃ r : Vertex w h, r.1.val = w ∧ (openGraph remaining).Reachable v r)

def squaredRadius {w h : ℕ} (u : Vertex w h) : ℕ :=
  u.1.val ^ 2 + u.2.val ^ 2

noncomputable def signedCount {w h : ℕ} (ω : Configuration w h) : ℤ := by
  classical
  exact ∑ u : Vertex w h, ∑ v : Vertex w h,
    if OrientedPivotal ω u v then
      if squaredRadius u < squaredRadius v then 1 else -1
    else 0

/-- At criticality each edge is independently open with probability one half,
so the conditional expectation is the average over crossing configurations. -/
noncomputable def expectedSignedCount (w h : ℕ) : ℝ := by
  classical
  let crossings := (grid w h).edgeFinset.powerset.filter (fun ω => Crosses ω)
  exact (∑ ω ∈ crossings, (signedCount ω : ℝ)) / (crossings.card : ℝ)

/-- For each fixed aspect ratio, does the expected excess of outward pivotal
edges tend to infinity, and in particular become positive for large sizes? -/
theorem main :
    ∀ a : ℝ, 1 ≤ a →
      let mean := fun n : ℕ => expectedSignedCount ⌊a * (n : ℝ)⌋₊ n
      Tendsto mean atTop atTop ∧ (∀ᶠ n in atTop, 0 < mean n) := by
  sorry

end OMA.S_mo_109537
