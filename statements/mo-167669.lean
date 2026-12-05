import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Regular graphs with unimodal subdegrees

Source: https://mathoverflow.net/questions/167669/regular-graphs-with-unimodal-subdegrees-that-are-not-distance-regular
-/

namespace OMA.S_mo_167669

/-- The number of vertices at distance `i` from `x` in a finite graph. -/
noncomputable def layerSize {V : Type*} (G : SimpleGraph V) (x : V) (i : ℕ) : ℕ :=
  Nat.card {y : V // G.dist x y = i}

/-- Each vertex has a distance layer at which its subdegree sequence reaches a peak. -/
def HasUnimodalSubdegrees {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x, ∃ peak ≤ G.diam,
    (∀ i < peak, layerSize G x i ≤ layerSize G x (i + 1)) ∧
    (∀ i, peak ≤ i → i < G.diam → layerSize G x (i + 1) ≤ layerSize G x i)

/-- In a connected finite graph, distance-regularity means that the number of neighbors of
`y` in each distance layer about `x` depends only on that layer and the distance from
`x` to `y`. -/
def IsDistanceRegular {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y x' y', G.dist x y = G.dist x' y' → ∀ i : ℕ,
    Nat.card {z : V // G.Adj y z ∧ G.dist x z = i} =
      Nat.card {z : V // G.Adj y' z ∧ G.dist x' z = i}

/-- Are there families of finite connected regular graphs with unimodal subdegrees
at every vertex that fail distance-regularity? -/
theorem main :
    ∀ N : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      N ≤ Nat.card V ∧ G.Connected ∧
      (∃ d : ℕ, ∀ x, layerSize G x 1 = d) ∧
      HasUnimodalSubdegrees G ∧ ¬ IsDistanceRegular G := by
  sorry

end OMA.S_mo_167669
