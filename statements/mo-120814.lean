import Mathlib

/-!
# Local geodesics in polyhedral graphs

Source: Hans-Peter Stricker, MathOverflow question 120814 (2013).
https://mathoverflow.net/questions/120814/geodesics-in-polyhedral-graphs

The two clauses answer the two explicit existence questions at the end of the
post. Geodesics through a vertex are unoriented local pairs of incident edges
in the author's Definitions 1 and 2. Two different geodesic pairs cannot share
an edge by Definition 2, so four pairs have eight distinct outer endpoints.

A polyhedral graph is a finite simple 3-connected planar graph. We use the
rotation-system characterization of planarity. At each vertex a ranking
enumerates the incident darts in cyclic order, starting at an arbitrary cut.
In a connected rotation system the face-boundary space has dimension F-1 and
the binary cycle space has dimension E-V+1. They agree exactly when Euler
characteristic is 2, i.e., the oriented rotation surface is the sphere.
The corner equations implement equality of these spaces: a binary cycle
toggles the face color on crossing each of its edges. A base color at every
vertex and the indicated prefix sums give all corner colors. The two colors
across an edge differ by its cycle coefficient, including at the cyclic wrap
because each vertex has even incidence. Equivalently, the color is constant
along each face and the prescribed cycle is its face-set boundary.
See Gross, Khan, Mansour and Tucker, Calculating genus polynomials via string
operations and matrices, sec. 1.1; Erickson and Nayyeri, Minimum cuts and
shortest non-separating cycles via homology covers, sec. 2.
-/

namespace OMA.S_mo_120814

/-- Relative to a base corner at each vertex, the sum records how many selected
edges have been passed on rotating to the corner immediately after the dart vu. -/
def corner {V : Type*} [Fintype V] (rank : V → V → ℕ)
    (B : V → V → ZMod 2) (s : V → ZMod 2) (v u : V) : ZMod 2 :=
  s v + ∑ w, if rank v w ≤ rank v u then B v w else 0

/-- A rotation system for a cellular embedding in the sphere. Its defining
homology condition is that every binary cycle is the boundary of a set of faces.
The value at a directed edge is the color of the face on its left. At its
reverse the color changes exactly for an edge in the prescribed boundary. -/
def Spherical {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ rank : V → V → ℕ,
    (∀ v a b, G.Adj v a → G.Adj v b → rank v a = rank v b → a = b) ∧
    ∀ B : V → V → ZMod 2, (∀ x y, B x y = B y x) →
      (∀ x y, ¬ G.Adj x y → B x y = 0) → (∀ x, ∑ y, B x y = 0) →
      ∃ s : V → ZMod 2, ∀ x y, G.Adj x y →
        corner rank B s x y + corner rank B s y x = B x y

/-- The length-two path from a to b via v is the unique shortest path.
Distinct endpoints exclude length zero and nonadjacency excludes length one. -/
def PreGeodesic {V : Type*} (G : SimpleGraph V) (a v b : V) : Prop :=
  a ≠ b ∧ G.Adj a v ∧ G.Adj v b ∧ ¬G.Adj a b ∧
    ∀ w, G.Adj a w → G.Adj w b → w = v

/-- The two incident edges have no competing pre-geodesic at v. -/
def Geodesic {V : Type*} (G : SimpleGraph V) (a v b : V) : Prop :=
  PreGeodesic G a v b ∧ ∀ w, G.Adj v w → w ≠ a → w ≠ b →
    ¬PreGeodesic G a v w ∧ ¬PreGeodesic G w v b

/-- Four distinct two-edge geodesics whose eight outer endpoints are distinct. -/
def FourThrough {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ f : Fin 8 → V, Function.Injective f ∧
    ∀ i : Fin 4, Geodesic G (f (Fin.castAdd 4 i)) v (f (Fin.natAdd 4 i))


/-- The graph has at least four vertices and remains connected when any set of
at most two vertices is deleted. The rotation system supplies planarity. -/
def Polyhedral {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  4 ≤ n ∧ Spherical G ∧
    ∀ S : Finset (Fin n), S.card ≤ 2 → (G.induce (S : Set (Fin n))ᶜ).Connected

/-- There is a degree-seven example, and no polyhedral vertex has four
distinct local geodesics through it. -/
theorem main :
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (v a b : Fin n),
      Polyhedral G ∧ (G.neighborSet v).ncard = 7 ∧ Geodesic G a v b) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n), Polyhedral G → ¬ FourThrough G v) := by
  sorry

end OMA.S_mo_120814
