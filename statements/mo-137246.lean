import Mathlib

/-!
# A surjective graph homomorphism between 4-valent graphs

Source: https://mathoverflow.net/questions/137246
Credit: @priit2000

We use the rotation-system description of an embedded finite graph. At each
vertex, ports 0, 1, 2, 3 label its four outgoing half-edges in cyclic order.
The face lists include the outer face. Choosing an outer face of the sphere
does not affect any of the conditions in the question.
-/

namespace OMA.S_mo_137246

abbrev Dart (v : ℕ) := Fin v × Fin 4

/-- The vertices are labelled by `Fin v`. A connected spherical embedding
with four darts per vertex has `2*v` edges and `v+2` faces. -/
structure PlaneCircuit (v : ℕ) where
  reverse : Dart v → Dart v
  boundary : Fin (v + 2) → List (Dart v)
  circuit : List (Dart v)

namespace PlaneCircuit

variable {v : ℕ} (G : PlaneCircuit v)

def turn (d : Dart v) (k : Fin 4) : Dart v := (d.1, d.2 + k)

/-- Traverse an edge, then leave its endpoint by the next port. -/
def faceStep (d : Dart v) : Dart v := turn (G.reverse d) 1

/-- Traverse an edge, then leave its endpoint by the opposite port. -/
def straightStep (d : Dart v) : Dart v := turn (G.reverse d) 2

/-- A cyclic list records the successor of its final entry at its beginning. -/
def follows {α : Type*} (s : α → α) (w : List α) : Prop :=
  w.map s = w.drop 1 ++ w.take 1

/-- Every dart occurs exactly once in this list. -/
def listsAllDarts (w : List (Dart v)) : Prop :=
  w.Nodup ∧ w.toFinset = Finset.univ

def edgeOnFace (d : Dart v) (F : Fin (v + 2)) : Prop :=
  d ∈ G.boundary F ∨ G.reverse d ∈ G.boundary F

/-- The facial cycles partition the darts. The tour contains each unoriented
edge exactly once and therefore connects the whole graph, since every vertex
has four incident darts. The rotation system is orientable, so the face count
`v+2` imposed above gives Euler characteristic two and hence a sphere. -/
def IsPlaneEuler : Prop :=
  (∀ d, G.reverse (G.reverse d) = d ∧ G.reverse d ≠ d) ∧
  (∀ F, G.boundary F ≠ [] ∧ follows G.faceStep (G.boundary F)) ∧
  listsAllDarts (List.ofFn G.boundary).flatten ∧
  listsAllDarts (G.circuit ++ G.circuit.map G.reverse) ∧
  follows G.straightStep G.circuit ∧
  (∀ d ∈ G.circuit, ∀ F, ¬(G.edgeOnFace d F ∧ G.edgeOnFace (G.straightStep d) F))

/-- The usual simple graph convention: the four neighbors are distinct and
none is the vertex itself. -/
def IsSimple : Prop :=
  ∀ x : Fin v, (∀ i : Fin 4, (G.reverse (x, i)).1 ≠ x) ∧
    Function.Injective (fun i : Fin 4 ↦ (G.reverse (x, i)).1)

/-- Distinct vertices on the facial boundary. -/
def faceVertices (F : Fin (v + 2)) : Finset (Fin v) :=
  ((G.boundary F).map Prod.fst).toFinset

end PlaneCircuit

/-- A vertex map together with the port of the image of each dart. -/
structure DartMap (k l : ℕ) where
  vertex : Fin k → Fin l
  port : Dart k → Fin 4

def DartMap.onDart {k l : ℕ} (f : DartMap k l) (d : Dart k) : Dart l :=
  (f.vertex d.1, f.port d)

/-- Commuting with reversal makes the two darts of each source edge the two
darts of a target edge. The vertex map already preserves their origins. -/
def DartMap.IsHom {k l : ℕ} (f : DartMap k l) (K : PlaneCircuit k) (L : PlaneCircuit l) : Prop :=
  ∀ d, f.onDart (K.reverse d) = L.reverse (f.onDart d)

/-- The lists choose starting darts and directions on the two circuits.
They can be chosen compatibly whenever the cyclic tours agree up to a
choice of start and direction. -/
def DartMap.repeatsCircuit {k l : ℕ} (f : DartMap k l) (K : PlaneCircuit k)
    (L : PlaneCircuit l) (n : ℕ) : Prop :=
  K.circuit.map f.onDart = (List.replicate n L.circuit).flatten

/-- Two different faces contain at least four distinct common vertices. -/
def fourCommonVertices {v : ℕ} (K : PlaneCircuit v) : Prop :=
  ∃ F H : Fin (v + 2), F ≠ H ∧ 4 ≤ (K.faceVertices F ∩ K.faceVertices H).card

theorem main :
    ∀ {k l : ℕ} (K : PlaneCircuit k) (L : PlaneCircuit l),
    K.IsPlaneEuler → L.IsPlaneEuler →
    ∀ n : ℕ, k = n * l →
    ∀ f : DartMap k l, f.IsHom K L → Function.Surjective f.vertex →
    f.repeatsCircuit K L n →
    ∀ (b t : ℕ) (faceL : Fin (l + 2)) (faceK : Fin (k + 2)),
    (L.faceVertices faceL).card = t → (K.faceVertices faceK).card = b * t →
    (K.faceVertices faceK).image f.vertex = L.faceVertices faceL →
    (¬ b ∣ n) → fourCommonVertices K := by
  sorry

end OMA.S_mo_137246
