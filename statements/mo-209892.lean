import Mathlib

/-!
# Weak connectivity with read-only outgoing adjacency lists

Source: https://mathoverflow.net/questions/209892
Credit: @harryxo

Given the outgoing adjacency lists of a directed graph, can weak connectivity be tested
in time linear in the number of vertices and edges, with a linear number of working words?

The algorithm reads at most one vertex count worth of edges into each batch. Between
batches it retains a representative for each vertex. A star per old component, together
with the current batch, suffices to compute the next representatives by a graph traversal.

Formalization notes
* Vertices are numbered from zero. Input rows are read-only and may contain repeated
  entries and loops. Traversal ignores the direction of all entries.
* Time counts word operations up to fixed factors. The work count charges input scans,
  allocating and scanning vertex arrays, building both directions of each batch edge,
  and each step of the traversal. A traversal stack contains cursors into the temporary
  adjacency lists. Lists are linked and arrays are updated in place in the word model.
* Workspace counts words up to fixed factors, including those cursors, all temporary
  adjacency lists and arrays, and the current batch. There is no reverse index of the input.
* The empty graph is considered disconnected.
-/

namespace OMA.S_mo_209892

abbrev Vertex (n : ℕ) := Fin n
abbrev Edge (n : ℕ) := Vertex n × Vertex n
abbrev Rows (n : ℕ) := Vertex n → List (Vertex n)
abbrev Labels (n : ℕ) := Vector (Option (Vertex n)) n
abbrev Adjacency (n : ℕ) := Vector (List (Vertex n)) n

def Adj {n : ℕ} (rows : Rows n) (u v : Vertex n) : Prop :=
  v ∈ rows u ∨ u ∈ rows v

def WeaklyConnected {n : ℕ} (rows : Rows n) : Prop :=
  0 < n ∧ ∀ u v, Relation.ReflTransGen (Adj rows) u v

def edgeCount {n : ℕ} (rows : Rows n) : ℕ :=
  ((List.finRange n).map fun v => (rows v).length).sum

def addEdge {n : ℕ} (a : Adjacency n) (e : Edge n) : Adjacency n :=
  let a := a.set e.1 (e.2 :: a.get e.1) e.1.isLt
  a.set e.2 (e.1 :: a.get e.2) e.2.isLt

def batchEdges {n : ℕ} (labels : Labels n) (batch : List (Edge n)) : List (Edge n) :=
  (List.finRange n |>.map fun v => (v, (labels.get v).getD v)) ++ batch

def buildAdj {n : ℕ} (edges : List (Edge n)) : Adjacency n :=
  edges.foldl addEdge (Vector.replicate n [])

def walk {n : ℕ} (a : Adjacency n) (root : Vertex n) :
    ℕ → List (List (Vertex n)) → Labels n → ℕ → Labels n × ℕ
  | 0, _, labels, work => (labels, work)
  | _ + 1, [], labels, work => (labels, work)
  | fuel + 1, [] :: more, labels, work => walk a root fuel more labels (work + 1)
  | fuel + 1, (v :: vs) :: more, labels, work =>
    if labels.get v = none then
      walk a root fuel (a.get v :: vs :: more) (labels.set v (some root) v.isLt) (work + 1)
    else
      walk a root fuel (vs :: more) labels (work + 1)

def labelBatch {n : ℕ} (labels : Labels n) (batch : List (Edge n)) : Labels n × ℕ :=
  let a := buildAdj (batchEdges labels batch)
  (List.finRange n).foldl
    (fun (state : Labels n × ℕ) v => walk a v (5 * n + 2) [[v]] state.1 state.2)
    (Vector.replicate n none, 0)

structure State (n : ℕ) where
  labels : Labels n
  batch : List (Edge n)
  count : ℕ
  work : ℕ

def flush {n : ℕ} (state : State n) : State n :=
  let result := labelBatch state.labels state.batch
  ⟨result.1, [], 0, state.work + 3 * n + state.count + result.2⟩

def readEdge {n : ℕ} (state : State n) (e : Edge n) : State n :=
  let state : State n := ⟨state.labels, e :: state.batch, state.count + 1, state.work + 1⟩
  if state.count = n then flush state else state

def run {n : ℕ} (rows : Rows n) : State n :=
  flush ((List.finRange n).foldl (fun state u =>
    (rows u).foldl (fun state v => readEdge state (u, v)) { state with work := state.work + 1 })
    ⟨Vector.replicate n none, [], 0, 0⟩)

def answer {n : ℕ} (labels : Labels n) : Bool :=
  match n with
  | 0 => false
  | _ + 1 => (List.finRange _).all fun v => labels.get v == labels.get 0

/-- Allocation bound in the word model. The counted lists contain at most n batch edges,
at most 2n edges to build the temporary graph, and at most 4n outgoing incidences.
A stack cursor occupies constant space, with at most 5n + 3 cursors by the fuel bound. -/
def workingWords (n : ℕ) : ℕ := 30 * n + 10

theorem main : ∀ (n : ℕ) (rows : Rows n),
    (answer (run rows).labels = true ↔ WeaklyConnected rows) ∧
    (run rows).work + n ≤ 20 * (n + edgeCount rows + 1) ∧
    workingWords n ≤ 40 * (n + 1) := by
  sorry

end OMA.S_mo_209892
