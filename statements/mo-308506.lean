import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-!
# Maximum number of Hamilton cycles in a Halin graph of a given order

Source: https://mathoverflow.net/questions/308506
Credit: @davidNbreslauer

Choose a leaf of the plane tree as the distinguished exterior vertex 0. Removing it
leaves an ordered rooted tree whose internal vertices have at least two children.
Conversely, attaching vertex 0 to the root and adding a cycle through the leaves in
perimeter order gives a Halin graph for every such tree of at least three vertices.
The ordered forests below have an initial segment and a last child so every internal
vertex has at least two children. Different encodings of one graph give the same count.

The returned tree encodes an explicit extremal example. The algorithm tabulates plane
tree shapes by size and chooses one maximizing a vertex-subset path recurrence on the
actual tree and perimeter edges. The target counts undirected Hamilton cycles by visiting
0 first and choosing the orientation in which the first neighbor has smaller label than
the last neighbor. A return to 0 is required.
-/

namespace OMA.S_mo_308506

/- A node's nonempty initial segment and last child specify at least two ordered children. -/
mutual
  inductive Tree where
    | leaf
    | node (init : Forest) (last : Tree)
  inductive Forest where
    | single (tree : Tree)
    | snoc (init : Forest) (last : Tree)
end

mutual
  def Tree.size : Tree → ℕ
    | .leaf => 1
    | .node f t => f.size+t.size+1
  def Forest.size : Forest → ℕ
    | .single t => t.size
    | .snoc f t => f.size+t.size
end

abbrev Edge := ℕ × ℕ

/-- Preorder indices of the component roots, the leaves in plane order,
and the edges in a forest. -/
structure Drawing where
  roots : List ℕ
  leaves : List ℕ
  edges : List Edge

def Drawing.shift (d : Drawing) (k : ℕ) : Drawing :=
  ⟨d.roots.map (k+·),d.leaves.map (k+·), d.edges.map fun e => (k+e.1,k+e.2)⟩

def Drawing.join (d e : Drawing) (k : ℕ) : Drawing :=
  let right := e.shift k
  ⟨d.roots ++ right.roots, d.leaves ++ right.leaves, d.edges ++ right.edges⟩

def Drawing.attachRoot (d : Drawing) : Drawing :=
  let children := d.shift 1
  ⟨[0],children.leaves,children.edges ++ children.roots.map (fun i => (0,i))⟩

mutual
  def Tree.drawing : Tree → Drawing
    | .leaf => ⟨[0],[0],[]⟩
    | .node f t => (f.drawing.join t.drawing f.size).attachRoot
  def Forest.drawing : Forest → Drawing
    | .single t => t.drawing
    | .snoc f t => f.drawing.join t.drawing f.size
end

/-- Put the distinguished outside leaf at 0 and join consecutive leaves around
the outer face, including the closing edge. -/
def halinEdges (t : Tree) : List Edge :=
  let d := t.drawing.shift 1
  let rim := 0 :: d.leaves
  (0,1) :: (d.edges ++ rim.zip (rim.tail ++ [0]))

def adjacent (t : Tree) (x y : ℕ) : Bool :=
  decide (x ≠ y ∧ ((x,y) ∈ halinEdges t ∨ (y,x) ∈ halinEdges t))

def halinGraph (t : Tree) : SimpleGraph (Fin (t.size+1)) where
  Adj i j := adjacent t i.val j.val = true
  symm := ⟨fun i j h => by simpa [adjacent, ne_comm, or_comm] using h⟩
  loopless := ⟨by intro x; simp [adjacent]⟩

/-- Attach children with total size m, considering each ordered split. -/
def joinShapes {X : Type} (xs : ℕ → List Forest) (ys : ℕ → List Tree)
    (make : Forest → Tree → X) (m : ℕ) : List X :=
  (List.range (m+1)).flatMap fun i => (xs i).flatMap fun f => (ys (m-i)).map (make f)

abbrev ShapeBucket := List Tree × List Forest
abbrev ShapeCache := List (ℕ × ShapeBucket)

def shapeBucket (cache : ShapeCache) (k : ℕ) : ShapeBucket :=
  (cache.lookup k).getD ([],[])

/-- At stage n+1 all child totals are smaller and are fetched from the cache.
Only the one new pair of size buckets is constructed. -/
def nextShapes (cache : ShapeCache) (n : ℕ) : ShapeBucket :=
  let xs := fun j => (shapeBucket cache j).2
  let ys := fun j => (shapeBucket cache j).1
  let trees := (if n = 0 then [.leaf] else []) ++ joinShapes xs ys Tree.node n
  (trees,trees.map Forest.single ++ joinShapes xs ys Forest.snoc (n+1))

def shapeCache : ℕ → ShapeCache
  | 0 => []
  | n+1 =>
    let prev := shapeCache n
    (n+1,nextShapes prev n) :: prev

def fastCandidates (m : ℕ) : List Tree := (shapeBucket (shapeCache m) m).1

def leafForest : ℕ → Forest
  | 0 => .single .leaf
  | k+1 => .snoc (leafForest k) .leaf

/-- The final step returns to the distinguished vertex zero. -/
def pathOK (adj : ℕ → ℕ → Bool) (last : ℕ) : List ℕ → Prop
  | [] => adj last 0 = true
  | y :: ys => adj last y = true ∧ pathOK adj y ys

abbrev Orders (adj : ℕ → ℕ → Bool) (s : Finset ℕ) (last : ℕ) :=
  {l : List ℕ // l.Nodup ∧ l.toFinset = s ∧ pathOK adj last l}

def walkRec (adj : ℕ → ℕ → Bool) : ℕ → Finset ℕ → ℕ → ℕ
  | 0, _, last => if adj last 0 then 1 else 0
  | k+1, s, last => ∑ y ∈ s, if adj last y then walkRec adj k (s.erase y) y else 0

def walkDP (adj : ℕ → ℕ → Bool) (s : Finset ℕ) (last : ℕ) : ℕ :=
  walkRec adj s.card s last

def forward (l : List ℕ) : Prop := l.head?.getD 0 < l.getLast?.getD 0

/-- At the distinguished vertex, order its two visited neighbors by label.
Exactly one traversal of each undirected Hamilton cycle has this orientation. -/
abbrev CycleOrders (adj : ℕ → ℕ → Bool) (s : Finset ℕ) :=
  {o : Orders adj s 0 // forward o.val}

/-- Every vertex other than the distinguished perimeter leaf. -/
def otherVertices (t : Tree) : Finset ℕ := (Finset.range t.size).image Nat.succ

abbrev HamiltonCycles (t : Tree) := CycleOrders (adjacent t) (otherVertices t)

def graphDP (t : Tree) : ℕ := walkDP (adjacent t) (otherVertices t) 0 / 2

def bestShape (value : Tree → ℕ) (seed : Tree) : List Tree → Tree
  | [] => seed
  | t :: ts =>
      let w := bestShape value seed ts
      if value w < value t then t else w

def wheel (n : ℕ) : Tree := .node (leafForest (n-4)) .leaf

def extremizer (n : ℕ) : Tree := bestShape graphDP (wheel n) (fastCandidates (n-1))

def extremalCount (n : ℕ) : ℕ := graphDP (extremizer n)

theorem main : ∀ (n : ℕ), 4 ≤ n →
    (extremizer n).size + 1 = n ∧
    Nat.card (HamiltonCycles (extremizer n)) = extremalCount n ∧
    ∀ t : Tree, t.size + 1 = n → Nat.card (HamiltonCycles t) ≤ extremalCount n := by
  sorry

end OMA.S_mo_308506
