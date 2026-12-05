import Mathlib

/-!
# A finite counting formula and upper bound for planar tesseract nets

Source: https://mathoverflow.net/questions/428499
Credit: @RGerhardt-Pressmind

The formula develops every finite hinge code and counts distinct congruence keys of successful planar developments. It also bounds the total before the overlap test.
An uncut hinge tree is used as in the source's spanning-tree model and Akitaya–Kandarpa,
“Unfolding Skeletons”, JCDCG³ 2022, pp. 116–117. Gray seams are retained by recording only
uncut hinges. Face labels exhibit a folding and are forgotten in the planar mesh.
-/

namespace OMA.S_mo_428499

abbrev Vertex := Fin 4 → Bool
abbrev Cell := Fin 4 → Option Bool
abbrev Face := {f : Cell // (Finset.univ.filter fun i => f i = none).card = 2}
abbrev Point := ℤ × ℤ
abbrev Bonds := Set (Point × Point)

def onFace (v : Vertex) (f : Face) : Prop :=
  ∀ i, ∀ b, f.val i = some b → v i = b

def cubeAdjacent (v w : Vertex) : Prop :=
  (Finset.univ.filter fun i => v i ≠ w i).card = 1

def neighbors (p q : Point) : Prop :=
  |p.1 - q.1| + |p.2 - q.2| = 1

def square (p : Point) : Set Point :=
  {q | (q.1 = p.1 ∨ q.1 = p.1 + 1) ∧ (q.2 = p.2 ∨ q.2 = p.2 + 1)}

def realizesWith (g : SimpleGraph Face) (bonds : Bonds) : Prop :=
  ∃ (pos : Face → Point) (corner : Face → Vertex → Point),
    g.IsTree ∧ Function.Injective pos ∧
    (∀ f, Set.BijOn (corner f) {v | onFace v f} (square (pos f))) ∧
    (∀ f v w, onFace v f → onFace w f →
      (cubeAdjacent v w ↔ neighbors (corner f v) (corner f w))) ∧
    (∀ f h, g.Adj f h → neighbors (pos f) (pos h) ∧
      ∃ v w, cubeAdjacent v w ∧ onFace v f ∧ onFace v h ∧ onFace w f ∧ onFace w h ∧
        corner f v = corner h v ∧ corner f w = corner h w) ∧
    (∀ p q, (p, q) ∈ bonds ↔ ∃ f h, g.Adj f h ∧ pos f = p ∧ pos h = q)

def realizes (bonds : Bonds) : Prop := ∃ g, realizesWith g bonds

def congruent (a b : Bonds) : Prop :=
  ∃ t : Point ≃ Point, (∀ p q, neighbors p q ↔ neighbors (t p) (t q)) ∧
    ∀ p q, (p, q) ∈ a ↔ (t p, t q) ∈ b

/-- The free meshes under translation, the quarter turns, and reflection of the square grid. -/
def Mesh := {q : Quot congruent // ∃ b, realizes b ∧ Quot.mk congruent b = q}

/-- Two incident squares can be joined along an original unit edge. -/
def shared (f h : Face) (v w : Vertex) : Prop :=
  cubeAdjacent v w ∧ onFace v f ∧ onFace w f ∧ onFace v h ∧ onFace w h

/-- A spanning tree in which an original edge is used by at most one pair. -/
def allowed (g : SimpleGraph Face) : Prop :=
  g.IsTree ∧ (∀ f h, g.Adj f h → ∃ v w, shared f h v w) ∧
  ∀ f h a b v w, g.Adj f h → g.Adj a b → shared f h v w → shared a b v w →
    (f = a ∧ h = b) ∨ (f = b ∧ h = a)

abbrev TreeCode := {g : SimpleGraph Face // allowed g}

def relabel (a b : TreeCode) : Prop :=
  ∃ (vf : Vertex ≃ Vertex) (ff : Face ≃ Face),
    (∀ v w, cubeAdjacent v w ↔ cubeAdjacent (vf v) (vf w)) ∧
    (∀ v f, onFace v f ↔ onFace (vf v) (ff f)) ∧
    ∀ f h, a.val.Adj f h ↔ b.val.Adj (ff f) (ff h)

abbrev TreeOrbit := Quot relabel

def describes (t : TreeOrbit) (m : Mesh) : Prop :=
  ∃ (g : TreeCode) (b : Bonds), Quot.mk relabel g = t ∧
    realizesWith g.val b ∧ Quot.mk congruent b = m.val

/-- Ternary words use digit zero for a free coordinate, one for false, two for true. -/
def digit (word i : ℕ) := word / 3^i % 3

def cellsOf (dim : ℕ) : List ℕ :=
  (List.range 81).filter fun w => ((List.range 4).countP fun i => digit w i == 0) == dim

def containsWord (f e : ℕ) : Bool :=
  (List.range 4).all fun i => digit f i == 0 || digit f i == digit e i

def containsCorner (f v : ℕ) : Bool :=
  (List.range 4).all fun i =>
    digit f i == 0 || digit f i == (if v.testBit i then 2 else 1)

def cubeStep (v w : ℕ) : Bool :=
  ((List.range 4).countP fun i => v.testBit i != w.testBit i) == 1

abbrev Pairing := ℕ × ℕ

/-- Two bits per original edge: cut completely, or choose one of the three possible pairs. -/
def hinges (n : ℕ) : List Pairing :=
  (cellsOf 1).zipIdx.filterMap fun ⟨e,i⟩ =>
    match (cellsOf 2).filter (fun f => containsWord f e) with
    | [a,b,c] => match n / 4^i % 4 with
      | 1 => some (a,b)
      | 2 => some (a,c)
      | 3 => some (b,c)
      | _ => none
    | _ => none

structure Placed where
  face : ℕ
  twiceCenter : Point
  corner : ℕ → Point

def rootSquare : Placed :=
  ⟨36, (1,1), fun v => (if v.testBit 0 then 1 else 0, if v.testBit 1 then 1 else 0)⟩

/-- Reflect the center through the common edge midpoint; preserve both labeled endpoints. -/
def attach (p : Placed) (f : ℕ) : Option Placed :=
  match (List.range 16).filter (fun v => containsCorner p.face v && containsCorner f v) with
  | [a,b] =>
    let u := p.corner a
    let v := p.corner b
    let d := u + v - p.twiceCenter
    some ⟨f, p.twiceCenter + d + d, fun w =>
      if w == a then u else if w == b then v else
      if cubeStep w a then u + d else v + d⟩
  | _ => none

def extend (placed : List Placed) (e : Pairing) : List Placed :=
  let atFace := fun f => placed.find? (fun p => p.face == f)
  match atFace e.1, atFace e.2 with
  | some p, none => (attach p e.2).toList ++ placed
  | none, some p => (attach p e.1).toList ++ placed
  | _, _ => placed

def turn (i : ℕ) (p : Point) : Point :=
  let (x,y) := if i % 2 == 0 then p else (p.2,p.1)
  (if i.testBit 1 then -x else x, if i.testBit 2 then -y else y)

abbrev Key := List ℕ
abbrev Segment := Point × Point

def normalizedKey (segs : List Segment) (i : ℕ) : Key :=
  let rotated := segs.map fun ⟨p,q⟩ => (turn i p, turn i q)
  let pts := rotated.flatMap fun ⟨p,q⟩ => [p,q]
  let ox := (pts.map Prod.fst).min?.getD 0
  let oy := (pts.map Prod.snd).min?.getD 0
  let code := fun p : Point => Nat.pair (p.1-ox).toNat (p.2-oy).toNat
  let edges := rotated.map fun ⟨p,q⟩ =>
    Nat.pair (min (code p) (code q)) (max (code p) (code q))
  edges.eraseDups.mergeSort

def canonical (segs : List Segment) : Key :=
  ((List.range 8).map (normalizedKey segs)).min?.getD []

/-- A successful 23-hinge connected code is a tree. Grid-square interiors overlap exactly when
their origins coincide. The output retains the chosen bonds, including coincident cut contacts. -/
def develop (n : ℕ) : Option Key := do
  let es := hinges n
  guard (es.length == 23)
  let ps := (List.range 23).foldl (fun acc _ => es.foldl extend acc) [rootSquare]
  guard (ps.length == 24)
  guard ((ps.map Placed.twiceCenter).eraseDups.length == 24)
  let origin := fun f => (ps.find? (fun p => p.face == f)).map fun p =>
    ((p.twiceCenter.1-1)/2, (p.twiceCenter.2-1)/2)
  let segs ← es.mapM fun ⟨f,h⟩ => do return (← origin f, ← origin h)
  return canonical segs

/-- A finite image rather than a sum: distinct tesseract codes producing the same marked
planar mesh contribute a single key. -/
def computedKeys : Finset Key :=
  Finset.univ.biUnion fun n : Fin (4^32) => (develop n.val).toFinset

/-- Relate a free geometric mesh to a canonical key by encoding its undirected planar hinges. -/
def encodes (m : Mesh) (k : Key) : Prop :=
  ∃ (b : Bonds) (edges : List Segment), Quot.mk congruent b = m.val ∧
    realizes b ∧ (∀ p q, (p,q) ∈ b ↔ (p,q) ∈ edges ∨ (q,p) ∈ edges) ∧ canonical edges = k

theorem main : Finite Mesh ∧ Nat.card Mesh = computedKeys.card ∧
    Nat.card Mesh ≤ 66487028062294 := by
  sorry

end OMA.S_mo_428499
