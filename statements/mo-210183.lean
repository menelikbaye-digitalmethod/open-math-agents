import Mathlib

namespace OMA.S_mo_210183

abbrev V := Fin 26

/-- Labels here are the source labels minus one. -/
def edges : List (V × V) :=
  [(0, 1), (0, 3), (0, 9), (1, 5), (1, 7), (2, 3),
   (2, 4), (2, 7), (3, 6), (4, 5), (4, 11), (5, 6),
   (6, 8), (8, 9), (9, 17), (10, 14), (10, 15), (11, 12),
   (11, 15), (12, 13), (12, 14), (13, 16), (14, 21), (15, 18),
   (16, 17), (16, 20), (17, 25), (18, 22), (18, 24), (19, 20),
   (19, 21), (19, 24), (20, 23), (21, 22), (22, 23), (23, 25),
   (24, 25)]

def edge (i : Fin 37) : V × V := edges[i.val]'(by change i.val < 37; exact i.isLt)

def touches (v : V) (e : V × V) : Prop := v = e.1 ∨ v = e.2

def internalProper {k : ℕ} (c : Fin 37 → Fin k) : Prop :=
  ∀ i j, i ≠ j → (touches (edge i).1 (edge j) ∨ touches (edge i).2 (edge j)) →
    c i ≠ c j

/-- The two links leaving copy i go from 8 to 7 and from 13 to 10
    in zero-based coordinates. -/
def colourable (n k : ℕ) [NeZero n] : Prop :=
  ∃ (c : ZMod n → Fin 37 → Fin k) (a b : ZMod n → Fin k),
    (∀ i, internalProper (c i)) ∧ ∀ i j,
      (touches 8 (edge j) → a i ≠ c i j) ∧
      (touches 7 (edge j) → a i ≠ c (i + 1) j) ∧
      (touches 13 (edge j) → b i ≠ c i j) ∧
      (touches 10 (edge j) → b i ≠ c (i + 1) j)

def steps (v : V) : List (ℤ × V) :=
  edges.filterMap (fun (x,y) =>
    if x = v then some ((0 : ℤ),y) else if y = v then some ((0 : ℤ),x) else none) ++
    (if v = 8 then [(1,7)] else if v = 7 then [(-1,8)] else
     if v = 13 then [(1,10)] else if v = 10 then [(-1,13)] else [])

/-- Endpoints of the empty walk, all single steps and all non-backtracking
    double steps from a vertex. The integer records displacement in the chain. -/
def twoSteps (v : V) : List (ℤ × V) :=
  [((0 : ℤ),v)] ++ steps v ++ (steps v).flatMap (fun (a,w) =>
    (steps w).filterMap (fun (b,z) => if z = v then none else some (a+b,z)))

def difference (a b : Bool) : ℕ := if a = b then 0 else 1

structure Strip where
  left : Bool × Bool
  right : Bool × Bool
  cut : ℕ
  inside : ℕ
  outside : ℕ
  deriving DecidableEq

def across (x y : Bool × Bool) : ℕ := difference x.1 y.1 + difference x.2 y.2

def newCuts (r : List ℕ) (past : List Bool) (x : Bool) : ℕ :=
  (r.map (fun j => difference (past.getD j false) x)).sum

/-- The final history lists labels 25 through 0. Read the four seam colours. -/
def lastBlock (past : List Bool) (k : ℕ) : Strip :=
  let a := (past.map Bool.toNat).sum
  ⟨(past.getD 18 false, past.getD 15 false),
    (past.getD 17 false, past.getD 12 false), k, min 2 a, min 2 (26-a)⟩

def followCut : List (List ℕ × Bool) → List Bool → ℕ → Strip
  | [], past, k => lastBlock past k
  | (r,x) :: rs, past, k => followCut rs (x :: past) (k + newCuts r past x)

/-- Each internal edge has smaller endpoint first. When processing its larger
    endpoint, the list of previous colours is in descending label order. -/
def earlier (v : V) : List ℕ :=
  (edges.filter (fun e => e.2 == v)).map (fun e => v.val - 1 - e.1.val)

def assignments (f : V → Bool) : List (List ℕ × Bool) :=
  (List.finRange 26).map (fun v => (earlier v, f v))

/-- Count each crossing internal edge once and cap the two side sizes at two. -/
def block (f : V → Bool) : Strip := followCut (assignments f) [] 0

def join (x y : Strip) : Strip :=
  ⟨x.left, y.right, x.cut + y.cut + across x.right y.left,
    min 2 (x.inside+y.inside), min 2 (x.outside+y.outside)⟩

def cutCondition (s : Strip) : Prop :=
  4 ≤ s.cut + across s.right s.left ∨ s.inside ≤ 1 ∨ s.outside ≤ 1

/-- Writing the first two blocks separately indexes exactly the cycles of
    length at least two. Each list entry is an arbitrary partition of its block. -/
theorem main : ∀ m : ℕ,
    (∀ v : V, (steps v).length = 3 ∧
      ((twoSteps v).map (fun (a,w) => ((a : ZMod (m+2)),w))).Nodup) ∧
    colourable (m+2) 4 ∧ ¬ colourable (m+2) 3 ∧
    ∀ (f g : V → Bool) (rest : List (V → Bool)), rest.length = m →
      cutCondition ((rest.map block).foldl join (join (block f) (block g))) := by
  sorry

end OMA.S_mo_210183
