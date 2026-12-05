import Mathlib

/-!
# Distribution of the rope count in a random Celtic tiling

Source: https://mathoverflow.net/questions/488172
Credit: @strickvl

The source calls its component count the genus. We follow the polygon convention
given there. Join exposed terminals in cyclic boundary order; if the internal
routing has L closed components and joins the boundary by a matching β, its
score is L plus the number of cycles of the boundary successor composed with β.
Each even-sided tile independently chooses a uniform matching. The square
specialization includes the exposed boundary ports of the pictured grid.
-/

namespace OMA.S_mo_488172

namespace CelticTransfer
noncomputable section
open Finset Polynomial

abbrev Wiring (α : Type*) := α → α

def splice {α : Type*} [DecidableEq α] (w : Wiring α) (p : α × α) : Wiring α :=
  fun i => if i=p.1 then p.1 else if i=p.2 then p.2 else
    if w i=p.1 then w p.2 else if w i=p.2 then w p.1 else w i

def install {α : Type*} [DecidableEq α] (w : Wiring α) : List (α × α) → ℕ × Wiring α
  | [] => (0,w)
  | p :: ps =>
    let r := install (splice w p) ps
    ((if w p.1=p.2 then 1 else 0)+r.1,r.2)

def pairingsAux {α : Type*} [DecidableEq α] : ℕ → List α → List (List (α × α))
  | 0, _ => []
  | _+1, [] => [[]]
  | k+1, a::xs => xs.flatMap fun b => (pairingsAux k (xs.erase b)).map ((a,b) :: ·)

def pairings {α : Type*} [DecidableEq α] (ports : List α) :=
  pairingsAux (ports.length+1) ports

def matchingCount : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1)*matchingCount n

def boundaryCount {α : Type*} (boundary : Finset α) (outer : α → α) (w : Wiring α) : ℕ :=
  Nat.card (Quot (fun i j : ↥boundary => j.val = outer (w i.val)))

def configurations {α : Type*} [DecidableEq α] : List (List α) → List (List (List (α × α)))
  | [] => [[]]
  | t::ts => (pairings t).flatMap (fun p => (configurations ts).map (p :: ·))

def score {α : Type*} [DecidableEq α] (boundary : Finset α) (outer : α→α)
    (w : Wiring α) : List (List (α × α)) → ℕ
  | [] => boundaryCount boundary outer w
  | p::ps =>
    let r := install w p
    r.1 + score boundary outer r.2 ps

def transfer {α : Type*} [DecidableEq α] (boundary : Finset α) (outer : α→α) :
    List (List α) → Wiring α → ℕ[X]
  | [], w => X^(boundaryCount boundary outer w)
  | t::ts, w => ((pairings t).map fun p =>
    let r := install w p
    X^r.1 * transfer boundary outer ts r.2).sum

end
end CelticTransfer

namespace CelticSquare
noncomputable section
open CelticTransfer Finset

inductive Side | north | east | south | west
  deriving DecidableEq

open Side

def sideIndex : Side ≃ Fin 4 where
  toFun | north => 0 | east => 1 | south => 2 | west => 3
  invFun := ![north,east,south,west]
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Side := Fintype.ofEquiv (Fin 4) sideIndex.symm

abbrev Cell (n : ℕ) := Fin n × Fin n

abbrev Terminal (n : ℕ) := Side × Fin n

abbrev Port (n : ℕ) := (Cell n × Side) ⊕ Terminal n

def tilePort {n : ℕ} (r c : Fin n) (d : Side) : Port n := .inl ((r,c),d)

def rim {n : ℕ} (d : Side) (i : Fin n) : Port n := .inr (d,i)

def first {n : ℕ} (i : Fin n) : Fin n := ⟨0, by have := i.isLt; omega⟩

def last {n : ℕ} (i : Fin n) : Fin n := (first i).rev

def prev {n : ℕ} (i : Fin n) : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩

def next {n : ℕ} (i : Fin n) (h : i.val+1<n) : Fin n := ⟨i.val+1,h⟩

def initial {n : ℕ} : Port n → Port n
  | .inl ((r,c),.north) => if r.val=0 then rim north c else tilePort (prev r) c south
  | .inl ((r,c),.east) => if h : c.val+1<n then tilePort r (next c h) west else rim east r
  | .inl ((r,c),.south) => if h : r.val+1<n then tilePort (next r h) c north else rim south c.rev
  | .inl ((r,c),.west) => if c.val=0 then rim west r.rev else tilePort r (prev c) east
  | .inr (.north,i) => tilePort (first i) i north
  | .inr (.east,i) => tilePort i (last i) east
  | .inr (.south,i) => tilePort (last i) i.rev south
  | .inr (.west,i) => tilePort i.rev (first i) west

def nextSide : Side → Side
  | north => east | east => south | south => west | west => north

def advance {n : ℕ} (p : Terminal n) : Terminal n :=
  if h : p.2.val+1<n then (p.1,next p.2 h) else (nextSide p.1,first p.2)

def outer {n : ℕ} : Port n → Port n
  | .inl p => .inl p
  | .inr p => .inr (advance p)

def boundary (n : ℕ) : Finset (Port n) := Finset.univ.map Function.Embedding.inr

def tile {n : ℕ} (r c : Fin n) : List (Port n) :=
  [tilePort r c north,tilePort r c east,tilePort r c south,tilePort r c west]

def tiles (n : ℕ) : List (List (Port n)) :=
  (List.ofFn (fun r : Fin n => List.ofFn (fun c : Fin n => tile r c))).flatten

def distribution (n : ℕ) : Polynomial ℕ := transfer (boundary n) outer (tiles n) initial

end
end CelticSquare

namespace CelticColors
noncomputable section
open scoped Classical
variable {V E B : Type*} {P : V → Type*}

abbrev Matching (P : Type*) := {m : Equiv.Perm P // ∀ i, m (m i) = i ∧ m i ≠ i}

abbrev Routing (P : V → Type*) := (v : V) → Matching (P v)

def adjacent (edge : (v : V) → P v → E) (s : Routing P) (a b : E) : Prop :=
  ∃ v i, edge v i = a ∧ edge v ((s v).val i) = b

abbrev Component (edge : (v : V) → P v → E) (s : Routing P) :=
  Quotient (Relation.EqvGen.setoid (adjacent edge s))

def component (edge : (v : V) → P v → E) (s : Routing P) :
    E → Component edge s := Quotient.mk _

noncomputable def closedCount (edge : (v : V) → P v → E) (bd : B → E) (s : Routing P) :=
  Nat.card {z : Component edge s // z ∉ Set.range (component edge s ∘ bd)}

def agrees {C Q : Type*} (f : B → C) (c : B → Q) : Prop :=
  ∀ i j, f i = f j → c i = c j

abbrev Extension {C Q : Type*} (f : B → C) (c : B → Q) :=
  {h : C → Q // ∀ b, h (f b) = c b}

abbrev FixedColor {Q : Type*} (bd : B → E) (c : B → Q) := Extension bd c

def localOK {Q : Type*} (edge : (v : V) → P v → E) (χ : E → Q) (v : V)
    (m : Matching (P v)) : Prop := ∀ i, χ (edge v i) = χ (edge v (m.val i))

abbrev LocalMatch {Q : Type*} (edge : (v : V) → P v → E) (χ : E → Q) (v : V) :=
  {m : Matching (P v) // localOK edge χ v m}

end
end CelticColors

open CelticTransfer CelticColors
open scoped Classical

theorem main :
    (∀ n g : ℕ,
      (((configurations (CelticSquare.tiles n)).filter (fun ps =>
        score (CelticSquare.boundary n) CelticSquare.outer CelticSquare.initial ps = g)).length : ℚ) /
        (configurations (CelticSquare.tiles n)).length =
      ((CelticSquare.distribution n).coeff g : ℚ) / 3^(n*n)) ∧
    (∀ n, (CelticSquare.distribution n).eval 1 = 3^(n*n)) ∧
    (∀ {α : Type} [DecidableEq α] (b : Finset α) (γ w : α → α) (ts : List (List α)) (g : ℕ),
      (transfer b γ ts w).coeff g = ((configurations ts).filter (fun ps => score b γ w ps = g)).length ∧
      (configurations ts).length = (ts.map (fun t => matchingCount t.length)).prod) ∧
    (∀ {V E B Q : Type} {P : V → Type} [Fintype V] [∀ v, Fintype (P v)] [Fintype E]
      [Fintype Q] (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q),
      (∑ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v)) =
      ∑ s : Routing P, if agrees (component edge s ∘ bd) c then
        (Nat.card Q)^closedCount edge bd s else 0) := by
  sorry

end OMA.S_mo_488172
