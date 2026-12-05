import Mathlib

/-! # Exact contraction width of a simple planar four-regular family

MathOverflow 291705 asks how large the maximum degree can be forced to grow when
contracting a regular graph to a single vertex, with parallel edges retained and
loops deleted. For each even circumference m ≥ 6 and integer height h > m/2, the explicit
capped cylinder has mh+m vertices and optimal maximum degree m+2. At minimal height
h = m/2+1, this width satisfies w² = 2|V|+4. It is a minor of the planar graph
C_m × P_(h+2): the projection's fibers are connected, and every edge lifts.
Together with the known planar separator upper bound this gives sharp square-root
order already for four-regular planar input.

https://mathoverflow.net/questions/291705/
-/

namespace MO291705
open Finset
noncomputable section

/-- An edge label is retained when two contracted bags touch at multiple edges. -/
structure Network (V E : Type*) where
  src : E → V
  dst : E → V

namespace Network
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def joins (G : Network V E) (e : E) (a b : V) : Prop :=
  (G.src e=a ∧ G.dst e=b) ∨ (G.src e=b ∧ G.dst e=a)

def cut (G : Network V E) (A : Finset V) : Finset E :=
  univ.filter (fun e => ¬(G.src e∈A ↔ G.dst e∈A))

/-- A step merges two disjoint live bags joined by an actual original edge.
The new partition retains the bags unrelated to this merge. -/
def MergeStep (G : Network V E) (P Q : Finset (Finset V)) : Prop :=
  ∃ A∈P, ∃ B∈P, Disjoint A B ∧ (∃ e, G.src e∈A ∧ G.dst e∈B) ∧
    Q=insert (A∪B) ((P.erase A).erase B)

inductive Trace (G : Network V E) :
    Finset (Finset V) → List (Finset (Finset V)) → Finset (Finset V) → Prop
  | done (P) : Trace G P [P] P
  | next {P Q F hist} : G.MergeStep P Q → Trace G Q hist F → Trace G P (P::hist) F

def starting (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  univ.image (fun v => {v})

variable (G : Network V E)

def valence (a : V) : ℕ :=
  ∑ e : E, ((if G.src e=a then 1 else 0)+(if G.dst e=a then 1 else 0))

end Network

def cycleNext {n : ℕ} (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val<n then ⟨i.val+1,by omega⟩ else 0

namespace Capped

abbrev half (k : ℕ × ℕ) := k.1+3
abbrev side (k : ℕ × ℕ) := 2*k.1+6
abbrev rowPred (k : ℕ × ℕ) := k.1+3+k.2
abbrev height (k : ℕ × ℕ) := rowPred k+1
abbrev pred (k : ℕ × ℕ) := 2*k.1+5

inductive Vertex (k : ℕ × ℕ)
  | lower (j : Fin (half k))
  | wall (i : Fin (height k)) (j : Fin (side k))
  | upper (j : Fin (half k))
  deriving DecidableEq, Fintype

abbrev Edge (k : ℕ × ℕ) := Vertex k ⊕ (Fin (side k) × Fin (height k+1))
variable {k : ℕ × ℕ}

def pair (j : Fin (side k)) : Fin (half k) := ⟨j.val/2,by have := j.isLt; unfold side half at *; omega⟩

def around : Vertex k → Vertex k
  | .lower j => .lower (cycleNext j)
  | .wall i j => .wall i (cycleNext j)
  | .upper j => .upper (cycleNext j)

def pathVertex (j : Fin (side k)) (t : Fin (height k+2)) : Vertex k :=
  if h : t.val=0 then .lower (pair j)
  else if h' : t.val ≤ height k then .wall ⟨t.val-1,by omega⟩ j
  else .upper (pair j)

def graph (k : ℕ × ℕ) : Network (Vertex k) (Edge k) where
  src := Sum.elim id (fun p => pathVertex p.1 p.2.castSucc)
  dst := Sum.elim around (fun p => pathVertex p.1 p.2.succ)

/-- Vertices and labelled edges of the uncapped planar cylinder C_m × P_(m+2). -/
abbrev GridVertex (k : ℕ × ℕ) := Fin (height k+2) × Fin (side k)
abbrev GridEdge (k : ℕ × ℕ) := GridVertex k ⊕ (Fin (side k) × Fin (height k+1))

def cylinder (k : ℕ × ℕ) : Network (GridVertex k) (GridEdge k) where
  src := Sum.elim id (fun p => (p.2.castSucc,p.1))
  dst := Sum.elim (fun p => (p.1,cycleNext p.2)) (fun p => (p.2.succ,p.1))

def project (p : GridVertex k) := pathVertex p.2 p.1

end Capped
end
end MO291705

namespace OMA.S_mo_291705
open Finset MO291705 MO291705.Capped

theorem main : ∀ k : ℕ × ℕ,
    Fintype.card (Vertex k) = height k * side k + side k ∧
    (k.2 = 0 → (side k + 2)^2 = 2 * Fintype.card (Vertex k) + 4) ∧
    (∀ e, (graph k).src e ≠ (graph k).dst e) ∧
    (∀ e f, (graph k).joins e ((graph k).src f) ((graph k).dst f) → e = f) ∧
    (∀ v, (graph k).valence v = 4) ∧
    Function.Surjective (project (k := k)) ∧
    (∀ x y : GridVertex k, project x = project y → x = y ∨ ∃ e, (cylinder k).joins e x y) ∧
    (∀ e : Edge k, ∃ f, project ((cylinder k).src f) = (graph k).src e ∧
      project ((cylinder k).dst f) = (graph k).dst e) ∧
    (∀ W : ℕ, (∃ hist, (graph k).Trace (Network.starting _) hist {univ} ∧
      ∀ P ∈ hist, ∀ A ∈ P, ((graph k).cut A).card ≤ W) ↔ side k + 2 ≤ W) := by sorry

end OMA.S_mo_291705
