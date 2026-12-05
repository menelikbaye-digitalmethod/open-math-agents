import Mathlib

/-!
# Maximum independent set on triangle-free regular graphs

Source: https://mathoverflow.net/questions/285301
Credit: @edjez

Independent Set is NP-complete on triangle-free graphs of maximum degree three
(see Lozin, Monnot and Ries, *On the maximum independent set problem in subclasses
of subcubic graphs*). For every fixed degree d = t+3 the explicit graph below is
a linear-size reduction from this problem. Its adjacency lists can be constructed
in polynomial time. The optimum changes by a computable affine transformation.
An independent set of a given size is a polynomial-time certificate.
-/

namespace OMA.S_mo_285301

/-- Adjacency lists of a finite simple triangle-free graph. -/
def SimpleTriangleFree {V : Type} (N : V → Finset V) : Prop :=
  (∀ x, x ∉ N x) ∧ (∀ x y, y ∈ N x ↔ x ∈ N y) ∧
  (∀ x y, y ∈ N x → ∀ z ∈ N x, z ∉ N y)

def Independent {V : Type} (N : V → Finset V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, y ∉ N x

def IsIndependenceNumber {V : Type} (N : V → Finset V) (a : ℕ) : Prop :=
  (∃ s : Finset V, Independent N s ∧ s.card = a) ∧
  ∀ s : Finset V, Independent N s → s.card ≤ a

/-- One edge of the complete bipartite graph is subdivided by the socket. -/
inductive Cell (t : ℕ)
  | left (i : Fin (t+2))
  | right (i : Fin (t+2))
  | leftTip | rightTip | socket
  deriving DecidableEq, Fintype

def inside (t : ℕ) : Cell t → Finset (Cell t)
  | .left _ => insert .rightTip (Finset.univ.image Cell.right)
  | .right _ => insert .leftTip (Finset.univ.image Cell.left)
  | .leftTip => insert .socket (Finset.univ.image Cell.right)
  | .rightTip => insert .socket (Finset.univ.image Cell.left)
  | .socket => {.leftTip, .rightTip}

abbrev Hole {n : ℕ} (t : ℕ) (G : Fin n → Finset (Fin n)) :=
  (v : Fin n) × Fin (t+3 - (G v).card)

abbrev Output {n : ℕ} (t : ℕ) (G : Fin n → Finset (Fin n)) :=
  (Fin (t+1) × Fin n) ⊕ (Hole t G × Cell t)

def neighbors {n : ℕ} (t : ℕ) (G : Fin n → Finset (Fin n)) :
    Output t G → Finset (Output t G)
  | .inl (i,v) =>
    ((G v).image (fun u => (i,u))).disjSum
      (Finset.univ.image (fun j : Fin (t+3 - (G v).card) =>
        ((⟨v,j⟩ : Hole t G), Cell.socket)))
  | .inr (h,c) =>
    (if c = Cell.socket then Finset.univ.image (fun i : Fin (t+1) => (i,h.1))
      else ∅).disjSum ((inside t c).image (fun b => (h,b)))

theorem main : ∀ (n t a : ℕ) (G : Fin n → Finset (Fin n)),
    SimpleTriangleFree G → (∀ v, (G v).card ≤ 3) → IsIndependenceNumber G a →
    SimpleTriangleFree (neighbors t G) ∧
    (∀ x, ((neighbors t G) x).card = t+3) ∧
    Fintype.card (Output t G) =
      (t+1)*n + Fintype.card (Hole t G) * (2*(t+3)+1) ∧
    IsIndependenceNumber (neighbors t G) ((t+1)*a + Fintype.card (Hole t G)*(t+3)) := by
  sorry

end OMA.S_mo_285301
