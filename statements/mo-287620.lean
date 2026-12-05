import Mathlib
/-! # Corporate salesman problem
https://mathoverflow.net/questions/287620

A route ends in a nonempty (possibly incomplete) city block. Distinctness of hotels is local to a rest block. -/
namespace OMA.S_mo_287620
variable {V : Type*} [Fintype V] [DecidableEq V]
inductive Pattern (C H : Finset V) (p q : ℕ) : List V → Prop
| last (a : List V) (hn : a ≠ []) (hl : a.length ≤ p) (hc : ∀ x ∈ a, x ∈ C) : Pattern C H p q a
| step (a b t : List V) (ha : a.length = p) (hc : ∀ x ∈ a, x ∈ C) (hb : b.length = q) (hh : ∀ x ∈ b, x ∈ H) (hd : b.Nodup) (ht : Pattern C H p q t) : Pattern C H p q (a ++ b ++ t)

def valid (G : SimpleGraph V) (C : Finset V) (w : List V) : Prop :=
  w.IsChain G.Adj ∧ w.head? ≠ w.getLast? ∧ ∀ x ∈ C, w.count x = 1

def words (S : Finset V) (k : ℕ) : Finset (List V) :=
  (Finset.univ : Finset (Fin k → V)).image List.ofFn |>.filter (fun w => ∀ x ∈ w, x ∈ S)

def routes (C H : Finset V) (p q : ℕ) : ℕ → Finset (List V)
| 0 => ∅
| n+1 => ((Finset.range p).biUnion fun i => words C (i+1)) ∪
  ((words C p).biUnion fun a => ((words H q).filter List.Nodup).biUnion fun b => (routes C H p q n).image (fun t => a ++ b ++ t))

def search (G : SimpleGraph V) [DecidableRel G.Adj] (C H : Finset V) (p q : ℕ) :=
  (routes C H p q C.card).filter (fun w => w.IsChain G.Adj ∧ w.head? ≠ w.getLast? ∧ ∀ x ∈ C, w.count x = 1)

theorem main : ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (C H : Finset V) (p q : ℕ), C ∪ H = Finset.univ → 0 < p → 0 < q → ∀ w, w ∈ search G C H p q ↔ Pattern C H p q w ∧ valid G C w := by sorry
end OMA.S_mo_287620
