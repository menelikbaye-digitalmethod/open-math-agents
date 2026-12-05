import Mathlib

/-!
# Hypergraph edge colouring

Source: https://mathoverflow.net/questions/238448
Credit: @jaredwilder

READING CHOICES:
- The question asks for hardness for each fixed uniformity k at least three, and explicitly requests a reduction in the comments.
- We formalize an explicit reduction from graph three-colourability, the standard NP-complete decision problem, to three-edge-colourability of k-uniform k-partite hypergraphs.
- A graph is given by n vertices and a finite list of m edges with distinct endpoints. Duplicate graph edges do not affect colourability.
- Hyperedges are indexed by Edge and given by one label in each of k parts. Injectivity ensures a simple hypergraph, not a multihypergraph.
- The reduction has n(3m+1) hyperedges, constructed by the explicit formulas below, using bounded-index comparisons and arithmetic. Each part has at most that many incident vertices. Thus for fixed k the construction is polynomial in the explicit input graph size.
- The formal statement certifies the reduction, its size, and its exact equivalence for every k at least three; the standard NP-completeness of graph three-colourability is the external starting theorem for the complexity interpretation.
-/

namespace OMA.S_mo_238448

abbrev Edge (n m : ℕ) := (Fin n × Fin (m+1)) ⊕ (Fin n × Fin m × Bool)
abbrev Label (n m : ℕ) := (Fin n × ℕ) ⊕ (Fin m ⊕ Edge n m)

def first {n m : ℕ} : Edge n m → Fin n × ℕ
  | .inl (v,i) => (v,i.val)
  | .inr (v,i,b) => (v,i.val+1)

def second {n m : ℕ} : Edge n m → Fin n × ℕ
  | .inl (v,i) => (v,i.val)
  | .inr (v,i,b) => (v,i.val)

def third {n m : ℕ} (s t : Fin m → Fin n) (e : Edge n m) : Fin m ⊕ Edge n m :=
  match e with
  | .inl (v,i) =>
    if h : i.val < m then
      if v = s ⟨i.val,h⟩ ∨ v = t ⟨i.val,h⟩ then .inl ⟨i.val,h⟩ else .inr e
    else .inr e
  | .inr _ => .inr e

def coord {n m k : ℕ} (s t : Fin m → Fin n) (e : Edge n m) (j : Fin k) : Label n m :=
  if j.val = 0 then .inl (first e)
  else if j.val = 1 then .inl (second e)
  else if j.val = 2 then .inr (third s t e)
  else .inr (.inr e)

def GraphColour {n m : ℕ} (s t : Fin m → Fin n) : Prop :=
  ∃ c : Fin n → Fin 3, ∀ i, c (s i) ≠ c (t i)

def HyperColour {n m k : ℕ} (s t : Fin m → Fin n) : Prop :=
  ∃ c : Edge n m → Fin 3, ∀ e f : Edge n m, e ≠ f →
    (∃ j : Fin k, coord s t e j = coord s t f j) → c e ≠ c f

/-- Explicit polynomial-size reduction from graph three-colourability to three-edge-colourability of k-partite k-uniform hypergraphs. -/
theorem main : ∀ n m k : ℕ, 3 ≤ k → ∀ s t : Fin m → Fin n,
    (∀ i, s i ≠ t i) →
    Function.Injective (fun e : Edge n m => fun j : Fin k => coord s t e j) ∧
    Fintype.card (Edge n m) = n*(3*m+1) ∧
    (GraphColour s t ↔ @HyperColour n m k s t) := by
  sorry

end OMA.S_mo_238448
