import Mathlib

namespace OMA.S_arxiv_2407_20217

open scoped BigOperators

abbrev MultiGraph (n m : ℕ) := Fin m → Fin n × Fin n

def Endpoints {V : Type} (e : V × V) (a b : V) : Prop :=
  e = (a, b) ∨ e = (b, a)

def ConnectedWith {n m : ℕ} (G : MultiGraph n m) (S : Finset (Fin m)) : Prop :=
  ∀ a b : Fin n, Relation.ReflTransGen
    (fun x y => ∃ i ∈ S, Endpoints (G i) x y) a b

noncomputable def reliability {n m : ℕ} (G : MultiGraph n m) (p : ℝ) : ℝ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
    if ConnectedWith G S then p ^ S.card * (1 - p) ^ (m - S.card) else 0

/-- Labels for the outer pentagon, inner pentagram, and spokes. -/
abbrev PetersenVertex := Bool × ZMod 5

abbrev PetersenEdge := Fin 3 × ZMod 5

def petersenEdge (e : PetersenEdge) : PetersenVertex × PetersenVertex :=
  if e.1 = 0 then ((false, e.2), (false, e.2 + 1))
  else if e.1 = 1 then ((true, e.2), (true, e.2 + 2))
  else ((false, e.2), (true, e.2))

def ConnectedByZeroEdges (length : PetersenEdge → ℕ) (skip : Option PetersenEdge)
    (a b : PetersenVertex) : Prop :=
  Relation.ReflTransGen
    (fun x y => ∃ e, length e = 0 ∧ some e ≠ skip ∧ Endpoints (petersenEdge e) x y)
    a b

abbrev RawVertex (length : PetersenEdge → ℕ) :=
  PetersenVertex ⊕ (Σ e : PetersenEdge, Fin (length e - 1))

abbrev NewEdge (length : PetersenEdge → ℕ) :=
  Σ e : PetersenEdge, Fin (length e)

/-- The vertex at position `k` in a chain, for `0 ≤ k ≤ length e`. -/
def chainVertex (length : PetersenEdge → ℕ) (e : PetersenEdge) (k : ℕ) :
    RawVertex length :=
  if k = 0 then .inl (petersenEdge e).1
  else if h : k - 1 < length e - 1 then .inr ⟨e, ⟨k - 1, h⟩⟩
  else .inl (petersenEdge e).2

/-- The zero-length edges must form a forest. Only original vertices in the
same zero-edge component are identified. The positive chains supply exactly the
edge set of the resulting multigraph. -/
def BalancedWeakSubdivision {n m : ℕ} (G : MultiGraph n m) : Prop :=
  ∃ (length : PetersenEdge → ℕ) (vertex : RawVertex length → Fin n)
    (edge : NewEdge length ≃ Fin m),
    (∀ e f, length e ≤ length f + 1) ∧
    (∀ e, length e = 0 → ¬ ConnectedByZeroEdges length (some e)
      (petersenEdge e).1 (petersenEdge e).2) ∧
    Function.Surjective vertex ∧
    (∀ x y, vertex x = vertex y ↔ x = y ∨
      ∃ a b, x = .inl a ∧ y = .inl b ∧ ConnectedByZeroEdges length none a b) ∧
    ∀ e, Endpoints (G (edge e)) (vertex (chainVertex length e.1 e.2.val))
      (vertex (chainVertex length e.1 (e.2.val + 1)))

/-- The structural assertion in Conjecture 2 of Landgren and Steif.
Source: https://arxiv.org/html/2407.20217 -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ p : ℝ, 0 < p → p < 1 →
      ∀ G : MultiGraph n (n + 5), ConnectedWith G Finset.univ →
        (∀ H : MultiGraph n (n + 5), ConnectedWith H Finset.univ →
          reliability H p ≤ reliability G p) →
        BalancedWeakSubdivision G := by
  sorry

end OMA.S_arxiv_2407_20217
