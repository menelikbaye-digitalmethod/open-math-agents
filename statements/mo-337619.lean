import Mathlib

/-!
Title: Matching of two weighted graphs allowing one-to-many mapping
Source: https://mathoverflow.net/questions/337619

A bundle pools capacities by addition. Host vertex bundles are disjoint, and an
edge is hosted by a nonempty set of edges crossing between its endpoint bundles.
The search tests vertex allocations (including singleton bundles); for links it
tries all compatible capacity at once instead of searching subsets.
-/
namespace OMA.S_mo_337619

structure Network (n : ℕ) where
  graph : SimpleGraph (Fin n)
  decAdj : DecidableRel graph.Adj
  node : Fin n → ℚ
  link : Fin n → Fin n → ℚ
  link_symm : ∀ x y, link x y = link y x
  link_nonneg : ∀ x y, 0 ≤ link x y

instance {n} (B : Network n) : DecidableRel B.graph.Adj := B.decAdj

abbrev Allocation (n m : ℕ) := Fin n → Finset (Fin m)

def Crossing {n m : ℕ} (B : Network m) (f : Allocation n m) (a c : Fin n) :
    Finset (Fin m × Fin m) :=
  ((f a).product (f c)).filter (fun p => B.graph.Adj p.1 p.2)

def NodesOK {n m : ℕ} (A : Network n) (B : Network m) (f : Allocation n m) : Prop :=
  (∀ a, (f a).Nonempty ∧ A.node a < ∑ b ∈ f a, B.node b) ∧
  (∀ a c, a ≠ c → Disjoint (f a) (f c))

def LinksOK {n m : ℕ} (A : Network n) (B : Network m) (f : Allocation n m)
    (g : Fin n → Fin n → Finset (Fin m × Fin m)) : Prop :=
  ∀ a c, a < c → A.graph.Adj a c →
    (g a c).Nonempty ∧ g a c ⊆ Crossing B f a c ∧
    A.link a c < ∑ p ∈ g a c, B.link p.1 p.2

def Feasible {n m : ℕ} (A : Network n) (B : Network m) : Prop :=
  ∃ f : Allocation n m, ∃ g, NodesOK A B f ∧ LinksOK A B f g

def test {n m : ℕ} (A : Network n) (B : Network m) (f : Allocation n m) : Bool :=
  decide ((∀ a, (f a).Nonempty ∧ A.node a < ∑ b ∈ f a, B.node b) ∧
    (∀ a c, a ≠ c → Disjoint (f a) (f c)) ∧
    (∀ a c, a < c → A.graph.Adj a c →
      (Crossing B f a c).Nonempty ∧
      A.link a c < ∑ p ∈ Crossing B f a c, B.link p.1 p.2))

def search {n m : ℕ} (A : Network n) (B : Network m)
    (candidates : List (Allocation n m)) : Option (Allocation n m) :=
  candidates.find? (test A B)

theorem main : ∀ {n m : ℕ} (A : Network n) (B : Network m)
    (candidates : List (Allocation n m)),
    (∀ f, f ∈ candidates) →
    ((∀ f, search A B candidates = some f →
      NodesOK A B f ∧ LinksOK A B f (Crossing B f)) ∧
    (search A B candidates = none ↔ ¬ Feasible A B)) := by
  sorry

end OMA.S_mo_337619
