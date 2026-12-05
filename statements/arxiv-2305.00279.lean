import Mathlib

namespace OMA.S_arxiv_2305_00279

abbrev VertexSet (n : ℕ) := Set (Fin n)

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

def IsCompleteMultipartite {n : ℕ} (S : VertexSet n) (G : Graph n) : Prop :=
  ∃ (m : ℕ) (part : Fin n → Fin (m + 1)),
    ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ part u ≠ part v

def DisjointUnionOf {n : ℕ} (P : VertexSet n → Graph n → Prop)
    (S : VertexSet n) (G : Graph n) : Prop :=
  ∃ (m : ℕ) (component : Fin n → Fin (m + 1)),
    (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → component u = component v) ∧
    ∀ i : Fin (m + 1), P {u ∈ S | component u = i} G

def WeakJoinOf {n : ℕ} (P : VertexSet n → Graph n → Prop)
    (S : VertexSet n) (G : Graph n) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧
    ∃ (part : Fin n → Option (Fin m)) (H : Fin m → Graph n),
      (∀ i : Fin m, P S (H i)) ∧
      (∀ i : Fin m, ∀ u ∈ S, ∀ v ∈ S, (H i).Adj u v →
        part u = some i ∧ part v = some i) ∧
      (∀ u ∈ S, (part u).isSome = true ↔ ∃ v ∈ S, G.Adj u v) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔
        (∃ i : Fin m, (H i).Adj u v) ∨
        (∃ i j : Fin m, i ≠ j ∧ part u = some i ∧ part v = some j)

def GeneralizedAtMost {n : ℕ} : ℕ → VertexSet n → Graph n → Prop
  | 0, S, G => IsCompleteMultipartite S G
  | depth + 1, S, G => GeneralizedAtMost depth S G ∨
      WeakJoinOf (DisjointUnionOf (fun T H => GeneralizedAtMost depth T H)) S G

noncomputable def cayleyMatrix {n : ℕ} (G : Graph n) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℂ := by
  classical
  exact fun p q => if ∃ u v : Fin n, G.Adj u v ∧ q = p * Equiv.swap u v then 1 else 0

def IntegralCayley {n : ℕ} (G : Graph n) : Prop :=
  ∀ z : ℂ, (cayleyMatrix G).charpoly.IsRoot z → ∃ k : ℤ, z = (k : ℂ)

/-- Conjecture 1 characterizes integral transposition Cayley graphs. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ G : Graph n,
      IntegralCayley G ↔ ∃ depth : ℕ, GeneralizedAtMost depth Set.univ G := by
  sorry

end OMA.S_arxiv_2305_00279
