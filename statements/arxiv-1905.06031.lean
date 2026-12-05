import Mathlib

/-!
# Strong chromatic index of K_k-minor-free multigraphs

Source: https://arxiv.org/abs/1905.06031
Credit: @max-otc

Conjecture: for each k ≥ 4, every K_k-minor-free multigraph of maximum degree Δ has strong chromatic index at most (3/2)(k-2)Δ.
Conventions: a finite loopless multigraph on Fin n is a symmetric multiplicity function m with zero diagonal. The hypothesis is that all degrees are ≤ Δ. Since the bound is monotone in Δ, this is equivalent to Δ being the maximum degree.
A strong edge-colouring gives distinct colours to distinct edges that share an endpoint or are joined by an edge. The bound is stated as 2c ≤ 3(k-2)Δ for a number of colours c.
-/

namespace OMA.S_arxiv_1905_06031

/-- Underlying simple adjacency of a multigraph given by multiplicities. -/
def adjG {n : ℕ} (m : Fin n → Fin n → ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b => 0 < m a b)

/-- The graph has a K_k minor: disjoint nonempty connected branch sets, pairwise adjacent. -/
def HasKMinor {n : ℕ} (m : Fin n → Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ B : Fin k → Set (Fin n),
    (∀ i, (B i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, ((adjG m).induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → ∃ a ∈ B i, ∃ b ∈ B j, 0 < m a b)

/-- Individual edges of the multigraph: a pair a < b with a parallel index. -/
def MEdge {n : ℕ} (m : Fin n → Fin n → ℕ) : Type :=
  {x : (Fin n × Fin n) × ℕ // x.1.1 < x.1.2 ∧ x.2 < m x.1.1 x.1.2}

/-- Two edges conflict if they share an endpoint or have endpoints joined by an edge. -/
def Conflict {n : ℕ} (m : Fin n → Fin n → ℕ) (e e' : MEdge m) : Prop :=
  ∃ x ∈ ({e.1.1.1, e.1.1.2} : Set (Fin n)), ∃ y ∈ ({e'.1.1.1, e'.1.1.2} : Set (Fin n)),
    x = y ∨ 0 < m x y

/-- Claim. -/
theorem main : ∀ k : ℕ, 4 ≤ k → ∀ (n : ℕ) (m : Fin n → Fin n → ℕ),
    (∀ a b, m a b = m b a) → (∀ a, m a a = 0) → ¬ HasKMinor m k →
    ∀ Δ : ℕ, (∀ v, ∑ w, m v w ≤ Δ) →
    ∃ c : ℕ, 2 * c ≤ 3 * (k - 2) * Δ ∧
      ∃ f : MEdge m → Fin c, ∀ e e' : MEdge m, e ≠ e' → Conflict m e e' → f e ≠ f e' := by
  sorry

end OMA.S_arxiv_1905_06031
