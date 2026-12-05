import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card

/-!
# Inradius isoperimetry in Cayley graphs

Source — https://mathoverflow.net/questions/436184

The boundary is the set of vertices outside the finite set that have a
neighbor in it. The inradius is the largest radius of an open graph ball
centered in the set and contained in it. With this convention it equals the
largest distance from a vertex of the set to its outer boundary, and a
singleton has inradius one. The constants may depend on the Cayley graph.
-/

namespace OMA.S_mo_436184

universe u

def cayley {Γ : Type u} [Group Γ] (S : Finset Γ) : SimpleGraph Γ :=
  SimpleGraph.fromRel fun x y => ∃ s ∈ S, x * s = y

def outerBoundary {Γ : Type u} (G : SimpleGraph Γ) (A : Finset Γ) : Set Γ :=
  {v | v ∉ A ∧ ∃ w ∈ A, G.Adj w v}

noncomputable def inradius {Γ : Type u} (G : SimpleGraph Γ) (A : Finset Γ) : ℕ :=
  sSup {r : ℕ | ∃ v ∈ A, ∀ w : Γ, G.dist v w < r → w ∈ A}

def InfiniteComplementComponents {Γ : Type u} (G : SimpleGraph Γ) (A : Finset Γ) : Prop :=
  let outside : Set Γ := (A : Set Γ)ᶜ
  ∀ v : outside, Set.Infinite {w : outside | (G.induce outside).Reachable v w}

theorem main :
    ∀ (Γ : Type u) [Group Γ] [Infinite Γ] (S : Finset Γ),
      Subgroup.closure (S : Set Γ) = ⊤ →
      ∃ K k : ℝ, 0 < K ∧ 0 < k ∧
        ∀ A : Finset Γ, A.Nonempty → InfiniteComplementComponents (cayley S) A →
          (A.card : ℝ) ≤
            K * (inradius (cayley S) A : ℝ) ^ k * ((outerBoundary (cayley S) A).ncard : ℝ) := by
  sorry

end OMA.S_mo_436184
