import Mathlib

/-!
# Is insoluble $p$-adic analytic just-infinite pro-$p$ group torsion-free?

Source: https://mathoverflow.net/questions/441580

Recall that an infinite pro-$p$ group $G$ is called just-infinite if every non-trivial closed
normal subgroup of $G$ has finite index. The question asks whether every insoluble $p$-adic
analytic just-infinite pro-$p$ group is torsion-free.
-/

namespace OMA.S_mo_441580

open scoped Manifold ContDiff

/-- A topological group `G` is a pro-`p` group if it is compact, Hausdorff, totally disconnected
(i.e. profinite), and every open normal subgroup has index a power of `p`. -/
def IsProPGroup (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
    ∀ N : Subgroup G, IsOpen (N : Set G) → N.Normal → ∃ k : ℕ, N.index = p ^ k

/-- A topological group `G` is `p`-adic analytic if it admits a finite-dimensional `ℚ_[p]`-analytic
manifold structure (`C^ω`) making it a Lie group over `ℚ_[p]`. -/
def IsPAdicAnalytic (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (d : ℕ) (_ : ChartedSpace (Fin d → ℚ_[p]) G),
    IsManifold (𝓘(ℚ_[p], Fin d → ℚ_[p])) ω G ∧ LieGroup (𝓘(ℚ_[p], Fin d → ℚ_[p])) ω G

/-- An infinite topological group `G` is just-infinite if every non-trivial closed normal
subgroup of `G` has finite index. -/
def IsJustInfinite (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  Infinite G ∧ ∀ N : Subgroup G, IsClosed (N : Set G) → N.Normal → N ≠ ⊥ → Finite (G ⧸ N)

/-- Every insoluble `p`-adic analytic just-infinite pro-`p` group is torsion-free. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      IsProPGroup p G →
      IsPAdicAnalytic p G →
      IsJustInfinite G →
      ¬ Group.IsSolvable G →
      ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1 := by
  sorry

end OMA.S_mo_441580
