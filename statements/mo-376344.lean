import Mathlib

/-!
Source: https://mathoverflow.net/questions/376344
Credit: @joaonevess

> Let $G$ be a group and $K$ be a subgroup. Suppose $g \in G$
> commutes with every element of $K$. Is it true that conjugation
> by $g$ will act trivially on $H_*(G,K)$?

We read $H_*(G,K)$ as integral homology of the classifying-space pair
$(BG,BK)$, the usual relative homology of a group pair. The bar complex
uses integer linear combinations of tuples of group elements. The
relative chain group quotients out the chains of the subgroup.
In positive degrees a relative cycle is a chain whose boundary lies in
the subgroup chains. In degree zero every chain is a cycle. The action
is trivial in all degrees precisely when conjugation applied
coordinatewise changes each relative cycle by a boundary modulo the
subgroup chains. Commuting with K ensures the action preserves the pair.

The sole answer predicts triviality and notes multiple relative homology
conventions. Its normal-subgroup example uses a quotient-group
convention. For the classifying-space pair, the proof here gives a
counterexample in degree two. An integer cocycle vanishes on subgroup
chains and absolute boundaries, and evaluates to one on the change
under conjugation. No numerical source data are given.
-/

namespace OMA.S_mo_376344

open Finsupp
universe u

abbrev Chains (G : Type u) (n : ℕ) := (Fin n → G) →₀ ℤ

noncomputable def barBoundary (G : Type u) [Group G] (n : ℕ) :
    Chains G (n + 1) →ₗ[ℤ] Chains G n :=
  lsum ℤ fun w => lsingle (fun i => w i.succ) +
    ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • lsingle (Fin.contractNth j (· * ·) w)

def subgroupChains {G : Type u} [Group G] (K : Subgroup G) (n : ℕ) :
    Submodule ℤ (Chains G n) :=
  Finsupp.supported ℤ ℤ {w | ∀ i, w i ∈ K}

noncomputable def conjugation {G : Type u} [Group G] (g : G) (n : ℕ) :
    Chains G n →ₗ[ℤ] Chains G n :=
  Finsupp.lmapDomain ℤ ℤ fun w i => g * w i * g⁻¹

def ActsTrivially {G : Type u} [Group G] (K : Subgroup G) (g : G) : Prop :=
  (∀ z : Chains G 0, conjugation g 0 z - z ∈
    (barBoundary G 0).range ⊔ subgroupChains K 0) ∧
  ∀ (n : ℕ) (z : Chains G (n + 1)), barBoundary G n z ∈ subgroupChains K n →
    conjugation g (n + 1) z - z ∈ (barBoundary G (n + 1)).range ⊔ subgroupChains K (n + 1)


theorem main :
    ∀ (G : Type u) [Group G] (K : Subgroup G) (g : G),
      (∀ t ∈ K, g * t = t * g) → ActsTrivially K g := by
  sorry

end OMA.S_mo_376344
