import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Approximate tilings of size about `log₂ |G|` in finite groups

Source: https://mathoverflow.net/questions/481931 (Tilings in finite (not necessarily Abelian)
groups, asked by Anurag Sahay on 7 November 2024).

The question, quoted:

  Let $G$ be a finite (not necessarily abelian) group. We call $A \subseteq G$ a right-tiling (for
  simplicity, a tiling) of $G$ if there exists a $B \subseteq G$ so that
  $$ G = \bigsqcup_{b\in B} bA.$$
  In other words, $G$ is equal to the product set $BA$ and the left-translates $\{ bA : b \in B\}$
  are disjoint.
  Further, let's call $A$ a $\delta$-approximate tiling of $G$ if there exists a $B$ where again, the
  left-translates are disjoint, but instead of $BA = G$, one has
  $$|BA| \geqslant (1-\delta)|G|.$$
  Here $0 \leqslant \delta < 1$ is a parameter that doesn't depend on $A$ or $G$, and so $BA$ is a
  positive proportion of $G$.
  For our application, we need to understand in what families of groups $G$, one has a
  $\delta$-approximate tiling of size $|A| \approx \log_2 |G|$ -- say
  $|A| = \log_2 |G| + O(\log\log|G|)$ where the implicit constant can depend on the family but not on
  the individual group. [...]
  Here are two concrete questions:
  Is there a family of groups such that there is no approximate tiling of size $\log_2 |G|$ at all?
  Are there alternative names for the concept of tilings or approximate tilings in the literature?
  [...]

`main` is the negative answer to the first concrete question (the second one is a question about
terminology).  It says that every family of finite groups has approximate tilings of size
`log₂ |G| + O(log log |G|)`.

Reading choices.
* A family of groups is a map `G : ι → Type v` from an arbitrary index type to the finite groups.
* The tile has size `log₂ |G|` in the sense that the source gives: `|A| = log₂ |G| + O(log log |G|)`,
  and the implicit constant `C` and the proportion parameter `δ < 1` depend on the family only.
  Nothing is asymptotic here: the bound is required for all members of the family.  For this
  `log log |G|` must be positive, so the groups have at least three elements.
* That there is no approximate tiling at all in a family could mean that for no `δ < 1` and no `C` all
  members of the family have such a tile, or that no member has one, or that only finitely many members
  have one.  `main` excludes all of these, because it finds one `δ`, one `C` and a tile in every member
  of every family.
  As the family may consist of all finite groups with at least three elements, the constants are in
  fact absolute.
* Translates and products are those of the source: the translates `b A` are the left translates, and
  `B * A` is the product set.  The sets `A` and `B` are subsets of a finite group, so `Set.ncard` and
  `Nat.card` are the usual numbers of elements.
-/

open scoped Pointwise

namespace OMA.S_mo_481931

/-- `A` is a `δ`-approximate (right-)tiling of the group `G`: for some `B` the left translates `b A`,
`b ∈ B`, are pairwise disjoint and `|B A| ≥ (1 - δ) |G|`. -/
def IsApproxTiling {G : Type*} [Group G] (δ : ℝ) (A : Set G) : Prop :=
  ∃ B : Set G, B.PairwiseDisjoint (fun b => b • A) ∧
    (1 - δ) * (Nat.card G : ℝ) ≤ ((B * A).ncard : ℝ)

/-- The family `G` of groups has approximate tilings of size `log₂ |G|`: there are a parameter
`0 ≤ δ < 1` and a constant `C`, the same for all members of the family, such that every member `G i`
has a `δ`-approximate tiling `A` with `|A| = log₂ |G i| + O(log log |G i|)`, with constant `C`. -/
def HasApproxTilings {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] : Prop :=
  ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∃ C : ℝ, ∀ i, ∃ A : Set (G i), IsApproxTiling δ A ∧
    |(A.ncard : ℝ) - Real.logb 2 (Nat.card (G i))| ≤ C * Real.log (Real.log (Nat.card (G i)))

universe u v

/-- Every family of finite groups has approximate tilings of size `log₂ |G|`. -/
theorem main : ∀ (ι : Type u) (G : ι → Type v) [∀ i, Group (G i)] [∀ i, Finite (G i)],
    (∀ i, 3 ≤ Nat.card (G i)) → HasApproxTilings G := by
  sorry

end OMA.S_mo_481931
