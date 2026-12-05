import Mathlib

/-!
# The Wang–Lih characterization of equitably 2-choosable graphs fails

Source: https://arxiv.org/abs/1806.11265 (Hemanshu Kaul, Jeffrey A. Mudrock,
Michael J. Pelsmajer, Benjamin Reiniger, A Simple Characterization of Proportionally
2-choosable Graphs), Section 1.3.

The abstract says: we also construct examples that show that characterizing equitably
2-choosable graphs is still open. In 2004 Wang and Lih claimed that a connected graph `G` is
equitably 2-choosable if and only if (1) `G` is 2-choosable and (2) `G` has a bipartition
`X, Y` with `||X| - |Y|| ≤ 1`. The paper shows that the backward direction fails: the tree
obtained from a path `u, v, w` by adding `k` pendant edges at `u`, `k` at `w` and `2k - 1` at
`v` (`k ≥ 3`) is 2-choosable and has a balanced bipartition, but is not equitably
2-choosable. `main` states the Wang–Lih characterization; it is false.

Definitions (as in the paper):
* A `k`-assignment `L` gives every vertex a list of exactly `k` colors; colors are natural
  numbers (relabelling the colors of a finite list assignment does not change anything).
* A proper `L`-coloring is a proper coloring `f` with `f v ∈ L v` for all `v`; `G` is
  `k`-choosable if it has a proper `L`-coloring for every `k`-assignment `L`.
* A proper `L`-coloring is equitable if each color is used on at most `⌈|V(G)|/k⌉` vertices,
  written `(|V(G)| + k - 1) / k`; `G` is equitably `k`-choosable if it has an equitable
  `L`-coloring for every `k`-assignment `L`.
* A bipartition `X, Y` of `G` is a partition of the vertex set into two independent sets;
  here `Y` is the complement of `X`.
-/

namespace OMA.S_arxiv_1806_11265

/-- `L` is a `k`-assignment: every list has exactly `k` colors. -/
def IsAssignment {V : Type} (L : V → Finset ℕ) (k : ℕ) : Prop :=
  ∀ v, (L v).card = k

/-- `f` is a proper `L`-coloring of `G`. -/
def IsProperLColoring {V : Type} (G : SimpleGraph V) (L : V → Finset ℕ) (f : V → ℕ) : Prop :=
  (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v

/-- `G` is `k`-choosable. -/
def IsChoosable {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, IsAssignment L k → ∃ f : V → ℕ, IsProperLColoring G L f

/-- `G` is equitably `k`-choosable: for every `k`-assignment there is a proper `L`-coloring
using each color on at most `⌈|V(G)|/k⌉` vertices. -/
def IsEquitablyChoosable {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, IsAssignment L k → ∃ f : V → ℕ, IsProperLColoring G L f ∧
    ∀ c : ℕ, (Finset.univ.filter fun v => f v = c).card ≤ (Fintype.card V + k - 1) / k

/-- `G` has a bipartition `X, Y` (both independent) with `||X| - |Y|| ≤ 1`. -/
def HasBalancedBipartition {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ X : Finset V, (∀ u v, G.Adj u v → (u ∈ X ↔ v ∉ X)) ∧
    X.card ≤ Xᶜ.card + 1 ∧ Xᶜ.card ≤ X.card + 1

/-- **The Wang–Lih characterization** (claimed in 2004, refuted in the paper): a connected
graph is equitably 2-choosable if and only if it is 2-choosable and has a bipartition whose
parts differ in size by at most one. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.Connected →
      (IsEquitablyChoosable G 2 ↔ (IsChoosable G 2 ∧ HasBalancedBipartition G)) := by
  sorry

end OMA.S_arxiv_1806_11265
