import Mathlib

/-!
# Prime labelings of the ladders P₂ × P₂ₚ for prime p

Source: https://arxiv.org/abs/2306.04088 (Stephen J. Curran and M. A. Ollis, "A Comment on
Dean's Construction of Prime Labelings on Ladders"), Lemma 3.1.

A prime labeling of a graph with `m` vertices assigns the labels `1, 2, …, m` to its vertices
(each label once) so that adjacent vertices receive coprime labels. The ladder `Lₙ` is the
`2 × n` grid graph `P₂ × Pₙ`. The paper shows that Dean's construction needs "strong canonical
partitions" and conjectures that these always exist; that conjecture is not stated here.
This file states the paper's Lemma 3.1, the base step of its alternative construction: if `p`
is prime, then `P₂ × P₂ₚ` has a prime labeling whose final column carries the labels `1` and
`4p`.
-/

namespace OMA.S_arxiv_2306_04088

/-- A prime labeling of a finite graph: an injective labeling by `{1, …, |V|}` (hence a
bijection onto it) under which adjacent vertices get coprime labels. -/
def IsPrimeLabeling {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  Function.Injective f ∧ (∀ v, f v ∈ Finset.Icc 1 (Fintype.card V)) ∧
    ∀ v w, G.Adj v w → Nat.Coprime (f v) (f w)

/-- The ladder `P₂ × Pₙ` (the box product of two paths), with vertices `(row, column)`. -/
def ladder (n : ℕ) : SimpleGraph (Fin 2 × Fin n) :=
  (SimpleGraph.pathGraph 2).boxProd (SimpleGraph.pathGraph n)

/-- Lemma 3.1: for prime `p`, the ladder `P₂ × P₂ₚ` has a prime labeling in which the two
vertices of the final column are labeled `1` and `4p`. -/
theorem main : ∀ p : ℕ, p.Prime →
    ∃ f : Fin 2 × Fin (2 * p) → ℕ, IsPrimeLabeling (ladder (2 * p)) f ∧
      ∀ j : Fin (2 * p), (j : ℕ) + 1 = 2 * p →
        ({f (0, j), f (1, j)} : Finset ℕ) = {1, 4 * p} := by
  sorry

end OMA.S_arxiv_2306_04088
