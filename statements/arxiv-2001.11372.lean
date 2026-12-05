import Mathlib

/-!
# Standard Young tableaux of a skew shape are connected by elementary transpositions

Source: https://arxiv.org/abs/2001.11372, Lemma 4.5 (N. Crampe and L. Poulain d'Andecy,
"Fused braids and centralisers of tensor representations of U_q(gl_N)")

Let λ/μ be a skew partition (two partitions with μ contained in λ) of size n; its Young diagram
is the set of nodes of λ which are not nodes of μ. A standard Young tableau of shape λ/μ is a
bijection from the nodes of λ/μ onto {1, ..., n} which is strictly ascending along rows and down
columns. For a tableau t and i in {1, ..., n - 1}, s_i(t) is the tableau obtained from t by
exchanging the entries i and i + 1. Lemma 4.5 of the paper: any two standard Young tableaux of
shape λ/μ can be obtained one from another by a sequence of elementary transpositions s_i such
that the tableaux remain standard after every step.

Modelling notes. Partitions are Mathlib Young diagrams (`YoungDiagram`, finite lower sets of
ℕ × ℕ; a node (x, y) has row x and column y). The nodes of λ/μ form the finset
`lam.cells \ mu.cells`, and a tableau is a function from this finset (as a type) to ℕ.
One step of the relation `Step` replaces t by s_i(t) for some 1 ≤ i ≤ n - 1 and requires the
result to be standard; the lemma says that two standard tableaux are related by the reflexive
transitive closure of `Step`. This is the lemma the paper states and proves (it is not the
conjecture mentioned in the paper's abstract, which is not what is stated here).
-/

namespace OMA.S_arxiv_2001_11372

/-- The nodes of the skew shape λ/μ: the cells of λ which are not cells of μ. -/
def skewCells (lam mu : YoungDiagram) : Finset (ℕ × ℕ) := lam.cells \ mu.cells

/-- A standard Young tableau of shape λ/μ: a bijection from the nodes of λ/μ onto
`{1, ..., n}`, where `n` is the number of nodes, strictly ascending along every row (first
coordinate fixed) and down every column (second coordinate fixed). -/
def IsStandard (lam mu : YoungDiagram) (t : skewCells lam mu → ℕ) : Prop :=
  Set.BijOn t Set.univ (Set.Icc 1 (skewCells lam mu).card) ∧
  (∀ c d : skewCells lam mu, c.1.1 = d.1.1 → c.1.2 < d.1.2 → t c < t d) ∧
  (∀ c d : skewCells lam mu, c.1.2 = d.1.2 → c.1.1 < d.1.1 → t c < t d)

/-- One step: `t'` is the tableau `s_i(t)` obtained from `t` by exchanging the entries `i` and
`i + 1`, for some `1 ≤ i ≤ n - 1`, and `t'` is standard. -/
def Step (lam mu : YoungDiagram) (t t' : skewCells lam mu → ℕ) : Prop :=
  IsStandard lam mu t' ∧
    ∃ i : ℕ, 1 ≤ i ∧ i + 1 ≤ (skewCells lam mu).card ∧ ∀ c, t' c = Equiv.swap i (i + 1) (t c)

theorem main : ∀ lam mu : YoungDiagram, mu ≤ lam →
    ∀ t t' : skewCells lam mu → ℕ, IsStandard lam mu t → IsStandard lam mu t' →
      Relation.ReflTransGen (Step lam mu) t t' := by
  sorry

end OMA.S_arxiv_2001_11372
