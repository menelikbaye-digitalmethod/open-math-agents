import Mathlib

/-!
# LO colourings from a solution of the homogeneous edge system

Source: https://arxiv.org/abs/2404.19556 (Johan Håstad, Björn Martinsson, Tamio-Vesa Nakajima,
Stanislav Živný, A logarithmic approximation of linearly ordered colourings, Lemma 6,
label lemma:unbal, Section 3)

> Suppose we have a solution, $u$, to the homogeneous system where $M$
> is the maximal value of the absolute value of a coordinate
> and $m > 0$ is the minimal absolute value.  Then, we can
> LO colour with $2+\log_2{(M/m)}$ colours.

Here the hypergraph $H$ is 3-uniform, the homogeneous system is $Av = 0^m$ with $A$ the incidence
matrix of $H$ (one equation $v_x + v_y + v_z = 0$ per edge $\{x, y, z\}$), and a colouring is an
LO colouring if every edge has a unique maximum colour.

What is stated: the lemma exactly, in a slightly more general form: the vertex set may be any
type (finite in the paper), the solution may be real-valued (rational in the paper), and $m, M$ are
only required to bound all the $|u_x|$ from below and above (the paper takes them to be the exact
minimum and maximum, which is a special case).

Conventions: the hypergraph is given by its edge set `E : Set (Finset V)`, each edge having exactly
3 elements; `u : V → ℝ` solves the homogeneous system when `∑ x ∈ e, u x = 0` for every edge `e`.
Colours are natural numbers; colouring with `k` colours means using colours in `{0, …, k − 1}`.
The conclusion says every colour is at most `1 + log₂ (M / m)`, i.e. the colours lie in
`{0, …, ⌊1 + log₂ (M / m)⌋}`, a palette of `⌊2 + log₂ (M / m)⌋ ≤ 2 + log₂ (M / m)` colours.
`IsLOColouring E c` says each edge `e ∈ E` has a vertex `x` with `c y < c x` for all other `y ∈ e`.
-/

namespace OMA.S_arxiv_2404_19556

/-- An LO (unique-maximum) colouring: every edge has a unique vertex of maximum colour. -/
def IsLOColouring {V : Type*} (E : Set (Finset V)) (c : V → ℕ) : Prop :=
  ∀ e ∈ E, ∃ x ∈ e, ∀ y ∈ e, y ≠ x → c y < c x

theorem main :
    ∀ (V : Type) (E : Set (Finset V)) (u : V → ℝ) (m M : ℝ),
      (∀ e ∈ E, e.card = 3) →
      (∀ e ∈ E, ∑ x ∈ e, u x = 0) →
      0 < m →
      (∀ x, m ≤ |u x| ∧ |u x| ≤ M) →
      ∃ c : V → ℕ, (∀ x, (c x : ℝ) ≤ 1 + Real.logb 2 (M / m)) ∧ IsLOColouring E c := by
  sorry

end OMA.S_arxiv_2404_19556
