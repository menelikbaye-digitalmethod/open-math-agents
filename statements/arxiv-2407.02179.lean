import Mathlib

/-!
# Graceful chromatic number versus the chromatic number of the square

Source: Cyriac Antony, Laavanya D. and Devi Yamini S., *Graceful coloring is computationally hard*,
arXiv:2407.02179, Theorem 2. https://arxiv.org/abs/2407.02179

Theorem 2. `χ(G²) ≤ χ_g(G) ≤ a(χ(G²))` for every graph `G`, where `a(n)` is the `n`-th
term of OEIS A065825.

## Encoding

Graphs are finite simple graphs, taken on the vertex type `Fin n`.

A graceful coloring of `G` (§1, following Bi et al.) is a proper vertex coloring `f` with
positive integer colors whose difference edge labelling `h(uv) = |f(u) - f(v)|` is a proper
edge coloring: two distinct edges `uw` and `wv` sharing the vertex `w` (so `u ≠ v`) get
different labels. This is the definition the paper's proof of Theorem 2 uses.
A graceful `k`-coloring is one with colors in `{1, ..., k}`, and the graceful chromatic
number `χ_g(G)` is the least `k` for which a graceful `k`-coloring exists. Differences are
taken in `ℤ`.

The square `G²` joins two distinct vertices when their distance in `G` is one or two, that
is, when they are adjacent or have a common neighbour. `χ(G²)` is the least `q` for which
`G²` is `q`-colorable in the sense of Mathlib's `SimpleGraph.Colorable`.

`a(n)` (§2.1, OEIS A065825) is the least integer `k` for which `{1, 2, ..., k}` contains an
`n`-element subset `S` such that no three distinct elements `i, j, l` of `S` satisfy
`|i - j| = |j - l|`.

The least elements are written with `sInf` on `ℕ`. Every one of the three sets involved is
non-empty, so `sInf` is the minimum; this is part of what the proof has to establish.
-/

namespace OMA.S_arxiv_2407_02179

/-- `f` is a graceful `k`-coloring of `G`. -/
def IsGracefulColoring {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (f : Fin n → ℕ) : Prop :=
  (∀ v, 1 ≤ f v ∧ f v ≤ k) ∧
  (∀ u v, G.Adj u v → f u ≠ f v) ∧
  (∀ u w v, G.Adj u w → G.Adj w v → u ≠ v →
    |(f u : ℤ) - f w| ≠ |(f v : ℤ) - f w|)

/-- The graceful chromatic number `χ_g(G)`. -/
noncomputable def gracefulChromaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ f : Fin n → ℕ, IsGracefulColoring G k f}

/-- The square `G²`: distinct vertices at distance one or two in `G`. -/
def square {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v

/-- The chromatic number `χ(G²)` of the square. -/
noncomputable def squareChromaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {q | (square G).Colorable q}

/-- OEIS A065825: the least `k` such that `{1, ..., k}` has an `m`-element subset with no
three distinct elements `i, j, l` satisfying `|i - j| = |j - l|`. -/
noncomputable def a (m : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 k ∧ S.card = m ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i ≠ j → j ≠ l → i ≠ l →
      |(i : ℤ) - j| ≠ |(j : ℤ) - l|}

/-- Theorem 2 of arXiv:2407.02179: `χ(G²) ≤ χ_g(G) ≤ a(χ(G²))` for every finite graph. -/
theorem main : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    squareChromaticNumber G ≤ gracefulChromaticNumber G ∧
      gracefulChromaticNumber G ≤ a (squareChromaticNumber G) := by
  sorry

end OMA.S_arxiv_2407_02179
