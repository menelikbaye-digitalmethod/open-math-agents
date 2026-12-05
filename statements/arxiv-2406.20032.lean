import Mathlib

/-!
# The graceful chromatic number of the complete graph

Source: Laavanya D. and Devi Yamini S., *An Analysis of Graceful Coloring in a Specific
r-Regular Graphs*, arXiv:2406.20032, Section 2 (Theorem 2.4 and the sentence after Table 2).
https://arxiv.org/abs/2406.20032

The abstract: the paper computes the graceful chromatic number of the complete graphs using a
set theoretic approach (three-term arithmetic progressions). Theorem 2.4 says that `K_n` is
gracefully colored exactly when its vertex colors form a 3-AP-free set, and the paper then
concludes: equivalently, `χ_g(K_n) = a(n)`, where `a(n)` is the `n`-th entry of OEIS A065825.

## Encoding

`K_n` is the complete graph `⊤ : SimpleGraph (Fin n)`.

A graceful coloring (§1) is a proper vertex coloring `f` with positive integer colors whose
difference edge labelling `h(uv) = |f(u) - f(v)|` is a proper edge coloring: two distinct edges
`uw` and `wv` sharing the vertex `w` (so `u ≠ v`) get different labels. A graceful
`k`-coloring uses colors in `{1, ..., k}`, and the graceful chromatic number `χ_g(G)` is the
least `k` for which one exists. Differences are taken in `ℤ`.

`a(n)` (OEIS A065825) is the least `k` for which `{1, ..., k}` contains an `n`-element subset
with no three distinct elements `i, j, l` satisfying `|j - i| = |l - j|` (a 3-AP-free set in the
sense of Definition 2.1).

The least elements are written with `sInf` on `ℕ`; both sets are non-empty, which is part of
what the proof establishes.
-/

namespace OMA.S_arxiv_2406_20032

/-- `f` is a graceful `k`-coloring of `G`. -/
def IsGracefulColoring {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (f : Fin n → ℕ) : Prop :=
  (∀ v, 1 ≤ f v ∧ f v ≤ k) ∧
  (∀ u v, G.Adj u v → f u ≠ f v) ∧
  (∀ u w v, G.Adj u w → G.Adj w v → u ≠ v →
    |(f u : ℤ) - f w| ≠ |(f v : ℤ) - f w|)

/-- The graceful chromatic number `χ_g(G)`. -/
noncomputable def gracefulChromaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ f : Fin n → ℕ, IsGracefulColoring G k f}

/-- OEIS A065825: the least `k` such that `{1, ..., k}` has an `m`-element 3-AP-free
subset. -/
noncomputable def a (m : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 k ∧ S.card = m ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i ≠ j → j ≠ l → i ≠ l →
      |(j : ℤ) - i| ≠ |(l : ℤ) - j|}

/-- arXiv:2406.20032, Section 2: `χ_g(K_n) = a(n)` for every `n`. -/
theorem main : ∀ n : ℕ, gracefulChromaticNumber (⊤ : SimpleGraph (Fin n)) = a n := by
  sorry

end OMA.S_arxiv_2406_20032
