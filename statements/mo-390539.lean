import Mathlib

/-!
# Coloring finite subsets of a fixed size with a single modular function

Source: https://mathoverflow.net/questions/390539
Credit: @lightsmite

Ronald Watro (MathOverflow, April 2021): "Let `k` and `N` be positive integers so that `k ∣ N`.
Let `M = (k/N) (N choose k)`. A function `f : [N]^k → M` is a coloring function if `f(s₁) = f(s₂)`
implies that `s₁ = s₂` or `s₁ ∩ s₂ = ∅`. Coloring functions exist for all `k` and `N` by Baranyai's
theorem. When `k = 2`, `M = N - 1` and it is widely known and easily shown that there is a function
`f(i, j)`, such that for every even `N`, `f(s) = f(i, j) mod (N - 1)` is a coloring function for 2
and `N` where `s = ⟨i, j⟩`, `0 ≤ i < j < N`. My question is whether there can exist for a `k > 2` an
`f(i₀, i₁, …, i_{k-1})` so that `f(⟨i₀, i₁, …, i_{k-1}⟩) = f(i₀, i₁, …, i_{k-1}) mod M` is a coloring
function for all `N` that are multiples of `k`. Probably not but I'd have no idea how to prove it."

`main` states the answer the asker expects: for no `k > 2` does such an `f` exist.

Formalization notes:
* `[N] = {0, …, N-1}` as in the source (`0 ≤ i < j < N`). A `k`-subset `⟨i₀, …, i_{k-1}⟩` is given
  by its increasing enumeration, a strictly monotone `a : Fin k → ℕ` with all values `< N`; distinct
  subsets have distinct enumerations, and two subsets are disjoint iff the ranges are.
* `f` is one fixed function of the `k` integer arguments, independent of `N` (this is the point of
  the question; for `N`-dependent colorings Baranyai's theorem answers it). It is integer-valued and
  reduced with `Int.emod`, so `f a % M ∈ {0, …, M-1}`, i.e. the colors are exactly the `M` colors of
  the source. Integer values are the most general reading of "`f(…) mod M`"; an `ℕ`-valued `f` is a
  special case.
* `M k N = k * (N choose k) / N`, the source's `(k/N) (N choose k)`; the division is exact and
  equals `(N-1) choose (k-1)` (checked by `#eval`: `M 3 6 = 10`, `M 3 9 = 28`, `M 4 8 = 35`,
  `M 2 10 = 9`). `N` ranges over the positive multiples of `k`, as in the source.
* Sanity check of the reading for `k = 2` (the case the source says is known):
  `f(i, j) = 2j` if `i = 0` and `f(i, j) = i + j` otherwise satisfies `IsColoring 2 N f` for every
  even `N` (vertex `0` plays the role of `∞` in the round-robin schedule; checked for all even
  `N ≤ 60`), so the predicate below is satisfiable for `k = 2` and the question is about `k > 2`.
-/

namespace OMA.S_mo_390539

/-- The number of colors `M = (k/N) · (N choose k)` (exact division, equal to `(N-1) choose (k-1)`). -/
def M (k N : ℕ) : ℕ := k * N.choose k / N

/-- `s ↦ f(s) mod M` is a coloring function for `k` and `N`: two `k`-subsets of `{0, …, N-1}`
(given by their increasing enumerations `a`, `b`) of the same color are equal or disjoint. -/
def IsColoring (k N : ℕ) (f : (Fin k → ℕ) → ℤ) : Prop :=
  ∀ a b : Fin k → ℕ, StrictMono a → StrictMono b → (∀ i, a i < N) → (∀ i, b i < N) →
    f a % (M k N : ℤ) = f b % (M k N : ℤ) → a = b ∨ Disjoint (Set.range a) (Set.range b)

/-- For every `k > 2` there is no single function `f` such that `f mod M` is a coloring function
for all positive multiples `N` of `k`. -/
theorem main :
    ∀ k : ℕ, 2 < k →
      ¬ ∃ f : (Fin k → ℕ) → ℤ, ∀ N : ℕ, 0 < N → k ∣ N → IsColoring k N f := by
  sorry

end OMA.S_mo_390539
