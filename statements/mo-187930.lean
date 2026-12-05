import Mathlib

/-!
# Log-concavity of the growth function

Source: https://mathoverflow.net/questions/187930
Credit: @xor2k

The question (MathOverflow 187930) begins:
  Given a Cayley graph of a group $G$ with finite generating set $A$ and exponential growth. Let
  $S_n$ be the elements whose word length is exactly $n$.
  Question: Is $f(n) = |S_{2n}|$ a log-concave function? i.e. $f(n)^2 \geq f(n+1)f(n-1)$.
  Positive answer for all groups is possibly out of reach, so any extra hypothesis is welcome...
and, under Motivation 1:
  There are a few groups where the growth series is rational, so one can get a lot of numerical
  data. The above holds up to $n \geq 10^5$. In fact, in almost all cases [exceptions are
  described below], even $n \mapsto |S_n|$ is log-concave except for a few small $n$ (i.e. up to
  three values $\leq 15$).

What is stated: the first Question, as the positive answer for all groups that the asker hopes
for: for every group `G` with a finite symmetric generating set `A` such that the Cayley graph has
exponential growth, and for every `n ≥ 1`,
  `|S_(2n+2)| * |S_(2n-2)| ≤ |S_(2n)| ^ 2`.
The further questions of the post (the restricted question on roots of rational growth series,
the variations on limits of ratios and on `n ↦ |S_(kn)|`) are not stated.

Reading choices:
* `A` is a finite subset of `G` that generates `G` as a group and is symmetric (`A⁻¹ = A`), so
  that the Cayley graph is undirected and the word length is the graph distance to the identity.
  (For a generating set that is not symmetric one would pass to `A ∪ A⁻¹`; requiring symmetry
  only makes the claim weaker.) Whether `1 ∈ A` does not change word lengths.
* `A ^ n` is the pointwise power: the set of all products of `n` elements of `A`. The word length
  of `g` is the least `n` with `g ∈ A ^ n`; `sphere A n` (the `S_n` of the question) is the set of
  elements of word length exactly `n`, and `ball A n` is the set of elements of word length at
  most `n`.
* Exponential growth: there is a real `c > 1` with `c ^ n ≤ |ball A n|` for all `n`. Since
  `|ball A (m + n)| ≤ |ball A m| * |ball A n|`, this is equivalent to the usual definition
  `lim |ball A n| ^ (1/n) > 1` (the limit is the infimum, by the lemma of Fekete).
* Log-concave is read as the question spells it out, `f(n)^2 ≥ f(n+1) f(n-1)`, for every `n ≥ 1`
  (so that `f(n-1)` is defined), not only for large `n`: the question contrasts it with the
  weaker property log-concave except for a few small `n`.
* `G : Type` (the lowest universe).

Where it is settled: the page had no answers in the public data dump of April 2024 (later answers
and edits were not seen). The statement is false: in the free product Z/2 * Z/4 = <a> * <c> with
`A = {a, c, c⁻¹}` the sphere sizes are 1, 3, 5, 8, 13, 21, 34, 55, ... (Fibonacci numbers from
`S_1` on; growth rate the golden ratio), so `f` is 1, 5, 13, 34, 89, ... and
`f(2)^2 = 169 < 170 = f(3) f(1)`. By computation `f(n)^2 - f(n+1) f(n-1) = -1` for every `n` from
2 to 299, so the failure is not confined to small `n`.
-/

namespace OMA.S_mo_187930

open Pointwise

/-- `S_n`: the elements of word length exactly `n` with respect to `A`, that is, the products of
`n` elements of `A` that are not products of fewer elements of `A`. -/
def sphere {G : Type} [Group G] (A : Set G) (n : ℕ) : Set G :=
  {g | g ∈ A ^ n ∧ ∀ m < n, g ∉ A ^ m}

/-- The ball of radius `n`: the elements of word length at most `n`. -/
def ball {G : Type} [Group G] (A : Set G) (n : ℕ) : Set G :=
  {g | ∃ m ≤ n, g ∈ A ^ m}

/-- Exponential growth: the balls have at least `c ^ n` elements for some real `c > 1`. -/
def ExponentialGrowth {G : Type} [Group G] (A : Set G) : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, c ^ n ≤ ((ball A n).ncard : ℝ)

/-- For every group with a finite symmetric generating set `A` and exponential growth,
`f(n) = |S_(2n)|` is log-concave: `f(n+1) f(n-1) ≤ f(n)^2` for all `n ≥ 1`. -/
theorem main : ∀ (G : Type) [Group G] (A : Set G), A.Finite → A⁻¹ = A →
    Subgroup.closure A = ⊤ → ExponentialGrowth A →
    ∀ n : ℕ, 1 ≤ n →
      (sphere A (2 * (n + 1))).ncard * (sphere A (2 * (n - 1))).ncard
        ≤ (sphere A (2 * n)).ncard ^ 2 := by
  sorry

end OMA.S_mo_187930
