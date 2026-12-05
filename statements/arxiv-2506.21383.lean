import Mathlib

/-!
# Zero-sum subsequences of bounded length: the conjectured value of `k_G`

Source: K. Zhao, *On zero-sum subsequences in a finite abelian group of length not exceeding a
given number*, https://arxiv.org/abs/2506.21383 (the conjecture of the abstract, v1)
Credit: @SulkBash

## The problem (as the source states it)

Let $G$ be an additive finite abelian group and let $k \in [\exp(G), \mathsf D(G) - 1]$. Denote by
$\mathsf s_{\le k}(G)$ the smallest positive integer $l \in \mathbb N \cup \{+\infty\}$ such that
each sequence of length $l$ over $G$ has a nonempty zero-sum subsequence of length at most $k$.
Let $k_G \in [\exp(G), \mathsf D(G) - 1]$ be the smallest positive integer such that
$\mathsf s_{\le \mathsf D(G) - d}(G) \le \mathsf D(G) + d$ for $\mathsf D(G) - d \ge k_G$.

**Conjecture.** $k_G = \frac{\mathsf D(G) + 1}{2}$ for finite abelian groups $G$ with
$r(G) \ge 2$ and $\mathsf D(G) = \mathsf D^*(G)$.

Here $\mathsf D(G)$ is the Davenport constant (the smallest $l$ such that every sequence of length
$l$ has a nonempty zero-sum subsequence), $r(G)$ is the rank, and for
$G \cong C_{n_1} \oplus \dots \oplus C_{n_r}$ with $1 < n_1 \mid \dots \mid n_r$,
$\mathsf D^*(G) = 1 + \sum_i (n_i - 1)$.

## Formalization notes

* **Groups.** Every finite abelian group of rank `r` is isomorphic to exactly one
  `(i : Fin r) → ZMod (n i)` with `2 ≤ n 0`, `n i ∣ n j` for `i ≤ j` (invariant factors), and
  all quantities here are isomorphism invariants. So we quantify over such `r ≥ 2` and `n`. Then
  `r(G) = r` and `D*(G) = 1 + ∑ i, (n i - 1)`.
* **Sequences.** A sequence over `G` is a `Multiset G` (an element of the free abelian monoid);
  a subsequence is a sub-multiset `T ≤ S`, of length `Multiset.card T`.
* **`s_{≤k}(G) ≤ l`** is `SmallLE G k l`: every sequence of length exactly `l` has a nonempty
  zero-sum subsequence of length at most `k`. This is equivalent, since the property passes to
  longer sequences (they contain a subsequence of length `l`); `s = +∞` makes it false for all `l`.
* **`D(G) = D*(G)`** is `DavenportEq G D*`: every sequence of length `D*` has a nonempty zero-sum
  subsequence, and some sequence of length `D* - 1` has none.
* **`k_G`.** With `D = D(G)`, `KGood G D k` says `s_{≤ D-d}(G) ≤ D + d` for every `d` with
  `D - d ≥ k` (written `k + d ≤ D`). `k_G` is the least `k ∈ [exp(G), D - 1]` with `KGood`; the
  exponent is `AddMonoid.exponent G`. The conjecture asserts that this least element exists and
  equals `(D + 1)/2`, stated with `IsLeast`.
* **Rounding.** The abstract writes `(D(G) + 1)/2` without rounding. For odd `D` this is an
  integer; for even `D` (e.g. `C_2^3`, `D = 4`) it is not, and we read it as the ceiling
  `⌈(D + 1)/2⌉ = (D + 2)/2` (natural division), which agrees with the threshold `(D(G) + 1)/2` in
  the paper's Conjecture 6.2.
-/

namespace OMA.S_arxiv_2506_21383

/-- `S` has a nonempty zero-sum subsequence of length at most `k`. -/
def HasZeroSumOfLengthLE {G : Type*} [AddCommMonoid G] (k : ℕ) (S : Multiset G) : Prop :=
  ∃ T ≤ S, T ≠ 0 ∧ Multiset.card T ≤ k ∧ T.sum = 0

/-- `s_{≤k}(G) ≤ l`: every sequence over `G` of length `l` has a nonempty zero-sum subsequence of
length at most `k`. -/
def SmallLE (G : Type*) [AddCommMonoid G] (k l : ℕ) : Prop :=
  ∀ S : Multiset G, Multiset.card S = l → HasZeroSumOfLengthLE k S

/-- `D(G) = D`: every sequence of length `D` has a nonempty zero-sum subsequence, and some
sequence of length `D - 1` has none. -/
def DavenportEq (G : Type*) [AddCommMonoid G] (D : ℕ) : Prop :=
  1 ≤ D ∧ (∀ S : Multiset G, Multiset.card S = D → ∃ T ≤ S, T ≠ 0 ∧ T.sum = 0) ∧
    ∃ S : Multiset G, Multiset.card S = D - 1 ∧ ∀ T ≤ S, T ≠ 0 → T.sum ≠ 0

/-- The condition defining `k_G` (with `D = D(G)`): `s_{≤ D - d}(G) ≤ D + d` whenever
`D - d ≥ k`. -/
def KGood (G : Type*) [AddCommMonoid G] (D k : ℕ) : Prop :=
  ∀ d : ℕ, k + d ≤ D → SmallLE G (D - d) (D + d)

/-- Zhao's conjecture: for `G = C_{n_1} ⊕ ⋯ ⊕ C_{n_r}` (invariant factors, `r ≥ 2`) with
`D(G) = D*(G) = 1 + ∑ (n_i - 1)`, the least `k ∈ [exp(G), D(G) - 1]` satisfying the `k_G`
condition is `(D(G) + 1)/2` (rounded up when `D(G)` is even). -/
theorem main :
    ∀ (r : ℕ) (n : Fin r → ℕ), 2 ≤ r → (∀ i, 2 ≤ n i) → (∀ i j, i ≤ j → n i ∣ n j) →
      DavenportEq ((i : Fin r) → ZMod (n i)) (1 + ∑ i, (n i - 1)) →
        IsLeast {k : ℕ | AddMonoid.exponent ((i : Fin r) → ZMod (n i)) ≤ k ∧
            k ≤ (1 + ∑ i, (n i - 1)) - 1 ∧
            KGood ((i : Fin r) → ZMod (n i)) (1 + ∑ i, (n i - 1)) k}
          ((1 + ∑ i, (n i - 1) + 2) / 2) := by
  sorry

end OMA.S_arxiv_2506_21383
