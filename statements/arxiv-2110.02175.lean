import Mathlib

/-!
# An extension of the Erdős-Ko-Rado theorem to set-wise 2-intersecting families of perfect matchings

Source: https://arxiv.org/abs/2110.02175
Credit: @faddat

Two perfect matchings `P` and `Q` of the complete graph on `2k` vertices are set-wise
`t`-intersecting if there exist edges `P_1, ..., P_t` in `P` and `Q_1, ..., Q_t` in `Q` such
that the union of the edges `P_1, ..., P_t` has the same set of vertices as the union of
`Q_1, ..., Q_t`.

Conjecture 1.1 of the paper: the size of the largest set of set-wise `t`-intersecting perfect
matchings in the complete graph `K_{2k}` with `k ≥ 2t` is `(2t - 1)!! (2k - 2t - 1)!!`, and a
set with maximum size is an orbit of the Young subgroup `Sym(2t) × Sym(2k - 2t)`.

Formalisation choices.

* A perfect matching of `K_{2k}` on the vertex set `Fin (2k)` is encoded by the permutation
  that swaps the two ends of every edge. This is a bijection between perfect matchings and
  fixed-point-free involutions of `Fin (2k)`.
* For such an involution `σ`, the vertex set of a union of `t` (distinct) edges is exactly a
  `σ`-invariant set of `2t` vertices: a union of `t` edges is invariant and has `2t` points,
  and an invariant set of `2t` points is a union of `t` orbits, each of which is an edge.
  Hence `P` and `Q` are set-wise `t`-intersecting if and only if some set of `2t` vertices is
  invariant under both involutions.
* A set of set-wise `t`-intersecting perfect matchings is a `Finset` of fixed-point-free
  involutions any two of which are set-wise `t`-intersecting (a matching is set-wise
  `t`-intersecting with itself as `t ≤ k`, so it does not matter whether the two are required
  to be distinct).
* The conjecture is stated as `IsGreatest`: the number `(2t-1)!! (2k-2t-1)!!` is the size of
  some such family and an upper bound for the size of every such family. The remark that an
  orbit of the Young subgroup attains the maximum is covered by the attainment part (that
  orbit, the matchings in which the first `2t` vertices are covered by `t` edges, is a family
  of exactly this size).
* The conjecture is stated in the paper for `k ≥ 2t`; we take `t ≥ 1` (for `t = 0` the
  expression `(2t - 1)!!` is not meaningful). Under `1 ≤ t` and `2t ≤ k` the natural
  subtractions `2t - 1` and `2k - 2t - 1` do not truncate.

Sanity check (done outside Lean): the largest family was computed by exhaustive clique search
for `(t, k) = (1, 2), (1, 3), (1, 4), (2, 4), (2, 5)` and equals `1, 3, 15, 9, 45`, which is
the conjectured value in each case.
-/

namespace OMA.S_arxiv_2110_02175

/-- A perfect matching of the complete graph on `Fin (2 * k)`, encoded as a fixed-point-free
involution. -/
def IsPerfectMatching {k : ℕ} (σ : Equiv.Perm (Fin (2 * k))) : Prop :=
  σ * σ = 1 ∧ ∀ x, σ x ≠ x

/-- Two matchings are set-wise `t`-intersecting: some set of `2 * t` vertices is a union of
edges of both. -/
def SetwiseIntersecting {k : ℕ} (t : ℕ) (σ τ : Equiv.Perm (Fin (2 * k))) : Prop :=
  ∃ S : Finset (Fin (2 * k)), S.card = 2 * t ∧ (∀ x ∈ S, σ x ∈ S) ∧ (∀ x ∈ S, τ x ∈ S)

/-- Conjecture 1.1: for `k ≥ 2t` the largest set-wise `t`-intersecting family of perfect
matchings of `K_{2k}` has size `(2t-1)!! (2k-2t-1)!!`. -/
theorem main :
    ∀ t k : ℕ, 1 ≤ t → 2 * t ≤ k →
      IsGreatest
        {m : ℕ | ∃ F : Finset (Equiv.Perm (Fin (2 * k))),
          (∀ σ ∈ F, IsPerfectMatching σ) ∧
          (∀ σ ∈ F, ∀ τ ∈ F, SetwiseIntersecting t σ τ) ∧ F.card = m}
        (Nat.doubleFactorial (2 * t - 1) * Nat.doubleFactorial (2 * k - 2 * t - 1)) := by
  sorry

end OMA.S_arxiv_2110_02175
