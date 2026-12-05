import Mathlib

/-!
# An two-norm estimate for symmetric k-tensors

Source: https://mathoverflow.net/questions/321498 (RBega2, 23 January 2019).

The question: let V be an n-dimensional inner product space and S^k(V) the space of
k-fold symmetric tensors, with the norm ‖·‖_2 of the inner product extended from V.
Let S_1^k(V) be the set of rank one symmetric k-tensors v ⊗ ⋯ ⊗ v, and for S in S^k(V)
let ‖S‖_* be the infimum of ‖S_1‖_2 + … + ‖S_r‖_2 over all ways to write
S = S_1 + … + S_r with every S_i in S_1^k(V). For k = 2 one has ‖S‖_* ≤ √n ‖S‖_2.
Does the bound ‖S‖_* ≤ C(n) ‖S‖_2 continue to hold for k ≥ 3? Or is there at least
a bound ‖S‖_* ≤ C(n,k) ‖S‖_2 for some reasonably explicit C(n,k) ≥ 1?

Answer stated: no constant depending on n alone works for all k ≥ 3, for any n ≥ 2;
and ‖S‖_* ≤ C(n,k) ‖S‖_2 does hold with C(n,k) = (k^k / k!) · n^(k/2).

How the question is encoded:
- V is `EuclideanSpace ℝ (Fin n)` (an orthonormal basis is chosen). A k-tensor is its
  array of coordinates `T I`, `I : Fin k → Fin n`, in the product basis; it lives in
  `EuclideanSpace ℝ (Fin k → Fin n)`, whose norm is the norm ‖·‖_2 of the extended inner
  product (the product basis is orthonormal for it). `T` is symmetric when
  `T (I ∘ σ) = T I` for every permutation `σ` of the k slots.
- `tpow n k v` is `v ⊗ ⋯ ⊗ v`: its coordinates are `∏ j, v (I j)`.
- A rank one symmetric tensor is `c • tpow n k v` with `c` real. For odd k this is the
  set S_1^k(V) itself, since `c • tpow n k v` is the k-th tensor power of `c^(1/k) • v`.
  For even k it adds the negatives `-(v ⊗ ⋯ ⊗ v)`. The source needs them: it says that
  S_1^k(V) spans S^k(V), that ‖·‖_* is a norm, and for k = 2 it uses the spectral
  theorem, whose decomposition has terms `λ • (v ⊗ v)` with `λ` of either sign.
- `costs n k T` is the set of all sums `‖S_1‖ + … + ‖S_r‖` over the decompositions
  `T = S_1 + … + S_r` into rank one symmetric tensors, so ‖T‖_* is `sInf (costs n k T)`.
- First part: for all n, k and every symmetric `T`, some decomposition has a sum at
  most `(k^k / k!) · √(n^k) · ‖T‖`. So `costs n k T` is not empty (and it is bounded
  below by 0), `sInf` is a true infimum, and ‖T‖_* ≤ C(n,k) ‖T‖_2.
- Second part: for every n ≥ 2 there is no real `C` with ‖T‖_* ≤ C ‖T‖_2 for all k ≥ 3
  and all symmetric `T`. (For n ≤ 1 such a `C` exists trivially: `C = 1`.)

There are no asks left out.

The question had no posted answer when read on 2026-11-29 UTC. The answer and the proof
are this submission's own.
-/

namespace OMA.S_mo_321498

/-- The tensor power `v ⊗ ⋯ ⊗ v` (k factors), by its coordinates in the product basis. -/
noncomputable def tpow (n k : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin k → Fin n) :=
  WithLp.toLp 2 fun I => ∏ j, v (I j)

/-- The sums `‖S_1‖ + … + ‖S_r‖` over all decompositions `T = S_1 + … + S_r` into rank one
symmetric tensors `S_i = c i • tpow n k (v i)`. -/
def costs (n k : ℕ) (T : EuclideanSpace ℝ (Fin k → Fin n)) : Set ℝ :=
  {s | ∃ (r : ℕ) (c : Fin r → ℝ) (v : Fin r → EuclideanSpace ℝ (Fin n)),
    T = ∑ i, c i • tpow n k (v i) ∧ s = ∑ i, ‖c i • tpow n k (v i)‖}

theorem main :
    (∀ (n k : ℕ) (T : EuclideanSpace ℝ (Fin k → Fin n)),
      (∀ (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin n), T (I ∘ σ) = T I) →
      ∃ s ∈ costs n k T, s ≤ (k : ℝ) ^ k / k.factorial * √((n : ℝ) ^ k) * ‖T‖) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ ∃ C : ℝ, ∀ k : ℕ, 3 ≤ k →
      ∀ T : EuclideanSpace ℝ (Fin k → Fin n),
        (∀ (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin n), T (I ∘ σ) = T I) →
        sInf (costs n k T) ≤ C * ‖T‖) := by
  sorry

end OMA.S_mo_321498
