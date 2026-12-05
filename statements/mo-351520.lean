import Mathlib

/-!
# Real rank of matrix algebras over a C*-algebra (MathOverflow 351520)

Source: https://mathoverflow.net/questions/351520
Credit: Sudharsan Rajendiran

Brown and Pedersen defined the real rank `rr(A)` of a unital C*-algebra `A` as the smallest
`n ∈ ℕ` such that every `(n+1)`-tuple `(x_0, ..., x_n)` of selfadjoint elements can be
approximated within any `ε > 0` (in each coordinate) by a selfadjoint tuple `(y_0, ..., y_n)`
with `∑ y_k^* y_k` invertible, and `rr(A) = ∞` if there is no such `n`; for nonunital `A` one
sets `rr(A) = rr(Ã)` with `Ã` the minimal unitization. The asker asks whether
`rr(M_n(A)) ≤ rr(A)` and says that this ought to be true; the statement below asserts it.

Formalization: `M_n(A)` is Mathlib's `CStarMatrix (Fin n) (Fin n) A` with its C*-algebra
structure; Mathlib requires the (unique) C*-order on `A` as the `PartialOrder` and
`StarOrderedRing` instances. `realRank` takes values in `ℕ∞` (the infimum of the empty set is
`⊤ = ∞`). The statement is the conjunction of the unital case (with `rr` defined directly)
and the nonunital case (with `rr` defined through `Unitization ℂ`), for every `n ≥ 1`.
-/

namespace OMA.S_mo_351520

/-- The real-rank approximation property of order `n` for a unital C*-algebra. -/
def HasRR (A : Type*) [CStarAlgebra A] (n : ℕ) : Prop :=
  ∀ x : Fin (n + 1) → A, (∀ k, IsSelfAdjoint (x k)) → ∀ ε : ℝ, 0 < ε →
    ∃ y : Fin (n + 1) → A, (∀ k, IsSelfAdjoint (y k)) ∧ (∀ k, ‖x k - y k‖ < ε) ∧
      IsUnit (∑ k, star (y k) * y k)

/-- The real rank of a unital C*-algebra, in `ℕ∞` (equal to `⊤` if no `n` works). -/
noncomputable def realRank (A : Type*) [CStarAlgebra A] : ℕ∞ :=
  sInf ((fun n : ℕ => (n : ℕ∞)) '' {n | HasRR A n})

/-- The real rank of a (possibly nonunital) C*-algebra, through its minimal unitization. -/
noncomputable def realRankNU (B : Type*) [NonUnitalCStarAlgebra B] : ℕ∞ :=
  realRank (Unitization ℂ B)

theorem main :
    (∀ (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (n : ℕ), 1 ≤ n →
      realRank (CStarMatrix (Fin n) (Fin n) A) ≤ realRank A) ∧
    (∀ (B : Type) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (n : ℕ),
      1 ≤ n → realRankNU (CStarMatrix (Fin n) (Fin n) B) ≤ realRankNU B) := by
  sorry

end OMA.S_mo_351520
