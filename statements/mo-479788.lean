import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Are idempotents in a nonnegatively graded algebra conjugate to homogeneous idempotents?

Source: https://mathoverflow.net/questions/479788 (Darius Dramburg, 29 September 2024).

Let `k` be a field (allowing `k` to be algebraically closed of characteristic zero, as explicitly
permitted by the question), and let `R = bigoplus_{i ≥ 0} R_i` be a unital associative
non-negatively graded `k`-algebra that is locally finite (`dim_k R_i < ∞` for all `i`) and
generated in degrees `0` and `1`. Given an idempotent `e ∈ R` (`e^2 = e`), its degree-`0`
component `e_0 ∈ R_0` is also an idempotent. The main question asks whether there exists an
automorphism `φ ∈ Aut_k(R)` sending `e` to `e_0`.

Excluded from this formalization: the conditional and open-ended follow-up sentences (`If yes, can
we find an automorphism that takes a complete set of primitive orthogonal idempotents to its degree
0 parts? If no, what additional assumptions are necessary?`), since the main question has a
definite yes/no answer and asking what additional assumptions are necessary is open-ended.
-/

namespace OMA.S_mo_479788

/-- Every idempotent `e` in a locally finite non-negatively graded `k`-algebra `R` (over an
algebraically closed field `k` of characteristic zero) generated in degrees `0` and `1` can be sent
to its degree-`0` component `e_0` by a `k`-algebra automorphism `φ : R ≃ₐ[k] R`. -/
theorem main :
    ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
      (R : Type) [Ring R] [Algebra k R]
      (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜],
      (∀ i : ℕ, FiniteDimensional k (𝒜 i)) →
      Algebra.adjoin k ((𝒜 0 : Set R) ∪ (𝒜 1 : Set R)) = ⊤ →
      ∀ e : R, e * e = e →
        ∃ φ : R ≃ₐ[k] R, φ e = (DirectSum.decompose 𝒜 e 0 : R) := by
  sorry

end OMA.S_mo_479788
