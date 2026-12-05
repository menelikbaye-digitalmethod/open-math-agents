import Mathlib

/-!
# MathOverflow 407892: Schmidt ellipsoids to different orthonormal bases

Source: https://mathoverflow.net/questions/407892
Credit: @YevhenDiachenko0

Let `H` be a separable infinite-dimensional (real) Hilbert space. For an orthonormal basis
`(e_n)` indexed by `ℕ`, a sequence `α_n > 0` with `∑ α_n² < ∞` and `r > 0`, the Schmidt
ellipsoid is `E_{α,e,r} = {x | ∑ ⟨x, e_n⟩² / α_n² ≤ r}`. The question asks: given two
orthonormal bases `e`, `b` and an ellipsoid `E_{α,e,r}`, do there always exist `β_n > 0` with
`∑ β_n² < ∞` and `R > 0` such that `E_{α,e,r} ⊆ E_{β,b,R}`?

Conventions: the Hilbert space is real (the question squares `⟨x, e_n⟩` without a modulus);
an orthonormal basis is a Mathlib `HilbertBasis ℕ ℝ H` (its existence forces `H` to be separable
and infinite-dimensional); membership in an ellipsoid requires the series to converge
(`Summable`) and its sum to be at most `r`.
-/

namespace OMA.S_mo_407892

/-- The Schmidt ellipsoid `E_{α,e,r}`: all `x` whose coordinates in the orthonormal basis `e`
satisfy `∑ ⟨x, e_n⟩² / α_n² ≤ r` (the series is required to converge). -/
def ellipsoid {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) (α : ℕ → ℝ) (r : ℝ) : Set H :=
  {x | Summable (fun n => (inner ℝ x (e n)) ^ 2 / (α n) ^ 2) ∧
       ∑' n, (inner ℝ x (e n)) ^ 2 / (α n) ^ 2 ≤ r}

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e b : HilbertBasis ℕ ℝ H) (α : ℕ → ℝ), (∀ n, 0 < α n) → Summable (fun n => α n ^ 2) →
    ∀ r : ℝ, 0 < r → ∃ β : ℕ → ℝ, (∀ n, 0 < β n) ∧ Summable (fun n => β n ^ 2) ∧
      ∃ R : ℝ, 0 < R ∧ ellipsoid e α r ⊆ ellipsoid b β R := by
  sorry

end OMA.S_mo_407892
