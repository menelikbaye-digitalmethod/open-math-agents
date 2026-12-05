import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp

/-!
Loeffler, Remark 4.3, the local determinant identity
following the Rankin--Selberg interpolation theorem.
https://arxiv.org/abs/2003.13738

In the crystalline case, write M for Frobenius on the periods of g.
The weight-ℓ conjugate form has Frobenius p^(ℓ-1) times the inverse
transpose of M.
With c = p^t / α, the argument p^(-(ℓ+t)) α therefore gives the
scalar p⁻¹ / c on the dual Frobenius, which is also the operator φ
on the crystalline periods of V⁺.
-/

namespace OMA.S_arxiv_2003_13738

open Matrix

noncomputable def eulerValue {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (s : K) : K :=
  (1 - s • M).det

theorem main : ∀ {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (p c : K), p ≠ 0 → c ≠ 0 → M.det ≠ 0 →
    eulerValue (M⁻¹)ᵀ (p⁻¹ / c) ≠ 0 →
    eulerValue M c / eulerValue (M⁻¹)ᵀ (p⁻¹ / c) =
      let φ := (p⁻¹ / c) • (M⁻¹)ᵀ
      ((1 - φ)⁻¹ * (1 - p⁻¹ • φ⁻¹)).det := by
  sorry

end OMA.S_arxiv_2003_13738
