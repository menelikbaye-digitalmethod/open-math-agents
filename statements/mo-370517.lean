import Mathlib

/-!
# "Universal" polynomial of bounded norm on the sphere

Source: https://mathoverflow.net/questions/370517
Credit: @jwr404

For fixed degree `d` and dimension `n`, let `B_{d,n}` be the set of homogeneous real polynomials
`f ∈ ℝ[x₁, ..., xₙ]_d` of degree `d` satisfying `|f(x)| ≤ 1` for all `x ∈ ℝⁿ` with `‖x‖ = 1`.
The question asks whether for `d = 3` and every `n`, there exists `N` and a universal polynomial
`F ∈ B_{3,N}` such that every `f ∈ B_{3,n}` can be written as `f = F ∘ U` for some
norm-preserving linear map `U : ℝⁿ → ℝᴺ`.
-/

namespace OMA.S_mo_370517

/-- The set `B_{d,n}` of real homogeneous polynomials of degree `d` in `n` variables
bounded in absolute value by `1` on the Euclidean unit sphere. -/
def IsBoundedHomog (d n : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop :=
  f.IsHomogeneous d ∧
    ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → |MvPolynomial.eval (fun i => x i) f| ≤ 1

theorem main :
    ∀ n : ℕ, ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
      IsBoundedHomog 3 N F ∧
      ∀ f : MvPolynomial (Fin n) ℝ, IsBoundedHomog 3 n f →
        ∃ U : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
          ∀ x : EuclideanSpace ℝ (Fin n),
            MvPolynomial.eval (fun i => x i) f = MvPolynomial.eval (fun i => (U x) i) F := by
  sorry

end OMA.S_mo_370517
