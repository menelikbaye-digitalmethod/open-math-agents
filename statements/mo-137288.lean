import Mathlib

/-!
# Lazard's Γ_n(f) as cocycle

Source: https://mathoverflow.net/questions/137288

Question (MathOverflow 137288). In Michel Lazard's Commutative Formal Groups (eq. 5.10), for a
formal group law bud `f(x, y) = x + y + (higher order terms)` whose associativity defect
`D(x, y, z) = f(f(x, y), z) - f(x, f(y, z))` has no terms of degree `< n`, let `Γ_n(f)` be the
degree-`n` homogeneous component of `D`. Prove that `Γ_n(f)` is a 3-cocycle (even without assuming
`f` is symmetric):
`δ(Γ_n(f))(x, y, z, w) = Γ_n(y, z, w) - Γ_n(x + y, z, w) + Γ_n(x, y + z, w) - Γ_n(x, y, z + w) + Γ_n(x, y, z) = 0`.
-/

namespace OMA.S_mo_137288

open MvPolynomial

/-- Substitute polynomials `u, v` for the two indeterminates `X 0, X 1` of `f`. -/
noncomputable def subst2 {R : Type} [CommRing R] {σ : Type}
    (f : MvPolynomial (Fin 2) R) (u v : MvPolynomial σ R) : MvPolynomial σ R :=
  aeval ![u, v] f

/-- The associativity defect `D(x, y, z) = f(f(x, y), z) - f(x, f(y, z))` in `R[x, y, z]`. -/
noncomputable def assocDefect {R : Type} [CommRing R]
    (f : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 3) R :=
  subst2 f (subst2 f (X 0) (X 1)) (X 2) - subst2 f (X 0) (subst2 f (X 1) (X 2))

/-- Lazard's operator `Γ_n(f)`: the degree-`n` homogeneous component of `f(f(x, y), z) - f(x, f(y, z))`. -/
noncomputable def lazardGamma {R : Type} [CommRing R] (n : ℕ)
    (f : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 3) R :=
  homogeneousComponent n (assocDefect f)

/-- The coboundary operator on 3-variable polynomials:
`δ(g)(x, y, z, w) = g(y, z, w) - g(x + y, z, w) + g(x, y + z, w) - g(x, y, z + w) + g(x, y, z)`. -/
noncomputable def coboundary {R : Type} [CommRing R]
    (g : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 4) R :=
  aeval ![X 1, X 2, X 3] g
    - aeval ![X 0 + X 1, X 2, X 3] g
    + aeval ![X 0, X 1 + X 2, X 3] g
    - aeval ![X 0, X 1, X 2 + X 3] g
    + aeval ![X 0, X 1, X 2] g

/-- Lazard's cocycle theorem: if `f(x, y) = x + y + (terms of degree ≥ 2)` is associative up to
degree `n - 1` (i.e. `assocDefect f` has no terms of degree `< n`), then `Γ_n(f)` satisfies
`δ(Γ_n(f)) = 0` without assuming symmetry of `f`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ) (f : MvPolynomial (Fin 2) R),
      homogeneousComponent 0 f = 0 →
      homogeneousComponent 1 f = X 0 + X 1 →
      (∀ k : ℕ, k < n → homogeneousComponent k (assocDefect f) = 0) →
      coboundary (lazardGamma n f) = 0 := by
  sorry

end OMA.S_mo_137288
