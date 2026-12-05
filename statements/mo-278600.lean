import Mathlib

/-!
# How can I find the differential in the Serre spectral sequence for this sphere fibration?
[Source](https://mathoverflow.net/questions/278600)
-/

namespace OMA.S_mo_278600

/-- The integral cohomology ring `H*(ℂPⁿ; ℤ) ≅ ℤ[x] / (x^(n+1))`, where `x` has cohomological
degree `2` and represents `c₁(𝒪(1))`. -/
abbrev CohomologyCP (n : ℕ) : Type :=
  Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}

/-- The hyperplane class `x = c₁(𝒪(1)) ∈ H²(ℂPⁿ; ℤ)`. -/
noncomputable def hyperplaneClass (n : ℕ) : CohomologyCP n :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}) Polynomial.X

/-- The total Chern polynomial of the line bundle `𝒪(k)` over `ℂPⁿ`, `c(𝒪(k)) = 1 + k·x`. -/
noncomputable def lineBundleChernPoly (k : ℤ) : Polynomial ℤ :=
  1 + Polynomial.C k * Polynomial.X

/-- The total Chern polynomial of `E = 𝒪(k) ⊕ 𝒪(l)` by the Whitney sum formula:
`c(𝒪(k) ⊕ 𝒪(l)) = c(𝒪(k)) · c(𝒪(l))`. -/
noncomputable def totalChernPoly (k l : ℤ) : Polynomial ℤ :=
  lineBundleChernPoly k * lineBundleChernPoly l

/-- The Euler class `e(E) = c₂(E) ∈ H⁴(ℂPⁿ; ℤ)` of the complex rank-2 bundle `E = 𝒪(k) ⊕ 𝒪(l)`,
given by the degree-2 coefficient (cohomological degree 4) of the total Chern polynomial. -/
noncomputable def eulerClass (n : ℕ) (k l : ℤ) : CohomologyCP n :=
  ((totalChernPoly k l).coeff 2) • (hyperplaneClass n) ^ 2

/-- The `E₄`-page of the Serre spectral sequence for an oriented `S³`-bundle over `ℂPⁿ`,
`E₄^{*,*} ≅ H*(ℂPⁿ; ℤ) ⊗_ℤ H*(S³; ℤ) ≅ H*(ℂPⁿ; ℤ)[u]/(u²)` with `deg(u) = (0, 3)`.
The `inl` summand is `E₄^{*,0}` (even total degree) and the `inr` summand is `E₄^{*,3}`
(odd total degree). -/
abbrev E4Page (n : ℕ) : Type :=
  TrivSqZeroExt (CohomologyCP n) (CohomologyCP n)

/-- The grading sign involution `x ↦ (-1)^|x| · x` on `E₄^{*,*}`: `+1` on `E₄^{*,0}` and `-1` on
`E₄^{*,3}`. -/
noncomputable def signGrad {n : ℕ} (x : E4Page n) : E4Page n :=
  TrivSqZeroExt.inl (TrivSqZeroExt.fst x) - TrivSqZeroExt.inr (TrivSqZeroExt.snd x)

/-- A Serre differential `d₄` on the `E₄`-page of `S(𝒪(k) ⊕ 𝒪(l)) → ℂPⁿ`: an additive graded
derivation vanishing on the base `E₄^{*,0}` whose transgression on the fiber generator
`u ∈ E₄^{0,3}` is the Euler class `e(𝒪(k) ⊕ 𝒪(l))`. -/
structure SerreDifferential (n : ℕ) (k l : ℤ) where
  toAddMonoidHom : E4Page n →+ E4Page n
  leibniz : ∀ x y : E4Page n,
    toAddMonoidHom (x * y) = toAddMonoidHom x * y + signGrad x * toAddMonoidHom y
  map_base : ∀ a : CohomologyCP n, toAddMonoidHom (TrivSqZeroExt.inl a) = 0
  transgression : toAddMonoidHom (TrivSqZeroExt.inr 1) = TrivSqZeroExt.inl (eulerClass n k l)

theorem main :
    ∀ (n : ℕ) (k l : ℤ),
      Nonempty (SerreDifferential n k l) ∧
      ∀ (d : SerreDifferential n k l),
        (∀ x : E4Page n, d.toAddMonoidHom (d.toAddMonoidHom x) = 0) ∧
        (∀ j : ℕ,
          d.toAddMonoidHom (TrivSqZeroExt.inr (hyperplaneClass n ^ j)) =
            TrivSqZeroExt.inl ((k * l) • hyperplaneClass n ^ (j + 2))) ∧
        (∀ j : ℕ, n < j + 2 →
          d.toAddMonoidHom (TrivSqZeroExt.inr (hyperplaneClass n ^ j)) = 0) ∧
        (∀ j : ℕ, j + 2 ≤ n → ∀ c : ℤ,
          d.toAddMonoidHom (TrivSqZeroExt.inr (c • hyperplaneClass n ^ j)) = 0 ↔
            c * (k * l) = 0) := by
  sorry

end OMA.S_mo_278600
