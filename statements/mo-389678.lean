import Mathlib

/-!
# Representation of a power of a quadratic form

Source: https://mathoverflow.net/questions/389678
Credit: @Andyi955

Let `A = A^T` be a non-singular real symmetric `n × n` matrix and let `d : ℕ`. For any multi-index
`γ : Fin n → ℕ` of total degree `|γ| = ∑ i, γ i = 2 d`, define
`b_γ = ∂^γ (y^T A⁻¹ y)^d`, the iterated partial derivative of `(y^T A⁻¹ y)^d` with respect to `y^γ`.
Indexing rows and columns by the multi-indices `α, β` of degree `d` in `n` variables, form the
Hankel-type matrix `B = (b_{α + β})`.

The question asks whether `B` is invertible and the degree-`2 d` homogeneous form
`∑_{α, β} (B⁻¹)_{α, β} x^{α + β}` is proportional (by a nonzero constant) to `(x^T A x)^d`.

## Encoding

* `multiIndexFinset n d` is the finite set of functions `α : Fin n → ℕ` with `∑ i, α i = d`, and
  `MultiIndex n d` is its subtype. Indexing `B` directly by `MultiIndex n d` is manifestly
  independent of any choice of ordering of the multi-indices of degree `d`.
* `quadForm M` encodes the quadratic form `x ↦ x^T M x` as an element of `MvPolynomial (Fin n) ℝ`.
* `multiPDeriv γ P` applies `(MvPolynomial.pderiv i)^[γ i]` for each `i : Fin n` to `P`. Since
  `(quadForm A⁻¹)^d` is homogeneous of degree `2 d`, its `γ`-th partial derivative for `|γ| = 2 d`
  is a constant polynomial, whose scalar value `b_γ` is extracted via `MvPolynomial.constantCoeff`.
* Non-singularity of `A` and invertibility of `B = hankelMatrix A d` are expressed as
  `IsUnit A.det` and `IsUnit (hankelMatrix A d).det`, ensuring `A⁻¹` and `B⁻¹` are genuine
  two-sided matrix inverses.
* Proportionality of the two degree-`2 d` forms is encoded directly as a polynomial identity in
  `MvPolynomial (Fin n) ℝ` with a nonzero scalar `c : ℝ`.
-/

namespace OMA.S_mo_389678

/-- The finite set of multi-indices `α : Fin n → ℕ` of total degree `d`. -/
def multiIndexFinset (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range (d + 1))).filter (fun α => ∑ i, α i = d)

/-- Multi-indices `α : Fin n → ℕ` of total degree `d`. -/
abbrev MultiIndex (n d : ℕ) : Type :=
  {α : Fin n → ℕ // α ∈ multiIndexFinset n d}

/-- The quadratic form `x ↦ x^T M x` as a multivariate polynomial in `n` variables. -/
noncomputable def quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X i * MvPolynomial.X j

/-- The iterated partial derivative `∂^γ P / ∂y^γ` of a multivariate polynomial `P`. -/
noncomputable def multiPDeriv {n : ℕ} (γ : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  (List.finRange n).foldl (fun Q i => (MvPolynomial.pderiv i)^[γ i] Q) P

/-- The entry `b_γ = ∂^γ (y^T A⁻¹ y)^d`, extracted as the constant term of the derivative. -/
noncomputable def hankelCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℕ)
    (γ : Fin n → ℕ) : ℝ :=
  MvPolynomial.constantCoeff (multiPDeriv γ ((quadForm A⁻¹) ^ d))

/-- The Hankel-type matrix `B = (b_{α + β})` indexed by multi-indices of degree `d`. -/
noncomputable def hankelMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) :
    Matrix (MultiIndex n d) (MultiIndex n d) ℝ :=
  fun α β => hankelCoeff A d (fun i => α.1 i + β.1 i)

/-- **MathOverflow #389678**: For any non-singular real symmetric `n × n` matrix `A` and any
`d : ℕ`, the Hankel-type matrix `B = (b_{α + β})` with `b_γ = ∂^γ (y^T A⁻¹ y)^d` is invertible,
and the degree-`2 d` form `∑_{α, β} (B⁻¹)_{α, β} x^{α + β}` is a nonzero scalar multiple of
`(x^T A x)^d`. -/
theorem main :
    ∀ (n d : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      A.IsSymm →
      IsUnit A.det →
      IsUnit (hankelMatrix A d).det ∧
        ∃ c : ℝ, c ≠ 0 ∧
          ∑ α : MultiIndex n d, ∑ β : MultiIndex n d,
            MvPolynomial.C ((hankelMatrix A d)⁻¹ α β) *
              (∏ i : Fin n, MvPolynomial.X i ^ (α.1 i + β.1 i)) =
            MvPolynomial.C c * (quadForm A) ^ d := by
  sorry

end OMA.S_mo_389678
