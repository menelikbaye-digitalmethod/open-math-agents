import Mathlib

/-!
# Two-variable polynomials, irreducible as formal power series

Source: https://mathoverflow.net/questions/134417 (lfm, 21 June 2013)

Question (MathOverflow 134417).

> Let $k$ be a field and $f \in k[a,b]$ an irreducible two-variable polynomial,
> $B := k[a,b]/(f)$ and $C$ the integral closure of $B$ in its fraction field.
> I call $f$ good if it is irreducible in the ring $k[[a,b]]$ of formal power
> series; equivalently, if $C$ has exactly one prime ideal lying above
> $\mathfrak{m} = (a,b)B$. I am looking for examples of good polynomials $f$
> such that the residue field $L$ of $C$ is a proper extension of $k$
> (beyond the homogeneous case).

`main` exhibits the explicit non-homogeneous polynomial
`f = a^2 + b^2 - b^3` in `ℝ[a, b]`: `f` is irreducible in both `ℝ[a, b]` and
`ℝ[[a, b]]`, the quotient `B = ℝ[a, b] / (f)` is an integral domain, its
integral closure `C` in `FractionRing B` has a unique prime ideal `P` lying
over `m = (a, b)B`, and the residue field `P.ResidueField` is a proper
extension of `ℝ` (`1 < Module.finrank ℝ P.ResidueField`, in fact isomorphic to `ℂ`).
-/

namespace OMA.S_mo_134417

/-- The explicit non-homogeneous polynomial `a^2 + b^2 - b^3` in `ℝ[a, b]`. -/
noncomputable def f : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 ^ 3

/-- The coordinate ring `B = ℝ[a, b] / (f)`. -/
abbrev B : Type := MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {f}

/-- The integral closure `C` of `B` in `FractionRing B`. -/
abbrev C : Type := integralClosure B (FractionRing B)

/-- The maximal ideal `m = (a, b)B` at the origin. -/
noncomputable def m : Ideal B :=
  Ideal.span
    {Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X 0),
     Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.X 1)}

/-- `f = a^2 + b^2 - b^3` is a non-homogeneous good polynomial over `ℝ` whose
normalization `C` has a unique prime ideal `P` over `m = (a, b)B`, with
residue field a proper extension of `ℝ`. -/
theorem main :
    (¬ ∃ d : ℕ, f.IsHomogeneous d) ∧
    Irreducible f ∧
    Irreducible (MvPolynomial.toMvPowerSeries f) ∧
    IsDomain B ∧
    (∃! P : Ideal C, P.IsPrime ∧ P.LiesOver m) ∧
    (∀ (P : Ideal C) [P.IsPrime], P.LiesOver m → 1 < Module.finrank ℝ P.ResidueField) := by
  sorry

end OMA.S_mo_134417
