import OMAReductions.R_RiemannHypothesis_li_criterion_rhs_R1

-- Reduction RiemannHypothesis.li_criterion_rhs.R1.H1.R1 of step RiemannHypothesis.li_criterion_rhs.R1.H1
-- Credit: @Oceanswave

/-!
# Right Half-Strip Functional-Equation Reduction of `RiemannHypothesis.li_criterion_rhs.R1.H1`

By conjugation symmetry (`riemannZeta_conj`) and the functional equation (`riemannZeta_one_sub`),
reflecting any zero `ρ` with `0 < ρ.re < 1 / 2` and `0 < ρ.im` to `s = 1 - starRingEnd ℂ ρ`
yields a zero in the open upper right half-strip `1 / 2 < s.re < 1`, `0 < s.im`. Thus
`∀ ρ ∈ nontrivialPosZeros, ρ.re = 1 / 2` reduces to zero-freeness of `riemannZeta` on the
upper right half-strip.
-/

namespace OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1

def H1 : Prop :=
  (∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → riemannZeta s ≠ 0) →
  (∀ ρ ∈ RiemannHypothesis.nontrivialPosZeros, ρ.re = 1 / 2)

def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → riemannZeta s ≠ 0

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_li_criterion_rhs_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1
