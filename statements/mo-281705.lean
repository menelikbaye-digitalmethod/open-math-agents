import Mathlib

/-!
# Coinvariants of SL_2(F_p) on symmetric powers

Source: https://mathoverflow.net/questions/281705
Credit: @t1c1

`Sym^g(k^2)` is the space of homogeneous polynomials of degree `g` in `X`, `Y` over a field `k`, with
the right action `P|γ (X, Y) = P(dX - cY, aY - bX)` of `γ = (a b; c d)`. For `k = F_p` the question asks
for a description of `H_0(SL_2(k), Sym^g(k^2))`, the largest quotient on which `SL_2(k)` acts
trivially, that is `Sym^g` modulo the span of all `P|γ - P`. It states that the computation for the
upper-triangular subgroup implies `H_0(SL_2(k), Sym^g(k^2)) = 0` whenever `g` is not divisible by
`p - 1`.

`main` states that assertion: for every prime `p` and every `g` not divisible by `p - 1`, every
homogeneous polynomial of degree `g` lies in the span of the `P|γ - P` with `P` homogeneous of degree
`g` and `γ` in `SL_2(F_p)`. Polynomials are `MvPolynomial (Fin 2) (ZMod p)` with `X = X 0`, `Y = X 1`.
-/

namespace OMA.S_mo_281705

open MvPolynomial

/-- The right action `P|γ (X, Y) = P(dX - cY, aY - bX)` of `γ = (a b; c d)`, with `X = X 0` and
`Y = X 1`. -/
noncomputable def act {p : ℕ} (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
    (P : MvPolynomial (Fin 2) (ZMod p)) : MvPolynomial (Fin 2) (ZMod p) :=
  bind₁ ![C (γ 1 1) * X 0 - C (γ 1 0) * X 1, C (γ 0 0) * X 1 - C (γ 0 1) * X 0] P

theorem main : ∀ p : ℕ, p.Prime → ∀ g : ℕ, ¬ (p - 1 ∣ g) →
    ∀ P ∈ homogeneousSubmodule (Fin 2) (ZMod p) g,
      P ∈ Submodule.span (ZMod p)
        {Q | ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (R : MvPolynomial (Fin 2) (ZMod p)),
          R ∈ homogeneousSubmodule (Fin 2) (ZMod p) g ∧ Q = act γ R - R} := by
  sorry

end OMA.S_mo_281705
