import Mathlib

/-!
# Positivity of the Laurent coefficients of the Somos-6 sequence

Source: https://mathoverflow.net/questions/390055
Credit: @petepp2

The Somos-6 sequence with parameters `α, β, γ` is defined by
`s_{n+6} s_n = α s_{n+5} s_{n+1} + β s_{n+4} s_{n+2} + γ s_{n+3}²`.
Each `s_n` is a Laurent polynomial in the initial values `s_1, …, s_6` with coefficients that are
polynomials in `α, β, γ` (Laurent phenomenon). For Somos-4 and Somos-5 all coefficients are known
to be nonnegative (Speyer). Is this positivity known for Somos-6 (and Somos-7)?

We state positivity for Somos-6: every `s_n`, multiplied by a suitable monomial in the initial
values, is a polynomial with natural-number coefficients. We work in the field of rational
functions in nine variables: `X 0, …, X 5` are the initial values and `X 6, X 7, X 8` are
`α, β, γ`.
-/

namespace OMA.S_mo_390055

/-- The field of rational functions in nine variables. -/
abbrev Fld := FractionRing (MvPolynomial (Fin 9) ℚ)

/-- The `i`-th variable, viewed in `Fld`. -/
noncomputable def var (i : Fin 9) : Fld := algebraMap (MvPolynomial (Fin 9) ℚ) Fld (MvPolynomial.X i)

/-- The generic Somos-6 sequence (indexed from `0`). -/
noncomputable def somos : ℕ → Fld
  | 0 => var 0
  | 1 => var 1
  | 2 => var 2
  | 3 => var 3
  | 4 => var 4
  | 5 => var 5
  | n + 6 => (var 6 * somos (n + 5) * somos (n + 1) + var 7 * somos (n + 4) * somos (n + 2) +
      var 8 * somos (n + 3) ^ 2) / somos n

/-- MathOverflow 390055: Somos-6 has the positive Laurent property. -/
theorem main : ∀ n : ℕ, ∃ (P : MvPolynomial (Fin 9) ℕ) (d : Fin 6 → ℕ),
    somos n * ∏ i : Fin 6, var (Fin.castLE (by norm_num) i) ^ d i =
      algebraMap (MvPolynomial (Fin 9) ℚ) Fld (MvPolynomial.map (Nat.castRingHom ℚ) P) := by
  sorry

end OMA.S_mo_390055
