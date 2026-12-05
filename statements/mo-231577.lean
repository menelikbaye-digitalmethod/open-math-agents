import Mathlib

/-!
# Approximation of rational functions

Source: https://mathoverflow.net/questions/231577 (Alex Wenxin Xu, 19 February 2016)
Credit: @sobrien032

Question (MathOverflow 231577, Alex Wenxin Xu, 2016). Suppose `\hat{p}/\hat{q}` and `p/q` are two
rational functions where `p, q, \hat{p}, \hat{q}` are of degree `n`, satisfying
`|p(z)/q(z) - \hat{p}(z)/\hat{q}(z)| < \epsilon` for any `z` on the unit circle. Moreover, assume
that `p` has all its roots inside the unit circle and `q` has all its roots outside the unit
circle, and that `C \ge |q(z)| \ge c > 0` and `C \ge |\hat{q}(z)| \ge c > 0` for any `z` on the
unit circle. In response to a comment by Robert Israel pointing out the scaling invariance
`(\hat{p}, \hat{q}) \mapsto (2p, 2q)`, the asker clarified in a comment to assume that `p` and
`\hat{p}` have leading coefficient `1`. Can we prove that for any `z` on the unit circle,
`|q(z) - \hat{q}(z)| < \epsilon' = \epsilon^{c_1} c^{c_2} C^{c_3} n^{c_4}` for a positive
constant `c_1` and constants `c_2, c_3, c_4`?

`main` states the affirmative answer.

Conventions and readings:
* `p, q, pHat, qHat : Polynomial ℂ` are complex polynomials. Exact degree `n` is expressed as
  `natDegree = n` together with `0 < n`, which excludes the degenerate constant case `n = 0` (where
  the power `n^{c_4}` would be degenerate for `c_4 \le 0` and `natDegree = 0` includes the zero
  polynomial) and ensures all four polynomials are nonzero of degree `n`.
* Monicity (`p.Monic` and `pHat.Monic`) incorporates the asker's comment fixing the scaling
  ambiguity.
* Roots inside and outside the unit circle are stated strictly (`‖z‖ < 1` for roots of `p` and
  `1 < ‖z‖` for roots of `q`) using `Polynomial.IsRoot`, matching the exact text, which puts root
  location hypotheses on `p` and `q` and unit-circle norm bounds on both `q` and `qHat`.
* The constants `c₁, c₂, c₃, c₄` are universal real exponents with `0 < c₁`, quantified outside
  `n, ε, c, C, p, q, pHat, qHat`, matching the explicit dependence on `n^{c_4}`. All bases
  `ε, c, C, (n : ℝ)` are strictly positive, and `0 < c` ensures `q.eval z ≠ 0` and
  `qHat.eval z ≠ 0` everywhere on the unit circle `‖z‖ = 1`.
* Omitted parenthetical remarks: the open-ended parenthetical asking what other conditions on `p, q`
  could make the statement true cannot be stated as a single mathematical claim; the parenthetical
  postscript noting that `\Re(q(z)/\hat{q}(z)) > 0` on the unit circle would suffice for the
  asker's application does not specify how small `ε` must be (by compactness it holds for fixed
  `n, c, C` and sufficiently small `ε`, whereas it fails if `ε` is only bounded uniformly or
  polynomially in `n`), so it is omitted as an underspecified remark.
-/

namespace OMA.S_mo_231577

/-- Affirmative answer to MathOverflow 231577 (including the asker's monicity clarification on
`p` and `pHat`): there exist universal real exponents `c₁ > 0` and `c₂, c₃, c₄` such that for
every degree `n ≥ 1`, positive bounds `ε, c, C` with `c ≤ C`, and degree-`n` complex polynomials
`p, q, pHat, qHat` with `p, pHat` monic, all roots of `p` strictly inside the unit circle, all
roots of `q` strictly outside the unit circle, `c ≤ ‖q(z)‖, ‖qHat(z)‖ ≤ C`, and
`‖p(z)/q(z) - pHat(z)/qHat(z)‖ < ε` on `‖z‖ = 1`, we have
`‖q(z) - qHat(z)‖ < ε ^ c₁ * c ^ c₂ * C ^ c₃ * n ^ c₄` for all `z` on the unit circle. -/
theorem main :
    ∃ c₁ c₂ c₃ c₄ : ℝ, 0 < c₁ ∧
      ∀ (n : ℕ) (ε c C : ℝ), 0 < n → 0 < ε → 0 < c → c ≤ C →
        ∀ (p q pHat qHat : Polynomial ℂ),
          p.natDegree = n → q.natDegree = n → pHat.natDegree = n → qHat.natDegree = n →
          p.Monic → pHat.Monic →
          (∀ z : ℂ, p.IsRoot z → ‖z‖ < 1) →
          (∀ z : ℂ, q.IsRoot z → 1 < ‖z‖) →
          (∀ z : ℂ, ‖z‖ = 1 → c ≤ ‖q.eval z‖ ∧ ‖q.eval z‖ ≤ C) →
          (∀ z : ℂ, ‖z‖ = 1 → c ≤ ‖qHat.eval z‖ ∧ ‖qHat.eval z‖ ≤ C) →
          (∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z / q.eval z - pHat.eval z / qHat.eval z‖ < ε) →
          ∀ z : ℂ, ‖z‖ = 1 →
            ‖q.eval z - qHat.eval z‖ < ε ^ c₁ * c ^ c₂ * C ^ c₃ * (n : ℝ) ^ c₄ := by
  sorry

end OMA.S_mo_231577
