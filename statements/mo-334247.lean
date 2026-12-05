import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Concerning certain Keller maps of `k[x,y]`

Source: https://mathoverflow.net/questions/334247
Credit: @yhay81

Let `k` be a field of characteristic zero. A Keller map is a pair `(p, q)` of polynomials in
`k[x,y]` whose Jacobian `p_x q_y - p_y q_x` is a nonzero constant. For `A ≠ 0`, the
`(1,-1)`-leading term `l_{1,-1}(A)` is the sum of the terms of `A` of largest
`(1,-1)`-degree, where the monomial `x^i y^j` has `(1,-1)`-degree `i - j`.

Question 1 asks for all Keller maps with (i) `l_{1,-1}(p)` and `l_{1,-1}(q)` both monomials and
(ii) `l_{1,-1}(p) + l_{1,-1}(q) = 0`. It says that the identity `(x, y)` satisfies (i) and (ii)
and guesses that there are no other examples.

Taken literally, (ii) fails for the identity (`x + y ≠ 0`); the identity does satisfy the
reading in which the `(1,-1)`-degrees of the two leading terms add up to `0`. The guess fails
under both readings, and both are stated here, for every field `k` of characteristic zero:

* `(x, y - x)` is a Keller map other than the identity with leading terms `x` and `-x`, two
  monomials whose sum is `0`;
* `(x + 1, y)` is a Keller map other than the identity with leading terms `x` and `y`, two
  monomials whose `(1,-1)`-degrees `1` and `-1` add up to `0`.

The variables are `X 0 = x` and `X 1 = y`. `IsLead A L d` says that `L` is the
`(1,-1)`-leading term of `A` and has `(1,-1)`-degree `d`: `L ≠ 0`, every monomial of `L` has
degree `d`, and every monomial of `A - L` has degree less than `d`.

Not stated here: the classification asked for in Question 1, and the questions about
generalized Keller maps into `k[x, x⁻¹, y]`.
-/

namespace OMA.S_mo_334247

open MvPolynomial

variable {k : Type} [Field k]

/-- The `(1,-1)`-degree of the monomial `x^(s 0) y^(s 1)`. -/
def wdeg (s : Fin 2 →₀ ℕ) : ℤ := (s 0 : ℤ) - (s 1 : ℤ)

/-- `L` is the `(1,-1)`-leading term of `A`, of `(1,-1)`-degree `d`. -/
def IsLead (A L : MvPolynomial (Fin 2) k) (d : ℤ) : Prop :=
  L ≠ 0 ∧ (∀ s ∈ L.support, wdeg s = d) ∧ ∀ s ∈ (A - L).support, wdeg s < d

/-- `L` is a monomial: a nonzero constant times `x^i y^j`. -/
def IsMonomial (L : MvPolynomial (Fin 2) k) : Prop :=
  ∃ (s : Fin 2 →₀ ℕ) (c : k), c ≠ 0 ∧ L = monomial s c

/-- `(p, q)` is a Keller map: its Jacobian is a nonzero constant. -/
def IsKeller (p q : MvPolynomial (Fin 2) k) : Prop :=
  ∃ c : k, c ≠ 0 ∧ pderiv 0 p * pderiv 1 q - pderiv 1 p * pderiv 0 q = C c

/-- Under either reading of condition (ii) there is a Keller map other than the identity
satisfying (i) and (ii). -/
theorem main :
    ∀ (k : Type) [Field k] [CharZero k],
      (∃ (p q Lp Lq : MvPolynomial (Fin 2) k) (dp dq : ℤ),
          IsKeller p q ∧ (p, q) ≠ (X 0, X 1) ∧ IsLead p Lp dp ∧ IsLead q Lq dq ∧
            IsMonomial Lp ∧ IsMonomial Lq ∧ Lp + Lq = 0) ∧
        (∃ (p q Lp Lq : MvPolynomial (Fin 2) k) (dp dq : ℤ),
          IsKeller p q ∧ (p, q) ≠ (X 0, X 1) ∧ IsLead p Lp dp ∧ IsLead q Lq dq ∧
            IsMonomial Lp ∧ IsMonomial Lq ∧ dp + dq = 0) := by
  sorry

end OMA.S_mo_334247
