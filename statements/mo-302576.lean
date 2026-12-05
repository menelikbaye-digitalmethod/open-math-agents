import Mathlib

/-!
# Jacobian pairs whose degrees have gcd twice a prime

Source: https://mathoverflow.net/questions/302576
Credit: Sudharsan Rajendiran

Let `p, q ∈ ℂ[x, y]` be a Jacobian pair, i.e. `p_x q_y - p_y q_x ∈ ℂ^*`, with total degrees
`a = deg p`, `b = deg q`. Classical results show that `(p, q)` is an automorphic pair
(`ℂ[p, q] = ℂ[x, y]`) when `gcd(a, b) = 1` (Magnus), `gcd(a, b) ≤ 2` (Nakai–Baba), `gcd(a, b)` is prime
(Appelgate–Onishi–Nagata), and the asker notes that `gcd(a, b) ∈ {4, 6}` is known. The asker asks for
progress on the case they call (3)'': `gcd(a, b) = 2Q` with `Q ≥ 5` prime. We state the expected
affirmative answer (a special case of the two-dimensional Jacobian conjecture): every such Jacobian
pair is automorphic.

Conventions: `x, y` are the variables `X 0, X 1` of `MvPolynomial (Fin 2) ℂ`; degrees are total
degrees; automorphic means `p, q` generate `ℂ[x, y]` as a `ℂ`-algebra.
-/

namespace OMA.S_mo_302576

/-- The Jacobian determinant `p_x q_y - p_y q_x`. -/
noncomputable def jac (p q : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.pderiv 0 p * MvPolynomial.pderiv 1 q -
    MvPolynomial.pderiv 1 p * MvPolynomial.pderiv 0 q

theorem main :
    ∀ (p q : MvPolynomial (Fin 2) ℂ) (Q : ℕ),
      (∃ c : ℂ, c ≠ 0 ∧ jac p q = MvPolynomial.C c) →
      Q.Prime → 5 ≤ Q → Nat.gcd p.totalDegree q.totalDegree = 2 * Q →
      Algebra.adjoin ℂ ({p, q} : Set (MvPolynomial (Fin 2) ℂ)) = ⊤ := by
  sorry

end OMA.S_mo_302576
