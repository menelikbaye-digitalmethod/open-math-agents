import Mathlib

/-!
# First column of the binomially weighted antidiagonal array

Source: https://oeis.org/A392058. Related entry: https://oeis.org/A233335.

Both indices of the array start at zero. The first row is constant one.
In the sum j ranges from zero through k, and the binomial factor is the
choice of j from k+1. The first column is compared with A233335 shifted
by one index. The constant term of that sequence's exponential generating
function is one. Its defining equation substitutes the formal integral
of the reciprocal from zero into the series and obtains exp(x).

G is the exponential generating function obtained by prepending one to
the first column. The first assertion realizes the independent A233335
definition. The second recovers every positive-index term from any series
satisfying that definition by multiplying its coefficient by the factorial.
-/

namespace OMA.S_oeis_a392058

open PowerSeries

def entry : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,k => entry n (k+1) +
      ∑ j : Fin (k+1), (k+1).choose j.val * entry n j.val * entry (k-j.val) 0
termination_by n k => (n+k,n)
decreasing_by
  all_goals first
    | apply Prod.Lex.left; omega
    | rw [show n+(k+1)=n.succ+k by omega]; apply Prod.Lex.right; omega

noncomputable def G : PowerSeries ℚ := mk fun
  | 0 => 1
  | n+1 => (entry n 0 : ℚ)/((n+1).factorial : ℚ)

noncomputable def primitive (S : PowerSeries ℚ) : PowerSeries ℚ := mk fun
  | 0 => 0
  | n+1 => coeff n S⁻¹ / ((n+1 : ℕ) : ℚ)

def realizes (S : PowerSeries ℚ) : Prop :=
  constantCoeff S = 1 ∧ subst (primitive S) S = exp ℚ

theorem main : realizes G ∧ ∀ S : PowerSeries ℚ, realizes S → ∀ n : ℕ,
    (((n+1).factorial : ℕ) : ℚ)*coeff (n+1) S = (entry n 0 : ℚ) := by
  sorry

end OMA.S_oeis_a392058
