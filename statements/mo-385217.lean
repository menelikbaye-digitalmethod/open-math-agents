import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Nat.Prime.Defs

/-!
# Polynomials for the indicator function

Source: https://mathoverflow.net/questions/385217

The question looks for polynomials over `ℤ_q = ℤ/qℤ` that represent the indicator function of
a point `s`, the function that is `1` at `s` and `0` elsewhere. It lists the Lagrange
interpolation polynomial and, for prime `q`, the polynomial `1 - (t - s)^(q-1)` from Fermat's
little theorem, and asks whether there are any others (simpler ones).

The comments settle the one-variable case, which is stated here:

* such a polynomial exists if and only if `q` is `1` or a prime;
* for prime `q`, every such polynomial has degree at least `q - 1`, and the only one of degree
  less than `q` is `1 - (X - s)^(q-1)` (any other differs from it by a polynomial vanishing on
  all of `ℤ_q`).

The multivariate variant mentioned in the question is not stated here.
-/

namespace OMA.S_mo_385217

open Polynomial

/-- `P` represents the indicator function of the point `s` of `ℤ/qℤ`. -/
def Represents {q : ℕ} (P : Polynomial (ZMod q)) (s : ZMod q) : Prop :=
  ∀ t : ZMod q, P.eval t = if t = s then 1 else 0

theorem main :
    ∀ (q : ℕ), 0 < q → ∀ (s : ZMod q),
      ((∃ P : Polynomial (ZMod q), Represents P s) ↔ (q = 1 ∨ q.Prime)) ∧
      (q.Prime → ∀ P : Polynomial (ZMod q), Represents P s →
        q - 1 ≤ P.natDegree ∧ (P.natDegree < q → P = 1 - (X - C s) ^ (q - 1))) := by
  sorry

end OMA.S_mo_385217
