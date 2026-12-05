import Mathlib

/-!
# OEIS A337015: transitive subgroups of S_n, counting conjugates as distinct

Source: https://oeis.org/A337015
Credit: Sudharsan Rajendiran

A337015(n) is the number of distinct transitive subgroups of `S_n`, counting conjugates as
distinct, and A005432(n) is the number of all subgroups of `S_n` (counting conjugates as
distinct). Based on `n ≤ 18`, the author of the entry conjectured that
`log(A005432(n)/a(n)) > (n-1)/2` for `n` prime and `log(A005432(n)/a(n)) < (n-1)/2` for `n`
composite. We state both parts (natural logarithm, real division). The separate remark about
Pyber's asymptotic bounds is not part of this statement.

Conventions: `S_n` is `Equiv.Perm (Fin n)`; a subgroup `H` is transitive if its action on `Fin n`
is pretransitive. Composite means `n > 1` and not prime.
-/

namespace OMA.S_oeis_a337015

/-- A337015(n): the number of transitive subgroups of `S_n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // MulAction.IsPretransitive H (Fin n)}

/-- A005432(n): the number of subgroups of `S_n`. -/
noncomputable def A005432 (n : ℕ) : ℕ := Nat.card (Subgroup (Equiv.Perm (Fin n)))

theorem main :
    (∀ n : ℕ, n.Prime →
      ((n : ℝ) - 1) / 2 < Real.log ((A005432 n : ℝ) / (a n : ℝ))) ∧
    (∀ n : ℕ, 1 < n → ¬ n.Prime →
      Real.log ((A005432 n : ℝ) / (a n : ℝ)) < ((n : ℝ) - 1) / 2) := by
  sorry

end OMA.S_oeis_a337015
