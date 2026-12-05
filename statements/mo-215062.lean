import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A generalization of coupon collector problem - `≥ 1` pick per experiment

Source: https://mathoverflow.net/questions/215062
Credit: @yhay81

`T ≥ 1` coupons numbered `1, ..., T` are mixed with `S ≥ 0` dummy coupons. At each trial `N`
of the `T + S` coupons are selected at random (and put back). Question 1 asks for the
probability that after `k` trials every numbered coupon has been selected at least once. A
comment (Max Alekseyev) gives the exact answer
`C(T+S, N)^{-k} ∑_{i=0}^{T} (-1)^i C(T, i) C(T-i+S, N)^k`, and says that it follows from
inclusion-exclusion (the asker had doubted it after numerical trouble).

Stated here: that formula, in counting form. The coupons are `Fin T ⊕ Fin S` (the numbered ones
are `Sum.inl j`). A trial selects an `N`-element set of coupons, uniformly among the `C(T+S, N)`
such sets, so the probability is the number of `k`-tuples of `N`-element sets whose union
contains every numbered coupon, divided by `C(T+S, N)^k`. The statement says that this number
equals `∑_{i=0}^{T} (-1)^i C(T, i) C(T-i+S, N)^k`; it holds for all `T, S, N, k`.

Not stated here: questions 2 and 3 (the numbers of trials needed, and their asymptotics).
-/

namespace OMA.S_mo_215062

/-- `x` lists the `k` draws: each is a set of `N` of the `T + S` coupons, and together they
contain every numbered coupon. -/
def Good (T S N k : ℕ) (x : Fin k → Finset (Fin T ⊕ Fin S)) : Prop :=
  (∀ t, (x t).card = N) ∧ ∀ j : Fin T, ∃ t, Sum.inl j ∈ x t

/-- The number of successful sequences of `k` draws is the inclusion-exclusion sum. -/
theorem main :
    ∀ T S N k : ℕ, (Nat.card {x : Fin k → Finset (Fin T ⊕ Fin S) // Good T S N k x} : ℤ) =
      ∑ i ∈ Finset.range (T + 1),
        (-1 : ℤ) ^ i * (T.choose i : ℤ) * ((T - i + S).choose N : ℤ) ^ k := by
  sorry

end OMA.S_mo_215062
