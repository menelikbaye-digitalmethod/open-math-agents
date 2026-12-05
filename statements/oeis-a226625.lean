import Mathlib

/-!
# OEIS A226625: lengths of the primitive cycles of the Collatz-like 3x-k function

Source: https://oeis.org/A226625
Credit: Sudharsan Rajendiran

For odd `k`, the 3x-k function is `T_k(x) = x/2` if `x` is even and `(3x - k)/2` if `x` is odd.
Following Lagarias (1990), a cycle of `T_k` is primitive if its elements are all relatively prime to
`k`. A226625(n) is the length of the primitive cycle of positive integers of `T_k` associated with
A226623(n), and A226626(n) is its number of odd elements. The entry conjectures: every cycle with the
same value of `k` (`k > 1`) has the same proportion of odd and even elements, i.e. A226626/A226625
is constant along each row. We state this for the primitive cycles of positive integers, the cycles
the array lists: for odd `k > 1`, any two such cycles have the same ratio of odd elements to length.

Conventions: `T k` acts on `ℤ`; a point `x` lies on a primitive cycle of positive integers when it is
periodic for `T k` and every iterate `(T k)^[i] x` is positive and coprime to `k`. The length of its
cycle is `Function.minimalPeriod (T k) x` and `oddCount k x` counts the odd elements of the cycle.
Equality of ratios is stated by cross-multiplication.
-/

namespace OMA.S_oeis_a226625

/-- The Collatz-like 3x-k function: `x/2` for even `x`, `(3x - k)/2` for odd `x`. -/
def T (k x : ℤ) : ℤ := if Even x then x / 2 else (3 * x - k) / 2

/-- `x` lies on a primitive cycle of positive integers of `T k`. -/
def OnPrimitiveCycle (k x : ℤ) : Prop :=
  x ∈ Function.periodicPts (T k) ∧ ∀ i : ℕ, 0 < (T k)^[i] x ∧ Int.gcd ((T k)^[i] x) k = 1

/-- The number of odd elements of the cycle of `T k` through `x`. -/
noncomputable def oddCount (k x : ℤ) : ℕ :=
  ((Finset.range (Function.minimalPeriod (T k) x)).filter fun i => Odd ((T k)^[i] x)).card

theorem main :
    ∀ k : ℤ, Odd k → 1 < k → ∀ x y : ℤ, OnPrimitiveCycle k x → OnPrimitiveCycle k y →
      oddCount k x * Function.minimalPeriod (T k) y =
        oddCount k y * Function.minimalPeriod (T k) x := by
  sorry

end OMA.S_oeis_a226625
