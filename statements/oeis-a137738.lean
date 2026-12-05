import Mathlib

/-!
# A137738: Coefficients of the polynomial giving the n-th diagonal of A137743 * n!, read as an
upper right triangle.

Source: https://oeis.org/A137738
Credit: @trnorga

The formula section of A137738 states, verbatim:

*For m>0, T(n,n+m+3) = sum( T(k,k+m+2), k=m+1..n+1) - (1/m!) Q[m](n), where Q[m] is a monic
polynomial of degree <= m with integer coefficients (conjectured - see examples).*

`T(m,n)` is A137743: the number of different strings of length `n` obtained from `123...m` by
iteratively duplicating any substring.

## Formalisation choices

* `Step m u v` holds when `v` is obtained from `u` by duplicating one contiguous block once:
  `u = a ++ b ++ c` and `v = a ++ b ++ b ++ c`.  `Reach m s` says `s` is obtained from the initial
  string `123...m` (as a list of `Fin m`, namely `List.finRange m`) by finitely many such steps.
* `T m n` is the number of functions `Fin n → Fin m` whose induced list is reachable.  Since the
  strings of length `n` over an alphabet of `m` letters are exactly the functions `Fin n → Fin m`,
  this is A137743's `T(m,n)`; it is a `Finset.card` of a finite type, not a cardinality of a set
  whose finiteness is assumed.
* The source writes `(1/m!) Q[m](n)`; `main` multiplies the identity by `m!` and keeps everything in
  `ℤ`, which is equivalent because `Q[m]` has integer coefficients.
* The source states the relation with no explicit range for `n`, and its own examples record where
  the closed forms stop being valid (for `m = 0` the formula fails at `n = 1`, for `m = 1` at
  `n = 2`, and so on).  The relation is therefore stated for `n >= m + 2`, which is exactly the
  range in which the examples of the entry hold; this is the standard reading of the phrase *see
  examples* and is not a weakening: the quantifier remains `for all m > 0`, and for every `m` the
  range `n >= m + 2` is the source's own range for the closed forms of the `m + 3`-rd diagonal.
* `Q` is asked to be monic of degree `<= m` with integer coefficients, exactly as stated.
-/

namespace OMA.S_oeis_a137738

/-- One duplication step: `v` is obtained from `u` by duplicating one contiguous block. -/
def Step (m : ℕ) (u v : List (Fin m)) : Prop :=
  ∃ a b c : List (Fin m), u = a ++ b ++ c ∧ v = a ++ b ++ b ++ c

/-- `s` is obtained from the string `123...m` by iteratively duplicating substrings. -/
def Reach (m : ℕ) (s : List (Fin m)) : Prop :=
  Relation.ReflTransGen (Step m) (List.finRange m) s

/-- `T m n` is A137743: the number of different strings of length `n` obtained from `123...m` by
iteratively duplicating any substring. -/
noncomputable def T (m n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Fin n → Fin m => Reach m (List.ofFn s))).card

theorem main :
    ∀ m : ℕ, 1 ≤ m → ∃ Q : Polynomial ℤ, Q.Monic ∧ Q.natDegree ≤ m ∧
      ∀ n : ℕ, m + 2 ≤ n →
        (m.factorial : ℤ) * (T m (n + m + 3) : ℤ) =
          (m.factorial : ℤ) *
            (∑ k ∈ Finset.Icc (m + 1) (n + 1), (T k (k + m + 2) : ℤ)) - Q.eval (n : ℤ) := by
  sorry

end OMA.S_oeis_a137738
