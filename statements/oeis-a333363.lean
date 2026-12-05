import Mathlib

/-!
# A closed form for OEIS A333363 (horizontal visibility sequence, 3-period cascade)

Source: https://oeis.org/A333363
Credit: @kristianstoyl

A333363 (offset 1): "Horizontal visibility sequence at the onset of chaos in the 3-period
cascade", data 3, 2, 5, 3, 2, 7, 3, 2, 5, 3, 2, 9, 3, 2, 5, 3, 2, 7, 3, 2, 5, 3, 2, 11, ...

The conjecture (Giovanni Resta, Mar 16 2020):
"Conjectured: a(n) = 2*A007814(n/3) + 5 if 3|n and a(n) = 4 - (n mod 3) otherwise."
Here A007814 is the 2-adic valuation.

Definition used. The name refers to the logistic map and is not a computable definition. The
entry defines the terms by two programs, which agree with each other:
* Mathematica (Resta): `L[n_] := L[n] = Block[{s = {3, 2, 2*n+3}}, Do[s = Join[L[i], s],
  {i, n-1}]; s]`,
* R (the author): `suc <- c(3,2, 2*(n+1)+1)`, then `suc <- c(visibsuc3(i), suc)` for
  `i = 1..n-1`.
Both give `L(n) = L(n-1) ++ ... ++ L(2) ++ L(1) ++ [3, 2, 2n+3]` for `n ≥ 1` (the loop prepends
`L(1)` first and `L(n-1)` last). Below, `blocks k` is the list `[L k, L (k-1), ..., L 1]`, so
`L (k+1)` is the concatenation of `blocks k` followed by `[3, 2, 2(k+1)+3]`.
`L k` has `3 * 2^(k-1)` terms and is an initial segment of `L (k+1)`; the sequence A333363 is
the common limit, i.e. `a(n)` is the `n`-th term (counting from 1) of every `L k` that is long
enough. Check: `L 6` is exactly the 96 terms of the OEIS DATA section (compared with `#eval`),
and the first 96 terms of `L 9` agree with them as well.

Reading.
* The conjecture is stated for every level `k` and every position `1 ≤ n ≤ length (L k)`, so no
  choice of a level is built in; this covers every `n ≥ 1` since the lengths are unbounded.
* `A007814(n/3)` is `padicValNat 2 (n / 3)`; it is only used when `3 ∣ n`, so the division is
  exact. In the other case `n mod 3 ∈ {1, 2}`, so the natural subtraction `4 - n % 3` does not
  truncate.
* `List.getD _ _ 0` is only evaluated inside the list, so the default value is never used.
-/

namespace OMA.S_oeis_a333363

/-- `blocks k = [L k, L (k-1), ..., L 1]`, where
`L (k+1) = L k ++ L (k-1) ++ ... ++ L 1 ++ [3, 2, 2(k+1)+3]`. -/
def blocks : ℕ → List (List ℕ)
  | 0 => []
  | k + 1 => ((blocks k).flatten ++ [3, 2, 2 * (k + 1) + 3]) :: blocks k

/-- The list `L[k]` of the programs in the entry (`L 0` is empty). -/
def L (k : ℕ) : List ℕ := (blocks k).headD []

/-- Resta's conjectured closed form, for every term of every `L k`. -/
theorem main : ∀ k n : ℕ, 1 ≤ n → n ≤ (L k).length →
    (L k).getD (n - 1) 0 = if 3 ∣ n then 2 * padicValNat 2 (n / 3) + 5 else 4 - n % 3 := by
  sorry

end OMA.S_oeis_a333363
