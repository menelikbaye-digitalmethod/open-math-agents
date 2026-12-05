import Mathlib

/-!
# mo-488609: four recursions for the Stirling numbers of both kinds
Source: https://mathoverflow.net/questions/488609 (Feb 28 2025)
Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)

The question conjectures that for 1 <= k < n the unsigned Stirling numbers of the first kind
satisfy

  [n,k] = 1/(n-k) * Sum_{j=2..n-k+1} binomial(-k, j) * [n, k+j-1] * (-1)^j,
  [n,k] = 1/(n-k) * Sum_{j=2..n-k+1} (j-2)! * binomial(n, j) * [n-j+1, k],

and, after swapping (-1)^j and (j-2)!, that the Stirling numbers of the second kind satisfy

  {n,k} = 1/(n-k) * Sum_{j=2..n-k+1} (j-2)! * binomial(-k, j) * {n, k+j-1},
  {n,k} = 1/(n-k) * Sum_{j=2..n-k+1} binomial(n, j) * {n-j+1, k} * (-1)^j.

The question says that it was cross-posted to and resolved on Mathematics Stack Exchange, and
that the third identity had been proved before; it asks for a proof covering all four.

Reading of the source:
* [n,k] and {n,k} are Mathlib's `Nat.stirlingFirst n k` (unsigned) and `Nat.stirlingSecond n k`.
* binomial(-k, j) is the generalized binomial coefficient x(x-1)...(x-j+1)/j! at x = -k; it is
  defined here as `gchoose`, with values in the rationals.
* The identities are stated in the rationals, with the division by n - k as in the source;
  n - k is not zero because k < n.
* `main` is the conjunction of the four identities, in the order of the source.
-/

namespace OMA.S_mo_488609

/-- The generalized binomial coefficient x(x-1)...(x-j+1)/j! for an integer x. -/
def gchoose (x : ℤ) (j : ℕ) : ℚ :=
  (∏ i ∈ Finset.range j, ((x : ℚ) - (i : ℚ))) / (j.factorial : ℚ)

theorem main : ∀ n k : ℕ, 1 ≤ k → k < n →
    ((Nat.stirlingFirst n k : ℚ) = 1 / ((n : ℚ) - (k : ℚ)) *
        ∑ j ∈ Finset.Icc 2 (n - k + 1),
          gchoose (-(k : ℤ)) j * (Nat.stirlingFirst n (k + j - 1) : ℚ) * (-1) ^ j) ∧
    ((Nat.stirlingFirst n k : ℚ) = 1 / ((n : ℚ) - (k : ℚ)) *
        ∑ j ∈ Finset.Icc 2 (n - k + 1),
          ((j - 2).factorial : ℚ) * (n.choose j : ℚ) * (Nat.stirlingFirst (n - j + 1) k : ℚ)) ∧
    ((Nat.stirlingSecond n k : ℚ) = 1 / ((n : ℚ) - (k : ℚ)) *
        ∑ j ∈ Finset.Icc 2 (n - k + 1),
          ((j - 2).factorial : ℚ) * gchoose (-(k : ℤ)) j * (Nat.stirlingSecond n (k + j - 1) : ℚ)) ∧
    ((Nat.stirlingSecond n k : ℚ) = 1 / ((n : ℚ) - (k : ℚ)) *
        ∑ j ∈ Finset.Icc 2 (n - k + 1),
          (n.choose j : ℚ) * (Nat.stirlingSecond (n - j + 1) k : ℚ) * (-1) ^ j) := by
  sorry

end OMA.S_mo_488609
