import Mathlib

/-!
# A365739: A365339(10^n) - A365740(10^n)

Source: https://oeis.org/A365739
Credit: @jarrettbranch

A365739 is `a(n) = A365339(10^n) - A365740(10^n)`. A365339(N) is the length of the longest
subsequence of `{1, ..., N}` on which the Euler totient function is nondecreasing, and A365740(N)
the same for the nonprimes in `{1, ..., N}`. The entry records:
*Pollack et al. conjectured that a(n) > 2 for n > 4.*

Conventions:
* A subsequence on which `phi` is nondecreasing is a set `S` (listed in increasing order) with
  `phi x ≤ phi y` whenever `x < y` in `S`. `longest P N` is the largest size of such a set inside
  `{m : 1 ≤ m ≤ N, P m}`; the sizes are bounded by `N`, so `sSup` is the maximum.
* `a(n) > 2` is `A365740(10^n) + 2 < A365339(10^n)` (no natural subtraction).
-/

namespace OMA.S_oeis_a365739

/-- The length of the longest subsequence of `{m ∈ [1, N] : P m}` on which `phi` is
nondecreasing. -/
noncomputable def longest (P : ℕ → Prop) (N : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset ℕ, S.card = k ∧ (∀ m ∈ S, 1 ≤ m ∧ m ≤ N ∧ P m) ∧
    ∀ x ∈ S, ∀ y ∈ S, x < y → Nat.totient x ≤ Nat.totient y}

/-- The conjecture of Pollack et al. (OEIS A365739): `A365339(10^n) - A365740(10^n) > 2` for
`n > 4`. -/
theorem main : ∀ n : ℕ, 4 < n →
    longest (fun m => ¬ m.Prime) (10 ^ n) + 2 < longest (fun _ => True) (10 ^ n) := by
  sorry

end OMA.S_oeis_a365739
