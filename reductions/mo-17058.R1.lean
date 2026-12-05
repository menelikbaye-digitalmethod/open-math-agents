import OMAStatements.S_mo_17058

/-!
# Reduction mo-17058.R1: a kernel-checked initial range, and the open rest

The claim: if `2 ≤ k ≤ n - 2` and `C(n, k) = m!`, then
`(n, k) ∈ {(4, 2), (10, 3), (10, 7), (16, 2), (16, 14)}`.

* `H1`: the claim for `n ≤ 100`. A finite computation, checked in the Lean kernel.
* `H2`: the claim for every `n > 100`. This is the open part.

`main` combines the two ranges.
-/

-- Credit: @dogaozden

namespace OMA.R_mo_17058_R1

/-- The initial range `n ≤ 100`. -/
def H1 : Prop := ∀ n k m : ℕ, 2 ≤ k → k + 2 ≤ n → n ≤ 100 → n.choose k = m.factorial →
    (n, k) ∈ ({(4, 2), (10, 3), (10, 7), (16, 2), (16, 14)} : Set (ℕ × ℕ))

/-- The open part: `n > 100`. -/
def H2 : Prop := ∀ n k m : ℕ, 2 ≤ k → k + 2 ≤ n → 100 < n → n.choose k = m.factorial →
    (n, k) ∈ ({(4, 2), (10, 3), (10, 7), (16, 2), (16, 14)} : Set (ℕ × ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_17058.main := by
  intro h1 h2 n k m hk hkn hc
  by_cases h : n ≤ 100
  · exact h1 n k m hk hkn h hc
  · exact h2 n k m hk hkn (by omega) hc

end OMA.R_mo_17058_R1
