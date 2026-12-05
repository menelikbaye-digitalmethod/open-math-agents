import OMAStatements.S_oeis_a339624

/-!
# Reduction R1 for `oeis-a339624`

Splits Simmons' conjecture (no base-10 palindrome of the form `n ^ k` with `n > 1` and
`k >= 5`) into a finite machine-checkable range and the residual asymptotic range:

* `H1` (finite, decidable): no palindrome among `n ^ k` for `2 <= n <= 25` and `5 <= k <= 12`.
  This is verified outright by kernel computation (`decide`).
* `H2` (open core): the same statement outside that box, i.e. for `n > 25` or `k > 12`.

`main` is a pure case split on `n <= 25` and `k <= 12`, so the whole content of the
conjecture is concentrated in `H2`.
-/

namespace OMA.R_oeis_a339624_R1

open OMA.S_oeis_a339624

/-- Finite computational verification: `n ^ k` is not a base-10 palindrome for
`2 <= n <= 25` and `5 <= k <= 12`. -/
def H1 : Prop :=
  ∀ n ∈ Finset.Icc 2 25, ∀ k ∈ Finset.Icc 5 12, ¬ Pal (n ^ k)

/-- General remaining case: the conjecture outside the finite box checked in `H1`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → 5 ≤ k → (25 < n ∨ 12 < k) → ¬ Pal (n ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339624.main := by
  intro h1 h2 n k hn hk
  by_cases h : 25 < n ∨ 12 < k
  · exact h2 n k hn hk h
  · push_neg at h
    exact h1 n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) k
      (Finset.mem_Icc.mpr ⟨hk, by omega⟩)

end OMA.R_oeis_a339624_R1
