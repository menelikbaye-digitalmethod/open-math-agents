import Mathlib

/-!
# OEIS A348058: least k > n with A235137(k) congruent to n modulo k

Source: https://oeis.org/A348058
Credit: Sudharsan Rajendiran

A348058(n) (offset 1) is the least `k > n` such that `A235137(k) ≡ n (mod k)`, or `-1` if no such
`k` exists, where `A235137(k) = Sum_{j=1..k} j^phi(k)`. The entry conjectures that `a(n) > 0` for
all `n`, i.e. that such a `k` always exists. We state: for every `n ≥ 1` there is `k > n` with
`A235137(k) ≡ n (mod k)`.

Conventions: `phi` is `Nat.totient`; the congruence is `Nat.ModEq k`.
-/

namespace OMA.S_oeis_a348058

/-- A235137(k) = Sum_{j=1..k} j^phi(k). -/
def A235137 (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 k, j ^ Nat.totient k

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, n < k ∧ A235137 k ≡ n [MOD k] := by
  sorry

end OMA.S_oeis_a348058
