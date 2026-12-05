import Mathlib

/-!
# OEIS A325808: sigma(n) as a base-3 carryless multiple of 2n

Source: https://oeis.org/A325808
Credit: Sudharsan Rajendiran

A325808 lists the numbers `n` such that `sigma(n)` can be obtained as the base-3 carryless product
of `2n` and some `k`; equivalently (as the entry notes), the polynomial over GF(3) encoded by the
base-3 digits of `2n` divides the polynomial encoded by the base-3 digits of `sigma(n)`:
1, 6, 28, 120, 259, 496, 8128, ... Antti Karttunen conjectured: if we select only those `n` of
these for which `sigma(n) ≥ 2n`, then we get a subsequence which contains only even terms. We state
this conjecture.

Conventions: `tpoly m = Σ_i d_i X^i ∈ (ZMod 3)[X]`, where `d_i` are the base-3 digits of `m`
(`Nat.digits 3`, least significant first). Every polynomial over GF(3) encodes some `k`, so the
existence of `k` is exactly divisibility. `sigma n = ∑ d ∈ Nat.divisors n, d`.
-/

namespace OMA.S_oeis_a325808

/-- The sum of divisors. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, d

/-- The polynomial over GF(3) encoded by the base-3 digits of `m`. -/
noncomputable def tpoly (m : ℕ) : Polynomial (ZMod 3) :=
  ∑ i ∈ Finset.range (Nat.digits 3 m).length,
    Polynomial.C (((Nat.digits 3 m).getD i 0 : ℕ) : ZMod 3) * Polynomial.X ^ i

/-- `n` is a term of A325808. -/
def InSeq (n : ℕ) : Prop := 1 ≤ n ∧ tpoly (2 * n) ∣ tpoly (sigma n)

theorem main : ∀ n : ℕ, InSeq n → 2 * n ≤ sigma n → Even n := by
  sorry

end OMA.S_oeis_a325808
