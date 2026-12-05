import Mathlib

/-!
# OEIS A359349: products of odd numbers modulo powers of 2 (Schoenfield's conjecture)

Source: https://oeis.org/A359349
Credit: Sudharsan Rajendiran

A359349 lists the stable initial bits of the 2-adic limit of the odd part of `(2^e)!` modulo `2^e`.
In the entry, Jon E. Schoenfield (Jul 22 2023) writes the odd part of `(2^e)!` as a product of the
blocks `h(m)` = product of all `m`-bit odd numbers, and conjectures, to speed up their computation:
for all `e, B` with `3 ≤ e < B ≤ 3e - 5`,

`Product_{j odd, 2^(e-1)+1 ≤ j ≤ 2^e-1} j ≡ (Product_{j odd, 2^(e-1)+1 ≤ j ≤ 2^(e-1)+2^d-1} j)^(2^(e-1-d)) (mod 2^B)`

where `d = 2 + floor((B-e)/2)`. We state this conjecture. (The entry also contains a second, less
precisely worded conjecture about a 2-adic constant `K` relating stable and unstable bits of its
table; it is not included here.)

Conventions: products range over the odd natural numbers in the closed interval; the congruence is
`Nat.ModEq (2^B)`; `(B - e) / 2` is natural-number division (`B > e`). Checked numerically for
`3 ≤ e ≤ 14` and all admissible `B`.
-/

namespace OMA.S_oeis_a359349

/-- The product of the odd natural numbers `j` with `lo ≤ j ≤ hi`. -/
def oddProd (lo hi : ℕ) : ℕ :=
  ∏ j ∈ (Finset.Icc lo hi).filter Odd, j

/-- Schoenfield's conjecture: for `3 ≤ e < B ≤ 3e - 5` and `d = 2 + floor((B-e)/2)`, the product
of the `e`-bit odd numbers is congruent mod `2^B` to the product of the first `2^(d-1)` of them
raised to the power `2^(e-1-d)`. -/
theorem main : ∀ e B : ℕ, 3 ≤ e → e < B → B + 5 ≤ 3 * e →
    oddProd (2 ^ (e - 1) + 1) (2 ^ e - 1) ≡
      oddProd (2 ^ (e - 1) + 1) (2 ^ (e - 1) + 2 ^ (2 + (B - e) / 2) - 1) ^
        (2 ^ (e - 1 - (2 + (B - e) / 2))) [MOD 2 ^ B] := by
  sorry

end OMA.S_oeis_a359349
