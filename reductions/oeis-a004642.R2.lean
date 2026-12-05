import OMAStatements.S_oeis_a004642

-- Reduction oeis-a004642.R2 of A004642: Powers of 2 written in base 3.
-- Credit: @hafidh561
-- Finite part (n <= 1457) proved here by kernel computation; the open core is the tail n >= 1458.

/-!
# A004642: Sloane's ternary-zero conjecture, split at 1458 = 2 * 3^6

The target is `0 ∈ Nat.digits 3 (2^n)` for every `n > 15`, i.e. every power of 2 beyond `2^16`
has a zero among its ternary digits (Sloane 1973, still open; verified computationally far beyond
this range but no proof is known).

This reduction cuts the target at the period `1458 = 2 * 3^6` of `2^n mod 3^7` (the order of 2
modulo `3^7`):

* `H1`: the claim for `15 < n <= 1457`, one full period. It is proved in this file by kernel
  evaluation of `Nat.digits` on the 1442 concrete powers `2^16, ..., 2^1457` (`finite_part`), so
  no work is left on it.
* `H2`: the claim for all `n > 1457` (the open core). The reduction `oeis-a004642.R1` splits this
  kind of tail further by the residue of `n` modulo 1458: for all but 128 of the 1458 classes some
  digit among the first seven is `0` for every exponent in the class.

So `main` is `H1 -> H2 -> target`, and `H1` is discharged here.
-/

namespace OMA.R_oeis_a004642_R2

def H1 : Prop := ∀ n : ℕ, 15 < n → n ≤ 1457 → 0 ∈ Nat.digits 3 (2 ^ n)

def H2 : Prop := ∀ n : ℕ, 1457 < n → 0 ∈ Nat.digits 3 (2 ^ n)

section

set_option maxHeartbeats 4000000 in
/-- Every `n` with `15 < n <= 1457` has a ternary zero in `2^n`: kernel evaluation of the 1442
concrete instances. -/
lemma finite_part : H1 := by
  intro n hn1 hn2
  have hmem : n ∈ Finset.Icc 16 1457 := Finset.mem_Icc.mpr ⟨by omega, hn2⟩
  exact (by decide +kernel : ∀ m ∈ Finset.Icc 16 1457, 0 ∈ Nat.digits 3 (2 ^ m)) n hmem

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004642.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1457
  · exact h1 n hn h
  · exact h2 n (by omega)

end

end OMA.R_oeis_a004642_R2
