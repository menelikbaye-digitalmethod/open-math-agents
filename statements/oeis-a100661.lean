import Mathlib

/-!
# A100661: Quet transform of A006519 (see A101387 for definition). Also, least k such that n+k has at most k ones in its binary representation.

Source: https://oeis.org/A100661 (and https://oeis.org/A108918 for the other sequence)
Credit: @kristianstoyl

The conjecture listed in the entry (example section):
* Conjecture (Joerg Arndt): a(n) is the number of bits in the binary words of sequence A108918
  (followed by a table: A108918(n) in binary, its number of 1 bits, n in binary, and n as a sum of
  terms 2^k - 1; e.g. 00011 -> 2, 00111 -> 3, 00110 -> 2, 00100 -> 1).

Stated as: for every n >= 1, a(n) equals the number of 1's in the binary expansion of A108918(n).

Conventions (interpretation choices):
- Both sequences have offset 1; the statement is for all n >= 1.
- `a n` follows the second description in the name of A100661: the least k such that n + k has
  at most k ones in its binary representation (`sInf` of the set of such k, which is nonempty:
  k = 2^n - n works). The Quet-transform description of the name is not used.
- `A108918 n` follows the formula in the formula section of A108918 (Andrei Zabolotskii, 2019):
  a(2^(m+1)-1) = 2^m; a(2^m+k) = a(k+1) + 2^m for 0 <= k < 2^m - 1. Here m = floor(log_2(n)) is
  `Nat.log 2 n`, the first case is n + 1 = 2^(m+1), and in the second case k + 1 = n - 2^m + 1.
  The value at 0 is set to 0 and is not used. (The name of A108918 describes the sequence as
  the subsets of a finite set in lexicographic order, read as binary words.)
- Here number of bits means the number of 1 bits, as the table of the entry shows; `wt` is the
  binary digit sum (A000120).

Data check: evaluated in Lean, `A108918` reproduces all 99 DATA terms of A108918 (n = 1..99).
`sInf` cannot be evaluated, so `a` was checked through the equivalent search for the first k in
0, 1, ..., n + 1 with wt(n + k) <= k: this reproduces all 105 DATA terms of A100661
(n = 1..105), and wt(A108918(n)) gives the same 105 values.
-/

namespace OMA.S_oeis_a100661

/-- The number of 1's in the binary representation of `n` (A000120). -/
def wt (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- OEIS A100661 (offset 1): the least `k` such that `n + k` has at most `k` ones in binary. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | wt (n + k) ≤ k}

/-- OEIS A108918 (offset 1): `A108918(2^(m+1)-1) = 2^m` and
`A108918(2^m + k) = A108918(k + 1) + 2^m` for `0 ≤ k < 2^m - 1`. -/
def A108918 (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if h2 : n + 1 = 2 ^ (Nat.log 2 n + 1) then 2 ^ Nat.log 2 n
  else A108918 (n - 2 ^ Nat.log 2 n + 1) + 2 ^ Nat.log 2 n
termination_by n
decreasing_by
  have hle := Nat.pow_log_le_self 2 h
  have hpos : 1 ≤ Nat.log 2 n := by
    by_contra hc
    have h0 : Nat.log 2 n = 0 := by omega
    rw [h0] at h2
    rcases Nat.log_eq_zero_iff.mp h0 with h3 | h3
    · have h1 : n = 1 := by omega
      subst h1
      exact h2 (by norm_num)
    · omega
  have h2le : 2 ^ 1 ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hpos
  omega

/-- Arndt's conjecture: `a(n)` is the number of 1 bits of `A108918(n)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = wt (A108918 n) := by
  sorry

end OMA.S_oeis_a100661
