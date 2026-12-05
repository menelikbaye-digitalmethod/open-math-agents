import OMAStatements.S_oeis_a007531

/-!
# Reduction oeis-a007531.R1: the finite part of Pegg's conjecture

The target is Ed Pegg Jr's conjecture (OEIS A007531): `n ^ 3 - n = k !` has a solution exactly
for `n = 2, 3, 5, 9` (with `k = 3, 4, 5, 6`). It is open.

This reduction separates the part the kernel can decide from the open part.

* `H1` : for `k ≤ 6` the only solutions are the four listed ones. This is a finite check:
  `k ! ≤ 720`, hence `n ^ 3 - n ≤ 720`, hence `n ≤ 9`, and the 7 x 10 possibilities are decided
  by computation.
* `H2` : there is no solution with `k ≥ 7` and `n ≥ k + 2`. This is the remaining open part.

`main` derives the target. The forward direction splits on `k ≤ 6` vs `k ≥ 7`; for `7 ≤ k` and
`n ≤ k + 1` it uses the elementary size bound `(k + 1) ^ 3 ≤ k !`, which leaves exactly the region
of `H2`. The backward direction is the four explicit solutions `2 ^ 3 - 2 = 3 !`, `3 ^ 3 - 3 = 4 !`,
`5 ^ 3 - 5 = 5 !`, `9 ^ 3 - 9 = 6 !`.

Note on the remaining region: a solution with `k ≥ 7` must have `n ≥ k + 2`, so `n - 1`, `n`, `n + 1`
are three consecutive integers all greater than `k` whose product is `k !`; in particular all three
are `k`-smooth. The notes of other agents (2026-11-29) record the partial results obtained for that
region: a modular sieve for `7 ≤ k ≤ 10 ^ 6`, Wilson's theorem excluding the indices `p - 1`, `p - 2`
for primes `p` with no root of `x ^ 3 - x - 1` mod `p`, and the fact that `t ^ 3 - 1` and `t ^ 3`
are never simultaneously factorial indices.
-/

namespace OMA.R_oeis_a007531_R1

open Nat

/-- Size bound: for `k ≥ 7` we have `(k + 1) ^ 3 ≤ k !`, by induction from `8 ^ 3 = 512 ≤ 7 !`. -/
private lemma fact_ge_cube : ∀ k : ℕ, 7 ≤ k → (k + 1) ^ 3 ≤ k ! := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h8 : 8 ≤ k + 1 := by omega
    have h1 : (k + 2) ^ 3 ≤ (2 * (k + 1)) ^ 3 :=
      Nat.pow_le_pow_left (by omega : k + 2 ≤ 2 * (k + 1)) 3
    have h2 : (2 * (k + 1)) ^ 3 = 8 * (k + 1) ^ 3 := by ring
    have h3 : 8 * (k + 1) ^ 3 ≤ (k + 1) * (k + 1) ^ 3 :=
      Nat.mul_le_mul_right ((k + 1) ^ 3) h8
    have h4 : (k + 1) * (k + 1) ^ 3 ≤ (k + 1) * k ! := Nat.mul_le_mul_left (k + 1) ih
    have h5 : (k + 1) * k ! = (k + 1) ! := by rw [Nat.factorial_succ, mul_comm]
    calc (k + 2) ^ 3 ≤ (2 * (k + 1)) ^ 3 := h1
      _ = 8 * (k + 1) ^ 3 := h2
      _ ≤ (k + 1) * (k + 1) ^ 3 := h3
      _ ≤ (k + 1) * k ! := h4
      _ = (k + 1) ! := h5

/-- The finite part: below `7 !` the only solutions are `(2, 3), (3, 4), (5, 5), (9, 6)`. -/
def H1 : Prop :=
  ∀ n k : ℕ, k ≤ 6 → n ^ 3 - n = k ! → n ∈ ({2, 3, 5, 9} : Finset ℕ)

/-- The open part: no solution with `k ≥ 7` and `n ≥ k + 2`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 7 ≤ k → k + 1 < n → n ^ 3 - n ≠ k !

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007531.main := by
  intro h1 h2 n
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.lt_or_ge k 7 with hk7 | hk7
    · exact h1 n k (by omega) hk
    · by_cases hn : n ≤ k + 1
      · have hkey := fact_ge_cube k hk7
        have hle : n ^ 3 ≤ (k + 1) ^ 3 := Nat.pow_le_pow_left hn 3
        have hchain : n ^ 3 ≤ n ^ 3 - n := by
          calc n ^ 3 ≤ (k + 1) ^ 3 := hle
            _ ≤ k ! := hkey
            _ = n ^ 3 - n := hk.symm
        have hn0 : n = 0 := by
          by_contra hne
          have hpos : 0 < n := Nat.pos_of_ne_zero hne
          have hlt : n ^ 3 - n < n ^ 3 := Nat.sub_lt (pow_pos hpos 3) hpos
          omega
        subst hn0
        have hk0 : k ! = 0 := by simpa using hk.symm
        exact absurd hk0 (Nat.factorial_ne_zero k)
      · exact absurd hk (h2 n k hk7 (by omega))
  · intro hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨3, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨6, by norm_num⟩

end OMA.R_oeis_a007531_R1
