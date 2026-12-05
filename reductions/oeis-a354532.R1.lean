import OMAStatements.S_oeis_a354532

-- Reduction oeis-a354532.R1 of A354532: every term other than 1 and 9 is prime
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A354532: even exponents excluded, multiples of 3 and 5 reduced to smoothness of `2^(k+1) + c`

Write `m = 2 * (2^k - 1)`. If a prime `p` divides `2^k - 1`, then membership of `m` in A354525
forces `m + p = 2^(k+1) + (p - 2)` to be `p`-smooth.

* `H1`: for odd `k` divisible by `3`, the number `2^(k+1) + 5` has a prime factor above `7`
  unless `k = 3` or `k = 9`.
* `H2`: for odd `k` divisible by `5`, the number `2^(k+1) + 29` has a prime factor above `31`
  unless `k = 5`.
* `H3`: the conjecture for odd `k` divisible by neither `3` nor `5`. This is the open rest.

`H1` and `H2` are explicit exponential Diophantine statements (a machine search finds no further
`k < 6000`).

The reduction proves the rest:
* even `k`: `3` divides `2^k - 1`, so `2^(k+1) + 1` is odd and `3`-smooth, hence a power of `3`;
  the equation `2^n + 1 = 3^j` has no solution with `n ≥ 4` (modulo `16` the exponent `j` is a
  multiple of `4`, and then `5` would divide `2^n`), so `k = 2`, a prime;
* odd `k` divisible by `3`: `7` divides `2^k - 1`, so `2^(k+1) + 5` is `7`-smooth and `H1` leaves
  `k = 3` (a prime) and the excluded `k = 9`;
* odd `k` divisible by `5`: `31` divides `2^k - 1`, so `2^(k+1) + 29` is `31`-smooth and `H2`
  leaves `k = 5`.
-/

namespace OMA.R_oeis_a354532_R1

open OMA.S_oeis_a354532

/-- Odd multiples of `3`: `2^(k+1) + 5` is `7`-smooth only for `k = 3` and `k = 9`. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → 3 ∣ k → (∀ q : ℕ, q.Prime → q ∣ 2 ^ (k + 1) + 5 → q ≤ 7) → k = 3 ∨ k = 9

/-- Odd multiples of `5`: `2^(k+1) + 29` is `31`-smooth only for `k = 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 5 ∣ k → (∀ q : ℕ, q.Prime → q ∣ 2 ^ (k + 1) + 29 → q ≤ 31) → k = 5

/-- The conjecture for odd `k` divisible by neither `3` nor `5`. -/
def H3 : Prop :=
  ∀ k : ℕ, Odd k → ¬ 3 ∣ k → ¬ 5 ∣ k → k ≠ 1 → A354532 k → k.Prime

lemma pow81 (i : ℕ) : (3 ^ 4) ^ i % 80 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    norm_num

/-- If `3^j ≡ 1 (mod 16)` then `4 ∣ j`, hence `3^j ≡ 1 (mod 5)`. -/
lemma three_pow (j : ℕ) (h : 3 ^ j % 16 = 1) : 3 ^ j % 5 = 1 := by
  obtain ⟨i, r, hr, rfl⟩ : ∃ i r : ℕ, r < 4 ∧ j = 4 * i + r :=
    ⟨j / 4, j % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 4).symm⟩
  have h81 := pow81 i
  rw [pow_add, pow_mul] at h ⊢
  generalize (3 ^ 4) ^ i = A at *
  interval_cases r <;> simp only [pow_zero, pow_one, mul_one, Nat.reducePow] at h ⊢ <;> omega

/-- `2^n + 1 = 3^j` has no solution with `n ≥ 4`. -/
lemma no_pow3 (n j : ℕ) (hn : 4 ≤ n) (h : 2 ^ n + 1 = 3 ^ j) : False := by
  have e : 2 ^ n = 2 ^ 4 * 2 ^ (n - 4) := by
    rw [← pow_add]
    congr 1
    omega
  have h16 : 3 ^ j % 16 = 1 := by
    rw [← h, e]
    omega
  have h5 := three_pow j h16
  rw [← h] at h5
  have hd : 5 ∣ 2 ^ n := by omega
  have h52 : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_five hd
  omega

/-- An odd `3`-smooth number is a power of `3`. -/
lemma pow3_of_smooth (N : ℕ) (hodd : N % 2 = 1) (hs : ∀ q : ℕ, q.Prime → q ∣ N → q ≤ 3) :
    ∃ j : ℕ, N = 3 ^ j := by
  refine ⟨N.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro d hd hdvd
  have h3 := hs d hd hdvd
  have h2 := hd.two_le
  have hne : d ≠ 2 := by
    rintro rfl
    omega
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a354532.main := by
  intro h1 h2 h3 k hk hk1 hk9
  obtain ⟨hpos, hnp, hA⟩ := hk
  have hone : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsucc : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  -- a prime `p` dividing `2^k - 1` makes `2^(k+1) + (p - 2)` a `p`-smooth number
  have key : ∀ p : ℕ, p.Prime → p ∣ 2 ^ k - 1 →
      ∀ q : ℕ, q.Prime → q ∣ 2 ^ (k + 1) + (p - 2) → q ≤ p := by
    intro p hp hd q hq hqd
    have hp2 := hp.two_le
    have e : 2 * (2 ^ k - 1) + p = 2 ^ (k + 1) + (p - 2) := by omega
    refine hA p hp (Dvd.dvd.mul_left hd 2) q hq ?_
    rw [e]
    exact hqd
  rcases Nat.even_or_odd k with hev | hodd
  · -- even `k`
    obtain ⟨t, rfl⟩ := hev
    have hd3 : 3 ∣ 2 ^ (t + t) - 1 :=
      Nat.pow_sub_one_dvd_pow_sub_one (x := 2) (m := 2) (hmk := Dvd.intro t (two_mul t))
    have hs := key 3 Nat.prime_three hd3
    obtain ⟨j, hj⟩ := pow3_of_smooth (2 ^ (t + t + 1) + 1) (by omega) (by simpa using hs)
    by_cases h4 : 4 ≤ t + t + 1
    · exact (no_pow3 _ j h4 hj).elim
    · have ht : t + t = 2 := by omega
      rw [ht]
      exact Nat.prime_two
  · by_cases c3 : 3 ∣ k
    · -- odd multiples of `3`
      obtain ⟨t, rfl⟩ := c3
      have hd7 : 7 ∣ 2 ^ (3 * t) - 1 :=
        Nat.pow_sub_one_dvd_pow_sub_one (x := 2) (m := 3) (hmk := Dvd.intro t rfl)
      have hs := key 7 (by norm_num) hd7
      rcases h1 (3 * t) hodd (Dvd.intro t rfl) (by simpa using hs) with h | h
      · rw [h]
        exact Nat.prime_three
      · exact absurd h hk9
    by_cases c5 : 5 ∣ k
    · -- odd multiples of `5`
      obtain ⟨t, rfl⟩ := c5
      have hd31 : 31 ∣ 2 ^ (5 * t) - 1 :=
        Nat.pow_sub_one_dvd_pow_sub_one (x := 2) (m := 5) (hmk := Dvd.intro t rfl)
      have hs := key 31 (by norm_num) hd31
      have h := h2 (5 * t) hodd (Dvd.intro t rfl) (by simpa using hs)
      rw [h]
      exact Nat.prime_five
    exact h3 k hodd c3 c5 hk1 ⟨hpos, hnp, hA⟩

end OMA.R_oeis_a354532_R1
