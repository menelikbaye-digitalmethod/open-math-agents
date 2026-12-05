import OMAStatements.S_oeis_a090086

-- Reduction oeis-a090086.R1 of A090086: Smallest pseudoprime to base n, not necessarily exceeding n (cf. A007535).
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The target: only finitely many `n ≥ 2` have no Fermat pseudoprime `m ≤ n` to base `n`
(a pseudoprime to base `n` is a composite `m > 1` with `n ^ (m - 1) % m = 1`).

Proved here, for every large `n`:
* `n - 1` composite: `m = n - 1` is a pseudoprime to base `n`, since `n ≡ 1 (mod n - 1)`.
* `p = n - 1` prime (so `p` is odd and `n + 1 = p + 2` is odd) and `p + 2` has at least three
  prime factors: write `p + 2 = q * s` with `q` its least prime factor; then `s` is an odd
  composite divisor of `n + 1` with `s < n`, and `n ≡ -1 (mod s)` gives
  `n ^ (s - 1) ≡ (-1) ^ (s - 1) = 1 (mod s)`.
Left open (the twin-prime-like core, a density-zero set of `n`):
* `H1`: `n = p + 1` with `p` and `p + 2` both prime;
* `H2`: `n = p + 1` with `p` prime and `p + 2 = q * r` a product of two primes.
-/

namespace OMA.R_oeis_a090086_R1

open OMA.S_oeis_a090086

/-- For all large twin primes `p, p + 2`, base `p + 1` has a pseudoprime below `p + 1`. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → (p + 2).Prime →
    ∃ m : ℕ, 1 < m ∧ m < p + 1 ∧ ¬ m.Prime ∧ (p + 1) ^ (m - 1) % m = 1

/-- For all large primes `p` with `p + 2 = q * r` (`q`, `r` prime), base `p + 1` has a
pseudoprime below `p + 1`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ p q r : ℕ, N ≤ p → p.Prime → q.Prime → r.Prime → p + 2 = q * r →
    ∃ m : ℕ, 1 < m ∧ m < p + 1 ∧ ¬ m.Prime ∧ (p + 1) ^ (m - 1) % m = 1

/-- Any pseudoprime to base `n` bounds `a n`. -/
lemma a_le {n m : ℕ} (h1 : 1 < m) (h2 : ¬ m.Prime) (h3 : n ^ (m - 1) % m = 1) : a n ≤ m :=
  Nat.sInf_le ⟨h1, h2, h3⟩

/-- Read off a remainder from a congruence in `ZMod m`. -/
lemma pow_mod_of_cast {b m e : ℕ} (hm : 1 < m) (h : ((b ^ e : ℕ) : ZMod m) = 1) :
    b ^ e % m = 1 := by
  have h' : ((b ^ e : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by rw [h, Nat.cast_one]
  rw [(ZMod.natCast_eq_natCast_iff' (b ^ e) 1 m).1 h']
  exact Nat.mod_eq_of_lt hm

/-- `k` is a pseudoprime-type witness for base `k + 1`: `(k + 1) ^ (k - 1) ≡ 1 (mod k)`. -/
lemma pred_case (k : ℕ) (hk : 1 < k) : (k + 1) ^ (k - 1) % k = 1 := by
  apply pow_mod_of_cast hk
  push_cast
  rw [ZMod.natCast_self, zero_add, one_pow]

/-- An odd `s > 1` dividing `n + 1` satisfies `n ^ (s - 1) ≡ 1 (mod s)`. -/
lemma odd_div_case (n s : ℕ) (hs : 1 < s) (hodd : Odd s) (hd : s ∣ n + 1) :
    n ^ (s - 1) % s = 1 := by
  apply pow_mod_of_cast hs
  have h0 : ((n + 1 : ℕ) : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at h0
  have hn : (n : ZMod s) = -1 := eq_neg_of_add_eq_zero_left h0
  have he : Even (s - 1) := by
    obtain ⟨t, ht⟩ := hodd
    exact ⟨t, by omega⟩
  push_cast
  rw [hn]
  exact he.neg_one_pow

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090086.main := by
  rintro ⟨N1, h1⟩ ⟨N2, h2⟩
  apply (Set.finite_Iio (N1 + N2 + 5)).subset
  rintro n ⟨hn2, hlt⟩
  show n < N1 + N2 + 5
  by_contra hge0
  have hge : N1 + N2 + 5 ≤ n := Nat.le_of_not_lt hge0
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  by_cases hk : k.Prime
  · have hkodd : Odd k := hk.odd_of_ne_two (by omega)
    by_cases hk2 : (k + 2).Prime
    · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := h1 k (by omega) hk hk2
      have := a_le hm1 hm3 hm4
      omega
    · obtain ⟨q, hqp, s, hs⟩ : ∃ q, q.Prime ∧ ∃ s, k + 2 = q * s :=
        ⟨(k + 2).minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩
      have hs1 : 2 ≤ s := by
        rcases Nat.lt_or_ge s 2 with h | h
        · interval_cases s
          · omega
          · exact absurd (by rw [hs, mul_one]; exact hqp) hk2
        · exact h
      have hsodd : Odd s := by
        rcases Nat.even_or_odd s with h | h
        · exfalso
          obtain ⟨t, ht⟩ := h
          obtain ⟨u, hu⟩ := hkodd
          have : k + 2 = 2 * (q * t) := by rw [hs, ht]; ring
          omega
        · exact h
      have hq3 : 3 ≤ q := by
        have h2q := hqp.two_le
        rcases Nat.lt_or_ge q 3 with h | h
        · exfalso
          have hq2 : q = 2 := by omega
          obtain ⟨u, hu⟩ := hkodd
          rw [hq2] at hs
          omega
        · exact h
      by_cases hsp : s.Prime
      · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := h2 k q s (by omega) hk hqp hsp hs
        have := a_le hm1 hm3 hm4
        omega
      · have hslt : s < k + 1 := by
          have : 3 * s ≤ q * s := Nat.mul_le_mul_right s hq3
          omega
        have hd : s ∣ k + 1 + 1 := by
          rw [show k + 1 + 1 = q * s by omega]
          exact Dvd.intro_left q rfl
        have hm := odd_div_case (k + 1) s (by omega) hsodd hd
        have := a_le (n := k + 1) (by omega : 1 < s) hsp hm
        omega
  · have hm := pred_case k (by omega)
    have := a_le (n := k + 1) (m := k) (by omega) hk hm
    omega

end OMA.R_oeis_a090086_R1
