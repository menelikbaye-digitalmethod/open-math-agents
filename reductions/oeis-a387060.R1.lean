import OMAStatements.S_oeis_a387060

-- Reduction oeis-a387060.R1 of A387060: Numbers k such that 16 * 3^k + 1 is prime.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The target: `16 * 3 ^ k + 1` and `16 * 3 ^ k - 1` are both prime only for `k = 3`
(`433` and `431`).

Proved here, by small prime divisors whose multiplicative order of `3` divides `60`:
* `k = 0`: `16 - 1 = 15` is not prime.
* `k ≥ 1` and `k mod 60` outside `{3, 15, 21, 33, 45, 51}`: one of `5, 7, 11, 13, 31` divides
  `16 * 3 ^ k + 1` or `16 * 3 ^ k - 1`, and both numbers are at least `47`, so one is composite.
  The orders of `3` are `4, 6, 5, 3, 30`, so the residue of `16 * 3 ^ k` modulo each of these
  primes only depends on `k mod 60`. For example `k ≡ 0, 2 (mod 4)` is killed by `5`,
  `k ≡ 1, 4 (mod 6)` by `7`, `k ≡ 2 (mod 3)` by `13`, `k ≡ 2 (mod 5)` by `11`.

This removes 54 of the 60 residue classes. What is left:
* `H1`: `k ≡ 3, 15, 51 (mod 60)`, `k > 3` (the classes `k ≡ 3 (mod 12)`, which contain `k = 3`);
* `H2`: `k ≡ 21, 33, 45 (mod 60)` (the classes `k ≡ 9 (mod 12)`).
-/

namespace OMA.R_oeis_a387060_R1

/-- The surviving classes `k ≡ 3 (mod 12)` beyond `k = 3`. -/
def H1 : Prop := ∀ k : ℕ, 3 < k → (k % 60 = 3 ∨ k % 60 = 15 ∨ k % 60 = 51) →
    ¬ (Nat.Prime (16 * 3 ^ k + 1) ∧ Nat.Prime (16 * 3 ^ k - 1))

/-- The surviving classes `k ≡ 9 (mod 12)`. -/
def H2 : Prop := ∀ k : ℕ, (k % 60 = 21 ∨ k % 60 = 33 ∨ k % 60 = 45) →
    ¬ (Nat.Prime (16 * 3 ^ k + 1) ∧ Nat.Prime (16 * 3 ^ k - 1))

/-- When the order of `3` modulo `q` divides `60`, `16 * 3 ^ k mod q` only depends on `k mod 60`. -/
lemma pow_mod60 (q k : ℕ) (hq : 3 ^ 60 % q = 1) : 16 * 3 ^ k % q = 16 * 3 ^ (k % 60) % q := by
  have h1 : 1 % q = 1 := by rw [← hq, Nat.mod_mod]
  have h3 : 3 ^ k % q = 3 ^ (k % 60) % q := by
    conv_lhs => rw [← Nat.div_add_mod k 60, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod (3 ^ 60) (k / 60) q, hq, one_pow, h1, one_mul, Nat.mod_mod]
  rw [Nat.mul_mod, h3, ← Nat.mul_mod]

/-- A small divisor `q` of `16 * 3 ^ k + 1` or `16 * 3 ^ k - 1` (detected modulo `q`) makes one
of them composite, for `k ≥ 1`. -/
lemma kill (q k : ℕ) (hq : 3 ^ 60 % q = 1) (hq2 : 2 ≤ q) (hq47 : q < 47) (hk : 1 ≤ k)
    (h : 16 * 3 ^ (k % 60) % q = q - 1 ∨ 16 * 3 ^ (k % 60) % q = 1) :
    ¬ (Nat.Prime (16 * 3 ^ k + 1) ∧ Nat.Prime (16 * 3 ^ k - 1)) := by
  rintro ⟨hp, hm⟩
  rw [← pow_mod60 q k hq] at h
  have h3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have ht : 48 ≤ 16 * 3 ^ k := by omega
  generalize 16 * 3 ^ k = t at h hp hm ht
  rcases h with h | h
  · have hd : q ∣ t + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, h, Nat.mod_eq_of_lt (by omega : 1 < q), Nat.sub_add_cancel (by omega),
        Nat.mod_self]
    rcases hp.eq_one_or_self_of_dvd q hd with h' | h' <;> omega
  · have hd : q ∣ t - 1 := by
      have hmod : 1 ≡ t [MOD q] := by
        show 1 % q = t % q
        rw [h, Nat.mod_eq_of_lt (by omega : 1 < q)]
      exact (Nat.modEq_iff_dvd' (by omega)).1 hmod
    rcases hm.eq_one_or_self_of_dvd q hd with h' | h' <;> omega

/-- The residue table: every class modulo `60` is one of the six survivors or is killed by one of
`5, 7, 11, 13, 31`. -/
lemma table : ∀ m : ℕ, m < 60 → (m = 3 ∨ m = 15 ∨ m = 51) ∨ (m = 21 ∨ m = 33 ∨ m = 45) ∨
    (16 * 3 ^ m % 5 = 5 - 1 ∨ 16 * 3 ^ m % 5 = 1) ∨
    (16 * 3 ^ m % 7 = 7 - 1 ∨ 16 * 3 ^ m % 7 = 1) ∨
    (16 * 3 ^ m % 11 = 11 - 1 ∨ 16 * 3 ^ m % 11 = 1) ∨
    (16 * 3 ^ m % 13 = 13 - 1 ∨ 16 * 3 ^ m % 13 = 1) ∨
    (16 * 3 ^ m % 31 = 31 - 1 ∨ 16 * 3 ^ m % 31 = 1) := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387060.main := by
  intro h1 h2
  ext k
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    OMA.S_oeis_a387060.A387060, OMA.S_oeis_a387060.A385115]
  constructor
  · rintro ⟨hp, hm⟩
    by_contra hk3
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · norm_num at hm
    have hne : ¬ (Nat.Prime (16 * 3 ^ k + 1) ∧ Nat.Prime (16 * 3 ^ k - 1)) := by
      rcases table (k % 60) (Nat.mod_lt _ (by norm_num)) with h | h | h | h | h | h | h
      · exact h1 k (by omega) h
      · exact h2 k h
      · exact kill 5 k (by norm_num) (by norm_num) (by norm_num) hk1 h
      · exact kill 7 k (by norm_num) (by norm_num) (by norm_num) hk1 h
      · exact kill 11 k (by norm_num) (by norm_num) (by norm_num) hk1 h
      · exact kill 13 k (by norm_num) (by norm_num) (by norm_num) hk1 h
      · exact kill 31 k (by norm_num) (by norm_num) (by norm_num) hk1 h
    exact hne ⟨hp, hm⟩
  · rintro rfl
    norm_num

end OMA.R_oeis_a387060_R1
