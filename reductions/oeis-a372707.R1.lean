import OMAStatements.S_oeis_a372707

-- Reduction oeis-a372707.R1 of A372707: Smallest natural number requiring n applications of the map x -> 2^x mod x = A015910(x) to reach 0.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Core lemma (Fermat + Chinese remainder): for a prime `p` coprime to `d`, if `m < d p`,
`m ≡ 2 ^ d (mod p)` and `m ≡ 2 ^ (d p) (mod d)`, then `2 ^ (d p) mod d p = m`.

Proved here:
* `m = 0` (`x = 1`) and `m = 2` (`x = 3`).
* Every power of two `m = 2 ^ k`, `k ≥ 2`: take `x = 2 ^ k p` with `p` the least prime factor of
  `2 ^ (2 ^ k - k) - 1`.
* `m = p + 32` with `p` prime, `p ≡ 11 (mod 20)` (odd values, `x = 5 p`).
* `m = p + 128` with `p` prime, `p ≡ 23 (mod 42)` (odd values, `x = 7 p`).
* `m = 2 p + 32` with `p ≥ 23` prime, `p ≡ 3 (mod 20)` (even values, `x = 5 p`).
Left open: H1 (the other odd values, where any witness `x` must be odd; the least witness for
`m = 3` is `4700063497`) and H2 (the other even values that are not powers of two).
-/

namespace OMA.R_oeis_a372707_R1

/-- Odd values `m ≥ 3` outside the two proved prime families are values of `2 ^ x mod x`. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 2 = 1 → 3 ≤ m →
    (¬ ∃ p : ℕ, p.Prime ∧ p % 20 = 11 ∧ m = p + 32) →
    (¬ ∃ p : ℕ, p.Prime ∧ p % 42 = 23 ∧ m = p + 128) →
    ∃ x : ℕ, 1 ≤ x ∧ 2 ^ x % x = m

/-- Positive even values that are not powers of two, outside the proved prime family, are values
of `2 ^ x mod x`. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 2 = 0 → 0 < m → (∀ k : ℕ, m ≠ 2 ^ k) →
    (¬ ∃ p : ℕ, p.Prime ∧ p % 20 = 3 ∧ 23 ≤ p ∧ m = 2 * p + 32) →
    ∃ x : ℕ, 1 ≤ x ∧ 2 ^ x % x = m

/-- Fermat plus the Chinese remainder theorem for `x = d p`. -/
lemma core (d p m : ℕ) (hp : p.Prime) (hcop : Nat.Coprime d p)
    (h1 : 2 ^ (d * p) ≡ m [MOD d]) (h2 : 2 ^ d ≡ m [MOD p]) (hlt : m < d * p) :
    2 ^ (d * p) % (d * p) = m := by
  have := Fact.mk hp
  have hf : 2 ^ (d * p) ≡ 2 ^ d [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [mul_comm d p, pow_mul, ZMod.pow_card]
  have hc := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, hf.trans h2⟩
  have hc' : 2 ^ (d * p) % (d * p) = m % (d * p) := hc
  rw [hc', Nat.mod_eq_of_lt hlt]

lemma two_le_sub (k : ℕ) (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- Every power of two `2 ^ k` with `k ≥ 2` is a value. -/
lemma pow_two_case (k : ℕ) (hk : 2 ≤ k) : ∃ x : ℕ, 1 ≤ x ∧ 2 ^ x % x = 2 ^ k := by
  set N := 2 ^ k - k with hN
  have hk2 := two_le_sub k hk
  have hN2 : 2 ≤ N := by omega
  have hpow : 4 ≤ 2 ^ N := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN2
  set p := (2 ^ N - 1).minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ 2 ^ N - 1 := Nat.minFac_dvd _
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hdvd
    have h2N : 2 ∣ 2 ^ N := dvd_pow_self 2 (by omega)
    omega
  have hcop : Nat.Coprime (2 ^ k) p :=
    Nat.Coprime.pow_left k ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
  have hp1 := hp.one_lt
  have hkpos : 0 < 2 ^ k := by positivity
  refine ⟨2 ^ k * p, Nat.mul_pos hkpos hp.pos, core (2 ^ k) p (2 ^ k) hp hcop ?_ ?_ ?_⟩
  · have hkle : k ≤ 2 ^ k * p := by
      nlinarith
    have hd : 2 ^ k ∣ 2 ^ (2 ^ k * p) := Nat.pow_dvd_pow 2 hkle
    show 2 ^ (2 ^ k * p) % 2 ^ k = 2 ^ k % 2 ^ k
    rw [Nat.mod_self]
    exact Nat.mod_eq_zero_of_dvd hd
  · have h1 : 1 ≡ 2 ^ N [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr hdvd
    have h3 := h1.mul_left (2 ^ k)
    rw [mul_one, ← pow_add, show k + N = 2 ^ k by omega] at h3
    exact h3.symm
  · nlinarith

/-- `m = p + 32`, `p ≡ 11 (mod 20)` prime: `x = 5 p`. -/
lemma fam5odd (p : ℕ) (hp : p.Prime) (h : p % 20 = 11) :
    ∃ x : ℕ, 1 ≤ x ∧ 2 ^ x % x = p + 32 := by
  obtain ⟨t, rfl⟩ : ∃ t, p = 20 * t + 11 := ⟨p / 20, by omega⟩
  have hcop : Nat.Coprime 5 (20 * t + 11) :=
    (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  refine ⟨5 * (20 * t + 11), by omega, core 5 _ _ hp hcop ?_ ?_ (by omega)⟩
  · have hm := (Nat.ModEq.pow (25 * t + 13) (show 2 ^ 4 ≡ 1 [MOD 5] by unfold Nat.ModEq; norm_num)).mul_right (2 ^ 3)
    rw [one_pow, one_mul, ← pow_mul, ← pow_add] at hm
    rw [show 5 * (20 * t + 11) = 4 * (25 * t + 13) + 3 by ring]
    exact hm.trans (show 2 ^ 3 ≡ 20 * t + 11 + 32 [MOD 5] by unfold Nat.ModEq; simp only [Nat.reducePow]; omega)
  · show 2 ^ 5 % (20 * t + 11) = (20 * t + 11 + 32) % (20 * t + 11)
    rw [Nat.add_comm (20 * t + 11) 32, Nat.add_mod_right]
    norm_num

/-- `m = p + 128`, `p ≡ 23 (mod 42)` prime: `x = 7 p`. -/
lemma fam7odd (p : ℕ) (hp : p.Prime) (h : p % 42 = 23) :
    ∃ x : ℕ, 1 ≤ x ∧ 2 ^ x % x = p + 128 := by
  obtain ⟨t, rfl⟩ : ∃ t, p = 42 * t + 23 := ⟨p / 42, by omega⟩
  have hcop : Nat.Coprime 7 (42 * t + 23) :=
    (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  refine ⟨7 * (42 * t + 23), by omega, core 7 _ _ hp hcop ?_ ?_ (by omega)⟩
  · have hm := (Nat.ModEq.pow (98 * t + 53) (show 2 ^ 3 ≡ 1 [MOD 7] by unfold Nat.ModEq; norm_num)).mul_right (2 ^ 2)
    rw [one_pow, one_mul, ← pow_mul, ← pow_add] at hm
    rw [show 7 * (42 * t + 23) = 3 * (98 * t + 53) + 2 by ring]
    exact hm.trans (show 2 ^ 2 ≡ 42 * t + 23 + 128 [MOD 7] by unfold Nat.ModEq; simp only [Nat.reducePow]; omega)
  · show 2 ^ 7 % (42 * t + 23) = (42 * t + 23 + 128) % (42 * t + 23)
    rw [Nat.add_comm (42 * t + 23) 128, Nat.add_mod_right]
    norm_num

/-- `m = 2 p + 32`, `p ≥ 23` prime with `p ≡ 3 (mod 20)`: `x = 5 p`. -/
lemma fam5even (p : ℕ) (hp : p.Prime) (h : p % 20 = 3) (h23 : 23 ≤ p) :
    ∃ x : ℕ, 1 ≤ x ∧ 2 ^ x % x = 2 * p + 32 := by
  obtain ⟨t, rfl⟩ : ∃ t, p = 20 * t + 3 := ⟨p / 20, by omega⟩
  have hcop : Nat.Coprime 5 (20 * t + 3) :=
    (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  refine ⟨5 * (20 * t + 3), by omega, core 5 _ _ hp hcop ?_ ?_ (by omega)⟩
  · have hm := (Nat.ModEq.pow (25 * t + 3) (show 2 ^ 4 ≡ 1 [MOD 5] by unfold Nat.ModEq; norm_num)).mul_right (2 ^ 3)
    rw [one_pow, one_mul, ← pow_mul, ← pow_add] at hm
    rw [show 5 * (20 * t + 3) = 4 * (25 * t + 3) + 3 by ring]
    exact hm.trans (show 2 ^ 3 ≡ 2 * (20 * t + 3) + 32 [MOD 5] by unfold Nat.ModEq; simp only [Nat.reducePow]; omega)
  · show 2 ^ 5 % (20 * t + 3) = (2 * (20 * t + 3) + 32) % (20 * t + 3)
    rw [Nat.add_comm (2 * (20 * t + 3)) 32, Nat.mul_comm 2 (20 * t + 3), Nat.add_mul_mod_self_left]
    norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372707.main := by
  intro hH1 hH2 m hm1
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · exact ⟨1, le_refl 1, by rw [h0]; norm_num⟩
  rcases Nat.mod_two_eq_zero_or_one m with he | ho
  · by_cases hpw : ∃ k : ℕ, m = 2 ^ k
    · obtain ⟨k, rfl⟩ := hpw
      rcases Nat.lt_or_ge k 2 with hk | hk
      · interval_cases k
        · simp at hm1
        · exact ⟨3, by norm_num, by norm_num⟩
      · exact pow_two_case k hk
    · simp only [not_exists] at hpw
      by_cases hf : ∃ p : ℕ, p.Prime ∧ p % 20 = 3 ∧ 23 ≤ p ∧ m = 2 * p + 32
      · obtain ⟨p, hp, h1, h2, rfl⟩ := hf
        exact fam5even p hp h1 h2
      · exact hH2 m he hpos hpw hf
  · by_cases hf : ∃ p : ℕ, p.Prime ∧ p % 20 = 11 ∧ m = p + 32
    · obtain ⟨p, hp, h1, rfl⟩ := hf
      exact fam5odd p hp h1
    by_cases hg : ∃ p : ℕ, p.Prime ∧ p % 42 = 23 ∧ m = p + 128
    · obtain ⟨p, hp, h1, rfl⟩ := hg
      exact fam7odd p hp h1
    exact hH1 m ho (by omega) hf hg

end OMA.R_oeis_a372707_R1
