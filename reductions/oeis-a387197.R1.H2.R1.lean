import OMAReductions.R_oeis_a387197_R1

/-!
Refine the four outstanding classes of the twin-prime exponent conjecture.
Each listed prime excludes a full exponent progression. The first component is
the prime, the second a period of the powers of 3, and the third the excluded
remainder. Modulo 110880 the exclusions remove 3434 of the 7392 original
classes for this step. The remaining classes split into two groups modulo 60.

Source: https://oeis.org/A387197
The mod-42 obstruction was recorded by @ilpoli in note 490198.
-/

namespace OMA.R_oeis_a387197_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, (k % 60 = 12 ∨ k % 60 = 24) →
    (∀ t ∈ [(23, 11, 9), (43, 42, 12), (89, 88, 52), (89, 88, 8),
      (113, 112, 108), (113, 112, 52), (127, 126, 18), (353, 352, 60),
      (353, 352, 236), (617, 616, 16), (617, 616, 324), (1051, 210, 156),
      (2113, 1056, 552), (2113, 1056, 24)], k % t.2.1 ≠ t.2.2) →
    (32 * 3 ^ k - 1).Prime → ¬ (32 * 3 ^ k + 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, (k % 60 = 36 ∨ k % 60 = 48) →
    (∀ t ∈ [(23, 11, 9), (43, 42, 12), (89, 88, 52), (89, 88, 8),
      (113, 112, 108), (113, 112, 52), (127, 126, 18), (353, 352, 60),
      (353, 352, 236), (617, 616, 16), (617, 616, 324), (1051, 210, 156),
      (2113, 1056, 552), (2113, 1056, 24)], k % t.2.1 ≠ t.2.2) →
    (32 * 3 ^ k - 1).Prime → ¬ (32 * 3 ^ k + 1).Prime

lemma excluded_remainder {k p d r : ℕ} (hp : p.Prime) (hsize : p + 1 < 32 * 3 ^ k)
    (period : 3 ^ d ≡ 1 [MOD p])
    (sign : (32 * 3 ^ r) % p = 1 ∨ (32 * 3 ^ r) % p = p - 1)
    (lower : (32 * 3 ^ k - 1).Prime) (upper : (32 * 3 ^ k + 1).Prime) :
    k % d ≠ r := by
  intro heq
  have eq := ((period.pow (k / d)).mul_right (3 ^ (k % d))).mul_left 32
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul, heq] at eq
  change (32 * 3 ^ k) % p = (32 * 3 ^ r) % p at eq
  have hp2 := hp.two_le
  rcases sign with h | h
  · have hd : p ∣ 32 * 3 ^ k - 1 := by
      apply (Nat.modEq_iff_dvd' (by omega)).mp
      change 1 % p = (32 * 3 ^ k) % p
      rw [eq, h, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have := (Nat.prime_dvd_prime_iff_eq hp lower).mp hd
    omega
  · have hd : p ∣ 32 * 3 ^ k + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, eq, h, Nat.mod_eq_of_lt (by omega : 1 < p),
        Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.mod_self]
    have := (Nat.prime_dvd_prime_iff_eq hp upper).mp hd
    omega

set_option maxHeartbeats 4000000 in
lemma certificate : ∀ t ∈ ([(23, 11, 9), (43, 42, 12), (89, 88, 52), (89, 88, 8),
      (113, 112, 108), (113, 112, 52), (127, 126, 18), (353, 352, 60),
      (353, 352, 236), (617, 616, 16), (617, 616, 324), (1051, 210, 156),
      (2113, 1056, 552), (2113, 1056, 24)] : List (ℕ × ℕ × ℕ)),
    t.1.Prime ∧ t.1 ≤ 2113 ∧ 3 ^ t.2.1 ≡ 1 [MOD t.1] ∧
      ((32 * 3 ^ t.2.2) % t.1 = 1 ∨ (32 * 3 ^ t.2.2) % t.1 = t.1 - 1) := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a387197_R1.H2 := by
  intro left right k hk hn lower upper
  have k12 : 12 ≤ k := by omega
  have minimum : 32 * 3 ^ 12 ≤ 32 * 3 ^ k :=
    Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide) k12)
  have bound : 17006112 ≤ 32 * 3 ^ k := minimum
  have survives : ∀ t ∈ ([(23, 11, 9), (43, 42, 12), (89, 88, 52), (89, 88, 8),
      (113, 112, 108), (113, 112, 52), (127, 126, 18), (353, 352, 60),
      (353, 352, 236), (617, 616, 16), (617, 616, 324), (1051, 210, 156),
      (2113, 1056, 552), (2113, 1056, 24)] : List (ℕ × ℕ × ℕ)), k % t.2.1 ≠ t.2.2 := by
    intro t ht
    obtain ⟨hp, hb, period, sign⟩ := certificate t ht
    exact excluded_remainder hp (by omega) period sign lower upper
  have split : (k % 60 = 12 ∨ k % 60 = 24) ∨ (k % 60 = 36 ∨ k % 60 = 48) := by
    omega
  exact split.elim (fun h => left k h survives lower upper)
    (fun h => right k h survives lower upper)

end OMA.R_oeis_a387197_R1_H2_R1
