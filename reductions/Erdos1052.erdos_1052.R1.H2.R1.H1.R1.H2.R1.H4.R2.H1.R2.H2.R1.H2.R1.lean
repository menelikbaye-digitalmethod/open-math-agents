import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R2.H2.R1.H2.R1
-- Credit: @muhuuh

/-! More classes of the least prime factor `d` of `a / 8` (`a = v₂(n)`) in the 257 case.

`main` excludes 70 more odd primes `d` (179 and primes from 1213 to 2477): if
`a ≡ 8 d (mod 16 d)` then `2 ^ (8 d) + 1 ∣ 2 ^ a + 1`. A prime `p ∣ 2 ^ (8 d) + 1` is then a simple
prime of `n`, and so is every odd prime `q ≠ 257` of `p + 1` (repeatedly). Each certificate ends in a
contradiction with unitary perfection: an odd square in some `p + 1`, one odd prime dividing
`p + 1` and `p' + 1` for two members `p ≠ p'`, or a prime dividing both `2 ^ a + 1` and some `p + 1`.
Besides the root and successor steps of the parent, the certificates use these two collision tests.

The remaining work is split by the class `a ≡ 104 (mod 208)` (least prime factor `13`, the smallest
class without a known certificate: the cofactor of `2 ^ 104 + 1` by `257` is a 29-digit prime):
* `H1`: a uniform bound on `a` in that single class;
* `H2`: the bound by the least prime factor for all other classes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Certificates for block 1 of the new classes. -/
theorem exclude_block1 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) :
    ∀ d ∈ ({179, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1319, 1321, 1427, 1453, 1471, 1483, 1499, 1511, 1523, 1553} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz : (257 : ℕ).Prime := by norm_num
  have hzmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn hzmem (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨successor, root, collide, rootFree, _, noSquare, _, _⟩ := facts hP hK balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have lift (d c : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d)
      (hd : c ∣ 1 + 2 ^ (8 * d)) : c ∣ 2 ^ padicValNat 2 n + 1 := by
    have hmod : padicValNat 2 n % (2 * (8 * d)) = 8 * d := by
      simpa only [← Nat.mul_assoc] using bad
    have hpow := one_add_pow_dvd_of_odd_mul (z := 2) hmod
    rw [add_comm (2 ^ padicValNat 2 n) 1]
    exact hd.trans hpow
  have start (d p : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d)
      (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257) (hd : p ∣ 1 + 2 ^ (8 * d)) : p ∈ P :=
    root p hp hp2 (by simpa only [Finset.mem_singleton] using hpz) (lift d p bad hd)
  have follow (q p : ℕ) (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqz : q ≠ 257) (hd : q ∣ p + 1) : q ∈ P :=
    successor q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  have stop (q p : ℕ) (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqz : q ≠ 257) (hd : q * q ∣ p + 1) : False :=
    noSquare q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  have col (c p p' : ℕ) (hp : p ∈ P) (hp' : p' ∈ P) (hc : c.Prime) (hc2 : c ≠ 2)
      (hcz : c ≠ 257) (hd : c ∣ p + 1) (hd' : c ∣ p' + 1) : p = p' :=
    collide c hc hc2 (by simpa only [Finset.mem_singleton] using hcz) p hp p' hp' hd hd'
  have rcol (d c p : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d) (hp : p ∈ P)
      (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ 257) (hd : c ∣ 1 + 2 ^ (8 * d))
      (hd' : c ∣ p + 1) : False :=
    rootFree c hc hc2 (by simpa only [Finset.mem_singleton] using hcz) (lift d c bad hd) p hp hd'
  clear_value P
  intro d hd bad
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- d = 179
    have h6925153 := start 179 6925153 bad (by norm_num) (by decide) (by decide) (by decide)
    have h17 := follow 17 6925153 h6925153 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 17 h17 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1213
    have h28374497 := start 1213 28374497 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 28374497 h28374497 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1223
    have h2152481 := start 1223 2152481 bad (by norm_num) (by decide) (by decide) (by decide)
    have h18002561 := start 1223 18002561 bad (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 2152481 18002561 h2152481 h18002561 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1229
    have h3539521 := start 1229 3539521 bad (by norm_num) (by decide) (by decide) (by decide)
    have h252823 := follow 252823 3539521 h3539521 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 13 252823 h252823 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1237
    have h8035553 := start 1237 8035553 bad (by norm_num) (by decide) (by decide) (by decide)
    have h1339259 := follow 1339259 8035553 h8035553 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 8035553 1339259 h8035553 h1339259 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1283
    have h41057 := start 1283 41057 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 41057 h41057 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1289
    have h15014273 := start 1289 15014273 bad (by norm_num) (by decide) (by decide) (by decide)
    have h11 := follow 11 15014273 h15014273 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 15014273 11 h15014273 h11 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1303
    have h875617 := start 1303 875617 bad (by norm_num) (by decide) (by decide) (by decide)
    have h437809 := follow 437809 875617 h875617 (by norm_num) (by decide) (by decide) (by decide)
    have h5 := follow 5 437809 h437809 (by norm_num) (by decide) (by decide) (by decide)
    have h43781 := follow 43781 437809 h437809 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 5 43781 h5 h43781 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1319
    have h7892897 := start 1319 7892897 bad (by norm_num) (by decide) (by decide) (by decide)
    have h47 := follow 47 7892897 h7892897 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 7892897 47 h7892897 h47 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1321
    have h253633 := start 1321 253633 bad (by norm_num) (by decide) (by decide) (by decide)
    have h4373 := follow 4373 253633 h253633 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 4373 h4373 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1427
    have h867617 := start 1427 867617 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 867617 h867617 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1453
    have h511457 := start 1453 511457 bad (by norm_num) (by decide) (by decide) (by decide)
    have h85243 := follow 85243 511457 h511457 (by norm_num) (by decide) (by decide) (by decide)
    have h101 := follow 101 85243 h85243 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 511457 101 h511457 h101 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1471
    have h6590081 := start 1471 6590081 bad (by norm_num) (by decide) (by decide) (by decide)
    have h479 := follow 479 6590081 h6590081 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 6590081 479 h6590081 h479 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1483
    have h379649 := start 1483 379649 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 5 379649 h379649 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1499
    have h47969 := start 1499 47969 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 47969 h47969 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1511
    have h6237409 := start 1511 6237409 bad (by norm_num) (by decide) (by decide) (by decide)
    have h48353 := start 1511 48353 bad (by norm_num) (by decide) (by decide) (by decide)
    have h8059 := follow 8059 48353 h48353 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 5 6237409 8059 h6237409 h8059 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1523
    have h5897057 := start 1523 5897057 bad (by norm_num) (by decide) (by decide) (by decide)
    have h982843 := follow 982843 5897057 h5897057 (by norm_num) (by decide) (by decide) (by decide)
    have h245711 := follow 245711 982843 h982843 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 5897057 245711 h5897057 h245711 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1553
    have h49697 := start 1553 49697 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 49697 h49697 (by norm_num) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Certificates for block 2 of the new classes. -/
theorem exclude_block2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) :
    ∀ d ∈ ({1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741, 1759, 1777, 1787, 1789, 1831, 1871} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz : (257 : ℕ).Prime := by norm_num
  have hzmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn hzmem (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨successor, root, collide, rootFree, _, noSquare, _, _⟩ := facts hP hK balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have lift (d c : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d)
      (hd : c ∣ 1 + 2 ^ (8 * d)) : c ∣ 2 ^ padicValNat 2 n + 1 := by
    have hmod : padicValNat 2 n % (2 * (8 * d)) = 8 * d := by
      simpa only [← Nat.mul_assoc] using bad
    have hpow := one_add_pow_dvd_of_odd_mul (z := 2) hmod
    rw [add_comm (2 ^ padicValNat 2 n) 1]
    exact hd.trans hpow
  have start (d p : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d)
      (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257) (hd : p ∣ 1 + 2 ^ (8 * d)) : p ∈ P :=
    root p hp hp2 (by simpa only [Finset.mem_singleton] using hpz) (lift d p bad hd)
  have follow (q p : ℕ) (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqz : q ≠ 257) (hd : q ∣ p + 1) : q ∈ P :=
    successor q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  have stop (q p : ℕ) (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqz : q ≠ 257) (hd : q * q ∣ p + 1) : False :=
    noSquare q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  have col (c p p' : ℕ) (hp : p ∈ P) (hp' : p' ∈ P) (hc : c.Prime) (hc2 : c ≠ 2)
      (hcz : c ≠ 257) (hd : c ∣ p + 1) (hd' : c ∣ p' + 1) : p = p' :=
    collide c hc hc2 (by simpa only [Finset.mem_singleton] using hcz) p hp p' hp' hd hd'
  have rcol (d c p : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d) (hp : p ∈ P)
      (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ 257) (hd : c ∣ 1 + 2 ^ (8 * d))
      (hd' : c ∣ p + 1) : False :=
    rootFree c hc hc2 (by simpa only [Finset.mem_singleton] using hcz) (lift d c bad hd) p hp hd'
  clear_value P
  intro d hd bad
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- d = 1559
    have h498881 := start 1559 498881 bad (by norm_num) (by decide) (by decide) (by decide)
    have h17 := follow 17 498881 h498881 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 17 h17 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1567
    have h702017 := start 1567 702017 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 702017 h702017 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1571
    have h50273 := start 1571 50273 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 50273 h50273 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1583
    have h303937 := start 1583 303937 bad (by norm_num) (by decide) (by decide) (by decide)
    exact rcol 1583 151969 303937 bad h303937 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- d = 1621
    have h414977 := start 1621 414977 bad (by norm_num) (by decide) (by decide) (by decide)
    have h69163 := follow 69163 414977 h414977 (by norm_num) (by decide) (by decide) (by decide)
    have h17291 := follow 17291 69163 h69163 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 414977 17291 h414977 h17291 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1627
    have h11714401 := start 1627 11714401 bad (by norm_num) (by decide) (by decide) (by decide)
    have h419 := follow 419 11714401 h11714401 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 7 11714401 419 h11714401 h419 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1657
    have h159073 := start 1657 159073 bad (by norm_num) (by decide) (by decide) (by decide)
    have h79537 := follow 79537 159073 h159073 (by norm_num) (by decide) (by decide) (by decide)
    have h39769 := follow 39769 79537 h79537 (by norm_num) (by decide) (by decide) (by decide)
    have h5 := follow 5 39769 h39769 (by norm_num) (by decide) (by decide) (by decide)
    have h41 := follow 41 39769 h39769 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 5 41 h5 h41 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1667
    have h160033 := start 1667 160033 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 7 160033 h160033 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1693
    have h162529 := start 1693 162529 bad (by norm_num) (by decide) (by decide) (by decide)
    have h16253 := follow 16253 162529 h162529 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 16253 h16253 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1721
    have h55073 := start 1721 55073 bad (by norm_num) (by decide) (by decide) (by decide)
    have h6002849 := start 1721 6002849 bad (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 55073 6002849 h55073 h6002849 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1733
    have h55457 := start 1733 55457 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 55457 h55457 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1741
    have h14707969 := start 1741 14707969 bad (by norm_num) (by decide) (by decide) (by decide)
    have h1470797 := follow 1470797 14707969 h14707969 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 1470797 h1470797 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1759
    have h112577 := start 1759 112577 bad (by norm_num) (by decide) (by decide) (by decide)
    have h29 := follow 29 112577 h112577 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 112577 29 h112577 h29 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1777
    have h2160833 := start 1777 2160833 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 13 2160833 h2160833 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1787
    have h29850049 := start 1787 29850049 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 5 29850049 h29850049 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1789
    have h2690657 := start 1789 2690657 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 2690657 h2690657 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1831
    have h644513 := start 1831 644513 bad (by norm_num) (by decide) (by decide) (by decide)
    have h8263 := follow 8263 644513 h644513 (by norm_num) (by decide) (by decide) (by decide)
    have h1033 := follow 1033 8263 h8263 (by norm_num) (by decide) (by decide) (by decide)
    have h11 := follow 11 1033 h1033 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 644513 11 h644513 h11 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1871
    have h1077697 := start 1871 1077697 bad (by norm_num) (by decide) (by decide) (by decide)
    have h17 := follow 17 1077697 h1077697 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 17 h17 (by norm_num) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Certificates for block 3 of the new classes. -/
theorem exclude_block3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) :
    ∀ d ∈ ({1873, 1879, 1907, 1913, 1933, 1951, 1993, 2003, 2029, 2063, 2081, 2089, 2099, 2137, 2207, 2243, 2269, 2281} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz : (257 : ℕ).Prime := by norm_num
  have hzmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn hzmem (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨successor, root, collide, rootFree, _, noSquare, _, _⟩ := facts hP hK balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have lift (d c : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d)
      (hd : c ∣ 1 + 2 ^ (8 * d)) : c ∣ 2 ^ padicValNat 2 n + 1 := by
    have hmod : padicValNat 2 n % (2 * (8 * d)) = 8 * d := by
      simpa only [← Nat.mul_assoc] using bad
    have hpow := one_add_pow_dvd_of_odd_mul (z := 2) hmod
    rw [add_comm (2 ^ padicValNat 2 n) 1]
    exact hd.trans hpow
  have start (d p : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d)
      (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257) (hd : p ∣ 1 + 2 ^ (8 * d)) : p ∈ P :=
    root p hp hp2 (by simpa only [Finset.mem_singleton] using hpz) (lift d p bad hd)
  have follow (q p : ℕ) (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqz : q ≠ 257) (hd : q ∣ p + 1) : q ∈ P :=
    successor q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  have stop (q p : ℕ) (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqz : q ≠ 257) (hd : q * q ∣ p + 1) : False :=
    noSquare q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  have col (c p p' : ℕ) (hp : p ∈ P) (hp' : p' ∈ P) (hc : c.Prime) (hc2 : c ≠ 2)
      (hcz : c ≠ 257) (hd : c ∣ p + 1) (hd' : c ∣ p' + 1) : p = p' :=
    collide c hc hc2 (by simpa only [Finset.mem_singleton] using hcz) p hp p' hp' hd hd'
  have rcol (d c p : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d) (hp : p ∈ P)
      (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ 257) (hd : c ∣ 1 + 2 ^ (8 * d))
      (hd' : c ∣ p + 1) : False :=
    rootFree c hc hc2 (by simpa only [Finset.mem_singleton] using hcz) (lift d c bad hd) p hp hd'
  clear_value P
  intro d hd bad
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- d = 1873
    have h1078849 := start 1873 1078849 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 5 1078849 h1078849 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1879
    have h3547553 := start 1879 3547553 bad (by norm_num) (by decide) (by decide) (by decide)
    have h591259 := follow 591259 3547553 h3547553 (by norm_num) (by decide) (by decide) (by decide)
    have h27779137 := start 1879 27779137 bad (by norm_num) (by decide) (by decide) (by decide)
    have h67 := follow 67 27779137 h27779137 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 17 591259 67 h591259 h67 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1907
    have h2440961 := start 1907 2440961 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 2440961 h2440961 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 1913
    have h1346753 := start 1913 1346753 bad (by norm_num) (by decide) (by decide) (by decide)
    have h1163 := follow 1163 1346753 h1346753 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 1346753 1163 h1346753 h1163 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1933
    have h185569 := start 1933 185569 bad (by norm_num) (by decide) (by decide) (by decide)
    have h5 := follow 5 185569 h185569 (by norm_num) (by decide) (by decide) (by decide)
    have h11 := follow 11 185569 h185569 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 5 11 h5 h11 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1951
    have h8990209 := start 1951 8990209 bad (by norm_num) (by decide) (by decide) (by decide)
    have h5 := follow 5 8990209 h8990209 (by norm_num) (by decide) (by decide) (by decide)
    have h491 := follow 491 8990209 h8990209 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 5 491 h5 h491 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 1993
    have h765313 := start 1993 765313 bad (by norm_num) (by decide) (by decide) (by decide)
    have h43 := follow 43 765313 h765313 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 11 765313 43 h765313 h43 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2003
    have h1025537 := start 2003 1025537 bad (by norm_num) (by decide) (by decide) (by decide)
    have h59 := follow 59 1025537 h1025537 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 1025537 59 h1025537 h59 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2029
    have h324641 := start 2029 324641 bad (by norm_num) (by decide) (by decide) (by decide)
    have h887 := follow 887 324641 h324641 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 324641 887 h324641 h887 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2063
    have h7591841 := start 2063 7591841 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 7591841 h7591841 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 2081
    have h13384993 := start 2081 13384993 bad (by norm_num) (by decide) (by decide) (by decide)
    have h30841 := follow 30841 13384993 h13384993 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 7 13384993 30841 h13384993 h30841 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2089
    have h2339681 := start 2089 2339681 bad (by norm_num) (by decide) (by decide) (by decide)
    have h12834817 := start 2089 12834817 bad (by norm_num) (by decide) (by decide) (by decide)
    have h191 := follow 191 12834817 h12834817 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 2339681 191 h2339681 h191 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2099
    have h67169 := start 2099 67169 bad (by norm_num) (by decide) (by decide) (by decide)
    have h5 := follow 5 67169 h67169 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 67169 5 h67169 h5 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2137
    have h2256673 := start 2137 2256673 bad (by norm_num) (by decide) (by decide) (by decide)
    have h359 := follow 359 2256673 h2256673 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 359 h359 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 2207
    have h211873 := start 2207 211873 bad (by norm_num) (by decide) (by decide) (by decide)
    have h29 := follow 29 211873 h211873 (by norm_num) (by decide) (by decide) (by decide)
    have h281 := follow 281 211873 h211873 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 29 281 h29 h281 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2243
    have h215329 := start 2243 215329 bad (by norm_num) (by decide) (by decide) (by decide)
    have h5 := follow 5 215329 h215329 (by norm_num) (by decide) (by decide) (by decide)
    have h353 := follow 353 215329 h215329 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 5 353 h5 h353 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2269
    have h21782401 := start 2269 21782401 bad (by norm_num) (by decide) (by decide) (by decide)
    have h10891201 := follow 10891201 21782401 h21782401 (by norm_num) (by decide) (by decide) (by decide)
    have h191 := follow 191 10891201 h10891201 (by norm_num) (by decide) (by decide) (by decide)
    have h4073 := follow 4073 10891201 h10891201 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 191 4073 h191 h4073 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2281
    have h364961 := start 2281 364961 bad (by norm_num) (by decide) (by decide) (by decide)
    have h4679 := follow 4679 364961 h364961 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 4679 h4679 (by norm_num) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Certificates for block 4 of the new classes. -/
theorem exclude_block4 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) :
    ∀ d ∈ ({2293, 2297, 2309, 2311, 2339, 2347, 2371, 2381, 2393, 2399, 2411, 2417, 2459, 2467, 2473, 2477} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz : (257 : ℕ).Prime := by norm_num
  have hzmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn hzmem (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨successor, root, collide, rootFree, _, noSquare, _, _⟩ := facts hP hK balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have lift (d c : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d)
      (hd : c ∣ 1 + 2 ^ (8 * d)) : c ∣ 2 ^ padicValNat 2 n + 1 := by
    have hmod : padicValNat 2 n % (2 * (8 * d)) = 8 * d := by
      simpa only [← Nat.mul_assoc] using bad
    have hpow := one_add_pow_dvd_of_odd_mul (z := 2) hmod
    rw [add_comm (2 ^ padicValNat 2 n) 1]
    exact hd.trans hpow
  have start (d p : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d)
      (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257) (hd : p ∣ 1 + 2 ^ (8 * d)) : p ∈ P :=
    root p hp hp2 (by simpa only [Finset.mem_singleton] using hpz) (lift d p bad hd)
  have follow (q p : ℕ) (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqz : q ≠ 257) (hd : q ∣ p + 1) : q ∈ P :=
    successor q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  have stop (q p : ℕ) (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqz : q ≠ 257) (hd : q * q ∣ p + 1) : False :=
    noSquare q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  have col (c p p' : ℕ) (hp : p ∈ P) (hp' : p' ∈ P) (hc : c.Prime) (hc2 : c ≠ 2)
      (hcz : c ≠ 257) (hd : c ∣ p + 1) (hd' : c ∣ p' + 1) : p = p' :=
    collide c hc hc2 (by simpa only [Finset.mem_singleton] using hcz) p hp p' hp' hd hd'
  have rcol (d c p : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d) (hp : p ∈ P)
      (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ 257) (hd : c ∣ 1 + 2 ^ (8 * d))
      (hd' : c ∣ p + 1) : False :=
    rootFree c hc hc2 (by simpa only [Finset.mem_singleton] using hcz) (lift d c bad hd) p hp hd'
  clear_value P
  intro d hd bad
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- d = 2293
    have h11593409 := start 2293 11593409 bad (by norm_num) (by decide) (by decide) (by decide)
    have h5 := follow 5 11593409 h11593409 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 11593409 5 h11593409 h5 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2297
    have h4189729 := start 2297 4189729 bad (by norm_num) (by decide) (by decide) (by decide)
    have h5 := follow 5 4189729 h4189729 (by norm_num) (by decide) (by decide) (by decide)
    have h3299 := follow 3299 4189729 h4189729 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 5 3299 h5 h3299 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2309
    have h3324961 := start 2309 3324961 bad (by norm_num) (by decide) (by decide) (by decide)
    have h17 := follow 17 3324961 h3324961 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 17 h17 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 2311
    have h2218561 := start 2311 2218561 bad (by norm_num) (by decide) (by decide) (by decide)
    have h1109281 := follow 1109281 2218561 h2218561 (by norm_num) (by decide) (by decide) (by decide)
    have h554641 := follow 554641 1109281 h1109281 (by norm_num) (by decide) (by decide) (by decide)
    have h17 := follow 17 554641 h554641 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 17 h17 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 2339
    have h3667553 := start 2339 3667553 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 3667553 h3667553 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 2347
    have h600833 := start 2347 600833 bad (by norm_num) (by decide) (by decide) (by decide)
    have h7703 := follow 7703 600833 h600833 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 7703 h7703 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 2371
    have h3641857 := start 2371 3641857 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 11 3641857 h3641857 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 2381
    have h457153 := start 2381 457153 bad (by norm_num) (by decide) (by decide) (by decide)
    have h228577 := follow 228577 457153 h457153 (by norm_num) (by decide) (by decide) (by decide)
    have h29 := follow 29 228577 h228577 (by norm_num) (by decide) (by decide) (by decide)
    have h563 := follow 563 228577 h228577 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 29 563 h29 h563 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2393
    have h918913 := start 2393 918913 bad (by norm_num) (by decide) (by decide) (by decide)
    have h53 := follow 53 918913 h918913 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 53 h53 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 2399
    have h18424321 := start 2399 18424321 bad (by norm_num) (by decide) (by decide) (by decide)
    have h1997 := follow 1997 18424321 h18424321 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 1997 h1997 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 2411
    have h77153 := start 2411 77153 bad (by norm_num) (by decide) (by decide) (by decide)
    have h11 := follow 11 77153 h77153 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 77153 11 h77153 h11 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2417
    have h3016417 := start 2417 3016417 bad (by norm_num) (by decide) (by decide) (by decide)
    have h233 := follow 233 3016417 h3016417 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 233 h233 (by norm_num) (by decide) (by decide) (by decide)
  · -- d = 2459
    have h1495073 := start 2459 1495073 bad (by norm_num) (by decide) (by decide) (by decide)
    have h35597 := follow 35597 1495073 h1495073 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 1495073 35597 h1495073 h35597 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2467
    have h157889 := start 2467 157889 bad (by norm_num) (by decide) (by decide) (by decide)
    have h5 := follow 5 157889 h157889 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 157889 5 h157889 h5 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2473
    have h2057537 := start 2473 2057537 bad (by norm_num) (by decide) (by decide) (by decide)
    have h48989 := follow 48989 2057537 h2057537 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 3 2057537 48989 h2057537 h48989 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · -- d = 2477
    have h21639073 := start 2477 21639073 bad (by norm_num) (by decide) (by decide) (by decide)
    have h1021 := follow 1021 21639073 h21639073 (by norm_num) (by decide) (by decide) (by decide)
    have h10597 := follow 10597 21639073 h21639073 (by norm_num) (by decide) (by decide) (by decide)
    exact absurd (col 7 1021 10597 h1021 h10597 (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- The single class `a ≡ 104 (mod 208)` (least prime factor `13` of `a / 8`). -/
def H1 : Prop :=
  ∃ A : ℕ,
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    8 < padicValNat 2 n →
    (∀ d ∈ ({3, 11, 29, 37, 53, 103, 113, 227, 239, 263, 277, 419} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    (1024 ∣ n.factorization 257) →
    (∀ d ∈ ({5, 7, 17, 19, 31, 43, 47, 67, 89, 97, 101, 107,
        131, 163, 173, 191, 193, 211, 223, 229, 233, 317, 331, 353,
        359, 373, 383, 389, 397, 409, 443, 449, 457, 463, 479, 487,
        503, 523, 547, 571, 587, 613, 673, 701, 739, 751, 757, 769,
        821, 827, 863, 881, 907, 941, 953, 991, 1019, 1091, 1151, 1163,
        1193} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    (∀ d ∈ ({179, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1319, 1321, 1427, 1453, 1471, 1483, 1499, 1511, 1523, 1553} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    (∀ d ∈ ({1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741, 1759, 1777, 1787, 1789, 1831, 1871} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    (∀ d ∈ ({1873, 1879, 1907, 1913, 1933, 1951, 1993, 2003, 2029, 2063, 2081, 2089, 2099, 2137, 2207, 2243, 2269, 2281} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    (∀ d ∈ ({2293, 2297, 2309, 2311, 2339, 2347, 2371, 2381, 2393, 2399, 2411, 2417, 2459, 2467, 2473, 2477} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    padicValNat 2 n % 208 = 104 →
    padicValNat 2 n ≤ A

/-- All other classes, with the new certificates as hypotheses. -/
def H2 : Prop :=
  ∃ B : ℕ → ℕ,
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    8 < padicValNat 2 n →
    (∀ d ∈ ({3, 11, 29, 37, 53, 103, 113, 227, 239, 263, 277, 419} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    (1024 ∣ n.factorization 257) →
    (∀ d ∈ ({5, 7, 17, 19, 31, 43, 47, 67, 89, 97, 101, 107,
        131, 163, 173, 191, 193, 211, 223, 229, 233, 317, 331, 353,
        359, 373, 383, 389, 397, 409, 443, 449, 457, 463, 479, 487,
        503, 523, 547, 571, 587, 613, 673, 701, 739, 751, 757, 769,
        821, 827, 863, 881, 907, 941, 953, 991, 1019, 1091, 1151, 1163,
        1193} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    (∀ d ∈ ({179, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1319, 1321, 1427, 1453, 1471, 1483, 1499, 1511, 1523, 1553} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    (∀ d ∈ ({1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741, 1759, 1777, 1787, 1789, 1831, 1871} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    (∀ d ∈ ({1873, 1879, 1907, 1913, 1933, 1951, 1993, 2003, 2029, 2063, 2081, 2089, 2099, 2137, 2207, 2243, 2269, 2281} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    (∀ d ∈ ({2293, 2297, 2309, 2311, 2339, 2347, 2371, 2381, 2393, 2399, 2411, 2417, 2459, 2467, 2473, 2477} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    padicValNat 2 n % 208 ≠ 104 →
    padicValNat 2 n ≤ B (padicValNat 2 n / 8).minFac

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨fun m => max A (B m), ?_⟩
  intro n hn hs ha he hl hold h1024 hnew
  have hb1 := exclude_block1 hn hs
  have hb2 := exclude_block2 hn hs
  have hb3 := exclude_block3 hn hs
  have hb4 := exclude_block4 hn hs
  by_cases h13 : padicValNat 2 n % 208 = 104
  · exact (hA n hn hs ha he hl hold h1024 hnew hb1 hb2 hb3 hb4 h13).trans (le_max_left _ _)
  · exact (hB n hn hs ha he hl hold h1024 hnew hb1 hb2 hb3 hb4 h13).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R1_H2_R1
