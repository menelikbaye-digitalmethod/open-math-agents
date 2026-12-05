import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2

/-!
# Reduction of step H2 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R3.H1.R2` (the class a = 6 mod 16, a = padicValNat 2 n)

Write a = 2m with m odd.  For every odd prime q dividing a, 2^(2q) + 1 divides 2^a + 1, so every
odd prime c (other than 11) dividing 2^(2q) + 1 is a simple prime of n, and so is every odd prime
(other than 11) dividing c + 1 for such a simple prime c (unitary perfect closure).  The simple
primes obey three exclusions: the only one that is 2 mod 3 is 5 (3 has the supplier 5 since
5 divides 2^a + 1), none is 4 mod 5 (5 divides 2^a + 1 and is simple), and none is 13 or 12 mod 13
(13 does not divide n).
* If q = 5 or 7 (mod 8), then 2q = 10 or 14 (mod 16), and the Aurifeuillean factor of 2^(2q) + 1
  that is 2 mod 3 is prime to 5 and 11, so it has a simple prime 2 mod 3 other than 5.
* If q < 131 and q = 1 or 3 (mod 8), an explicit chain of at most two primes reaches an
  excluded prime (for example q = 11: 397 | 2^22 + 1, 199 | 398, 199 = 4 mod 5).

Hence every odd prime q dividing a satisfies q ≥ 131 and q = 1 or 3 (mod 8).  H1 is the step with
this premise and all such q = 3 (mod 8); H2 is the step with this premise and some q = 1 (mod 8).
`main` splits on the existence of a prime factor q = 1 (mod 8) of a.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R3.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R3.H1.R2.H2
-- Credit: @usjpin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts five_dvd_two_pow_add_one prime_dvd_prime_pow exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Open part 1: every odd prime factor q of a = padicValNat 2 n has q ≥ 131 and q = 3 (mod 8). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    12 ≤ padicValNat 2 n → 127 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 77977≤p) →
    223 ∣ n →
    padicValNat 2 n % 16 = 6 →
    2 ^ padicValNat 2 n ≡ 64 [MOD 257] →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n → 131 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3)) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n → q % 8 = 3) →
    padicValNat 2 n ≤ A

/-- Open part 2: every odd prime factor q of a has q ≥ 131 and q = 1, 3 (mod 8), and some q = 1 (mod 8). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    12 ≤ padicValNat 2 n → 127 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 77977≤p) →
    223 ∣ n →
    padicValNat 2 n % 16 = 6 →
    2 ^ padicValNat 2 n ≡ 64 [MOD 257] →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n → 131 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3)) →
    (∃ q : ℕ, q.Prime ∧ q ∣ padicValNat 2 n ∧ q % 8 = 1) →
    padicValNat 2 n ≤ A

theorem closed_of {n D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11)
    (hm : padicValNat 2 n % 4 = 2) (h13 : ¬ 13 ∣ n) (hD : D ∣ 2 ^ padicValNat 2 n + 1) :
    ∃ P : Finset ℕ, (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ D → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P := by
  classical
  obtain ⟨hzn, hsimp⟩ := simple_of_unique_repeated hn.2.ne' hu
  have hzf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn.2.ne'⟩
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzf (by decide) hsimp
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2 ^ n.factorization 2 + 1) * (1 + 11 ^ n.factorization 11) *
      ∏ p ∈ P, (p + 1) = 2 ^ (n.factorization 2 + 1) *
      11 ^ n.factorization 11 * ∏ p ∈ P, p at E
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK := prime_dvd_prime_pow (e := n.factorization 11) (z := 11) (by decide)
  obtain ⟨up, seed, uniq, excl, _, _, _, _⟩ := facts hP hK E
  have hPn : ∀ p ∈ P, p ∣ n := fun p hp => by
    simp only [P, Finset.mem_filter, Finset.mem_erase] at hp
    exact Nat.dvd_of_mem_primeFactors hp.1.2
  have h5 : (5 : ℕ) ∣ 2 ^ padicValNat 2 n + 1 := five_dvd_two_pow_add_one hm
  have h5P := seed 5 (by decide) (by decide) (by decide) h5
  have h13P : (13 : ℕ) ∉ P := fun h => h13 (hPn 13 h)
  have hne11 : ∀ c : ℕ, c ≠ 11 → c ∉ ({11} : Finset ℕ) :=
    fun c hc h => hc (Finset.mem_singleton.mp h)
  refine ⟨P, fun c hc hc2 hc11 hcD => seed c hc hc2 (hne11 c hc11) (hcD.trans hD),
    fun c hc hc2 hc11 p hp hcp => up c hc hc2 (hne11 c hc11) p hp hcp, ?_, ?_, ?_, h13P⟩
  · intro c hc hc3
    exact uniq 3 (by decide) (by decide) (by decide) c hc 5 h5P (by omega) (by decide)
  · intro c hc hc5
    exact excl 5 (by decide) (by decide) (by decide) h5 c hc (by omega)
  · intro c hc hc13
    exact h13P (up 13 (by decide) (by decide) (by decide) c hc (by omega))

/-- For an odd prime factor q of a (a = 2 mod 4), 2^(2q) + 1 divides 2^a + 1. -/
theorem dvd_of_odd_factor {a q : ℕ} (ha : a % 4 = 2) (hq : q % 2 = 1) (hqa : q ∣ a) :
    2 ^ (2 * q) + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨t, rfl⟩ := hqa
  have ht : t % 2 = 0 := by
    have h1 : (q * t) % 2 = 0 := by omega
    rw [Nat.mul_mod, hq] at h1
    omega
  obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s := ⟨t / 2, by omega⟩
  have hs : s % 2 = 1 := by
    have e : q * (2 * s) = 2 * (q * s) := by ring
    rw [e] at ha
    have h1 : (q * s) % 2 = 1 := by omega
    rw [Nat.mul_mod, hq] at h1
    omega
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 * q)) 1 (n := s) (Nat.odd_iff.mpr hs)
  rw [one_pow, ← pow_mul] at h
  have e : 2 * q * s = q * (2 * s) := by ring
  rw [e] at h
  exact h

theorem aurif_identity (v : ℕ) :
    4 * (v + 1) ^ 4 + 1 = (2 * v * v + 2 * v + 1) * (2 * v * v + 6 * v + 5) := by
  ring

theorem two_pow_four_mul_add_two (k : ℕ) : 2 ^ (4 * k + 2) = 4 * (2 ^ k) ^ 4 := by
  ring

theorem not_z_dvd_minus (v : ℕ) : ¬ 11 ∣ 2 * v * v + 2 * v + 1 := by
  intro h
  have h' : ((2 * v * v + 2 * v + 1 : ℕ) : ZMod 11) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact h
  push_cast at h'
  generalize (v : ZMod 11) = x at h'
  revert x; decide

theorem not_z_dvd_plus (v : ℕ) : ¬ 11 ∣ 2 * v * v + 6 * v + 5 := by
  intro h
  have h' : ((2 * v * v + 6 * v + 5 : ℕ) : ZMod 11) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact h
  push_cast at h'
  generalize (v : ZMod 11) = x at h'
  revert x; decide

theorem two_pow_mod_fifteen_two (k : ℕ) (hk : k % 4 = 2) : 2 ^ k % 15 = 4 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 2 := ⟨k / 4, by omega⟩
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem two_pow_mod_fifteen_three (k : ℕ) (hk : k % 4 = 3) : 2 ^ k % 15 = 8 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 3 := ⟨k / 4, by omega⟩
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem plus_mod_fifteen (v : ℕ) (hv : v % 15 = 3) : (2 * v * v + 6 * v + 5) % 15 = 11 := by
  obtain ⟨t, rfl⟩ : ∃ t, v = 15 * t + 3 := ⟨v / 15, by omega⟩
  have e : 2 * (15 * t + 3) * (15 * t + 3) + 6 * (15 * t + 3) + 5
      = 11 + 15 * (30 * t * t + 18 * t + 2) := by ring
  rw [e, Nat.add_mul_mod_self_left]

theorem minus_mod_fifteen (v : ℕ) (hv : v % 15 = 7) : (2 * v * v + 2 * v + 1) % 15 = 8 := by
  obtain ⟨t, rfl⟩ : ∃ t, v = 15 * t + 7 := ⟨v / 15, by omega⟩
  have e : 2 * (15 * t + 7) * (15 * t + 7) + 2 * (15 * t + 7) + 1
      = 8 + 15 * (30 * t * t + 30 * t + 7) := by ring
  rw [e, Nat.add_mul_mod_self_left]

/-- The case 2q = 10 or 14 (mod 16): the Aurifeuillean factor 2 mod 3 of 2^(2q) + 1. -/
theorem aurif_kill {P : Finset ℕ} {b : ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ b + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P)
    (hb : b % 16 = 10 ∨ b % 16 = 14) : False := by
  obtain ⟨seed, -, h3, -, -, -⟩ := hC
  have key : ∀ F : ℕ, F ∣ 2 ^ b + 1 → F % 3 = 2 → ¬ 11 ∣ F → ¬ 5 ∣ F → False := by
    intro F hF hF3 hFz hF5
    obtain ⟨c, hc, hcF, hc3⟩ := exists_prime_mod3 F hF3
    have hc2 : c ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ 2 ^ b + 1 := hcF.trans hF
      have h2' : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
      omega
    have hc11 : c ≠ 11 := by
      rintro rfl
      exact hFz hcF
    have hc5 := h3 c (seed c hc hc2 hc11 (hcF.trans hF)) hc3
    rw [hc5] at hcF
    exact hF5 hcF
  obtain ⟨k, hk⟩ : ∃ k, b = 4 * k + 2 := ⟨b / 4, by omega⟩
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  obtain ⟨v, hv⟩ : ∃ v, 2 ^ k = v + 1 := ⟨2 ^ k - 1, by omega⟩
  have hfac : 2 ^ b + 1 = (2 * v * v + 2 * v + 1) * (2 * v * v + 6 * v + 5) := by
    rw [hk, two_pow_four_mul_add_two, hv, aurif_identity]
  rcases hb with h16 | h16
  · have h15 := two_pow_mod_fifteen_two k (by omega)
    have hM := plus_mod_fifteen v (by omega)
    exact key (2 * v * v + 6 * v + 5) (by rw [hfac]; exact dvd_mul_left _ _) (by omega)
      (not_z_dvd_plus v) (by omega)
  · have h15 := two_pow_mod_fifteen_three k (by omega)
    have hL := minus_mod_fifteen v (by omega)
    exact key (2 * v * v + 2 * v + 1) (by rw [hfac]; exact dvd_mul_right _ _) (by omega)
      (not_z_dvd_minus v) (by omega)


theorem kill_3 {P : Finset ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * 3) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  obtain ⟨seed, up, h3, h5, h13, h13P⟩ := hC
  have e0 : (13 : ℕ) ∈ P := seed 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h13P e0

theorem kill_11 {P : Finset ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * 11) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  obtain ⟨seed, up, h3, h5, h13, h13P⟩ := hC
  have e0 : (397 : ℕ) ∈ P := seed 397 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 : (199 : ℕ) ∈ P := up 199 (by norm_num) (by norm_num) (by norm_num) 397 e0 (by norm_num)
  exact h5 199 e1 (by norm_num)

theorem kill_17 {P : Finset ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * 17) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  obtain ⟨seed, up, h3, h5, h13, h13P⟩ := hC
  have e0 : (137 : ℕ) ∈ P := seed 137 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 137 e0 (by norm_num)) (by norm_num)

theorem kill_19 {P : Finset ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * 19) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  obtain ⟨seed, up, h3, h5, h13, h13P⟩ := hC
  have e0 : (229 : ℕ) ∈ P := seed 229 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5 229 e0 (by norm_num)

theorem kill_41 {P : Finset ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * 41) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  obtain ⟨seed, up, h3, h5, h13, h13P⟩ := hC
  have e0 : (10169 : ℕ) ∈ P := seed 10169 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 10169 e0 (by norm_num)) (by norm_num)

theorem kill_43 {P : Finset ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * 43) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  obtain ⟨seed, up, h3, h5, h13, h13P⟩ := hC
  have e0 : (173 : ℕ) ∈ P := seed 173 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 173 e0 (by norm_num)) (by norm_num)

theorem kill_59 {P : Finset ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * 59) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  obtain ⟨seed, up, h3, h5, h13, h13P⟩ := hC
  have e0 : (1181 : ℕ) ∈ P := seed 1181 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 1181 e0 (by norm_num)) (by norm_num)

theorem kill_67 {P : Finset ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * 67) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  obtain ⟨seed, up, h3, h5, h13, h13P⟩ := hC
  have e0 : (269 : ℕ) ∈ P := seed 269 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 269 e0 (by norm_num)) (by norm_num)

theorem kill_73 {P : Finset ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * 73) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  obtain ⟨seed, up, h3, h5, h13, h13P⟩ := hC
  have e0 : (293 : ℕ) ∈ P := seed 293 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 293 e0 (by norm_num)) (by norm_num)

theorem kill_83 {P : Finset ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * 83) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  obtain ⟨seed, up, h3, h5, h13, h13P⟩ := hC
  have e0 : (997 : ℕ) ∈ P := seed 997 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 : (499 : ℕ) ∈ P := up 499 (by norm_num) (by norm_num) (by norm_num) 997 e0 (by norm_num)
  exact h5 499 e1 (by norm_num)

theorem kill_89 {P : Finset ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * 89) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  obtain ⟨seed, up, h3, h5, h13, h13P⟩ := hC
  have e0 : (1069 : ℕ) ∈ P := seed 1069 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5 1069 e0 (by norm_num)

theorem kill_97 {P : Finset ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * 97) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  obtain ⟨seed, up, h3, h5, h13, h13P⟩ := hC
  have e0 : (389 : ℕ) ∈ P := seed 389 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 389 e0 (by norm_num)) (by norm_num)

theorem kill_107 {P : Finset ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * 107) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  obtain ⟨seed, up, h3, h5, h13, h13P⟩ := hC
  have e0 : (857 : ℕ) ∈ P := seed 857 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 857 e0 (by norm_num)) (by norm_num)

theorem kill_113 {P : Finset ℕ} (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * 113) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  obtain ⟨seed, up, h3, h5, h13, h13P⟩ := hC
  have e0 : (58309 : ℕ) ∈ P := seed 58309 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5 58309 e0 (by norm_num)

/-- Every odd prime q < 131, and every odd prime q = 5, 7 (mod 8), is excluded. -/
theorem kill_all {P : Finset ℕ} {q : ℕ} (hq : q.Prime) (hq1 : q % 2 = 1)
    (hbad : ¬ (131 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3))) (hC : (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ (2 ^ (2 * q) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ (∀ c ∈ P, c % 13 ≠ 12) ∧ 13 ∉ P) : False := by
  by_cases h8 : q % 8 = 5 ∨ q % 8 = 7
  · exact aurif_kill hC (by omega)
  · have hlt : q < 131 := by omega
    have hmem : q ∈ ({3, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113} : Finset ℕ) := by
      interval_cases q <;> first | decide | omega | (exfalso; norm_num at hq)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill_3 hC
    · exact kill_11 hC
    · exact kill_17 hC
    · exact kill_19 hC
    · exact kill_41 hC
    · exact kill_43 hC
    · exact kill_59 hC
    · exact kill_67 hC
    · exact kill_73 hC
    · exact kill_83 hC
    · exact kill_89 hC
    · exact kill_97 hC
    · exact kill_107 hC
    · exact kill_113 hC

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hu h6 h11 hm h20 h28 h7 h13 h12 h127 hp h223 h16 h257
  have hall : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n →
      131 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3) := by
    intro q hq hq2 hqa
    by_contra hbad
    have hq1 : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    obtain ⟨P, hC⟩ := closed_of hn hu hm h13 (dvd_of_odd_factor hm hq1 hqa)
    exact kill_all hq hq1 hbad hC
  by_cases h3 : ∃ q : ℕ, q.Prime ∧ q ∣ padicValNat 2 n ∧ q % 8 = 1
  · exact le_trans (hA2 n hn hu h6 h11 hm h20 h28 h7 h13 h12 h127 hp h223 h16 h257 hall h3)
      (le_max_right _ _)
  · refine le_trans (hA1 n hn hu h6 h11 hm h20 h28 h7 h13 h12 h127 hp h223 h16 h257 hall ?_)
      (le_max_left _ _)
    intro q hq hq2 hqa
    have := hall q hq hq2 hqa
    by_contra hne
    exact h3 ⟨q, hq, hqa, by omega⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1
