import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

/-!
For the repeated prime 23, the supplied primes 13 and 103 rule out
two binary residue classes. Separate modular certificates narrow the
odd part of the exponent of 23 at exact dyadic levels 11, 12, and 18,
and remove levels 15 and 19.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Max-Henning-Junghans
-- Related low- and high-level 23 certificates appear in parallel branches.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem checked_mod {q d : ℕ} (h : 1 + npowBinRecAuto d (23 : ZMod q) = 0) :
    q ∣ 1 + 23 ^ d := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  have hPow (k : ℕ) : (23 : ZMod q) ^ k = npowBinRecAuto k (23 : ZMod q) := by
    induction k with
    | zero => exact (pow_zero _).trans (npowBinRec_zero _).symm
    | succ k ih => simp only [pow_succ, npowBinRecAuto, npowBinRec_succ, ih]
  rw [hPow]
  exact h

private theorem exclude_odd_divisor {e b s : ℕ} (hb : 0 < b) (hk : e % (2 * b) = b)
    (hexclude : e % (2 * (b * s)) ≠ b * s) : ¬ s ∣ e / b := by
  rintro ⟨m, hm⟩
  have hbdiv : b ∣ e := by
    have h := Nat.div_add_mod e (2 * b)
    rw [hk] at h
    exact ⟨2 * (e / (2 * b)) + 1, by linear_combination -h⟩
  have he : e = b * (s * m) := by
    rw [← hm]
    exact (Nat.mul_div_cancel' hbdiv).symm
  have hmod : (s * m) % 2 = 1 := by
    rw [he, mul_comm 2 b, Nat.mul_mod_mul_left] at hk
    exact Nat.eq_of_mul_eq_mul_left hb (hk.trans (Nat.mul_one b).symm)
  have hmOdd : m % 2 = 1 := by
    rw [Nat.mul_mod] at hmod
    by_contra h
    have hmEven : m % 2 = 0 := by omega
    simp [hmEven] at hmod
  apply hexclude
  rw [he, ← mul_assoc, mul_comm 2 (b * s), Nat.mul_mod_mul_left, hmOdd, mul_one]

private theorem binary_seed_lift {a d r : ℕ} (h : a % (2 * d) = d)
    (hd : r ∣ 1 + 2 ^ d) : r ∣ 2 ^ a + 1 := by
  rw [add_comm]
  exact hd.trans (one_add_pow_dvd_of_odd_mul h)

set_option maxHeartbeats 1200000 in
theorem additional_exponent_cuts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (ha : padicValNat 2 n % 4 = 2) (h13 : 13 ∣ n) (h103 : 103 ∣ n) :
    let a := padicValNat 2 n
    let e := n.factorization 23
    (¬ 3 ∣ a) ∧ (¬ 11 ∣ a) ∧
    (e % 4096 = 2048 → ∀ s ∈ ({3, 5, 23, 41, 53, 67} : Finset ℕ), ¬ s ∣ e / 2048) ∧
    (e % 8192 = 4096 → ∀ s ∈ ({3, 5, 41, 43, 61, 97} : Finset ℕ), ¬ s ∣ e / 4096) ∧
    e % 65536 ≠ 32768 ∧ e % 1048576 ≠ 524288 ∧
    (e % 524288 = 262144 → ∀ s ∈ ({11, 71} : Finset ℕ), ¬ s ∣ e / 262144) := by
  intro a e
  have h23prime : Nat.Prime 23 := by decide
  obtain ⟨h23, hs⟩ := simple_of_unique_repeated hn.2.ne' hu
  have h23mem : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h23prime, h23, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h23mem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({23} : Finset ℕ))
  obtain ⟨child, seed2, unique, noShare, _, _, seed23, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := e) h23prime) balance
  have from_dvd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ 23) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr
      ⟨hp, hd, hn.2.ne'⟩⟩, by simpa using hz⟩
  have h13P : 13 ∈ P := from_dvd (by norm_num) (by decide) (by decide) h13
  have h103P : 103 ∈ P := from_dvd (by norm_num) (by decide) (by decide) h103
  have h5P : 5 ∈ P := seed2 5 (by norm_num) (by decide) (by decide)
    (binary_seed_lift (d := 2) ha (by decide))
  have from23 {q d : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hz : q ≠ 23)
      (hd : q ∣ 1 + 23 ^ d) (hm : e % (2 * d) = d) : q ∈ P :=
    seed23 q hq h2 (by simpa using hz) (hd.trans (one_add_pow_dvd_of_odd_mul hm))
  have only5 {r : ℕ} (hr : r ∈ P) (hh : 3 ∣ r + 1) : r = 5 :=
    unique 3 (by decide) (by decide) (by decide) r hr 5 h5P hh (by decide)
  have reject_direct {d q : ℕ} (hq2 : ¬ 2 ∣ q) (hq5 : ¬ 5 ∣ q) (hq3 : q % 3 = 2)
      (hd : q ∣ 1 + 23 ^ d) : e % (2 * d) ≠ d := by
    intro hm
    obtain ⟨p, hp, hpq, hp3⟩ := exists_prime_mod3 q hq3
    have hp2 : p ≠ 2 := by rintro rfl; exact hq2 hpq
    have hp5 : p ≠ 5 := by rintro rfl; exact hq5 hpq
    have hpd := hpq.trans hd
    have hp23 : p ≠ 23 := by
      intro h
      subst p
      by_cases hd0 : d = 0
      · subst d
        norm_num at hpd
      have hpow : 23 ∣ (23 : ℕ) ^ d := dvd_pow_self 23 hd0
      have hOne : 23 ∣ (1 : ℕ) := by
        simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hpd hpow
      norm_num at hOne
    exact hp5 (only5 (from23 hp hp2 hp23 hpd hm) (by omega))
  have reject_child {d q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 23)
      (hr : r.Prime) (hr2 : r ≠ 2) (hrz : r ≠ 23) (hr5 : r ≠ 5)
      (hrq : r ∣ q + 1) (hr3 : 3 ∣ r + 1) (hd : q ∣ 1 + 23 ^ d) : e % (2 * d) ≠ d := by
    intro hm
    have hrP := child r hr hr2 (by simpa using hrz) q (from23 hq hq2 hqz hd hm) hrq
    exact hr5 (only5 hrP hr3)
  have reject_thirteen {d q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 23)
      (hq103 : q ≠ 103) (hq13 : 13 ∣ q + 1) (hd : q ∣ 1 + 23 ^ d) : e % (2 * d) ≠ d := by
    intro hm
    exact hq103 (unique 13 (by decide) (by decide) (by decide)
      q (from23 hq hq2 hqz hd hm) 103 h103P hq13 (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hm : a % (2 * 6) = 6 := by
      change a % 4 = 2 at ha
      omega
    exact noShare 13 (by norm_num) (by decide) (by decide)
      (binary_seed_lift hm (by decide)) 103 h103P (by decide)
  · intro h
    have hm : a % (2 * 22) = 22 := by
      change a % 4 = 2 at ha
      omega
    have hqP : 2113 ∈ P := seed2 2113 (by norm_num) (by decide) (by decide)
      (binary_seed_lift hm (by decide))
    have hne : (2113 : ℕ) ≠ 13 := by decide
    exact hne (unique 7 (by norm_num) (by decide) (by decide) 2113 hqP 13 h13P (by decide) (by decide))
  · intro hLevel s hs
    apply exclude_odd_divisor (by decide) hLevel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact reject_child (d := 2048 * 3) (q := 12289) (r := 1229)
        (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (checked_mod (q := 12289) (d := 2048 * 3) (by decide +kernel))
    · exact reject_direct (d := 2048 * 5) (q := 286721) (by decide) (by decide) (by decide)
        (checked_mod (q := 286721) (d := 2048 * 5) (by decide +kernel))
    · exact reject_direct (d := 2048 * 23) (q := 188417) (by decide) (by decide) (by decide)
        (checked_mod (q := 188417) (d := 2048 * 23) (by decide +kernel))
    · exact reject_direct (d := 2048 * 41) (q := 6885377) (by decide) (by decide) (by decide)
        (checked_mod (q := 6885377) (d := 2048 * 41) (by decide +kernel))
    · exact reject_direct (d := 2048 * 53) (q := 2387969) (by decide) (by decide) (by decide)
        (checked_mod (q := 2387969) (d := 2048 * 53) (by decide +kernel))
    · exact reject_direct (d := 2048 * 67) (q := 1097729) (by decide) (by decide) (by decide)
        (checked_mod (q := 1097729) (d := 2048 * 67) (by decide +kernel))
  · intro hLevel s hs
    apply exclude_odd_divisor (by decide) hLevel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact reject_thirteen (d := 4096 * 3) (q := 417793)
        (by norm_num) (by decide) (by decide) (by decide) (by decide)
        (checked_mod (q := 417793) (d := 4096 * 3) (by decide +kernel))
    · exact reject_direct (d := 4096 * 5) (q := 40961) (by decide) (by decide) (by decide)
        (checked_mod (q := 40961) (d := 4096 * 5) (by decide +kernel))
    · exact reject_direct (d := 4096 * 41) (q := 58777601) (by decide) (by decide) (by decide)
        (checked_mod (q := 58777601) (d := 4096 * 41) (by decide +kernel))
    · exact reject_direct (d := 4096 * 43) (q := 244817921) (by decide) (by decide) (by decide)
        (checked_mod (q := 244817921) (d := 4096 * 43) (by decide +kernel))
    · exact reject_direct (d := 4096 * 61) (q := 26484737) (by decide) (by decide) (by decide)
        (checked_mod (q := 26484737) (d := 4096 * 61) (by decide +kernel))
    · exact reject_direct (d := 4096 * 97) (q := 1589249) (by decide) (by decide) (by decide)
        (checked_mod (q := 1589249) (d := 4096 * 97) (by decide +kernel))
  · exact reject_direct (d := 32768) (q := 65537) (by decide) (by decide) (by decide)
      (checked_mod (q := 65537) (d := 32768) (by decide +kernel))
  · exact reject_direct (d := 524288) (q := 957349889) (by decide) (by decide) (by decide)
      (checked_mod (q := 957349889) (d := 524288) (by decide +kernel))
  · intro hLevel s hs
    apply exclude_odd_divisor (by decide) hLevel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact reject_direct (d := 262144 * 11) (q := 5767169) (by decide) (by decide) (by decide)
        (checked_mod (q := 5767169) (d := 262144 * 11) (by decide +kernel))
    · exact reject_direct (d := 262144 * 71) (q := 37224449) (by decide) (by decide) (by decide)
        (checked_mod (q := 37224449) (d := 262144 * 71) (by decide +kernel))



/-- Bound the dyadic exponent at exact level eleven for the exponent of 23. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) → 2048 ∣ n.factorization 23 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) → ¬ 16927 ∣ n →
    (∃ C ∈ ([{7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 1685503},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 3113647},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 4315903},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 524287, 775513},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 4826071},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 4845823},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 12058531},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 135367, 4315903},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 524287},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 775513},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 1048447},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111, 524221},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111, 524287}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 11 ∣ padicValNat 2 n →
    n.factorization 23 % 4096 = 2048 →
    (∀ s ∈ ({3, 5, 23, 41, 53, 67} : Finset ℕ), ¬ s ∣ n.factorization 23 / 2048) →
    padicValNat 2 n ≤ A

/-- Bound the dyadic exponent at exact level twelve for the exponent of 23. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) → 2048 ∣ n.factorization 23 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) → ¬ 16927 ∣ n →
    (∃ C ∈ ([{7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 1685503},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 3113647},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 4315903},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 524287, 775513},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 4826071},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 4845823},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 12058531},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 135367, 4315903},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 524287},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 775513},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 1048447},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111, 524221},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111, 524287}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 11 ∣ padicValNat 2 n →
    n.factorization 23 % 8192 = 4096 →
    (∀ s ∈ ({3, 5, 41, 43, 61, 97} : Finset ℕ), ¬ s ∣ n.factorization 23 / 4096) →
    padicValNat 2 n ≤ A

/-- Bound the dyadic exponent for exponents of 23 divisible by 8192. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) → 2048 ∣ n.factorization 23 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) → ¬ 16927 ∣ n →
    (∃ C ∈ ([{7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 1685503},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 3113647},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 4315903},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 524287, 775513},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 4826071},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 4845823},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 12058531},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 135367, 4315903},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 524287},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 775513},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 1048447},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111, 524221},
      {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111, 524287}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 11 ∣ padicValNat 2 n →
    8192 ∣ n.factorization 23 →
    n.factorization 23 % 65536 ≠ 32768 → n.factorization 23 % 1048576 ≠ 524288 →
    (n.factorization 23 % 524288 = 262144 →
      ∀ s ∈ ({11, 71} : Finset ℕ), ¬ s ∣ n.factorization 23 / 262144) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ⟨A₃, h₃⟩
  refine ⟨max A₁ (max A₂ A₃), ?_⟩
  intro n hn hu h2048 h20 h28 ha hBase h16927 _ hC
  obtain ⟨ha3, ha11, hLow, hMid, h15, h19, h18⟩ := additional_exponent_cuts hn hu ha
    (hBase 13 (by decide)) (hBase 103 (by decide))
  by_cases hLowLevel : n.factorization 23 % 4096 = 2048
  · exact (h₁ n hn hu h2048 h20 h28 ha hBase h16927 hC ha3 ha11 hLowLevel
      (hLow hLowLevel)).trans (le_max_left _ _)
  have h4096 : 4096 ∣ n.factorization 23 := by omega
  by_cases hMidLevel : n.factorization 23 % 8192 = 4096
  · exact (h₂ n hn hu h2048 h20 h28 ha hBase h16927 hC ha3 ha11 hMidLevel
      (hMid hMidLevel)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h8192 : 8192 ∣ n.factorization 23 := by omega
  exact (h₃ n hn hu h2048 h20 h28 ha hBase h16927 hC ha3 ha11 h8192 h15 h19 h18).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
