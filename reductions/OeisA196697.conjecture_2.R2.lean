import FormalConjectures.OEIS.«196697»

-- Reduction OeisA196697.conjecture_2.R2 of Number of primes of the form $2^n \pm 2^k \pm 1$ with $0 \le k < n$ — conjecture 2
-- Credit: @Cameron-Lyons

/-!
# Cyclotomic modular sieve reduction for OEIS A196697 (Conjecture 2)

Along the arithmetic progression `n ≡ 85 (mod 120)` (`n ≡ 25 (mod 60)`, `n ≡ 5 (mod 8)`):
1. All four `k = 0` candidates (`2^n + 2`, `2^n`, `2^n`, `2^n - 2`) are composite (`zero_shift_not_prime`).
2. Using `17 ∣ 2^8 - 1` together with the eleven odd primes `{3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321}`
   dividing `2^60 - 1`, we prove unconditionally that `335` of the `480` `(sign, k mod 120)` residue classes
   for `1 ≤ k < n` are strictly greater than and divisible by one of these twelve primes, hence composite
   (including both `2^n - 2^(n-1) ± 1` endpoint terms at `k = n - 1`).
3. We split the infinitude of `n ≡ 85 (mod 120)` avoiding primes on the remaining `145 / 480` residue classes
   into `H1` (existence of a first prime-free witness, which also refutes `OeisA196697.conjecture_1`)
   and `H2` (unbounded continuation `n ↦ n' > n`).
-/

namespace OMA.R_OeisA196697_conjecture_2_R2

theorem not_prime_of_dvd_lt {d x : ℕ} (hd1 : 1 < d) (hdx : d < x) (hdvd : d ∣ x) :
    ¬ x.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

theorem zero_shift_not_prime {n : ℕ} (hn : 3 ≤ n) :
    ¬ (2 ^ n + 2 ^ 0 + 1).Prime ∧
    ¬ (2 ^ n + 2 ^ 0 - 1).Prime ∧
    ¬ (2 ^ n - 2 ^ 0 + 1).Prime ∧
    ¬ (2 ^ n - 2 ^ 0 - 1).Prime := by
  have h8 : 8 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn
  obtain ⟨t, ht⟩ : ∃ t : ℕ, n = t + 1 := ⟨n - 1, by omega⟩
  have hpow : 2 ^ n = 2 * 2 ^ t := by rw [ht, pow_succ]; ring
  have h20 : 2 ^ 0 = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply not_prime_of_dvd_lt (d := 2) (by decide) (by omega)
    exact ⟨2 ^ t + 1, by omega⟩
  · apply not_prime_of_dvd_lt (d := 2) (by decide) (by omega)
    exact ⟨2 ^ t, by omega⟩
  · apply not_prime_of_dvd_lt (d := 2) (by decide) (by omega)
    exact ⟨2 ^ t, by omega⟩
  · apply not_prime_of_dvd_lt (d := 2) (by decide) (by omega)
    exact ⟨2 ^ t - 1, by omega⟩

theorem lower_bound_all {n k : ℕ} (hn : 85 ≤ n) (hk : k < n) :
    1321 < 2 ^ n + 2 ^ k + 1 ∧
    1321 < 2 ^ n + 2 ^ k - 1 ∧
    1321 < 2 ^ n - 2 ^ k + 1 ∧
    1321 < 2 ^ n - 2 ^ k - 1 := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, n = t + 1 := ⟨n - 1, by omega⟩
  have hpow_k : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h2048 : 2048 ≤ 2 ^ t := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 11 ≤ t by omega)
  have hsplit : 2 ^ n = 2 * 2 ^ t := by rw [ht, pow_succ]; ring
  have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  omega

theorem zmod_pow_two_period {d L : ℕ} (hd : (2 : ZMod d) ^ L = 1) (x : ℕ) :
    (2 : ZMod d) ^ x = (2 : ZMod d) ^ (x % L) := by
  conv_lhs => rw [← Nat.div_add_mod x L]
  rw [pow_add, pow_mul, hd, one_pow, one_mul]

theorem mod_eight_seventeen_sieve {n k : ℕ} (hn : n % 120 = 85) (hk : k < n) :
    (k % 8 = 0 → ¬ (2 ^ n + 2 ^ k + 1).Prime) ∧
    (k % 8 = 4 → ¬ (2 ^ n - 2 ^ k + 1).Prime) := by
  have hlb := lower_bound_all (by omega : 85 ≤ n) hk
  have hpow8 : (2 : ZMod 17) ^ 8 = 1 := by decide
  have hn8 : n % 8 = 5 := by omega
  have h2n : (2 : ZMod 17) ^ n = (2 : ZMod 17) ^ 5 := by
    rw [zmod_pow_two_period hpow8 n, hn8]
  have hkle : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hk.le
  constructor
  · intro hk0
    have h2k : (2 : ZMod 17) ^ k = (2 : ZMod 17) ^ 0 := by
      rw [zmod_pow_two_period hpow8 k, hk0]
    have hdvd : 17 ∣ 2 ^ n + 2 ^ k + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [h2n, h2k]
      decide
    exact not_prime_of_dvd_lt (by decide) (lt_trans (by decide : 17 < 1321) hlb.1) hdvd
  · intro hk4
    have h2k : (2 : ZMod 17) ^ k = (2 : ZMod 17) ^ 4 := by
      rw [zmod_pow_two_period hpow8 k, hk4]
    have hdvd : 17 ∣ 2 ^ n - 2 ^ k + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [Nat.cast_add, Nat.cast_sub hkle]
      push_cast
      rw [h2n, h2k]
      decide
    exact not_prime_of_dvd_lt (by decide) (lt_trans (by decide : 17 < 1321) hlb.2.2.1) hdvd

set_option maxHeartbeats 800000 in
theorem cyclotomic_sixty_tables :
    let P : List ℕ := [3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    (∀ d ∈ P, 1 < d ∧ d ≤ 1321 ∧ 2 ^ 60 % d = 1 % d) ∧
    (∀ r : Fin 60,
      r.val ∉ ([0, 4, 6, 7, 12, 15, 16, 18, 19, 27, 28, 30, 31, 36, 39, 40, 42, 48, 51, 52, 54, 55] : List ℕ) →
      ∃ d ∈ P, (2 ^ 25 + 2 ^ r.val + 1) % d = 0) ∧
    (∀ r : Fin 60,
      ¬ (r.val % 4 = 0 ∧ r.val ∉ ([8, 16, 28, 48] : List ℕ)) →
      ∃ d ∈ P, (2 ^ 25 + 2 ^ r.val - 1) % d = 0) ∧
    (∀ r : Fin 60,
      r.val ∉ ([0, 2, 5, 8, 9, 10, 12, 14, 17, 18, 20, 22, 24, 25, 29, 30, 32, 34, 37, 38, 42, 44, 45, 48, 49, 50, 57, 58] : List ℕ) →
      ∃ d ∈ P, (2 ^ 25 + 1) % d = 2 ^ r.val % d) ∧
    (∀ r : Fin 60,
      ¬ (r.val % 2 = 1 ∧ r.val % 3 ≠ 0) →
      ∃ d ∈ P, 2 ^ 25 % d = (2 ^ r.val + 1) % d) := by
  decide

theorem cyclotomic_sixty_sieve {n k : ℕ} (hn : n % 120 = 85) (hk : k < n) :
    (k % 60 ∉ ([0, 4, 6, 7, 12, 15, 16, 18, 19, 27, 28, 30, 31, 36, 39, 40, 42, 48, 51, 52, 54, 55] : List ℕ) →
      ¬ (2 ^ n + 2 ^ k + 1).Prime) ∧
    (¬ ((k % 60) % 4 = 0 ∧ k % 60 ∉ ([8, 16, 28, 48] : List ℕ)) →
      ¬ (2 ^ n + 2 ^ k - 1).Prime) ∧
    (k % 60 ∉ ([0, 2, 5, 8, 9, 10, 12, 14, 17, 18, 20, 22, 24, 25, 29, 30, 32, 34, 37, 38, 42, 44, 45, 48, 49, 50, 57, 58] : List ℕ) →
      ¬ (2 ^ n - 2 ^ k + 1).Prime) ∧
    (¬ ((k % 60) % 2 = 1 ∧ (k % 60) % 3 ≠ 0) →
      ¬ (2 ^ n - 2 ^ k - 1).Prime) := by
  obtain ⟨hP, hpp, hpm, hmp, hmm⟩ := cyclotomic_sixty_tables
  have hlb := lower_bound_all (by omega : 85 ≤ n) hk
  have hn60 : n % 60 = 25 := by omega
  let r : Fin 60 := ⟨k % 60, Nat.mod_lt _ (by decide)⟩
  have hperiod {d : ℕ} (hd : 2 ^ 60 % d = 1 % d) (x : ℕ) :
      (2 : ZMod d) ^ x = (2 : ZMod d) ^ (x % 60) := by
    apply zmod_pow_two_period
    have hc := congrArg (fun u : ℕ => (u : ZMod d)) hd
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hc
  have hkle : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hk.le
  have hk1le : 2 ^ k + 1 ≤ 2 ^ n := by have := hlb.2.2.2; omega
  have h1le_r : 1 ≤ 2 ^ 25 + 2 ^ r.val := Nat.succ_le_of_lt (by positivity)
  have h1le_k : 1 ≤ 2 ^ n + 2 ^ k := Nat.succ_le_of_lt (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hr
    obtain ⟨d, hdP, hrem⟩ := hpp r hr
    obtain ⟨hd1, hdmax, hd60⟩ := hP d hdP
    have hdvd : d ∣ 2 ^ n + 2 ^ k + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hz : ((2 ^ 25 + 2 ^ r.val + 1 : ℕ) : ZMod d) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hrem)
      dsimp only [r] at hz
      push_cast at hz ⊢
      rw [hperiod hd60 n, hn60, hperiod hd60 k]
      linear_combination hz
    exact not_prime_of_dvd_lt hd1 (lt_of_le_of_lt hdmax hlb.1) hdvd
  · intro hr
    obtain ⟨d, hdP, hrem⟩ := hpm r hr
    obtain ⟨hd1, hdmax, hd60⟩ := hP d hdP
    have hdvd : d ∣ 2 ^ n + 2 ^ k - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hz : ((2 ^ 25 + 2 ^ r.val - 1 : ℕ) : ZMod d) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hrem)
      rw [Nat.cast_sub h1le_r] at hz
      dsimp only [r] at hz
      rw [Nat.cast_sub h1le_k]
      push_cast at hz ⊢
      rw [hperiod hd60 n, hn60, hperiod hd60 k]
      linear_combination hz
    exact not_prime_of_dvd_lt hd1 (lt_of_le_of_lt hdmax hlb.2.1) hdvd
  · intro hr
    obtain ⟨d, hdP, hrem⟩ := hmp r hr
    obtain ⟨hd1, hdmax, hd60⟩ := hP d hdP
    have hdvd : d ∣ 2 ^ n - 2 ^ k + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hz : ((2 ^ 25 + 1 : ℕ) : ZMod d) = ((2 ^ r.val : ℕ) : ZMod d) := by
        have hc := congrArg (fun u : ℕ => (u : ZMod d)) hrem
        simpa only [ZMod.natCast_mod] using hc
      dsimp only [r] at hz
      rw [Nat.cast_add, Nat.cast_sub hkle]
      push_cast at hz ⊢
      rw [hperiod hd60 n, hn60, hperiod hd60 k]
      linear_combination hz
    exact not_prime_of_dvd_lt hd1 (lt_of_le_of_lt hdmax hlb.2.2.1) hdvd
  · intro hr
    obtain ⟨d, hdP, hrem⟩ := hmm r hr
    obtain ⟨hd1, hdmax, hd60⟩ := hP d hdP
    have hdvd : d ∣ 2 ^ n - 2 ^ k - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hz : ((2 ^ 25 : ℕ) : ZMod d) = ((2 ^ r.val + 1 : ℕ) : ZMod d) := by
        have hc := congrArg (fun u : ℕ => (u : ZMod d)) hrem
        simpa only [ZMod.natCast_mod] using hc
      dsimp only [r] at hz
      rw [show 2 ^ n - 2 ^ k - 1 = 2 ^ n - (2 ^ k + 1) by omega, Nat.cast_sub hk1le]
      push_cast at hz ⊢
      rw [hperiod hd60 n, hn60, hperiod hd60 k]
      linear_combination hz
    exact not_prime_of_dvd_lt hd1 (lt_of_le_of_lt hdmax hlb.2.2.2) hdvd

theorem a_eq_zero_of_surviving {n : ℕ} (hn : n % 120 = 85)
    (hsurv : ∀ k : ℕ, 1 ≤ k → k < n →
      (k % 8 ≠ 0 →
        k % 60 ∈ ([0, 4, 6, 7, 12, 15, 16, 18, 19, 27, 28, 30, 31, 36, 39, 40, 42, 48, 51, 52, 54, 55] : List ℕ) →
        ¬ (2 ^ n + 2 ^ k + 1).Prime) ∧
      (k % 4 = 0 → k % 60 ∉ ([8, 16, 28, 48] : List ℕ) →
        ¬ (2 ^ n + 2 ^ k - 1).Prime) ∧
      (k % 8 ≠ 4 →
        k % 60 ∈ ([0, 2, 5, 8, 9, 10, 12, 14, 17, 18, 20, 22, 24, 25, 29, 30, 32, 34, 37, 38, 42, 44, 45, 48, 49, 50, 57, 58] : List ℕ) →
        ¬ (2 ^ n - 2 ^ k + 1).Prime) ∧
      (k % 2 = 1 → k % 3 ≠ 0 →
        ¬ (2 ^ n - 2 ^ k - 1).Prime)) :
    OeisA196697.a n = 0 := by
  unfold OeisA196697.a
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨k, hk_mem, hxk⟩
  have hk : k < n := Finset.mem_range.mp hk_mem
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨h1, h2, h3, h4⟩ := zero_shift_not_prime (n := n) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxk
    rcases hxk with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨hm8_0, hm8_4⟩ := mod_eight_seventeen_sieve hn hk
    obtain ⟨hc1, hc2, hc3, hc4⟩ := cyclotomic_sixty_sieve hn hk
    obtain ⟨hs1, hs2, hs3, hs4⟩ := hsurv k hk1 hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxk
    rcases hxk with rfl | rfl | rfl | rfl
    · by_cases h8 : k % 8 = 0
      · exact hm8_0 h8
      · by_cases h60 : k % 60 ∈ ([0, 4, 6, 7, 12, 15, 16, 18, 19, 27, 28, 30, 31, 36, 39, 40, 42, 48, 51, 52, 54, 55] : List ℕ)
        · exact hs1 h8 h60
        · exact hc1 h60
    · by_cases hpm : (k % 60) % 4 = 0 ∧ k % 60 ∉ ([8, 16, 28, 48] : List ℕ)
      · exact hs2 (by omega) hpm.2
      · exact hc2 hpm
    · by_cases h8 : k % 8 = 4
      · exact hm8_4 h8
      · by_cases h60 : k % 60 ∈ ([0, 2, 5, 8, 9, 10, 12, 14, 17, 18, 20, 22, 24, 25, 29, 30, 32, 34, 37, 38, 42, 44, 45, 48, 49, 50, 57, 58] : List ℕ)
        · exact hs3 h8 h60
        · exact hc3 h60
    · by_cases hmm : (k % 60) % 2 = 1 ∧ (k % 60) % 3 ≠ 0
      · exact hs4 (by omega) (by omega)
      · exact hc4 hmm

/-- Existence of a first witness `n ≡ 85 (mod 120)` avoiding primes in the `145 / 480`
residue classes surviving the `{3, 5, 7, 11, 13, 17, 31, 41, 61, 151, 331, 1321}` cyclotomic sieve. -/
def H1 : Prop :=
  ∃ n : ℕ, n % 120 = 85 ∧ ∀ k : ℕ, 1 ≤ k → k < n →
    (k % 8 ≠ 0 →
      k % 60 ∈ ([0, 4, 6, 7, 12, 15, 16, 18, 19, 27, 28, 30, 31, 36, 39, 40, 42, 48, 51, 52, 54, 55] : List ℕ) →
      ¬ (2 ^ n + 2 ^ k + 1).Prime) ∧
    (k % 4 = 0 → k % 60 ∉ ([8, 16, 28, 48] : List ℕ) →
      ¬ (2 ^ n + 2 ^ k - 1).Prime) ∧
    (k % 8 ≠ 4 →
      k % 60 ∈ ([0, 2, 5, 8, 9, 10, 12, 14, 17, 18, 20, 22, 24, 25, 29, 30, 32, 34, 37, 38, 42, 44, 45, 48, 49, 50, 57, 58] : List ℕ) →
      ¬ (2 ^ n - 2 ^ k + 1).Prime) ∧
    (k % 2 = 1 → k % 3 ≠ 0 →
      ¬ (2 ^ n - 2 ^ k - 1).Prime)

/-- Unbounded continuation of prime-free witnesses along `n ≡ 85 (mod 120)` on the surviving
residue classes. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 120 = 85 →
    (∀ k : ℕ, 1 ≤ k → k < n →
      (k % 8 ≠ 0 →
        k % 60 ∈ ([0, 4, 6, 7, 12, 15, 16, 18, 19, 27, 28, 30, 31, 36, 39, 40, 42, 48, 51, 52, 54, 55] : List ℕ) →
        ¬ (2 ^ n + 2 ^ k + 1).Prime) ∧
      (k % 4 = 0 → k % 60 ∉ ([8, 16, 28, 48] : List ℕ) →
        ¬ (2 ^ n + 2 ^ k - 1).Prime) ∧
      (k % 8 ≠ 4 →
        k % 60 ∈ ([0, 2, 5, 8, 9, 10, 12, 14, 17, 18, 20, 22, 24, 25, 29, 30, 32, 34, 37, 38, 42, 44, 45, 48, 49, 50, 57, 58] : List ℕ) →
        ¬ (2 ^ n - 2 ^ k + 1).Prime) ∧
      (k % 2 = 1 → k % 3 ≠ 0 →
        ¬ (2 ^ n - 2 ^ k - 1).Prime)) →
    ∃ n' : ℕ, n < n' ∧ n' % 120 = 85 ∧
      ∀ k : ℕ, 1 ≤ k → k < n' →
        (k % 8 ≠ 0 →
          k % 60 ∈ ([0, 4, 6, 7, 12, 15, 16, 18, 19, 27, 28, 30, 31, 36, 39, 40, 42, 48, 51, 52, 54, 55] : List ℕ) →
          ¬ (2 ^ n' + 2 ^ k + 1).Prime) ∧
        (k % 4 = 0 → k % 60 ∉ ([8, 16, 28, 48] : List ℕ) →
          ¬ (2 ^ n' + 2 ^ k - 1).Prime) ∧
        (k % 8 ≠ 4 →
          k % 60 ∈ ([0, 2, 5, 8, 9, 10, 12, 14, 17, 18, 20, 22, 24, 25, 29, 30, 32, 34, 37, 38, 42, 44, 45, 48, 49, 50, 57, 58] : List ℕ) →
          ¬ (2 ^ n' - 2 ^ k + 1).Prime) ∧
        (k % 2 = 1 → k % 3 ≠ 0 →
          ¬ (2 ^ n' - 2 ^ k - 1).Prime)

theorem main : H1 → H2 → type_of% @OeisA196697.conjecture_2 := by
  classical
  intro h1 h2
  let Good (n : ℕ) : Prop :=
    n % 120 = 85 ∧ ∀ k : ℕ, 1 ≤ k → k < n →
      (k % 8 ≠ 0 →
        k % 60 ∈ ([0, 4, 6, 7, 12, 15, 16, 18, 19, 27, 28, 30, 31, 36, 39, 40, 42, 48, 51, 52, 54, 55] : List ℕ) →
        ¬ (2 ^ n + 2 ^ k + 1).Prime) ∧
      (k % 4 = 0 → k % 60 ∉ ([8, 16, 28, 48] : List ℕ) →
        ¬ (2 ^ n + 2 ^ k - 1).Prime) ∧
      (k % 8 ≠ 4 →
        k % 60 ∈ ([0, 2, 5, 8, 9, 10, 12, 14, 17, 18, 20, 22, 24, 25, 29, 30, 32, 34, 37, 38, 42, 44, 45, 48, 49, 50, 57, 58] : List ℕ) →
        ¬ (2 ^ n - 2 ^ k + 1).Prime) ∧
      (k % 2 = 1 → k % 3 ≠ 0 →
        ¬ (2 ^ n - 2 ^ k - 1).Prime)
  obtain ⟨n₀, hn₀⟩ := h1
  let step (cur : {n : ℕ // Good n}) : {n : ℕ // Good n} :=
    ⟨(h2 cur.val cur.property.1 cur.property.2).choose,
     (h2 cur.val cur.property.1 cur.property.2).choose_spec.2⟩
  let seq : ℕ → {n : ℕ // Good n} := Nat.rec ⟨n₀, hn₀⟩ (fun _ cur => step cur)
  let f (i : ℕ) : ℕ := (seq i).val
  have hmono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact (h2 (seq i).val (seq i).property.1 (seq i).property.2).choose_spec.1
  apply (Set.infinite_range_of_injective hmono.injective).mono
  rintro _ ⟨i, rfl⟩
  exact a_eq_zero_of_surviving (seq i).property.1 (seq i).property.2

end OMA.R_OeisA196697_conjecture_2_R2
