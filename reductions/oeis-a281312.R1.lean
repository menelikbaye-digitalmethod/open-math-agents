import OMAStatements.S_oeis_a281312

-- Reduction oeis-a281312.R1 of A281312: Numbers n such that sigma(4*(n-1)) is prime.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A281312: the sequence is `2 ^ i + 1` with `2 ^ (i + 3) - 1` a Mersenne prime

`sigma` is multiplicative and `sigma (2 ^ j) = 2 ^ (j + 1) - 1 > 1`, so `sigma (4 (n - 1))` is prime
exactly when `n - 1 = 2 ^ i` and `2 ^ (i + 3) - 1` is prime (`mem_S`). The three claims then read:

* the terms of index 7 to 10 are given by the Mersenne exponents 61, 89, 107, 127: this needs the list
  of the Mersenne primes with exponent at most 127, which is `H2` (a known, finite statement);
* a term is prime only if `i = 0` or `i = 2 ^ t` (a Fermat prime). The cases `t ≤ 4` give 5, 17, 65537
  and are settled here. For `t ≥ 5` one needs that `2 ^ 2 ^ t + 1` and `2 ^ (2 ^ t + 3) - 1` are not both
  prime: this is `H1`, the open core. It follows from the conjecture that there is no Fermat prime
  beyond 65537, and conversely the second claim of the statement implies `H1`, so nothing is lost;
* the last claim (`sigma = 2 ^ q - 1 > 3`) is proved here outright.
-/

namespace OMA.R_oeis_a281312_R1

open ArithmeticFunction OMA.S_oeis_a281312

/-- Open core: no Fermat number `2 ^ 2 ^ t + 1` with `t ≥ 5` is prime together with the Mersenne
number of exponent `2 ^ t + 3`. -/
def H1 : Prop := ∀ t : ℕ, 5 ≤ t → ¬ ((2 ^ 2 ^ t + 1).Prime ∧ (2 ^ (2 ^ t + 3) - 1).Prime)

/-- The Mersenne primes with exponent at most 127. -/
def H2 : Prop := ∀ p : ℕ, p ≤ 127 →
  ((2 ^ p - 1).Prime ↔ p ∈ ({2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127} : Finset ℕ))

lemma sigma_two_pow (j : ℕ) : sigma 1 (2 ^ j) = 2 ^ (j + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq (le_refl 2)]
  simp

lemma sigma_eq_one {m : ℕ} (h : sigma 1 m = 1) : m = 1 := by
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · interval_cases m
    · simp at h
    · rfl
  · exfalso
    rw [sigma_one_apply] at h
    have := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self m (by omega))
    omega

lemma sig (i : ℕ) : sigma 1 (4 * (2 ^ i + 1 - 1)) = 2 ^ (i + 3) - 1 := by
  have : 4 * (2 ^ i + 1 - 1) = 2 ^ (i + 2) := by
    rw [Nat.add_sub_cancel]
    ring
  rw [this, sigma_two_pow]

lemma mem_S (n : ℕ) : n ∈ S ↔ ∃ i, n = 2 ^ i + 1 ∧ (2 ^ (i + 3) - 1).Prime := by
  constructor
  · intro h
    change (sigma 1 (4 * (n - 1))).Prime at h
    have hn : n - 1 ≠ 0 := by
      intro h0
      rw [h0] at h
      simp at h
      exact Nat.not_prime_zero h
    obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_two_pow_mul_odd hn
    have hc : Nat.Coprime (2 ^ (a + 2)) m :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (fun hd => by
        obtain ⟨k, hk⟩ := hm
        omega))
    have e4 : 4 * (n - 1) = 2 ^ (a + 2) * m := by
      rw [e]
      ring
    rw [e4, isMultiplicative_sigma.map_mul_of_coprime hc, sigma_two_pow] at h
    have h7 : 2 ^ (a + 2 + 1) - 1 ≠ 1 := by
      have : 2 ^ 3 ≤ 2 ^ (a + 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases Nat.prime_mul_iff.1 h with ⟨hp, h1⟩ | ⟨_, h1⟩
    · have hm1 := sigma_eq_one h1
      rw [hm1, mul_one] at e
      exact ⟨a, by omega, hp⟩
    · exact absurd h1 h7
  · rintro ⟨i, rfl, hp⟩
    change (sigma 1 (4 * (2 ^ i + 1 - 1))).Prime
    rw [sig]
    exact hp

lemma count_S (i0 : ℕ) [DecidablePred (· ∈ S)] : Nat.count (· ∈ S) (2 ^ i0 + 1) =
    ((Finset.range i0).filter fun i => (2 ^ (i + 3) - 1).Prime).card := by
  have inj : Function.Injective fun i : ℕ => 2 ^ i + 1 := fun a b h =>
    Nat.pow_right_injective (le_refl 2) (by simpa using h)
  rw [Nat.count_eq_card_filter_range]
  refine (congrArg Finset.card ?_).trans (Finset.card_image_of_injective _ inj)
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, mem_S]
  constructor
  · rintro ⟨hlt, i, rfl, hp⟩
    exact ⟨i, ⟨(Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by omega), hp⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
    have := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).2 hi
    exact ⟨by omega, i, rfl, hp⟩

lemma nth_S (h2 : H2) (i0 c : ℕ) (hi : i0 + 3 ≤ 127)
    (hP : i0 + 3 ∈ ({2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127} : Finset ℕ))
    (hc : ((Finset.range i0).filter fun i =>
      i + 3 ∈ ({2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127} : Finset ℕ)).card = c) :
    Nat.nth (· ∈ S) c = 2 ^ i0 + 1 := by
  classical
  have hm : (2 ^ i0 + 1) ∈ S := (mem_S _).2 ⟨i0, rfl, (h2 _ hi).2 hP⟩
  have key := Nat.nth_count (p := (· ∈ S)) hm
  rw [count_S] at key
  have e : ((Finset.range i0).filter fun i => (2 ^ (i + 3) - 1).Prime) =
      (Finset.range i0).filter fun i =>
        i + 3 ∈ ({2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127} : Finset ℕ) :=
    Finset.filter_congr fun i hi' => h2 (i + 3) (by
      have := Finset.mem_range.1 hi'
      omega)
  rw [e, hc] at key
  exact key

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281312.main := by
  intro h1 h2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [nth_S h2 58 7 (by norm_num) (by decide) (by decide)]
    norm_num
  · rw [nth_S h2 86 8 (by norm_num) (by decide) (by decide)]
    norm_num
  · rw [nth_S h2 104 9 (by norm_num) (by decide) (by decide)]
    norm_num
  · rw [nth_S h2 124 10 (by norm_num) (by decide) (by decide)]
    norm_num
  · ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hS, hn⟩
      obtain ⟨i, rfl, hp⟩ := (mem_S n).1 hS
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · norm_num
      · obtain ⟨t, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) hi.ne' hn
        rcases Nat.lt_or_ge t 5 with ht | ht
        · interval_cases t
          · norm_num at hp
          · norm_num
          · norm_num
          · norm_num at hp
          · norm_num
        · exact absurd ⟨hn, hp⟩ (h1 t ht)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨(mem_S _).2 ⟨0, by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨(mem_S _).2 ⟨2, by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨(mem_S _).2 ⟨4, by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨(mem_S _).2 ⟨16, by norm_num, by norm_num⟩, by norm_num⟩
  · intro n hn
    obtain ⟨i, rfl, _⟩ := (mem_S n).1 hn
    rw [sig]
    have : 2 ^ 3 ≤ 2 ^ (i + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨by omega, i + 3, rfl⟩

end OMA.R_oeis_a281312_R1
