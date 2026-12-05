import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-!
Three-way valuation and Fermat-factor reduction for the 3-coprime, 8-divisible exponent
branch. Splits padicValNat 2 n congruent to 0 mod 8 into 8 mod 16 (forcing 257 into S with
exact 4112-periodic square characterization and simple-source threshold 4111), 16 mod 32
(forcing 65537 into S with simple-source threshold 262147), and 0 mod 32 (proving Euler
and Landry Fermat-factor memberships 641 in S at 32 mod 64 and 67280421310721 in S at
64 mod 128).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

-- Exact 8-mod-16 branch: 257 is in S with 4112-periodic square criterion and simple-source bound 4111.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 136 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 16 = 8 → 257 ∈ S →
    (257 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ↔ padicValNat 2 n % 4112 = 2056) →
    (padicValNat 2 n % 4112 = 2056 ∨
      (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ q % 1542 = 1027 ∧ 4111 ≤ q ∧ 257 ∣ 1 + q) ∨
      (∃ q ∈ S, q ≠ 257 ∧ 257 ∣ 1 + q ^ n.factorization q)) →
    padicValNat 2 n ≤ A

-- Exact 16-mod-32 branch: 65537 is in S with simple-source bound 262147.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q) ∨
      (∃ q ∈ S, q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q)) →
    padicValNat 2 n ≤ A

-- High 32-divisible branch: Euler F5 and Landry F6 Fermat-factor memberships in S.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 128 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    32 ∣ padicValNat 2 n →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ∈ S ∧ 274177 ∣ n) →
    padicValNat 2 n ≤ A

-- Section 1. Lucas primality certificates for Fermat factors of F5 and F6.

theorem lprime_2998279 : Nat.Prime 2998279 := by
  refine lucas_primality 2998279 (3 : ZMod 2998279) ?_ (fun q hq hd => ?_)
  · rw [show 2998279 - 1 = 2998278 from by norm_num]
    reduce_mod_char
  · have e : 2998279 - 1 = [2 ^ 1, 3 ^ 2, 166571 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2998279 - 1) / 2 = 1499139 from by norm_num]
      have h2 : (3 : ZMod 2998279) ^ 1499139 = ((2998278 : ℕ) : ZMod 2998279) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2998279 - 1) / 3 = 999426 from by norm_num]
      have h2 : (3 : ZMod 2998279) ^ 999426 = ((2714024 : ℕ) : ZMod 2998279) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2998279 - 1) / 166571 = 18 from by norm_num]
      have h2 : (3 : ZMod 2998279) ^ 18 = ((642498 : ℕ) : ZMod 2998279) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lprime_6700417 : Nat.Prime 6700417 := by
  refine lucas_primality 6700417 (5 : ZMod 6700417) ?_ (fun q hq hd => ?_)
  · rw [show 6700417 - 1 = 6700416 from by norm_num]
    reduce_mod_char
  · have e : 6700417 - 1 = [2 ^ 7, 3 ^ 1, 17449 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6700417 - 1) / 2 = 3350208 from by norm_num]
      have h2 : (5 : ZMod 6700417) ^ 3350208 = ((6700416 : ℕ) : ZMod 6700417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6700417 - 1) / 3 = 2233472 from by norm_num]
      have h2 : (5 : ZMod 6700417) ^ 2233472 = ((660974 : ℕ) : ZMod 6700417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6700417 - 1) / 17449 = 384 from by norm_num]
      have h2 : (5 : ZMod 6700417) ^ 384 = ((1909498 : ℕ) : ZMod 6700417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lprime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq lprime_2998279).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- Section 2. Periodicity modulo 257^2 = 66049 and Fermat-factor forcing helpers.

lemma pow2_mod66049 (a : ℕ) : (2 ^ a + 1) % 66049 = (2 ^ (a % 4112) + 1) % 66049 := by
  conv_lhs => rw [← Nat.div_add_mod a 4112]
  have h4112 : (2 ^ (4112 * (a / 4112))) % 66049 = 1 := by
    have base : (2 ^ 4112) % 66049 = 1 := by
      rw [show (4112 : ℕ) = 257 * 16 from rfl, pow_mul, Nat.pow_mod]
      decide +kernel
    rw [pow_mul, Nat.pow_mod, base, one_pow]
    norm_num
  rw [pow_add, Nat.add_mod, Nat.mul_mod, h4112, one_mul]
  simp

lemma dvd66049_iff_mod4112 {a : ℕ} (ha16 : a % 16 = 8) :
    257 ^ 2 ∣ 2 ^ a + 1 ↔ a % 4112 = 2056 := by
  rw [show (257 ^ 2 : ℕ) = 66049 from by norm_num, Nat.dvd_iff_mod_eq_zero, pow2_mod66049]
  have hr16 : (a % 4112) % 16 = 8 := by omega
  have hr_eq : a % 4112 = 16 * ((a % 4112) / 16) + 8 := by omega
  set k := (a % 4112) / 16
  have hk_lt : k < 257 := by omega
  rw [hr_eq, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  rw [show 2 ^ 16 % 66049 = 65536 from by norm_num, show 2 ^ 8 % 66049 = 256 from by norm_num]
  have hcheck : ∀ j : Fin 257, ((65536 ^ j.val % 66049 * 256 % 66049 + 1 % 66049) % 66049 = 0 ↔ j.val = 128) := by
    decide +kernel
  have hiff := hcheck ⟨k, hk_lt⟩
  dsimp at hiff
  constructor
  · intro h0
    have hk128 : k = 128 := hiff.mp h0
    omega
  · intro ha2056
    have hk128 : k = 128 := by omega
    exact hiff.mpr hk128

lemma dvd_n_of_dvd_two_pow_add_one {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1 + 2 ^ padicValNat 2 n) : p ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn0⟩
  have hd' : p ∣ 1 + 2 ^ n.factorization 2 := by rwa [fact2_eq]
  exact dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src h h2pf hd')

lemma mem_S_of_mod3_two {n p : ℕ} {S : Finset ℕ} (hn0 : n ≠ 0)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hpn : p ∣ n) : p ∈ S := by
  have hppf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have heven : n.factorization p % 2 = 0 := hq2 p hppf hp3
  have hpos : 1 ≤ n.factorization p := fact_pos hppf
  have hge2 : 2 ≤ n.factorization p := by omega
  exact (hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr hge2⟩

lemma simple_src_65537 {q : ℕ} (hq2 : q % 2 = 1) (hq3 : q % 3 = 1) (hd : 65537 ∣ 1 + q) :
    q % 393222 = 262147 ∧ 262147 ≤ q := by
  have hk2 : (1 + q) % 2 = 0 := by rw [Nat.add_mod, hq2]
  have hk3 : (1 + q) % 3 = 2 := by rw [Nat.add_mod, hq3]
  obtain ⟨k, hk⟩ := hd
  rw [hk, Nat.mul_mod, show 65537 % 2 = 1 from by norm_num, one_mul, Nat.mod_mod] at hk2
  rw [hk, Nat.mul_mod, show 65537 % 3 = 2 from by norm_num] at hk3
  have hk6_check : ∀ r : Fin 6, r.val % 2 = 0 → 2 * (r.val % 3) % 3 = 2 → r.val = 4 := by decide
  have hr2 : k % 6 % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd k (by norm_num : 2 ∣ 6)]
    exact hk2
  have hr3 : 2 * (k % 6 % 3) % 3 = 2 := by
    rw [Nat.mod_mod_of_dvd k (by norm_num : 3 ∣ 6)]
    exact hk3
  have hk6 : k % 6 = 4 := hk6_check ⟨k % 6, Nat.mod_lt _ (by norm_num)⟩ hr2 hr3
  set m := k / 6
  have hk_eq : k = 6 * m + 4 := by
    have hdiv := Nat.div_add_mod k 6
    rw [hk6] at hdiv
    exact hdiv.symm
  have h1 : 1 + q = 393222 * m + 262148 := by
    rw [hk, hk_eq, mul_add, ← mul_assoc,
      show 65537 * 6 = 393222 from by norm_num,
      show 65537 * 4 = 262148 from by norm_num]
  have hq_eq : q = 393222 * m + 262147 := by
    have h2 : q + 1 = (393222 * m + 262147) + 1 := by
      rw [add_comm q 1, h1, add_assoc, show 262147 + 1 = 262148 from by norm_num]
    exact Nat.add_right_cancel h2
  refine ⟨?_, ?_⟩
  · rw [hq_eq, Nat.mul_add_mod]
  · rw [hq_eq]
    exact Nat.le_add_left _ _

-- Section 3. Main reduction theorem.

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3),
    fun n h S hS hc hna h3n ha2 ha125 hsimp hq2 hz hcard hsrc ha8 h257 h65537 => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  by_cases ha16 : padicValNat 2 n % 16 = 8
  · have ha136 : 136 ≤ padicValNat 2 n := by omega
    have h257S : 257 ∈ S := h257 ha16
    have hiff257 := dvd66049_iff_mod4112 ha16
    have hdich257 : padicValNat 2 n % 4112 = 2056 ∨
        (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ q % 1542 = 1027 ∧ 4111 ≤ q ∧ 257 ∣ 1 + q) ∨
        (∃ q ∈ S, q ≠ 257 ∧ 257 ∣ 1 + q ^ n.factorization q) := by
      rcases hsrc 257 h257S with hdsq | ⟨q, hqpf, hq2_ne, hq257_ne, h257q⟩
      · exact Or.inl (hiff257.mp hdsq)
      · by_cases hqS : q ∈ S
        · exact Or.inr (Or.inr ⟨q, hqS, hq257_ne, h257q⟩)
        · right; left
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
          have hnot_sq : ¬ q ^ 2 ∣ n := fun hsq => hqS ((hS q).mpr ⟨hqp, hq2_ne, hsq⟩)
          have hnot_ge2 : ¬ 2 ≤ n.factorization q :=
            fun hge => hnot_sq ((hqp.pow_dvd_iff_le_factorization hn0).mpr hge)
          have he_pos : 1 ≤ n.factorization q := fact_pos hqpf
          have he1 : n.factorization q = 1 := by omega
          have hq3_1 : q % 3 = 1 := hsimp q hqpf hq2_ne he1
          have hq_odd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq2_ne
          have h257q1 : 257 ∣ 1 + q := by simpa [he1] using h257q
          have hq1542 : q % 1542 = 1027 := by omega
          have hq4111 : 4111 ≤ q := by
            by_contra hlt
            have hcand : q = 1027 ∨ q = 2569 := by omega
            rcases hcand with rfl | rfl <;> norm_num at hqp
          exact ⟨q, hqpf, hqS, he1, hq1542, hq4111, h257q1⟩
    exact (h1 n h S hS hc hna h3n ha136 hsimp hq2 hz hcard hsrc ha16 h257S hiff257 hdich257).trans
      (le_max_left _ _)
  · by_cases ha32 : padicValNat 2 n % 32 = 16
    · have ha144 : 144 ≤ padicValNat 2 n := by omega
      have h65537S : 65537 ∈ S := h65537 ha32
      have hdich65537 : 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
          (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q) ∨
          (∃ q ∈ S, q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q) := by
        rcases hsrc 65537 h65537S with hdsq | ⟨q, hqpf, hq2_ne, hq_ne, hdiv⟩
        · exact Or.inl hdsq
        · by_cases hqS : q ∈ S
          · exact Or.inr (Or.inr ⟨q, hqS, hq_ne, hdiv⟩)
          · right; left
            have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
            have hnot_sq : ¬ q ^ 2 ∣ n := fun hsq => hqS ((hS q).mpr ⟨hqp, hq2_ne, hsq⟩)
            have hnot_ge2 : ¬ 2 ≤ n.factorization q :=
              fun hge => hnot_sq ((hqp.pow_dvd_iff_le_factorization hn0).mpr hge)
            have he_pos : 1 ≤ n.factorization q := fact_pos hqpf
            have he1 : n.factorization q = 1 := by omega
            have hq3_1 : q % 3 = 1 := hsimp q hqpf hq2_ne he1
            have hq_odd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq2_ne
            have hdiv1 : 65537 ∣ 1 + q := by simpa [he1] using hdiv
            obtain ⟨hq_mod, hq_ge⟩ := simple_src_65537 hq_odd hq3_1 hdiv1
            exact ⟨q, hqpf, hqS, he1, hq_mod, hq_ge, hdiv1⟩
      exact (h2 n h S hS hc hna h3n ha144 hsimp hq2 hz hcard hsrc ha32 h65537S hdich65537).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hd32 : 32 ∣ padicValNat 2 n := by omega
      have ha128 : 128 ≤ padicValNat 2 n := by omega
      have hf5 : padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n := by
        intro hm64
        have hd_f5 : 1 + 2 ^ 32 ∣ 1 + 2 ^ padicValNat 2 n :=
          one_add_pow_dvd_of_odd_mul (e0 := 32) hm64
        have h641_n : 641 ∣ n :=
          dvd_n_of_dvd_two_pow_add_one h (by norm_num) (by norm_num)
            ((by norm_num : 641 ∣ 1 + 2 ^ 32).trans hd_f5)
        have h6700417_n : 6700417 ∣ n :=
          dvd_n_of_dvd_two_pow_add_one h lprime_6700417 (by norm_num)
            ((by norm_num : 6700417 ∣ 1 + 2 ^ 32).trans hd_f5)
        exact ⟨mem_S_of_mod3_two hn0 hS hq2 (by norm_num) (by norm_num) (by norm_num) h641_n, h6700417_n⟩
      have hf6 : padicValNat 2 n % 128 = 64 → 67280421310721 ∈ S ∧ 274177 ∣ n := by
        intro hm128
        have hd_f6 : 1 + 2 ^ 64 ∣ 1 + 2 ^ padicValNat 2 n :=
          one_add_pow_dvd_of_odd_mul (e0 := 64) hm128
        have hbig_n : 67280421310721 ∣ n :=
          dvd_n_of_dvd_two_pow_add_one h lprime_67280421310721 (by norm_num)
            ((by norm_num : 67280421310721 ∣ 1 + 2 ^ 64).trans hd_f6)
        have h274177_n : 274177 ∣ n :=
          dvd_n_of_dvd_two_pow_add_one h (by norm_num) (by norm_num)
            ((by norm_num : 274177 ∣ 1 + 2 ^ 64).trans hd_f6)
        exact ⟨mem_S_of_mod3_two hn0 hS hq2 lprime_67280421310721 (by norm_num) (by norm_num) hbig_n,
          h274177_n⟩
      exact (h3 n h S hS hc hna h3n ha128 hsimp hq2 hz hcard hsrc hd32 hf5 hf6).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
