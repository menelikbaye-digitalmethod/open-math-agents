import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3
-- Credit: @joshuadc11

/-!
# Reduction of the 128 | a thick-kernel branch via cardinality, root-order, and Fermat-factor sieving

We prove unconditionally across the entire `128 ∣ padicValNat 2 n` thick-kernel step:
1. `card_le_44`: `S.card ≤ 44`, by comparing the admissibility product and thickness product via
   `prod_one_add_mul_le` with `c = 5 / 48`.
2. `exists_small_kernel`: `∃ w ∈ S, w ≤ 1100220`, via `one_sub_sum_mul_prod_le` and `S.card ≤ 44`.
3. `mod256`: any prime `z ∣ 2 ^ a + 1` with `128 ∣ a` satisfies `z % 256 = 1`, giving a root
   `z ∈ S` with `z % 768 = 257` and `Even (n.factorization z)`.
4. Exact Fermat-factor kernel and exponent constraints from the unitary balance equation:
   - `H1` (`a % 1024 = 512`, F_9): `2424833 ∈ S`, `4 ∣ v_2424833(n)`, and `v_2424833(n) % 16 ≠ 8`
     (via forbidden primes `107, 13, 97`).
   - `H2` (`a % 4096 = 2048`, F_11): `319489 ∈ S`, `8 ∣ v_319489(n)`, `974849 ∈ S`,
     `8 ∣ v_974849(n)`, and `v_974849(n) % 32 ≠ 16` (via forbidden primes `43, 37, 17, 67, 13, 281, 353`).
   - `H3` (`a % 8192 = 4096`, F_12): `114689 ∈ S`, `Even (v_114689(n))`, and `v_114689(n) % 16 ≠ 8`
     (via unique parentage of `3` from `5` and forbidden prime `17`).
   - `H4`: the remaining dyadic strata of `128 ∣ a`, equipped with all unconditional invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R4

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17

-- H1: The F_9 stratum (a = 512 mod 1024), with forced kernel prime 2424833 and exponent bounds.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∃ w ∈ S, w ≤ 1100220) →
    padicValNat 2 n % 1024 = 512 →
    2424833 ∈ S → 4 ∣ n.factorization 2424833 → n.factorization 2424833 % 16 ≠ 8 →
    padicValNat 2 n ≤ A

-- H2: The F_11 stratum (a = 2048 mod 4096), with forced kernel primes 319489 and 974849.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∃ w ∈ S, w ≤ 1100220) →
    padicValNat 2 n % 4096 = 2048 →
    319489 ∈ S → 8 ∣ n.factorization 319489 →
    974849 ∈ S → 8 ∣ n.factorization 974849 → n.factorization 974849 % 32 ≠ 16 →
    padicValNat 2 n ≤ A

-- H3: The F_12 stratum (a = 4096 mod 8192), with forced kernel prime 114689.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∃ w ∈ S, w ≤ 1100220) →
    padicValNat 2 n % 8192 = 4096 →
    114689 ∈ S → Even (n.factorization 114689) → n.factorization 114689 % 16 ≠ 8 →
    padicValNat 2 n ≤ A

-- H4: Remaining dyadic strata of 128 | a, with proved cardinality, small-prime, and mod-768 root bounds.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∃ w ∈ S, w ≤ 1100220) →
    128 ∣ padicValNat 2 n →
    padicValNat 2 n % 1024 ≠ 512 →
    padicValNat 2 n % 4096 ≠ 2048 →
    padicValNat 2 n % 8192 ≠ 4096 →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 768 = 257 ∧ Even (n.factorization z)) →
    padicValNat 2 n ≤ A

lemma zmod_cast_ne_one {p a : ℕ} (ha : a % p ≠ 1 % p) : ((a : ℕ) : ZMod p) ≠ 1 := by
  intro h
  have h1 : ((a : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  exact ha ((ZMod.natCast_eq_natCast_iff' a 1 p).mp h1)

lemma prime_2424833 : Nat.Prime 2424833 := by
  refine lucas_primality 2424833 (3 : ZMod 2424833) ?_ (fun q hq hd => ?_)
  · rw [show 2424833 - 1 = 2424832 from by norm_num]
    reduce_mod_char
  · have e : 2424833 - 1 = [2 ^ 16, 37 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2424833 - 1) / 2 = 1212416 from by norm_num]
      have h2 : (3 : ZMod 2424833) ^ 1212416 = ((2424832 : ℕ) : ZMod 2424833) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_cast_ne_one (by decide)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2424833 - 1) / 37 = 65536 from by norm_num]
      have h2 : (3 : ZMod 2424833) ^ 65536 = ((2139377 : ℕ) : ZMod 2424833) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_cast_ne_one (by decide)

lemma prime_319489 : Nat.Prime 319489 := by
  refine lucas_primality 319489 (23 : ZMod 319489) ?_ (fun q hq hd => ?_)
  · rw [show 319489 - 1 = 319488 from by norm_num]
    reduce_mod_char
  · have e : 319489 - 1 = [2 ^ 13, 3 ^ 1, 13 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (319489 - 1) / 2 = 159744 from by norm_num]
      have h2 : (23 : ZMod 319489) ^ 159744 = ((319488 : ℕ) : ZMod 319489) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_cast_ne_one (by decide)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (319489 - 1) / 3 = 106496 from by norm_num]
      have h2 : (23 : ZMod 319489) ^ 106496 = ((288206 : ℕ) : ZMod 319489) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_cast_ne_one (by decide)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (319489 - 1) / 13 = 24576 from by norm_num]
      have h2 : (23 : ZMod 319489) ^ 24576 = ((26620 : ℕ) : ZMod 319489) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_cast_ne_one (by decide)

lemma prime_974849 : Nat.Prime 974849 := by
  refine lucas_primality 974849 (3 : ZMod 974849) ?_ (fun q hq hd => ?_)
  · rw [show 974849 - 1 = 974848 from by norm_num]
    reduce_mod_char
  · have e : 974849 - 1 = [2 ^ 13, 7 ^ 1, 17 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (974849 - 1) / 2 = 487424 from by norm_num]
      have h2 : (3 : ZMod 974849) ^ 487424 = ((974848 : ℕ) : ZMod 974849) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_cast_ne_one (by decide)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (974849 - 1) / 7 = 139264 from by norm_num]
      have h2 : (3 : ZMod 974849) ^ 139264 = ((487579 : ℕ) : ZMod 974849) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_cast_ne_one (by decide)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (974849 - 1) / 17 = 57344 from by norm_num]
      have h2 : (3 : ZMod 974849) ^ 57344 = ((190050 : ℕ) : ZMod 974849) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_cast_ne_one (by decide)

lemma prime_114689 : Nat.Prime 114689 := by
  refine lucas_primality 114689 (3 : ZMod 114689) ?_ (fun q hq hd => ?_)
  · rw [show 114689 - 1 = 114688 from by norm_num]
    reduce_mod_char
  · have e : 114689 - 1 = [2 ^ 14, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (114689 - 1) / 2 = 57344 from by norm_num]
      have h2 : (3 : ZMod 114689) ^ 57344 = ((114688 : ℕ) : ZMod 114689) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_cast_ne_one (by decide)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (114689 - 1) / 7 = 16384 from by norm_num]
      have h2 : (3 : ZMod 114689) ^ 16384 = ((72185 : ℕ) : ZMod 114689) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_cast_ne_one (by decide)

/-- The admissibility and thickness products force `S.card ≤ 44`. -/
lemma card_le_44 {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    S.card ≤ 44 := by
  by_contra hlt
  have hk45 : 45 ≤ S.card := by omega
  have h48 : ∏ z ∈ S, (1 + 48 / (z : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hz2 := (hadm1 z hz).2
    have hzq : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hz2
    have hk45q : (45 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hk45
    have hden1 : (0 : ℚ) < (z : ℚ) := by linarith
    have hden2 : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    rw [le_div_iff₀ hden2]
    have hmul : (1 + 48 / (z : ℚ)) * ((z : ℚ) - 2 - (S.card : ℚ)) =
        (z : ℚ) + 46 - (S.card : ℚ) - 48 * (2 + (S.card : ℚ)) / (z : ℚ) := by
      field_simp
      ring
    rw [hmul]
    have h48z : 0 ≤ 48 * (2 + (S.card : ℚ)) / (z : ℚ) := by positivity
    linarith
  have hprod48 : ∏ z ∈ S, (1 + 48 / (z : ℚ)) ≤ 2101 / 2097 := h48.trans hadm2
  have hscale := prod_one_add_mul_le S (fun z => 48 / (z : ℚ)) (5 / 48)
    (by norm_num) (by norm_num) (fun z _ => by positivity)
  have heq : ∏ z ∈ S, (1 + (5 : ℚ) / 48 * (48 / (z : ℚ))) = ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by
    refine Finset.prod_congr rfl fun z _ => ?_
    ring
  rw [heq] at hscale
  have hbound : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 1 + 5 / 48 * (2101 / 2097 - 1) := by
    linarith [hscale, hprod48]
  linarith

/-- With `S.card ≤ 44` and `∏ (1 + 5/z) > 5001/5000`, some kernel prime is at most `1100220`. -/
lemma exists_small_kernel {S : Finset ℕ} (hk : S.card ≤ 44)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    ∃ w ∈ S, w ≤ 1100220 := by
  by_contra hnone
  simp only [not_exists, not_and, not_le] at hnone
  have hsum : ∑ z ∈ S, 5 / (z : ℚ) ≤ 220 / 1100221 := by
    calc
      ∑ z ∈ S, 5 / (z : ℚ) ≤ ∑ _z ∈ S, (5 : ℚ) / 1100221 := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hgt : 1100221 ≤ z := hnone z hz
        have hgtq : (1100221 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hgt
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hgtq
      _ = (S.card : ℚ) * (5 / 1100221) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 44 * (5 / 1100221) := by
        have hk' : (S.card : ℚ) ≤ 44 := by exact_mod_cast hk
        linarith
      _ = 220 / 1100221 := by norm_num
  have hone := one_sub_sum_mul_prod_le S (fun z => 5 / (z : ℚ)) (fun z _ => by positivity)
  have hpos : (0 : ℚ) ≤ ∏ z ∈ S, (1 + 5 / (z : ℚ)) := Finset.prod_nonneg fun z _ => by positivity
  have hmul : (1 - 220 / 1100221) * ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 1 := by
    have hle : (1 : ℚ) - 220 / 1100221 ≤ 1 - ∑ z ∈ S, 5 / (z : ℚ) := by linarith
    exact (mul_le_mul_of_nonneg_right hle hpos).trans hone
  linarith

/-- A prime dividing `2 ^ a + 1` with `128 ∣ a` satisfies `z % 256 = 1`. -/
lemma mod256 {z a : ℕ} (hzp : z.Prime) (hz : 2 < z) (h128 : 128 ∣ a) (hd : z ∣ 2 ^ a + 1) :
    z % 256 = 1 := by
  have hf : Fact z.Prime := ⟨hzp⟩
  obtain ⟨m, rfl⟩ := h128
  have e1 := neg_one_of_dvd hd
  have hx128 : ((2 : ZMod z) ^ m) ^ 128 = -1 := by rw [← pow_mul, mul_comm]; exact e1
  have hord : orderOf ((2 : ZMod z) ^ m) = 2 ^ (7 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 7)
      (by rw [show (2 : ℕ) ^ 7 = 128 by norm_num, hx128]; exact neg_one_ne_one hz)
      (by rw [show (2 : ℕ) ^ (7 + 1) = 128 * 2 by norm_num, pow_mul, hx128]; norm_num)
  have hx0 : (2 : ZMod z) ^ m ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at hx128
    exact one_ne_zero (neg_eq_zero.mp hx128.symm)
  obtain ⟨k, hk⟩ := hord ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have := hzp.two_le
  omega

/-- Every odd prime dividing a unitary component `1 + q ^ v_q(n)` divides `n`. -/
lemma odd_prime_dvd_of_component {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hrp : r.Prime) (hr2 : r ≠ 2)
    (hdvd : r ∣ 1 + q ^ n.factorization q) : r ∣ n := by
  have h1 : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← prod_eq_two_mul h]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq
  have hr2n : r ∣ 2 * n := hdvd.trans h1
  have hcop : Nat.Coprime r 2 := hrp.coprime_iff_not_dvd.mpr fun h2 =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h2)
  exact hcop.dvd_of_dvd_mul_left hr2n

/-- If an odd prime `r ∣ q ^ d + 1` does not divide `n`, then `v_q(n)` is not an odd multiple of `d`. -/
lemma exp_mod_ne_of_not_dvd {n q r d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hqp : q.Prime) (hqn : q ∣ n) (hrp : r.Prime) (hr2 : r ≠ 2) (hrn : ¬ r ∣ n)
    (_hd : 0 < d) (hrqd : r ∣ q ^ d + 1) :
    n.factorization q % (2 * d) ≠ d := by
  intro hmod
  have hqpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, h.2.ne'⟩
  have hdiv := Nat.div_add_mod (n.factorization q) (2 * d)
  rw [hmod] at hdiv
  have heq : n.factorization q = d * (2 * (n.factorization q / (2 * d)) + 1) := by linarith
  have hodd : Odd (2 * (n.factorization q / (2 * d)) + 1) := ⟨n.factorization q / (2 * d), rfl⟩
  have hpow : q ^ d + 1 ∣ 1 + q ^ n.factorization q := by
    rw [add_comm 1, heq, pow_mul]
    simpa [one_pow] using hodd.nat_add_dvd_pow_add_pow (q ^ d) 1
  exact hrn (odd_prime_dvd_of_component h hqpf hrp hr2 (hrqd.trans hpow))

/-- Every odd prime dividing `2 ^ (padicValNat 2 n) + 1` divides `n` when `padicValNat 2 n ≠ 0`. -/
lemma odd_prime_dvd_of_two_pow {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha0 : padicValNat 2 n ≠ 0) (hqp : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 2 ^ padicValNat 2 n + 1) : q ∣ n := by
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr ha0)
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, h.2.ne'⟩
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [add_comm] at hd
  rw [← hfac] at hd
  exact odd_prime_dvd_of_component h h2pf hqp hq2 hd

lemma pow_two_mul_modEq {p k k' r s : ℕ} (hk : k' = 2 * k)
    (h1 : 2 ^ k ≡ r [MOD p]) (h2 : r * r % p = s % p) :
    2 ^ k' ≡ s [MOD p] := by
  rw [hk, two_mul, pow_add]
  exact (h1.mul h1).trans h2

lemma dvd_F9_2424833 : 2424833 ∣ 2 ^ 512 + 1 := by
  have h16 : 2 ^ 16 ≡ 65536 [MOD 2424833] := by decide
  have h32 : 2 ^ 32 ≡ 588053 [MOD 2424833] := pow_two_mul_modEq (by decide) h16 (by decide)
  have h64 : 2 ^ 64 ≡ 896679 [MOD 2424833] := pow_two_mul_modEq (by decide) h32 (by decide)
  have h128 : 2 ^ 128 ≡ 2253235 [MOD 2424833] := pow_two_mul_modEq (by decide) h64 (by decide)
  have h256 : 2 ^ 256 ≡ 1126485 [MOD 2424833] := pow_two_mul_modEq (by decide) h128 (by decide)
  have h512 : 2 ^ 512 ≡ 2424832 [MOD 2424833] := pow_two_mul_modEq (by decide) h256 (by decide)
  exact Nat.dvd_of_mod_eq_zero ((h512.add_right 1).trans (by decide : 2424832 + 1 ≡ 0 [MOD 2424833]))

lemma dvd_F11_319489 : 319489 ∣ 2 ^ 2048 + 1 := by
  have h16 : 2 ^ 16 ≡ 65536 [MOD 319489] := by decide
  have h32 : 2 ^ 32 ≡ 76669 [MOD 319489] := pow_two_mul_modEq (by decide) h16 (by decide)
  have h64 : 2 ^ 64 ≡ 176939 [MOD 319489] := pow_two_mul_modEq (by decide) h32 (by decide)
  have h128 : 2 ^ 128 ≡ 43633 [MOD 319489] := pow_two_mul_modEq (by decide) h64 (by decide)
  have h256 : 2 ^ 256 ≡ 3738 [MOD 319489] := pow_two_mul_modEq (by decide) h128 (by decide)
  have h512 : 2 ^ 512 ≡ 234617 [MOD 319489] := pow_two_mul_modEq (by decide) h256 (by decide)
  have h1024 : 2 ^ 1024 ≡ 57390 [MOD 319489] := pow_two_mul_modEq (by decide) h512 (by decide)
  have h2048 : 2 ^ 2048 ≡ 319488 [MOD 319489] := pow_two_mul_modEq (by decide) h1024 (by decide)
  exact Nat.dvd_of_mod_eq_zero ((h2048.add_right 1).trans (by decide : 319488 + 1 ≡ 0 [MOD 319489]))

lemma dvd_F11_974849 : 974849 ∣ 2 ^ 2048 + 1 := by
  have h16 : 2 ^ 16 ≡ 65536 [MOD 974849] := by decide
  have h32 : 2 ^ 32 ≡ 757451 [MOD 974849] := pow_two_mul_modEq (by decide) h16 (by decide)
  have h64 : 2 ^ 64 ≡ 236035 [MOD 974849] := pow_two_mul_modEq (by decide) h32 (by decide)
  have h128 : 2 ^ 128 ≡ 875724 [MOD 974849] := pow_two_mul_modEq (by decide) h64 (by decide)
  have h256 : 2 ^ 256 ≡ 262554 [MOD 974849] := pow_two_mul_modEq (by decide) h128 (by decide)
  have h512 : 2 ^ 512 ≡ 105579 [MOD 974849] := pow_two_mul_modEq (by decide) h256 (by decide)
  have h1024 : 2 ^ 1024 ≡ 501775 [MOD 974849] := pow_two_mul_modEq (by decide) h512 (by decide)
  have h2048 : 2 ^ 2048 ≡ 974848 [MOD 974849] := pow_two_mul_modEq (by decide) h1024 (by decide)
  exact Nat.dvd_of_mod_eq_zero ((h2048.add_right 1).trans (by decide : 974848 + 1 ≡ 0 [MOD 974849]))

lemma dvd_F12_114689 : 114689 ∣ 2 ^ 4096 + 1 := by
  have h16 : 2 ^ 16 ≡ 65536 [MOD 114689] := by decide
  have h32 : 2 ^ 32 ≡ 93624 [MOD 114689] := pow_two_mul_modEq (by decide) h16 (by decide)
  have h64 : 2 ^ 64 ≡ 2484 [MOD 114689] := pow_two_mul_modEq (by decide) h32 (by decide)
  have h128 : 2 ^ 128 ≡ 91739 [MOD 114689] := pow_two_mul_modEq (by decide) h64 (by decide)
  have h256 : 2 ^ 256 ≡ 50612 [MOD 114689] := pow_two_mul_modEq (by decide) h128 (by decide)
  have h512 : 2 ^ 512 ≡ 110418 [MOD 114689] := pow_two_mul_modEq (by decide) h256 (by decide)
  have h1024 : 2 ^ 1024 ≡ 5890 [MOD 114689] := pow_two_mul_modEq (by decide) h512 (by decide)
  have h2048 : 2 ^ 2048 ≡ 56022 [MOD 114689] := pow_two_mul_modEq (by decide) h1024 (by decide)
  have h4096 : 2 ^ 4096 ≡ 114688 [MOD 114689] := pow_two_mul_modEq (by decide) h2048 (by decide)
  exact Nat.dvd_of_mod_eq_zero ((h4096.add_right 1).trans (by decide : 114688 + 1 ≡ 0 [MOD 114689]))

lemma pow_mod_step {q a k k' r s : ℕ} (hk : k' = 2 * k)
    (h1 : a ^ k ≡ r [MOD q]) (h2 : r * r % q = s % q) :
    a ^ k' ≡ s [MOD q] := by
  rw [hk, two_mul, pow_add]
  exact (h1.mul h1).trans h2

lemma dvd_pow_add_one_of_mod {q p d r : ℕ} (h1 : p ≡ r [MOD q]) (h2 : q ∣ r ^ d + 1) :
    q ∣ p ^ d + 1 :=
  ((h1.pow d).add_right 1).dvd_iff dvd_rfl |>.mpr h2

lemma mem_S_of_even_exp {n q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hqp : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hmod : n.factorization q % 2 ≠ 1) :
    q ∈ S := by
  have hpos : 1 ≤ n.factorization q := hqp.factorization_pos_of_dvd h.2.ne' hqn
  have hge2 : 2 ≤ n.factorization q := by omega
  exact (hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization h.2.ne').mpr hge2⟩

lemma odd_mul_of_mod {a c : ℕ} (h : a % (2 * c) = c) : a = c * (2 * (a / (2 * c)) + 1) := by
  have h1 := Nat.div_add_mod a (2 * c)
  rw [h] at h1
  linarith

lemma four_dvd_of_mod {e : ℕ} (h1 : e % 2 ≠ 1) (h2 : e % 4 ≠ 2) : 4 ∣ e := by omega

lemma eight_dvd_of_mod {e : ℕ} (h1 : e % 2 ≠ 1) (h2 : e % 4 ≠ 2) (h4 : e % 8 ≠ 4) : 8 ∣ e := by omega

lemma mod768_of_mod256_mod3 {z : ℕ} (h1 : z % 256 = 1) (h2 : z % 3 = 2) : z % 768 = 257 := by omega

lemma two_lt_of_le128 {z : ℕ} (h : 128 ≤ z) : 2 < z := by omega

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres
    h16 h64 h31 hl h223 h607 h48 hthick hS2 h128 => ?_⟩
  have hcard44 : S.card ≤ 44 := card_le_44 hadm1 hadm2 hthick
  have hsmall : ∃ w ∈ S, w ≤ 1100220 := exists_small_kernel hcard44 hthick
  have ha0 : padicValNat 2 n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 48) h48)
  have hforb : ∀ r : ℕ, r.Prime → r < 2100 →
      r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 7 → r ≠ 19 → r ≠ 31 → r ≠ 223 → r ≠ 607 → ¬ r ∣ n := by
    intro r hrp hlt h2 h3' h5' h7' h19' h31' h223' h607' hrn
    rcases hl r hrp hrn hlt with e | e | e | e | e | e | e | e <;> contradiction
  by_cases hc1 : padicValNat 2 n % 1024 = 512
  · have hF9 : 2424833 ∣ 2 ^ padicValNat 2 n + 1 := by
      rw [odd_mul_of_mod (c := 512) hc1]
      exact dvd_F9_2424833.trans (odd_mult ⟨padicValNat 2 n / 1024, rfl⟩)
    have hqn : 2424833 ∣ n := odd_prime_dvd_of_two_pow h ha0 prime_2424833 (by decide) hF9
    have hm1 : n.factorization 2424833 % 2 ≠ 1 :=
      exp_mod_ne_of_not_dvd (d := 1) h prime_2424833 hqn (by norm_num : Nat.Prime 107) (by decide)
        (hforb 107 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)) (by decide)
        (dvd_pow_add_one_of_mod (d := 1) (r := 106) (by decide) (by norm_num))
    have hm2 : n.factorization 2424833 % 4 ≠ 2 :=
      exp_mod_ne_of_not_dvd (d := 2) h prime_2424833 hqn (by norm_num : Nat.Prime 13) (by decide)
        (hforb 13 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)) (by decide)
        (dvd_pow_add_one_of_mod (d := 2) (r := 8) (by decide) (by norm_num))
    have hm8 : n.factorization 2424833 % 16 ≠ 8 := by
      have hd8 : 97 ∣ 2424833 ^ 8 + 1 := by
        have h1 : 2424833 ^ 1 ≡ 27 [MOD 97] := by decide
        have h2 : 2424833 ^ 2 ≡ 50 [MOD 97] := pow_mod_step (by decide) h1 (by decide)
        have h4 : 2424833 ^ 4 ≡ 75 [MOD 97] := pow_mod_step (by decide) h2 (by decide)
        have h8 : 2424833 ^ 8 ≡ 96 [MOD 97] := pow_mod_step (by decide) h4 (by decide)
        exact Nat.dvd_of_mod_eq_zero ((h8.add_right 1).trans (by decide : 96 + 1 ≡ 0 [MOD 97]))
      exact exp_mod_ne_of_not_dvd (d := 8) h prime_2424833 hqn (by norm_num : Nat.Prime 97) (by decide)
        (hforb 97 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)) (by decide) hd8
    have hmemS : 2424833 ∈ S := mem_S_of_even_exp h hS prime_2424833 (by decide) hqn hm1
    have h4e : 4 ∣ n.factorization 2424833 := four_dvd_of_mod hm1 hm2
    exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h607 h48
      hthick hS2 hcard44 hsmall hc1 hmemS h4e hm8).trans (le_max_of_le_left (le_max_left _ _))
  by_cases hc2 : padicValNat 2 n % 4096 = 2048
  · have hF11a : 319489 ∣ 2 ^ padicValNat 2 n + 1 := by
      rw [odd_mul_of_mod (c := 2048) hc2]
      exact dvd_F11_319489.trans (odd_mult ⟨padicValNat 2 n / 4096, rfl⟩)
    have hF11b : 974849 ∣ 2 ^ padicValNat 2 n + 1 := by
      rw [odd_mul_of_mod (c := 2048) hc2]
      exact dvd_F11_974849.trans (odd_mult ⟨padicValNat 2 n / 4096, rfl⟩)
    have hqna : 319489 ∣ n := odd_prime_dvd_of_two_pow h ha0 prime_319489 (by decide) hF11a
    have hqnb : 974849 ∣ n := odd_prime_dvd_of_two_pow h ha0 prime_974849 (by decide) hF11b
    have hma1 : n.factorization 319489 % 2 ≠ 1 :=
      exp_mod_ne_of_not_dvd (d := 1) h prime_319489 hqna (by norm_num : Nat.Prime 43) (by decide)
        (hforb 43 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)) (by decide)
        (dvd_pow_add_one_of_mod (d := 1) (r := 42) (by decide) (by norm_num))
    have hma2 : n.factorization 319489 % 4 ≠ 2 :=
      exp_mod_ne_of_not_dvd (d := 2) h prime_319489 hqna (by norm_num : Nat.Prime 37) (by decide)
        (hforb 37 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)) (by decide)
        (dvd_pow_add_one_of_mod (d := 2) (r := 31) (by decide) (by norm_num))
    have hma4 : n.factorization 319489 % 8 ≠ 4 :=
      exp_mod_ne_of_not_dvd (d := 4) h prime_319489 hqna (by norm_num : Nat.Prime 17) (by decide)
        (hforb 17 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)) (by decide)
        (dvd_pow_add_one_of_mod (d := 4) (r := 8) (by decide) (by norm_num))
    have hmb1 : n.factorization 974849 % 2 ≠ 1 :=
      exp_mod_ne_of_not_dvd (d := 1) h prime_974849 hqnb (by norm_num : Nat.Prime 67) (by decide)
        (hforb 67 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)) (by decide)
        (dvd_pow_add_one_of_mod (d := 1) (r := 66) (by decide) (by norm_num))
    have hmb2 : n.factorization 974849 % 4 ≠ 2 :=
      exp_mod_ne_of_not_dvd (d := 2) h prime_974849 hqnb (by norm_num : Nat.Prime 13) (by decide)
        (hforb 13 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)) (by decide)
        (dvd_pow_add_one_of_mod (d := 2) (r := 5) (by decide) (by norm_num))
    have hmb4 : n.factorization 974849 % 8 ≠ 4 := by
      have hd4 : 281 ∣ 974849 ^ 4 + 1 := by
        have h1 : 974849 ^ 1 ≡ 60 [MOD 281] := by decide
        have h2 : 974849 ^ 2 ≡ 228 [MOD 281] := pow_mod_step (by decide) h1 (by decide)
        have h4 : 974849 ^ 4 ≡ 280 [MOD 281] := pow_mod_step (by decide) h2 (by decide)
        exact Nat.dvd_of_mod_eq_zero ((h4.add_right 1).trans (by decide : 280 + 1 ≡ 0 [MOD 281]))
      exact exp_mod_ne_of_not_dvd (d := 4) h prime_974849 hqnb (by norm_num : Nat.Prime 281) (by decide)
        (hforb 281 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)) (by decide) hd4
    have hmb16 : n.factorization 974849 % 32 ≠ 16 := by
      have hd16 : 353 ∣ 974849 ^ 16 + 1 := by
        have h1 : 974849 ^ 1 ≡ 216 [MOD 353] := by decide
        have h2 : 974849 ^ 2 ≡ 60 [MOD 353] := pow_mod_step (by decide) h1 (by decide)
        have h4 : 974849 ^ 4 ≡ 70 [MOD 353] := pow_mod_step (by decide) h2 (by decide)
        have h8 : 974849 ^ 8 ≡ 311 [MOD 353] := pow_mod_step (by decide) h4 (by decide)
        have h16 : 974849 ^ 16 ≡ 352 [MOD 353] := pow_mod_step (by decide) h8 (by decide)
        exact Nat.dvd_of_mod_eq_zero ((h16.add_right 1).trans (by decide : 352 + 1 ≡ 0 [MOD 353]))
      exact exp_mod_ne_of_not_dvd (d := 16) h prime_974849 hqnb (by norm_num : Nat.Prime 353) (by decide)
        (hforb 353 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)) (by decide) hd16
    have hmema : 319489 ∈ S := mem_S_of_even_exp h hS prime_319489 (by decide) hqna hma1
    have hmemb : 974849 ∈ S := mem_S_of_even_exp h hS prime_974849 (by decide) hqnb hmb1
    have h8a : 8 ∣ n.factorization 319489 := eight_dvd_of_mod hma1 hma2 hma4
    have h8b : 8 ∣ n.factorization 974849 := eight_dvd_of_mod hmb1 hmb2 hmb4
    exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h607 h48
      hthick hS2 hcard44 hsmall hc2 hmema h8a hmemb h8b hmb16).trans
      (le_max_of_le_left (le_max_right _ _))
  by_cases hc3 : padicValNat 2 n % 8192 = 4096
  · have hF12 : 114689 ∣ 2 ^ padicValNat 2 n + 1 := by
      rw [odd_mul_of_mod (c := 4096) hc3]
      exact dvd_F12_114689.trans (odd_mult ⟨padicValNat 2 n / 8192, rfl⟩)
    have hqn : 114689 ∣ n := odd_prime_dvd_of_two_pow h ha0 prime_114689 (by decide) hF12
    have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
      ⟨((hS z).mp hz).1, hadm1 z hz⟩
    have hNb := adm_ge_2100 hNS hadm2
    have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr ha0)
    obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2n
    obtain ⟨_, S5, S2, _, _, _, _, _⟩ := facts hP hK E
    have m5 : 5 ∈ P := (hmem 5).mpr ⟨by norm_num, by decide, h5, big_notMem hNb (by decide)⟩
    have hmemS : 114689 ∈ S := by
      by_contra hnot
      have h114P : 114689 ∈ P := S5 114689 prime_114689 (by decide) hnot hF12
      have h5eq := S2 3 (by norm_num) (by decide) (big_notMem hNb (by decide))
        114689 h114P 5 m5 (by decide) (by decide)
      exact (by decide : 114689 ≠ 5) h5eq
    have heven : Even (n.factorization 114689) :=
      (hres S subset_rfl hNS hadm2).2 114689 hmemS (by decide)
    have hm8 : n.factorization 114689 % 16 ≠ 8 :=
      exp_mod_ne_of_not_dvd (d := 8) h prime_114689 hqn (by norm_num : Nat.Prime 17) (by decide)
        (hforb 17 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)) (by decide)
        (dvd_pow_add_one_of_mod (d := 8) (r := 7) (by decide) (by norm_num))
    exact (hA3 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h607 h48
      hthick hS2 hcard44 hsmall hc3 hmemS heven hm8).trans
      (le_max_of_le_right (le_max_left _ _))
  · have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
      ⟨((hS z).mp hz).1, hadm1 z hz⟩
    obtain ⟨⟨z, hzS, hzd, hz3⟩, heven⟩ := hres S subset_rfl hNS hadm2
    have hzp : z.Prime := ((hS z).mp hzS).1
    have hz128 : 128 ≤ z := (hadm1 z hzS).1
    have hz256 : z % 256 = 1 := mod256 hzp (two_lt_of_le128 hz128) h128 hzd
    have hroot : ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 768 = 257 ∧
        Even (n.factorization z) :=
      ⟨z, hzS, hzd, mod768_of_mod256_mod3 hz256 hz3, heven z hzS hz3⟩
    exact (hA4 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h607 h48
      hthick hS2 hcard44 hsmall h128 hc1 hc2 hc3 hroot).trans
      (le_max_of_le_right (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R4
