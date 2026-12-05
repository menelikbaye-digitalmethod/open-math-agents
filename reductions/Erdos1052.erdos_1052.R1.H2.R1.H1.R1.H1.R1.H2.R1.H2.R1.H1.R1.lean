import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1 hiding H1 H2 H3 main

-- H1: a is odd and divisible by 3, 5, or 7, with all sieved divisor exclusions.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (3 ∣ padicValNat 2 n ∨ 5 ∣ padicValNat 2 n ∨ 7 ∣ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d, 2 ≤ d → d ≤ 400 → d % 2 = 1 →
      d ∉ ({3, 5, 7, 269, 353, 383} : Finset ℕ) → ¬ d ∣ padicValNat 2 n) →
    (∀ d ∈ ({419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 599, 607, 617, 631, 641, 647, 653, 659, 661, 673, 677, 683} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    padicValNat 2 n ≤ A

-- H2: a is odd and coprime to 3, 5, and 7, so every prime factor exceeds 400 or lies in {269, 353, 383}.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    ¬ 7 ∣ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → 401 ≤ q ∨ q = 269 ∨ q = 353 ∨ q = 383) →
    (∀ d ∈ ({419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 599, 607, 617, 631, 641, 647, 653, 659, 661, 673, 677, 683} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    padicValNat 2 n ≤ A

theorem dvd_two_pow_add_one_of_zmod {d q : ℕ} (hq : 0 < q)
    (h : (2 : ZMod q) ^ d = ((q - 1 : ℕ) : ZMod q)) : q ∣ 2 ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h, ← Nat.cast_add_one, Nat.sub_add_cancel hq, ZMod.natCast_self]

theorem odd_mul_of_dvd_odd {m d : ℕ} (hm : m % 2 = 1) (hd1 : d % 2 = 1) (hd : d ∣ m) :
    m % (2 * d) = d := by
  obtain ⟨t, rfl⟩ := hd
  have ht : t % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · rw [Nat.mul_mod, h0] at hm; simp at hm
    · exact h1
  obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s + 1 := ⟨t / 2, by omega⟩
  rw [show d * (2 * s + 1) = 2 * d * s + d from by ring, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem cert_16851229 : Nat.Prime 16851229 := by
  refine lucas_primality 16851229 (6 : ZMod 16851229) ?_ (fun q hq hd => ?_)
  · rw [show 16851229 - 1 = 16851228 from by norm_num]
    reduce_mod_char
  · have e : 16851229 - 1 = [2 ^ 2, 3 ^ 1, 31 ^ 1, 97 ^ 1, 467 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16851229 - 1) / 2 = 8425614 from by norm_num]
      have h2 : (6 : ZMod 16851229) ^ 8425614 = ((16851228 : ℕ) : ZMod 16851229) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16851229 - 1) / 3 = 5617076 from by norm_num]
      have h2 : (6 : ZMod 16851229) ^ 5617076 = ((16485052 : ℕ) : ZMod 16851229) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16851229 - 1) / 31 = 543588 from by norm_num]
      have h2 : (6 : ZMod 16851229) ^ 543588 = ((6702178 : ℕ) : ZMod 16851229) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16851229 - 1) / 97 = 173724 from by norm_num]
      have h2 : (6 : ZMod 16851229) ^ 173724 = ((7306757 : ℕ) : ZMod 16851229) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16851229 - 1) / 467 = 36084 from by norm_num]
      have h2 : (6 : ZMod 16851229) ^ 36084 = ((4096449 : ℕ) : ZMod 16851229) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem cert_33702457 : Nat.Prime 33702457 := by
  refine lucas_primality 33702457 (5 : ZMod 33702457) ?_ (fun q hq hd => ?_)
  · rw [show 33702457 - 1 = 33702456 from by norm_num]
    reduce_mod_char
  · have e : 33702457 - 1 = [2 ^ 3, 3 ^ 1, 31 ^ 1, 97 ^ 1, 467 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33702457 - 1) / 2 = 16851228 from by norm_num]
      have h2 : (5 : ZMod 33702457) ^ 16851228 = ((33702456 : ℕ) : ZMod 33702457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33702457 - 1) / 3 = 11234152 from by norm_num]
      have h2 : (5 : ZMod 33702457) ^ 11234152 = ((5090505 : ℕ) : ZMod 33702457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33702457 - 1) / 31 = 1087176 from by norm_num]
      have h2 : (5 : ZMod 33702457) ^ 1087176 = ((16389813 : ℕ) : ZMod 33702457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33702457 - 1) / 97 = 347448 from by norm_num]
      have h2 : (5 : ZMod 33702457) ^ 347448 = ((24289773 : ℕ) : ZMod 33702457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33702457 - 1) / 467 = 72168 from by norm_num]
      have h2 : (5 : ZMod 33702457) ^ 72168 = ((9626508 : ℕ) : ZMod 33702457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem cert_83207209 : Nat.Prime 83207209 := by
  refine lucas_primality 83207209 (11 : ZMod 83207209) ?_ (fun q hq hd => ?_)
  · rw [show 83207209 - 1 = 83207208 from by norm_num]
    reduce_mod_char
  · have e : 83207209 - 1 = [2 ^ 3, 3 ^ 1, 7 ^ 1, 523 ^ 1, 947 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (83207209 - 1) / 2 = 41603604 from by norm_num]
      have h2 : (11 : ZMod 83207209) ^ 41603604 = ((83207208 : ℕ) : ZMod 83207209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (83207209 - 1) / 3 = 27735736 from by norm_num]
      have h2 : (11 : ZMod 83207209) ^ 27735736 = ((80006003 : ℕ) : ZMod 83207209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (83207209 - 1) / 7 = 11886744 from by norm_num]
      have h2 : (11 : ZMod 83207209) ^ 11886744 = ((11789208 : ℕ) : ZMod 83207209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (83207209 - 1) / 523 = 159096 from by norm_num]
      have h2 : (11 : ZMod 83207209) ^ 159096 = ((73529311 : ℕ) : ZMod 83207209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (83207209 - 1) / 947 = 87864 from by norm_num]
      have h2 : (11 : ZMod 83207209) ^ 87864 = ((34320997 : ℕ) : ZMod 83207209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem cert_366994123 : Nat.Prime 366994123 := by
  refine lucas_primality 366994123 (3 : ZMod 366994123) ?_ (fun q hq hd => ?_)
  · rw [show 366994123 - 1 = 366994122 from by norm_num]
    reduce_mod_char
  · have e : 366994123 - 1 = [2 ^ 1, 3 ^ 1, 11 ^ 1, 599 ^ 1, 9283 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (366994123 - 1) / 2 = 183497061 from by norm_num]
      have h2 : (3 : ZMod 366994123) ^ 183497061 = ((366994122 : ℕ) : ZMod 366994123) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (366994123 - 1) / 3 = 122331374 from by norm_num]
      have h2 : (3 : ZMod 366994123) ^ 122331374 = ((178687973 : ℕ) : ZMod 366994123) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (366994123 - 1) / 11 = 33363102 from by norm_num]
      have h2 : (3 : ZMod 366994123) ^ 33363102 = ((31745232 : ℕ) : ZMod 366994123) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (366994123 - 1) / 599 = 612678 from by norm_num]
      have h2 : (3 : ZMod 366994123) ^ 612678 = ((201979991 : ℕ) : ZMod 366994123) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (366994123 - 1) / 9283 = 39534 from by norm_num]
      have h2 : (3 : ZMod 366994123) ^ 39534 = ((304858254 : ℕ) : ZMod 366994123) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem cert_489333371 : Nat.Prime 489333371 := by
  refine lucas_primality 489333371 (6 : ZMod 489333371) ?_ (fun q hq hd => ?_)
  · rw [show 489333371 - 1 = 489333370 from by norm_num]
    reduce_mod_char
  · have e : 489333371 - 1 = [2 ^ 1, 5 ^ 1, 443 ^ 1, 110459 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (489333371 - 1) / 2 = 244666685 from by norm_num]
      have h2 : (6 : ZMod 489333371) ^ 244666685 = ((489333370 : ℕ) : ZMod 489333371) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (489333371 - 1) / 5 = 97866674 from by norm_num]
      have h2 : (6 : ZMod 489333371) ^ 97866674 = ((470263448 : ℕ) : ZMod 489333371) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (489333371 - 1) / 443 = 1104590 from by norm_num]
      have h2 : (6 : ZMod 489333371) ^ 1104590 = ((90454410 : ℕ) : ZMod 489333371) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (489333371 - 1) / 110459 = 4430 from by norm_num]
      have h2 : (6 : ZMod 489333371) ^ 4430 = ((177951636 : ℕ) : ZMod 489333371) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem cert_1330725593 : Nat.Prime 1330725593 := by
  refine lucas_primality 1330725593 (3 : ZMod 1330725593) ?_ (fun q hq hd => ?_)
  · rw [show 1330725593 - 1 = 1330725592 from by norm_num]
    reduce_mod_char
  · have e : 1330725593 - 1 = [2 ^ 3, 7 ^ 1, 17 ^ 1, 31 ^ 1, 67 ^ 1, 673 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1330725593 - 1) / 2 = 665362796 from by norm_num]
      have h2 : (3 : ZMod 1330725593) ^ 665362796 = ((1330725592 : ℕ) : ZMod 1330725593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1330725593 - 1) / 7 = 190103656 from by norm_num]
      have h2 : (3 : ZMod 1330725593) ^ 190103656 = ((612514210 : ℕ) : ZMod 1330725593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1330725593 - 1) / 17 = 78277976 from by norm_num]
      have h2 : (3 : ZMod 1330725593) ^ 78277976 = ((365802151 : ℕ) : ZMod 1330725593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1330725593 - 1) / 31 = 42926632 from by norm_num]
      have h2 : (3 : ZMod 1330725593) ^ 42926632 = ((260636707 : ℕ) : ZMod 1330725593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1330725593 - 1) / 67 = 19861576 from by norm_num]
      have h2 : (3 : ZMod 1330725593) ^ 19861576 = ((189457217 : ℕ) : ZMod 1330725593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1330725593 - 1) / 673 = 1977304 from by norm_num]
      have h2 : (3 : ZMod 1330725593) ^ 1977304 = ((1213316430 : ℕ) : ZMod 1330725593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem k_d419 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 419 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 5867 ∣ 2 ^ 419 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g5867 : 5867 ∈ P := S2 5867 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 5867 g5867 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d421 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 421 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 4211 ∣ 2 ^ 421 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g4211 : 4211 ∈ P := S2 4211 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4211 g4211 103 g103 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d433 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 433 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 2837017 ∣ 2 ^ 433 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g2837017 : 2837017 ∈ P := S2 2837017 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g19979 : 19979 ∈ P := S1 19979 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837017 g2837017 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19979 g19979 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d439 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 439 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 3740281 ∣ 2 ^ 439 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g3740281 : 3740281 ∈ P := S2 3740281 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3740281 g3740281 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d443 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 443 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 489333371 ∣ 2 ^ 443 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g489333371 : 489333371 ∈ P := S2 489333371 cert_489333371 (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 489333371 g489333371 398581 g398581 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d449 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 449 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 4332851 ∣ 2 ^ 449 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g4332851 : 4332851 ∈ P := S2 4332851 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
  have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 4332851 g4332851 (by norm_num)
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 103 g103 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d461 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 461 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 99577 ∣ 2 ^ 461 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g99577 : 99577 ∈ P := S2 99577 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g49789 : 49789 ∈ P := S1 49789 (by norm_num) (by norm_num) (hnz (by norm_num)) 99577 g99577 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 49789 g49789 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d467 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 467 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 33702457 ∣ 2 ^ 467 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g33702457 : 33702457 ∈ P := S2 33702457 cert_33702457 (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g16851229 : 16851229 ∈ P := S1 16851229 cert_16851229 (by norm_num) (hnz (by norm_num)) 33702457 g33702457 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 16851229 g16851229 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d479 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 479 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 38321 ∣ 2 ^ 479 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g38321 : 38321 ∈ P := S2 38321 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g2129 : 2129 ∈ P := S1 2129 (by norm_num) (by norm_num) (hnz (by norm_num)) 38321 g38321 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2129 g2129 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d499 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 499 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 163673 ∣ 2 ^ 499 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g163673 : 163673 ∈ P := S2 163673 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 163673 g163673 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d509 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 509 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 1019 ∣ 2 ^ 509 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g1019 : 1019 ∈ P := S2 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1019 g1019 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d523 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 523 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 83207209 ∣ 2 ^ 523 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g83207209 : 83207209 ∈ P := S2 83207209 cert_83207209 (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 83207209 g83207209 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d541 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 541 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 86561 ∣ 2 ^ 541 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g86561 : 86561 ∈ P := S2 86561 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 86561 g86561 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d557 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 557 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 124769 ∣ 2 ^ 557 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g124769 : 124769 ∈ P := S2 124769 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 124769 g124769 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d569 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 569 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 10243 ∣ 2 ^ 569 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g10243 : 10243 ∈ P := S2 10243 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 10243 g10243 103 g103 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d577 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 577 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 75011 ∣ 2 ^ 577 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g75011 : 75011 ∈ P := S2 75011 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 75011 g75011 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d587 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 587 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 2769467 ∣ 2 ^ 587 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g2769467 : 2769467 ∈ P := S2 2769467 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2769467 g2769467 103 g103 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d599 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 599 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 366994123 ∣ 2 ^ 599 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g366994123 : 366994123 ∈ P := S2 366994123 cert_366994123 (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 366994123 g366994123 (by norm_num)

theorem k_d607 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 607 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 115331 ∣ 2 ^ 607 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g115331 : 115331 ∈ P := S2 115331 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 115331 g115331 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d617 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 617 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 4937 ∣ 2 ^ 617 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g4937 : 4937 ∈ P := S2 4937 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g823 : 823 ∈ P := S1 823 (by norm_num) (by norm_num) (hnz (by norm_num)) 4937 g4937 (by norm_num)
  exact absurd (S3 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 823 g823 617 g617 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d631 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 631 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 8309009 ∣ 2 ^ 631 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g8309009 : 8309009 ∈ P := S2 8309009 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8309009 g8309009 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d641 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 641 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 32051 ∣ 2 ^ 641 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g32051 : 32051 ∈ P := S2 32051 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  have g2671 : 2671 ∈ P := S1 2671 (by norm_num) (by norm_num) (hnz (by norm_num)) 32051 g32051 (by norm_num)
  have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 2671 g2671 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 167 g167 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d647 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 647 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 4570409 ∣ 2 ^ 647 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g4570409 : 4570409 ∈ P := S2 4570409 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4570409 g4570409 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d653 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 653 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 1307 ∣ 2 ^ 653 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g1307 : 1307 ∈ P := S2 1307 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 1307 g1307 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d659 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 659 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 67219 ∣ 2 ^ 659 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g67219 : 67219 ∈ P := S2 67219 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 67219 g67219 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d661 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 661 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 206233 ∣ 2 ^ 661 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g206233 : 206233 ∈ P := S2 206233 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 206233 g206233 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d673 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 673 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 1330725593 ∣ 2 ^ 673 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g1330725593 : 1330725593 ∈ P := S2 1330725593 cert_1330725593 (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g283979 : 283979 ∈ P := S1 283979 (by norm_num) (by norm_num) (hnz (by norm_num)) 1330725593 g1330725593 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 283979 g283979 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d677 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 677 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 2920579 ∣ 2 ^ 677 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g2920579 : 2920579 ∈ P := S2 2920579 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2920579 g2920579 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d683 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ 683 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hq : 1676083 ∣ 2 ^ 683 + 1 := by
    apply dvd_two_pow_add_one_of_zmod (by norm_num)
    push_cast
    reduce_mod_char
  have g1676083 : 1676083 ∈ P := S2 1676083 (by norm_num) (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1676083 g1676083 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem extra_odd_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hm : m % 2 = 1) :
    ∀ d ∈ ({419, 421, 433, 439, 443, 449, 461, 467, 479, 499, 509, 523, 541, 557, 569, 577, 587, 599, 607, 617, 631, 641, 647, 653, 659, 661, 673, 677, 683} : Finset ℕ), ¬ d ∣ m := by
  intro d hd hdvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_d419 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d421 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d433 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d439 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d443 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d449 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d461 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d467 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d479 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d499 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d509 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d523 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d541 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d557 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d569 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d577 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d587 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d599 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d607 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d617 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d631 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d641 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d647 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d653 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d659 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d661 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d673 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d677 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d683 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he hodd h262 hs hcard => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, ha] at E
  have hextra := extra_odd_sieve hP E hodd
  have hdvd_le : ∀ d, 2 ≤ d → d ≤ 400 → d % 2 = 1 →
      d ∉ ({3, 5, 7, 269, 353, 383} : Finset ℕ) → ¬ d ∣ padicValNat 2 n := by
    intro d hd2 hd400 hdodd hnot hdvd
    apply hs d (by omega) hd400
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hnot ⊢
      omega
    · exact odd_mul_of_dvd_odd hodd hdodd hdvd
  by_cases h357 : 3 ∣ padicValNat 2 n ∨ 5 ∣ padicValNat 2 n ∨ 7 ∣ padicValNat 2 n
  · exact (h1 n h hiff he hodd h262 h357 hs hdvd_le hextra hcard).trans (le_max_left _ _)
  · rcases not_or.mp h357 with ⟨h3', h57⟩
    rcases not_or.mp h57 with ⟨h5', h7'⟩
    have hq_lb : ∀ q, q.Prime → q ∣ padicValNat 2 n → 401 ≤ q ∨ q = 269 ∨ q = 353 ∨ q = 383 := by
      intro q hqp hqd
      by_cases h401 : 401 ≤ q
      · exact Or.inl h401
      by_cases h269 : q = 269
      · exact Or.inr (Or.inl h269)
      by_cases h353 : q = 353
      · exact Or.inr (Or.inr (Or.inl h353))
      by_cases h383 : q = 383
      · exact Or.inr (Or.inr (Or.inr h383))
      exfalso
      have hq2 : q ≠ 2 := by
        rintro rfl
        omega
      have hqodd : q % 2 = 1 := by
        have := hqp.eq_two_or_odd
        omega
      refine hdvd_le q hqp.two_le (by omega) hqodd ?_ hqd
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3' hqd
      · exact h5' hqd
      · exact h7' hqd
      · exact h269 rfl
      · exact h353 rfl
      · exact h383 rfl
    exact (h2 n h hiff he hodd h262 h3' h5' h7' hs hq_lb hextra hcard).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
