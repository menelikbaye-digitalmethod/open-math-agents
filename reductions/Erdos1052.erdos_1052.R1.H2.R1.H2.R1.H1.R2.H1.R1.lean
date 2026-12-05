import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# The repeated 7/19 source in the unitary-perfect 19-core

Uniqueness of the simple factor 7 prevents 223 and 433 from dividing the number whenever a repeated component supplies 7. The previously established support and 607-family bounds then exclude this branch entirely. A repeated component supplying 19 excludes 607. The 433-family bound leaves 31 and 223 forced.

For the remaining supplier z, its exponent is odd and prime to 19, and the simple valuation at 19 puts it into three residue families. A second repeated prime with even exponent supplies a factor of the base-two seed. The three H statements ask for uniform exponent bounds in these remaining families.

The support and Graham-weight lemmas reproduce the project work of @adammcarter and @Dugongue from the merged sibling reductions Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1 and its H3.R1. The checker permits a submission to import only its direct parent and Mathlib.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1

namespace RepeatedSourceCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1 hiding H1 H2 main

-- A set of primes that is at least 2100 does not contain a number below 2100.
theorem big_notMem {N : Finset ℕ} (hNb : ∀ z ∈ N, 2100 ≤ z) {c : ℕ} (hc : c < 2100) : c ∉ N :=
  fun h => by
    have := hNb c h
    omega

-- A prime p ≠ 37 with 19 ∣ p + 1 and 3 ∤ p + 1 is at least 151.
theorem Q19 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (hne : p ≠ 37) :
    151 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcc : 38 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := hcc
  have hjlt : j < 4 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 38 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

-- A prime p ≠ 13, 223 with 7 ∣ p + 1 and none of 3, 5, 11, 13, 49 dividing p + 1 is at least 433.
theorem Q7c {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1)
    (h13 : ¬ 13 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1) (hne : p ≠ 223) (hne13 : p ≠ 13) :
    433 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcc : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := hcc
  have hjlt : j < 31 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

-- A prime p ≠ 73 whose least odd child is 37 is at least 2737.
theorem R37 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 37 ≤ c') (hne : p ≠ 73) : 2737 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 7 := by
      by_contra hcon
      have : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> first | (exfalso; omega) |
      (norm_num at hi <;> (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hi) <;> norm_num at hp)
  · omega

-- A prime whose least odd child is 223 is at least 1783.
theorem R223 {p : ℕ} (hp : p.Prime) (hd : 223 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 223 ≤ c') : 1783 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 3 := by
      by_contra hcon
      have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> norm_num at hi <;> (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hi) <;> norm_num at hp
  · omega

-- Core with 19: neither 31 nor 37 is in P.  Then the chain parent of 19 is at least 151.
theorem core19_A {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (h13 : 13 ∉ P) (h31 : 31 ∉ P) (h37 : 37 ∉ P) : False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (152 / 150))) else
      if p = 5 then 6 / 5 * (20 / 19 * (152 / 150)) else
      if p = 19 then 20 / 19 * (152 / 150) else
      if p = 7 then 8 / 7 * (224 / 222) else
      if p = 31 then 1 else
      if p = 127 then 128 / 127 * (32258 / 32256) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (152 / 150))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (152 / 150)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (152 / 150) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e19 e7 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 151 ≤ p := Q19 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h37 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 151) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 223 ≤ p := R7 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h13 (S1 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (S4b 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun h => h13 (h ▸ hp))
      rw [b7]
      exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e7 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

-- Core with 19 and 37, without 31, 73, 127.
theorem core19_C {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (h13 : 13 ∉ P) (h31 : 31 ∉ P) (h37 : 37 ∈ P) (h73 : 73 ∉ P) (h127 : 127 ∉ P) : False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h11 : 11 ∉ P := fun h => by
    have := T3 11 h (by norm_num)
    omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (2738 / 2736)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (2738 / 2736))) else
      if p = 19 then 20 / 19 * (38 / 37 * (2738 / 2736)) else
      if p = 37 then 38 / 37 * (2738 / 2736) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1782)) else
      if p = 223 then 224 / 223 * (1784 / 1782) else
      if p = 31 then 1 else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (2738 / 2736)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (38 / 37 * (2738 / 2736))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (38 / 37 * (2738 / 2736)) := by rw [hβ]; norm_num
  have b37 : β 37 = 38 / 37 * (2738 / 2736) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1782)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1782) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 37 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e37 e7 e223 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e37, if_neg e7, if_neg e223, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e37 : p = 37
    · subst e37; rw [b37]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e37 e7 e223 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : p = 37 := S2 19 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 37 h37 hd (by norm_num)
      rw [b19, b37]; norm_num
    by_cases e37 : c = 37
    · subst e37
      have hge : 2737 ≤ p := R37 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
        (fun h => h73 (h ▸ hp))
      rw [b37]
      exact step_ge (t := 2737) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      by_cases e : p = 223
      · subst e; rw [b7, b223]; norm_num
      have hge : 433 ≤ p := Q7c (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h11 (S1 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (fun h => h13 (S1 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (S4b 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        e
        (fun h => h13 (h ▸ hp))
      rw [b7]
      exact step_ge (t := 433) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e223 : c = 223
    · subst e223
      have hge : 1783 ≤ p := R223 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega
          else hmin c' h1 h2 hcN h3)
      rw [b223]
      exact step_ge (t := 1783) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e37 e7 e223 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num


-- Abundancy: a subset A of P and one more element q of P together have product of 1 + 1/p below 2.
theorem abund_gap {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {A : Finset ℕ} (hA : A ⊆ P) {q : ℕ} (hq : q ∈ P) (hqA : q ∉ A) :
    (q + 1) * ∏ p ∈ A, (p + 1) < 2 * (q * ∏ p ∈ A, p) := by
  have h := S_abund hP (K_pos hN hK) hKK.1 E (Finset.insert_subset hq hA)
  rwa [Finset.prod_insert hqA, Finset.prod_insert hqA] at h


-- The master inequality of the parent file for m at least 16 (same proof, with 65537/65536 in
-- place of 1025/1024).
theorem master16 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 16 ≤ m)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hfin : 65537 / 65536 * (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) * (2101 / 2097) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_bound (fun z hz => ⟨(hN z hz).1, (hN z hz).2.2⟩) _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    refine ⟨?_, hne, hleaf q hqL⟩
    rcases hqP.1.eq_two_or_odd with h | h
    · exact absurd h hqP.2
    · omega
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have h3 : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hN z hz).2.2
      exact div_nonneg (by linarith) (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hΛ0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  -- the equation over ℚ
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 65537 / 65536 := by
    have h2 : (2 : ℚ) ^ 16 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 16 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 65537 / 65536 * ((K' : ℚ) / K) :=
    mul_le_mul_of_nonneg_right hT hKr0
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (mul_nonneg (by norm_num) hKr0)
  have hD : (K' : ℚ) / K * (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) ≤
      2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) :=
    mul_le_mul_of_nonneg_right hKK.2 hM0
  have hfinal : (2 : ℚ) ≤
      65537 / 65536 * (2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
    calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ 65537 / 65536 * ((K' : ℚ) / K) *
          ((∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
            ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := hC
      _ = 65537 / 65536 * ((K' : ℚ) / K * (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
          ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by ring
      _ ≤ 65537 / 65536 * (2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul_of_nonneg_left hD (by norm_num)
  linarith

-- Variant of child_cases: c divides N exactly once and every other odd prime factor of N is at
-- least b.
theorem child_cases_c {N c b : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N) (hc : c.Prime) (hc2 : c ≠ 2)
    (hcN : c ∣ N) (hsq : ¬ c * c ∣ N)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ c → c' ∣ N → b ≤ c') :
    (∃ i, N = c * 2 ^ i) ∨ 2 * c * b ≤ N := by
  obtain ⟨k, rfl⟩ := hcN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo
      rw [h] at h'
      exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hqc : (k / 2 ^ k.factorization 2).minFac ≠ c := fun h => by
      have h' := hqo.trans hok
      rw [h] at h'
      exact hsq (Nat.mul_dvd_mul_left c h')
    have hcq : b ≤ (k / 2 ^ k.factorization 2).minFac :=
      hmin _ hq hq2 hqc ((hqo.trans hok).mul_left c)
    have hco : b ≤ k / 2 ^ k.factorization 2 := hcq.trans (Nat.minFac_le hopos)
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2c).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    calc 2 * c * b = c * (2 * b) := by ring
      _ ≤ c * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hco)
      _ ≤ c * k := Nat.mul_le_mul_left _ h2o

-- A prime p ≠ 73 with 37 dividing p + 1 exactly once and every other odd prime factor of p + 1
-- at least 127 is at least 9397.
theorem R37c {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1) (hsq : ¬ 37 * 37 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 37 → c' ∣ p + 1 → 127 ≤ c') (hne : p ≠ 73) : 9397 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases_c (by omega) h2 (by norm_num) (by norm_num) hd hsq hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 8 := by
      by_contra hcon
      have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> first | (exfalso; omega) |
      (norm_num at hi <;> (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hi) <;> norm_num at hp)
  · omega

-- A prime p with 127 dividing p + 1 exactly once and every other odd prime factor of p + 1 at
-- least 263 is at least 66801.
theorem R127c {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) (hsq : ¬ 127 * 127 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 127 → c' ∣ p + 1 → 263 ≤ c') : 66801 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases_c (by omega) h2 (by norm_num) (by norm_num) hd hsq hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 10 := by
      by_contra hcon
      have : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> norm_num at hi <;> (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hi) <;> norm_num at hp
  · omega

-- A prime p ≠ 13, 223 with 7 ∣ p + 1, 49 ∤ p + 1 and none of the listed primes dividing p + 1 is
-- at least 1777.
theorem Q7e {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1) (h19 : ¬ 19 ∣ p + 1) (h23 : ¬ 23 ∣ p + 1) (h29 : ¬ 29 ∣ p + 1) (h31 : ¬ 31 ∣ p + 1) (h43 : ¬ 43 ∣ p + 1) (h53 : ¬ 53 ∣ p + 1) (h61 : ¬ 61 ∣ p + 1) (h67 : ¬ 67 ∣ p + 1) (h73 : ¬ 73 ∣ p + 1)
    (hsq : ¬ 7 * 7 ∣ p + 1) (hne13 : p ≠ 13) (hne223 : p ≠ 223) :
    1777 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcc : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := hcc
  have hjlt : j < 127 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

-- Core with 19, 37 and 127 for m at least 16, when the elements of P below 263 are exactly
-- 3, 5, 7, 19, 37, 127: impossible.
theorem core19_C16 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 16 ≤ m)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (h37 : 37 ∈ P) (hs : ∀ q ∈ P, q < 263 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 37 ∨ q = 127) : False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h31 : 31 ∉ P := fun h => by
    have := hs 31 h (by norm_num)
    omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (9398 / 9396)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (9398 / 9396))) else
      if p = 19 then 20 / 19 * (38 / 37 * (9398 / 9396)) else
      if p = 37 then 38 / 37 * (9398 / 9396) else
      if p = 7 then 8 / 7 * (1778 / 1776) else
      if p = 31 then 1 else
      if p = 127 then 128 / 127 * (66802 / 66800) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (9398 / 9396)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (38 / 37 * (9398 / 9396))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (38 / 37 * (9398 / 9396)) := by rw [hβ]; norm_num
  have b37 : β 37 = 38 / 37 * (9398 / 9396) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (1778 / 1776) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (66802 / 66800) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 37 → c ≠ 7 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e37 e7 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e37, if_neg e7, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e37 : p = 37
    · subst e37; rw [b37]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e19 e37 e7 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master16 hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : p = 37 := S2 19 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 37 h37 hd (by norm_num)
      rw [b19, b37]; norm_num
    by_cases e37 : c = 37
    · subst e37
      have hge : 9397 ≤ p := R37c (hP p hp).1 hd
        (S4b 37 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun c' h1 h2 hne h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega else by
          have hle := hmin c' h1 h2 hcN h3
          by_contra hlt
          have := hs c' (S1 c' h1 h2 hcN p hp h3) (by omega)
          omega)
        (fun h => by
          have := hs 73 (h ▸ hp) (by norm_num)
          omega)
      rw [b37]
      exact step_ge (t := 9397) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 1777 ≤ p := Q7e (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by
          have := hs 11 (S1 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 13 (S1 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := S2 19 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 37 h37 h (by norm_num)
          subst this
          omega)
        (fun h => by
          have := hs 23 (S1 23 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 29 (S1 29 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 31 (S1 31 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 43 (S1 43 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 53 (S1 53 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 61 (S1 61 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 67 (S1 67 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 73 (S1 73 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h) (by norm_num)
          omega)
        (S4b 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun h => by
          have := hs 13 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := hs 223 (h ▸ hp) (by norm_num)
          omega)
      rw [b7]
      exact step_ge (t := 1777) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      have hge : 66801 ≤ p := R127c (hP p hp).1 hd
        (S4b 127 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun c' h1 h2 hne h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega else by
          have hle := hmin c' h1 h2 hcN h3
          by_contra hlt
          have := hs c' (S1 c' h1 h2 hcN p hp h3) (by omega)
          omega)
      rw [b127]
      exact step_ge (t := 66801) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e37 e7 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num


-- A prime p other than 13, 223, 433, 1063 with 7 ∣ p + 1, 49 ∤ p + 1 and none of the listed primes
-- dividing p + 1 is at least 2281.
theorem Q7f {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1) (h23 : ¬ 23 ∣ p + 1) (h29 : ¬ 29 ∣ p + 1) (h43 : ¬ 43 ∣ p + 1) (h53 : ¬ 53 ∣ p + 1) (h61 : ¬ 61 ∣ p + 1) (h67 : ¬ 67 ∣ p + 1) (h71 : ¬ 71 ∣ p + 1) (h73 : ¬ 73 ∣ p + 1) (h127 : ¬ 127 ∣ p + 1) (h151 : ¬ 151 ∣ p + 1)
    (hsq : ¬ 7 * 7 ∣ p + 1) (hne13 : p ≠ 13) (hne223 : p ≠ 223) (hne433 : p ≠ 433)
    (hne1063 : p ≠ 1063) : 2281 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcc : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := hcc
  have hjlt : j < 163 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

-- A prime p other than 37, 151, 607 with 19 dividing p + 1 exactly once, 3 ∤ p + 1 and every
-- other odd prime factor of p + 1 either 31 or at least 152 is at least 5775.
theorem Q19f {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 19 → c' ∣ p + 1 → c' = 31 ∨ 152 ≤ c')
    (h37 : p ≠ 37) (h151 : p ≠ 151) (h607 : p ≠ 607) : 5775 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  by_cases h31 : 31 ∣ p + 1
  · obtain ⟨j, hj⟩ : 19 * 31 ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hd h31
    have hj10 : j < 10 := by
      clear hd hsq h3 h31 h2 hmin h37 h151 h607 hp2
      omega
    have hj0 : 0 < j := by
      clear hd hsq h3 h31 h2 hmin h37 h151 h607 hp2
      omega
    obtain rfl : p = 19 * 31 * j - 1 := Nat.eq_sub_of_add_eq hj
    clear hd hsq h31 h2 hmin h37 h151 h607 hp2 hj
    interval_cases j <;> first | omega | (norm_num at hp)
  · rcases child_cases_c (by omega) h2 (by norm_num) (by norm_num) hd hsq
      (fun c' h1 h2' h3' h4 => by
        rcases hmin c' h1 h2' h3' h4 with rfl | h
        · exact absurd h4 h31
        · exact h) with ⟨i, hi⟩ | h
    · have hi9 : i < 9 := by
        by_contra hcon
        have : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases i <;> first | (exfalso; omega) |
        (norm_num at hi <;> (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hi) <;> norm_num at hp)
    · omega

-- A prime p other than 61 and 991 with 31 dividing p + 1 exactly once and every other odd prime
-- factor of p + 1 at least 152 is at least 3967.
theorem R31f {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (hsq : ¬ 31 * 31 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 31 → c' ∣ p + 1 → 152 ≤ c')
    (h61 : p ≠ 61) (h991 : p ≠ 991) : 3967 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases_c (by omega) h2 (by norm_num) (by norm_num) hd hsq hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 8 := by
      by_contra hcon
      have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> first | (exfalso; omega) |
      (norm_num at hi <;> (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hi) <;> norm_num at hp)
  · omega

-- A prime p with 991 dividing p + 1 exactly once and every other odd prime factor of p + 1 at
-- least 991 is at least 3963.
theorem R991 {p : ℕ} (hp : p.Prime) (hd : 991 ∣ p + 1) (hsq : ¬ 991 * 991 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 991 → c' ∣ p + 1 → 991 ≤ c') : 3963 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases_c (by omega) h2 (by norm_num) (by norm_num) hd hsq hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 2 := by
      by_contra hcon
      have : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> first | (exfalso; omega) |
      (norm_num at hi <;> (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hi) <;> norm_num at hp)
  · omega

-- A prime p with 1063 dividing p + 1 exactly once and every other odd prime factor of p + 1 at
-- least 1063 is at least 4251.
theorem R1063 {p : ℕ} (hp : p.Prime) (hd : 1063 ∣ p + 1) (hsq : ¬ 1063 * 1063 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 1063 → c' ∣ p + 1 → 1063 ≤ c') : 4251 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases_c (by omega) h2 (by norm_num) (by norm_num) hd hsq hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 2 := by
      by_contra hcon
      have : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> first | (exfalso; omega) |
      (norm_num at hi <;> (obtain rfl : p = _ := Nat.eq_sub_of_add_eq hi) <;> norm_num at hp)
  · omega

-- Core with 19 and 31, m at least 16, elements of P below 152 exactly 3, 5, 7, 19, 31, and none
-- of 223, 433, 607, 991, 1063 in P: impossible.
theorem core19_31_a {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 16 ≤ m)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h223 : 223 ∉ P) (h433 : 433 ∉ P) (h607 : 607 ∉ P) (h991 : 991 ∉ P) (h1063 : 1063 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (5776 / 5774))) else
      if p = 5 then 6 / 5 * (20 / 19 * (5776 / 5774)) else
      if p = 19 then 20 / 19 * (5776 / 5774) else
      if p = 7 then 8 / 7 * (2282 / 2280) else
      if p = 31 then 32 / 31 * (3968 / 3966) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (5776 / 5774))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (5776 / 5774)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (5776 / 5774) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (2282 / 2280) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3966) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master16 hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 5775 ≤ p := Q19f (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h; omega)
        (fun c' h1 h2 hne h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega else by
          have hle := hmin c' h1 h2 hcN h3
          by_contra hcon
          have := hs c' (S1 c' h1 h2 hcN p hp h3) (by omega)
          omega)
        (fun h => by
          have := hs 37 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := hs 151 (h ▸ hp) (by norm_num)
          omega)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 5775) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 2281 ≤ p := Q7f (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h; omega)
        (fun h => by
          have := hs 11 (S1 11 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 13 (S1 13 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 23 (S1 23 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 29 (S1 29 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 43 (S1 43 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 53 (S1 53 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 61 (S1 61 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 67 (S1 67 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 71 (S1 71 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 73 (S1 73 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 127 (S1 127 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 151 (S1 151 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (S4b 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun h => by
          have := hs 13 (h ▸ hp) (by norm_num)
          omega)
        (fun h => h223 (h ▸ hp))
        (fun h => h433 (h ▸ hp))
        (fun h => h1063 (h ▸ hp))
      rw [b7]
      exact step_ge (t := 2281) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 3967 ≤ p := R31f (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun c' h1 h2 hne h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega else by
          have hle := hmin c' h1 h2 hcN h3
          by_contra hcon
          have := hs c' (S1 c' h1 h2 hcN p hp h3) (by omega)
          omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => h991 (h ▸ hp))
      rw [b31]
      exact step_ge (t := 3967) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

-- Core with 19 and 31, m at least 16, elements of P below 152 exactly 3, 5, 7, 19, 31, none of
-- 223, 433, 607, 1063 in P, and 991 in P: impossible.
theorem core19_31_b {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 16 ≤ m)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h223 : 223 ∉ P) (h433 : 433 ∉ P) (h607 : 607 ∉ P) (h1063 : 1063 ∉ P) (h991 : 991 ∈ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (5776 / 5774))) else
      if p = 5 then 6 / 5 * (20 / 19 * (5776 / 5774)) else
      if p = 19 then 20 / 19 * (5776 / 5774) else
      if p = 7 then 8 / 7 * (2282 / 2280) else
      if p = 31 then 32 / 31 * (992 / 991 * (3964 / 3962)) else
      if p = 991 then 992 / 991 * (3964 / 3962) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (5776 / 5774))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (5776 / 5774)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (5776 / 5774) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (2282 / 2280) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (3964 / 3962)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (3964 / 3962) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 31 → c ≠ 991 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e31 e991 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e31, if_neg e991, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e31 e991 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master16 hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 5775 ≤ p := Q19f (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h; omega)
        (fun c' h1 h2 hne h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega else by
          have hle := hmin c' h1 h2 hcN h3
          by_contra hcon
          have := hs c' (S1 c' h1 h2 hcN p hp h3) (by omega)
          omega)
        (fun h => by
          have := hs 37 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := hs 151 (h ▸ hp) (by norm_num)
          omega)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 5775) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 2281 ≤ p := Q7f (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h; omega)
        (fun h => by
          have := hs 11 (S1 11 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 13 (S1 13 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 23 (S1 23 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 29 (S1 29 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 43 (S1 43 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 53 (S1 53 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 61 (S1 61 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 67 (S1 67 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 71 (S1 71 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 73 (S1 73 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 127 (S1 127 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (fun h => by
          have := hs 151 (S1 151 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
          omega)
        (S4b 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun h => by
          have := hs 13 (h ▸ hp) (by norm_num)
          omega)
        (fun h => h223 (h ▸ hp))
        (fun h => h433 (h ▸ hp))
        (fun h => h1063 (h ▸ hp))
      rw [b7]
      exact step_ge (t := 2281) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 3963 ≤ p := R991 (hP p hp).1 hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun c' h1 h2 hne h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega
          else hmin c' h1 h2 hcN h3)
      rw [b991]
      exact step_ge (t := 3963) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e31 e991 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

-- Core with 19 and 31, m at least 16, elements of P below 152 exactly 3, 5, 7, 19, 31, and 1063
-- in P (the common parent of 7 and 19): impossible.
theorem core19_31_c {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 16 ≤ m)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h1063 : 1063 ∈ P) : False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19)) else
      if p = 5 then 6 / 5 * (20 / 19) else
      if p = 19 then 20 / 19 else
      if p = 7 then 8 / 7 * (1064 / 1063 * (4252 / 4250)) else
      if p = 1063 then 1064 / 1063 * (4252 / 4250) else
      if p = 31 then 32 / 31 * (992 / 990) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19)) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (1064 / 1063 * (4252 / 4250)) := by rw [hβ]; norm_num
  have b1063 : β 1063 = 1064 / 1063 * (4252 / 4250) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 990) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 1063 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e1063 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e1063, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e1063 : p = 1063
    · subst e1063; rw [b1063]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e1063 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master16 hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : p = 1063 := S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1063 h1063 hd (by norm_num)
      have := hmin 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) (by norm_num)
      omega
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 1063 := S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1063 h1063 hd (by norm_num)
      rw [b7, b1063]; norm_num
    by_cases e1063 : c = 1063
    · subst e1063
      have hge : 4251 ≤ p := R1063 (hP p hp).1 hd
        (S4b 1063 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun c' h1 h2 hne h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega
          else hmin c' h1 h2 hcN h3)
      rw [b1063]
      exact step_ge (t := 4251) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      by_cases e991 : p = 991
      · subst e991
        rw [b31, bd 991 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      have hge : 3967 ≤ p := R31f (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun c' h1 h2 hne h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega else by
          have hle := hmin c' h1 h2 hcN h3
          by_contra hcon
          have := hs c' (S1 c' h1 h2 hcN p hp h3) (by omega)
          omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        e991
      rw [b31]
      exact step_ge (t := 3967) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e1063 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num


-- The core with 19, for the balance equation (E) with m at least 16 and exceptional primes at
-- least 2100: 31 is in P, the elements of P below 152 are exactly 3, 5, 7, 19, 31, and one of
-- 223, 433, 607 is in P.
theorem core_19 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 16 ≤ m)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P) :
    31 ∈ P ∧ (∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) ∧
      (223 ∈ P ∨ 433 ∈ P ∨ 607 ∈ P) := by
  have hm10 : 10 ≤ m := by omega
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h3 : 3 ∈ P := S1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 5 h5 (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 5 h5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 19 h19 hd (by norm_num)
  have h13 : 13 ∉ P := fun hx => by
    have hsub : ({3, 5, 7, 13, 19} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact hx
      · exact h19
    have h := S_abund hP (K_pos hN hK) hKK.1 E hsub
    revert h
    decide
  by_cases h31 : 31 ∈ P
  · have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
      intro q hq hlt
      by_contra hne
      have hsub : ({3, 5, 7, 19, 31} : Finset ℕ) ⊆ P := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact h3
        · exact h5
        · exact h7
        · exact h19
        · exact h31
      have hqA : q ∉ ({3, 5, 7, 19, 31} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        intro hmem
        apply hne
        omega
      have hg := abund_gap hP hN hK hKK E hsub hq hqA
      have e1 : ∏ p ∈ ({3, 5, 7, 19, 31} : Finset ℕ), (p + 1) = 122880 := by decide
      have e2 : ∏ p ∈ ({3, 5, 7, 19, 31} : Finset ℕ), p = 61845 := by decide
      rw [e1, e2] at hg
      omega
    refine ⟨h31, hs, ?_⟩
    by_contra hno
    have h223 : 223 ∉ P := fun h => hno (Or.inl h)
    have h433 : 433 ∉ P := fun h => hno (Or.inr (Or.inl h))
    have h607 : 607 ∉ P := fun h => hno (Or.inr (Or.inr h))
    by_cases h1063 : 1063 ∈ P
    · exact core19_31_c hP hN hK hKK E hm hNb T3 T5 hs h1063
    · by_cases h991 : 991 ∈ P
      · exact core19_31_b hP hN hK hKK E hm hNb T3 T5 hs h223 h433 h607 h1063 h991
      · exact core19_31_a hP hN hK hKK E hm hNb T3 T5 hs h223 h433 h607 h991 h1063
  · by_cases h37 : 37 ∈ P
    · have h73 : 73 ∉ P := fun hx => by
        have hsub : ({3, 5, 7, 19, 37, 73} : Finset ℕ) ⊆ P := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact h3
          · exact h5
          · exact h7
          · exact h19
          · exact h37
          · exact hx
        have h := S_abund hP (K_pos hN hK) hKK.1 E hsub
        revert h
        decide
      have h127 : 127 ∈ P := by
        by_contra h127
        exact core19_C hP hN hK hKK E hm10 hNb T3 T5 h13 h31 h37 h73 h127
      refine (core19_C16 hP hN hK hKK E hm hNb T3 T5 h37 ?_).elim
      intro q hq hlt
      by_contra hne
      have hsub : ({3, 5, 7, 19, 37, 127} : Finset ℕ) ⊆ P := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact h3
        · exact h5
        · exact h7
        · exact h19
        · exact h37
        · exact h127
      have hqA : q ∉ ({3, 5, 7, 19, 37, 127} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        intro hmem
        apply hne
        omega
      have hg := abund_gap hP hN hK hKK E hsub hq hqA
      have e1 : ∏ p ∈ ({3, 5, 7, 19, 37, 127} : Finset ℕ), (p + 1) = 18677760 := by decide
      have e2 : ∏ p ∈ ({3, 5, 7, 19, 37, 127} : Finset ℕ), p = 9374505 := by decide
      rw [e1, e2] at hg
      omega
    · exact (core19_A hP hN hK hKK E hm10 T3 T5 h13 h31 h37).elim


-- Every prime of an admissible set is at least 2100.
theorem adm_ge_2100 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ N, 2100 ≤ z := by
  intro z hz
  have hNq : ∀ w ∈ N, (N.card : ℚ) + 3 ≤ w := fun w hw => by exact_mod_cast (hN w hw).2.2
  have h1 : ∀ w ∈ N, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ)) := fun w hw => by
    have := hNq w hw
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ)) ≤
      ∏ w ∈ N, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) := by
    have := Finset.prod_le_prod_of_subset_of_one_le (f := fun w : ℕ =>
      ((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) (Finset.singleton_subset_iff.mpr hz)
      (fun w hw => by
        rw [Finset.mem_singleton] at hw
        subst hw
        exact le_trans zero_le_one (h1 w hz))
      (fun w hw _ => h1 w hw)
    rwa [Finset.prod_singleton] at this
  have hc1 : (1 : ℚ) ≤ (N.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩
  have hzq := hNq z hz
  have h2 := hle.trans hΛ
  rw [div_le_iff₀ (by linarith)] at h2
  have h3 : (2100 : ℚ) ≤ z := by linarith
  exact_mod_cast h3

-- 17 divides 2^m + 1 when m = 4 mod 8.
theorem dvd_17 {m : ℕ} (h : m % 8 = 4) : 17 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k + 4 := ⟨m / 8, by omega⟩
  have h1 : (2 ^ 8) ^ k % 17 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [pow_add, pow_mul]
  omega

-- 257 divides 2^m + 1 when m = 8 mod 16.
theorem dvd_257 {m : ℕ} (h : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 16 * k + 8 := ⟨m / 16, by omega⟩
  have h1 : (2 ^ 16) ^ k % 257 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [pow_add, pow_mul]
  omega

-- 641 divides 2^m + 1 when m = 32 mod 64.
theorem dvd_641 {m : ℕ} (h : m % 64 = 32) : 641 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 64 * k + 32 := ⟨m / 64, by omega⟩
  have h1 : (2 ^ 64) ^ k % 641 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [pow_add, pow_mul]
  omega

-- In the balance equation (E) with exceptional primes at least 2100, with 5 in P and 4 ∣ m:
-- 16 ∣ m and m is not 32 mod 64.  (17, 257 and 641 would be simple primes p with 3 ∣ p + 1.)
theorem core_two_adic {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (h5 : 5 ∈ P) (h4 : 4 ∣ m) : 16 ∣ m ∧ m % 64 ≠ 32 := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 5 h5 hd (by norm_num)
  have a8 : m % 8 ≠ 4 := fun h => by
    have := T3 17 (S5 17 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) (dvd_17 h))
      (by norm_num)
    omega
  have a16 : m % 16 ≠ 8 := fun h => by
    have := T3 257 (S5 257 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) (dvd_257 h))
      (by norm_num)
    omega
  have a64 : m % 64 ≠ 32 := fun h => by
    have := T3 641 (S5 641 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) (dvd_641 h))
      (by norm_num)
    omega
  exact ⟨by omega, a64⟩

-- The balance equation (E) of a unitary perfect number, for an admissible set N outside which
-- every odd prime of n is simple; P is the set of odd primes of n outside N.
theorem exists_balance {n : ℕ} {N : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1) (h2 : 2 ∣ n) :
    ∃ (K K' : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) ∧
      (K ≤ K' ∧
        (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) ∧
      ((2 ^ padicValNat 2 n + 1) * K' * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * K * ∏ p ∈ P, p) ∧
      (∀ q, q ∈ P ↔ q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ N) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have E := kernel_balance h h2 hs
  rw [hfac] at E
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p.Prime ∧ p ≠ 2 :=
    fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hMmem : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
      z.Prime ∧ z ∈ N ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨h1, hzN⟩ := Finset.mem_filter.mp hz
    have hzpf := Finset.mem_of_mem_erase h1
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzN,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  have hK : ∀ c : ℕ, c.Prime →
      c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z →
      c ∈ N := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK1 : ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z ≤
      ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
    Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hNq : ∀ z ∈ N, (N.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast (hN z hz).2.2
  have hK2 : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
        (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) *
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 := by
    have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
      Finset.prod_nonneg fun z hz => by
        have := hNq z hz
        exact div_nonneg (by linarith) (by linarith)
    have hratio : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
          (1 + z ^ n.factorization z) : ℕ) : ℚ) /
        ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) ≤
        ∏ z ∈ N, (1 + 1 / (z : ℚ)) := by
      push_cast
      rw [← Finset.prod_div_distrib]
      refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
        (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
          (fun z _ => by positivity)
          (fun z _ _ => by
            have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
            linarith))
      · positivity
      · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
        have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
        have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
          calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
            _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
        have hzpos : (0 : ℚ) < z := by linarith
        rw [div_le_iff₀ (by linarith)]
        have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
          rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
          linarith
        nlinarith
    calc _ ≤ (∏ z ∈ N, (1 + 1 / (z : ℚ))) * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hNq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (N.card : ℚ) ≠ 0 := by linarith
          field_simp
      _ ≤ 2101 / 2097 := hΛ
  refine ⟨_, _, _, hP, hK, ⟨hK1, hK2⟩, E, fun q => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hq2, hqp, hqn, _⟩, hqN⟩
    exact ⟨hqp, hq2, hqn, hqN⟩
  · rintro ⟨hqp, hq2, hqn, hqN⟩
    exact ⟨⟨hq2, hqp, hqn, hn0⟩, hqN⟩

-- The same for N = S, the set of non-simple odd primes, when S is admissible.
theorem core_setup {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) (h2 : 2 ∣ n) :
    (∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z) ∧ (∀ z ∈ S, 2100 ≤ z) ∧
    ∃ (K K' : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (∀ c : ℕ, c.Prime → c ∣ K → c ∈ S) ∧
      (K ≤ K' ∧
        (K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
      ((2 ^ padicValNat 2 n + 1) * K' * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * K * ∏ p ∈ P, p) ∧
      (∀ q, q ∈ P ↔ q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ S) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrN
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hrN ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  exact ⟨hNS, adm_ge_2100 hNS hadm2, exists_balance h hNS hadm2 hs h2⟩

-- Core with 19 (step H1 of the parent reduction): n unitary perfect, S (the non-simple odd primes)
-- admissible, 5, 7, 19 divide n and 4 divides a.  Then a ≤ 9, or 31 ∣ n, the primes of n
-- below 152 are exactly 2, 3, 5, 7, 19, 31, and one of 223, 433, 607 divides n.
theorem core_with_19 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h4 : 4 ∣ padicValNat 2 n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) :
    padicValNat 2 n ≤ 9 ∨
    (31 ∣ n ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) ∧
      (223 ∣ n ∨ 433 ∣ n ∨ 607 ∣ n)) := by
  by_cases hm : padicValNat 2 n ≤ 9
  · exact Or.inl hm
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨hNS, hNb, K, K', P, hP, hK, hKK, E, hmem⟩ := core_setup h hS hadm1 hadm2 h2
  have m5 : 5 ∈ P := (hmem 5).mpr ⟨by norm_num, by norm_num, h5, big_notMem hNb (by norm_num)⟩
  have h16 := (core_two_adic hP hNS hK E hNb m5 h4).1
  obtain ⟨a, hall, h6⟩ := core_19 hP hNS hK hKK E (by omega) hNb m5
    ((hmem 7).mpr ⟨by norm_num, by norm_num, h7, big_notMem hNb (by norm_num)⟩)
    ((hmem 19).mpr ⟨by norm_num, by norm_num, h19, big_notMem hNb (by norm_num)⟩)
  exact Or.inr ⟨((hmem 31).mp a).2.2.1, (fun q hqp hqn hlt => by
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    · exact Or.inr (hall q ((hmem q).mpr ⟨hqp, hq2, hqn, big_notMem hNb (by omega)⟩) hlt)),
    h6.imp (fun h => ((hmem 223).mp h).2.2.1)
      (Or.imp (fun h => ((hmem 433).mp h).2.2.1) (fun h => ((hmem 607).mp h).2.2.1))⟩


end RepeatedSourceCore

namespace Erdos1052C7

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open RepeatedSourceCore

-- (1 - sum x) * prod (1 + x) is at most 1 for nonnegative x.
theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

theorem one_le_prod_one_add {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : 1 ≤ ∏ i ∈ s, (1 + a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    have hab := ha b (Finset.mem_insert_self b s)
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    nlinarith

-- prod (1 + c * a) is at most 1 + c * (prod (1 + a) - 1) for 0 ≤ c ≤ 1 and nonnegative a.
theorem prod_one_add_mul_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ) (c : ℚ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, (1 + c * a i) ≤ 1 + c * (∏ i ∈ s, (1 + a i) - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb]
    have hab := ha b (Finset.mem_insert_self b s)
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hQ := one_le_prod_one_add s a (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have h0 : 0 ≤ 1 + c * a b := by nlinarith
    calc (1 + c * a b) * ∏ i ∈ s, (1 + c * a i) ≤ (1 + c * a b) * (1 + c * (∏ i ∈ s, (1 + a i) - 1)) :=
          mul_le_mul_of_nonneg_left ih' h0
      _ ≤ 1 + c * ((1 + a b) * ∏ i ∈ s, (1 + a i) - 1) := by
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hc0 hab) (by linarith : (0 : ℚ) ≤ ∏ i ∈ s, (1 + a i) - 1))
            (by linarith : (0 : ℚ) ≤ 1 - c)]

-- A finite geometric sum with ratio 1/z is at most z/(z-1).
theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0

end Erdos1052C7

namespace Erdos1052C7

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open RepeatedSourceCore

theorem mersenne_small7 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 131071) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  have hk17 : k < 17 := by
    by_contra h
    have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

-- The Mersenne leaves: weights at 3, 7, 31, 127, then 8191, then the tail from 131071 on.
theorem mersenne_bound7 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (4096 / 4095 * (32768 / 32767)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h1, by omega⟩
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ q < 8191))
    (fun q => q < 131071) β
  have hmid : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q ≤
      4096 / 4095 := by
    have hsub : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071) ⊆ {8191} := by
      intro q hq
      obtain ⟨hqL2, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hge⟩ := hmemT q hqL2
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small7 (hLp q hqL) hk hlt
      rw [Finset.mem_singleton]
      omega
    calc ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q
        ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071),
            (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le)
            (fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).2)
      _ ≤ ∏ q ∈ ({8191} : Finset ℕ), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_le_prod_of_subset_of_one_le hsub
            (fun q hq => by
              have h8 := (hmemT q (Finset.mem_filter.mp hq).1).2
              have h8q : (8191 : ℚ) ≤ q := by exact_mod_cast h8
              exact div_nonneg (by linarith) (by linarith))
            (fun q (hq : q ∈ ({8191} : Finset ℕ)) _ => by
              have := Finset.mem_singleton.mp hq
              subst this
              norm_num)
      _ = 4096 / 4095 := by norm_num
  have htail : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
      32768 / 32767 := by
    have hmemT2 : ∀ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
        q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨(hmemT q h1).1, by omega⟩
    have hle : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
          (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT2 q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT2 q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT2 q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT2 q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT2 q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnn1 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hnnA : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hnnB : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hM : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  rw [← hsplit, ← hsplit2]
  exact mul_le_mul hsmall (mul_le_mul hmid htail hnnB (by norm_num))
    (mul_nonneg hnnA hnnB) hM

-- The N-leaves, with the sharper bound 1 / (1 - d), d = (2100/1049) * 2100 / (2099 * 2097).
theorem nleaf_bound7 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z)
    (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097) (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      1 / (1 - 2100 / 1049 * (2100 / (2099 * 2097))) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have h3 : ∀ u ∈ L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2), 3 ≤ u ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    refine ⟨by omega, h0, hne1, fun r hr hrd => ?_⟩
    exact hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
  refine (Finset.prod_le_prod (g := fun u : ℕ => (u : ℚ) / ((u : ℚ) - 2))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber_bound (h3 u hu').1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨_, hk, by rw [← hqu]; exact he⟩)
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  rw [← hU] at h3
  have hUge : ∀ u : ℕ, u ∈ U → (2100 : ℚ) ≤ (u : ℚ) :=
    fun u hu' => by
      obtain ⟨_, h0, h1, hr⟩ := h3 u hu'
      have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
      have := (hN _ hmem).2
      have := Nat.minFac_le (Nat.pos_of_ne_zero h0)
      exact_mod_cast (by omega : 2100 ≤ u)
  have hstep : ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 2)) ≤ ∏ u ∈ U, (1 + 2100 / 1049 * (1 / (u : ℚ))) := by
    refine Finset.prod_le_prod (fun u hu' => ?_) (fun u hu' => ?_)
    · have := hUge u hu'
      exact div_nonneg (by linarith) (by linarith)
    · have h := hUge u hu'
      have hw : (u : ℚ) * (1 / (u : ℚ)) = 1 := by field_simp
      have hw2 : 1 / (u : ℚ) ≤ 1 / 2100 := one_div_le_one_div_of_le (by norm_num) h
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  have hσ : ∑ u ∈ U, 1 / (u : ℚ) ≤ 2100 / (2099 * 2097) := by
    have h1U : 1 ∉ U := fun h => (h3 1 h).2.2.1 rfl
    have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
        rcases Finset.mem_insert.mp hu' with rfl | hu'
        · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
            have := hr.two_le
            omega)⟩
        · obtain ⟨_, h0, _, hr⟩ := h3 u hu'
          exact ⟨h0, hr⟩)
    rw [Finset.sum_insert h1U] at hs
    have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤ ∏ z ∈ N, (1 + 525 / 2099 * (4 / (z : ℚ))) := by
      refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
      · have : (2100 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        exact div_nonneg (by linarith) (by linarith)
      · have h : (2100 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        have hw : (z : ℚ) * (1 / (z : ℚ)) = 1 := by field_simp
        have hw2 : 1 / (z : ℚ) ≤ 1 / 2100 := one_div_le_one_div_of_le (by norm_num) h
        have e : (525 : ℚ) / 2099 * (4 / (z : ℚ)) = 2100 / 2099 * (1 / (z : ℚ)) := by ring
        rw [e, div_le_iff₀ (by linarith)]
        nlinarith
    have hL2 := prod_one_add_mul_le N (fun z => 4 / (z : ℚ)) (525 / 2099) (by norm_num) (by norm_num)
      (fun z hz => by
        have : (2100 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
        positivity)
    simp only [Nat.cast_one, div_one] at hs
    have hfin := hs.trans (hprod.trans hL2)
    linarith
  have hL1 := one_sub_sum_mul_prod_le U (fun u => 2100 / 1049 * (1 / (u : ℚ))) (fun u _ => by positivity)
  rw [← Finset.mul_sum] at hL1
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + 2100 / 1049 * (1 / (u : ℚ))) := Finset.prod_nonneg fun u hu' => by
    have := hUge u hu'
    positivity
  refine hstep.trans ?_
  rw [le_div_iff₀ (by norm_num)]
  have hcmp : (1 : ℚ) - 2100 / 1049 * (2100 / (2099 * 2097)) ≤
      1 - 2100 / 1049 * ∑ u ∈ U, 1 / (u : ℚ) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

-- The kernel factor: a product of 1 + 1/z^2 over a subset of N.
theorem kk_bound {N Z : Finset ℕ} (hZ : Z ⊆ N) (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097) :
    ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ 1 + 1 / (2097 * 2100) := by
  have h1 : ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ N, (1 + 1 / 8400 * (4 / (z : ℚ))) := by
    calc ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ Z, (1 + 1 / 8400 * (4 / (z : ℚ))) :=
          Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => by
            have hq : (2100 : ℚ) ≤ z := by exact_mod_cast hNb z (hZ hz)
            have hw : 1 / (z : ℚ) ≤ 1 / 2100 := one_div_le_one_div_of_le (by norm_num) hq
            have e1 : 1 / (z : ℚ) ^ 2 = (1 / (z : ℚ)) * (1 / (z : ℚ)) := by ring
            have e2 : (1 : ℚ) / 8400 * (4 / (z : ℚ)) = 1 / 2100 * (1 / (z : ℚ)) := by ring
            rw [e1, e2]
            have := mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℚ) ≤ 1 / (z : ℚ))
            linarith)
      _ ≤ ∏ z ∈ N, (1 + 1 / 8400 * (4 / (z : ℚ))) :=
          Finset.prod_le_prod_of_subset_of_one_le hZ (fun z _ => by positivity)
            (fun z _ _ => by
              have : (0 : ℚ) ≤ 1 / 8400 * (4 / (z : ℚ)) := by positivity
              linarith)
  have h2 := prod_one_add_mul_le N (fun z => 4 / (z : ℚ)) (1 / 8400) (by norm_num) (by norm_num)
    (fun z _ => by positivity)
  have h3 := h1.trans h2
  nlinarith

-- Admissibility gives the product of 1 + 4/z over N.
theorem adm_hY {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097 := by
  rcases N.eq_empty_or_nonempty with rfl | hne
  · norm_num
  have hc : (1 : ℚ) ≤ N.card := by exact_mod_cast Finset.card_pos.mpr hne
  refine (Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)).trans hΛ
  have hq : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hN z hz).2.2
  have hz0 : (0 : ℚ) < z := by linarith
  rw [le_div_iff₀ (by linarith)]
  have hw : (z : ℚ) * (1 / (z : ℚ)) = 1 := by field_simp
  have e : (1 + 4 / (z : ℚ)) * ((z : ℚ) - 2 - N.card) =
      (z : ℚ) + 2 - N.card - 4 * (2 + N.card) * (1 / (z : ℚ)) := by
    field_simp
    ring
  rw [e]
  have : 0 ≤ 4 * (2 + (N.card : ℚ)) * (1 / (z : ℚ)) := by positivity
  linarith

end Erdos1052C7

namespace Erdos1052C7

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open RepeatedSourceCore

-- The balance equation with N = S; the kernel ratio K'/K is at most the product of 1 + 1/z^2.
theorem setup7 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h2 : 2 ∣ n) :
    ∃ (K K' : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (∀ c : ℕ, c.Prime → c ∣ K → c ∈ S) ∧ K ≤ K' ∧
      ((K' : ℚ) / K ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)) ∧
      ((2 ^ padicValNat 2 n + 1) * K' * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * K * ∏ p ∈ P, p) ∧
      (∀ q, q ∈ P ↔ q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ S) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrN
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hrN ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have E := kernel_balance h h2 hs
  rw [hfac] at E
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S), p.Prime ∧ p ≠ 2 :=
    fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hMmem : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S),
      z.Prime ∧ z ∈ S ∧ 2 ≤ n.factorization z := fun z hz => by
    obtain ⟨h1, hzN⟩ := Finset.mem_filter.mp hz
    have hzpf := Finset.mem_of_mem_erase h1
    have hzp := Nat.prime_of_mem_primeFactors hzpf
    exact ⟨hzp, hzN, (hzp.pow_dvd_iff_le_factorization hn0).mp ((hS z).mp hzN).2.2⟩
  have hK : ∀ c : ℕ, c.Prime →
      c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), z ^ n.factorization z →
      c ∈ S := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hratio : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S),
        (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), z ^ n.factorization z : ℕ) : ℚ) ≤
      ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2) := by
    push_cast
    rw [← Finset.prod_div_distrib]
    refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
      (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
        (fun z _ => by positivity)
        (fun z _ _ => by
          have : (0 : ℚ) ≤ 1 / (z : ℚ) ^ 2 := by positivity
          linarith))
    · positivity
    · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
      have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
      have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
      have hz2 : (0 : ℚ) < (z : ℚ) ^ 2 := by positivity
      rw [div_le_iff₀ (by linarith)]
      have h1 : 1 ≤ (z : ℚ) ^ n.factorization z / (z : ℚ) ^ 2 := by
        rw [le_div_iff₀ hz2]
        linarith
      have e : (1 + 1 / (z : ℚ) ^ 2) * (z : ℚ) ^ n.factorization z =
          (z : ℚ) ^ n.factorization z + (z : ℚ) ^ n.factorization z / (z : ℚ) ^ 2 := by ring
      rw [e]
      linarith
  have hK1 : ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), z ^ n.factorization z ≤
      ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), (1 + z ^ n.factorization z) :=
    Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  refine ⟨_, _, _, hP, hK, hK1, hratio, E, fun q => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hq2, hqp, hqn, _⟩, hqN⟩
    exact ⟨hqp, hq2, hqn, hqN⟩
  · rintro ⟨hqp, hq2, hqn, hqN⟩
    exact ⟨⟨hq2, hqp, hqn, hn0⟩, hqN⟩

-- The master inequality for m at least 16 with the sharper constant
-- T = (65537/65536) (4096/4095) (32768/32767) (1 + 1/(2097 * 2100)) / (1 - d).
theorem masterT {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 16 ≤ m)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hfin : 65537 / 65536 * (β 3 * β 7 * β 31 * β 127) * (4096 / 4095 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - 2100 / 1049 * (2100 / (2099 * 2097))))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - 2100 / 1049 * (2100 / (2099 * 2097))) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_bound7 (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) hY _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    refine ⟨?_, hne, hleaf q hqL⟩
    rcases hqP.1.eq_two_or_odd with h | h
    · exact absurd h hqP.2
    · omega
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (4096 / 4095 * (32768 / 32767)) := by
    refine mersenne_bound7 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (4096 / 4095 * (32768 / 32767)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - 2100 / 1049 * (2100 / (2099 * 2097))) := by norm_num
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - 2100 / 1049 * (2100 / (2099 * 2097)))) *
        ((β 3 * β 7 * β 31 * β 127) * (4096 / 4095 * (32768 / 32767))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 65537 / 65536 := by
    have h2 : (2 : ℚ) ^ 16 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 16 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 65537 / 65536 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 65537 / 65536 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - 2100 / 1049 * (2100 / (2099 * 2097)))) *
        ((β 3 * β 7 * β 31 * β 127) * (4096 / 4095 * (32768 / 32767)))) =
      65537 / 65536 * (β 3 * β 7 * β 31 * β 127) * (4096 / 4095 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - 2100 / 1049 * (2100 / (2099 * 2097))))) := by ring
  rw [hEq, e2] at hC
  linarith

end Erdos1052C7

namespace Erdos1052C7

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open RepeatedSourceCore

-- A prime p with 433 ∣ p + 1 is at least 3463 (865, 1731, 2597 are composite).
theorem T433a {p : ℕ} (hp : p.Prime) (hd : 433 ∣ p + 1) : 3463 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * 433 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 hd
  have hjlt : j < 4 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 2 * 433 * j - 1 := by omega
  clear hd h2 hlt hp2 hj
  interval_cases j <;> first | omega | (norm_num at hp)

-- A prime p ≠ 3463 with 433 ∣ p + 1 is at least 6000 (865, 1731, 2597, 4329, 5195 are composite).
theorem T433b {p : ℕ} (hp : p.Prime) (hd : 433 ∣ p + 1) (hne : p ≠ 3463) : 6000 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * 433 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 hd
  have hjlt : j < 7 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 2 * 433 * j - 1 := by omega
  clear hd h2 hlt hp2 hj
  interval_cases j <;> first | omega | (norm_num at hp)

-- A prime p ≠ 1213 with 607 ∣ p + 1 is at least 3641 (2427 is composite).
theorem T607 {p : ℕ} (hp : p.Prime) (hd : 607 ∣ p + 1) (hne : p ≠ 1213) : 3641 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * 607 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 hd
  have hjlt : j < 3 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 2 * 607 * j - 1 := by omega
  clear hd h2 hlt hp2 hj
  interval_cases j <;> first | omega | (norm_num at hp)

-- A prime p with 1213 ∣ p + 1 and 7 ∤ p + 1 is at least 20000 (16981 has 7 ∣ 16982; the other
-- candidates 2426 j - 1, j ≤ 8, are composite).
theorem T1213 {p : ℕ} (hp : p.Prime) (hd : 1213 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : 20000 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * 1213 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 hd
  have hjlt : j < 9 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 2 * 1213 * j - 1 := by omega
  clear hd h2 hlt hp2 hj
  interval_cases j <;> first | omega | (norm_num at hp)

-- A prime p with 3463 ∣ p + 1 is at least 20000 (6925 and 13851 are composite).
theorem T3463 {p : ℕ} (hp : p.Prime) (hd : 3463 ∣ p + 1) : 20000 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * 3463 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 hd
  clear hd h2 hp2
  have hjlt : j < 3 := by
    clear hp
    omega
  have hj0 : 0 < j := by
    clear hp
    omega
  obtain rfl : p = 2 * 3463 * j - 1 := by
    clear hp
    omega
  clear hlt hj
  interval_cases j <;> norm_num at hp

-- Node A of the 433 family: 607 does not divide n.
theorem node433_A {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 16 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h433 : 433 ∈ P) (h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 433 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 433 h433 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 433 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 433 h433 hd (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (5776 / 5774))) else
      if p = 5 then 6 / 5 * (20 / 19 * (5776 / 5774)) else
      if p = 19 then 20 / 19 * (5776 / 5774) else
      if p = 7 then 8 / 7 * (434 / 433 * (3464 / 3462)) else
      if p = 433 then 434 / 433 * (3464 / 3462) else
      if p = 31 then 32 / 31 else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (5776 / 5774))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (5776 / 5774)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (5776 / 5774) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (434 / 433 * (3464 / 3462)) := by rw [hβ]; norm_num
  have b433 : β 433 = 434 / 433 * (3464 / 3462) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 433 → c ≠ 31 → c ≠ 127 → 
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e433 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e433, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e433 : p = 433
    · subst e433; rw [b433]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e433 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterT hP hN hK hKr hNb hY E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 5775 ≤ p := Q19f (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h; omega)
        (fun c' h1 h2 hne h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega else by
          have hle := hmin c' h1 h2 hcN h3
          by_contra hcon
          have := hs c' (S1 c' h1 h2 hcN p hp h3) (by omega)
          omega)
        (fun h => by
          have := hs 37 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := hs 151 (h ▸ hp) (by norm_num)
          omega)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 5775) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 433 := T7 p hp hd
      rw [b7, b433]; norm_num
    by_cases e433 : c = 433
    · subst e433
      have hge : 3463 ≤ p := T433a (hP p hp).1 hd
      rw [b433]
      exact step_ge (t := 3463) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 433 := T31 p hp hd
      have := hmin 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) (by norm_num)
      omega
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e433 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

-- Node B: 607 divides n, 1213 does not.
theorem node433_B {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 16 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h433 : 433 ∈ P) (h607 : 607 ∈ P) (h1213 : 1213 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 433 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 433 h433 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 433 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 433 h433 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (3642 / 3640)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (3642 / 3640))) else
      if p = 19 then 20 / 19 * (608 / 607 * (3642 / 3640)) else
      if p = 607 then 608 / 607 * (3642 / 3640) else
      if p = 7 then 8 / 7 * (434 / 433 * (3464 / 3462)) else
      if p = 433 then 434 / 433 * (3464 / 3462) else
      if p = 31 then 32 / 31 else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (3642 / 3640)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (3642 / 3640))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (3642 / 3640)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (3642 / 3640) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (434 / 433 * (3464 / 3462)) := by rw [hβ]; norm_num
  have b433 : β 433 = 434 / 433 * (3464 / 3462) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 433 → c ≠ 31 → c ≠ 127 → 
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e433 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e433, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607
    · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e433 : p = 433
    · subst e433; rw [b433]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e7 e433 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterT hP hN hK hKr hNb hY E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : p = 607 := T19 p hp hd
      rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 3641 ≤ p := T607 (hP p hp).1 hd (fun h => h1213 (h ▸ hp))
      rw [b607]
      exact step_ge (t := 3641) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 433 := T7 p hp hd
      rw [b7, b433]; norm_num
    by_cases e433 : c = 433
    · subst e433
      have hge : 3463 ≤ p := T433a (hP p hp).1 hd
      rw [b433]
      exact step_ge (t := 3463) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 433 := T31 p hp hd
      have := hmin 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) (by norm_num)
      omega
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e7 e433 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

-- Node C: 607 and 1213 divide n, 3463 does not.
theorem node433_C {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 16 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h433 : 433 ∈ P) (h607 : 607 ∈ P) (h1213 : 1213 ∈ P) (h3463 : 3463 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 433 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 433 h433 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 433 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 433 h433 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T607u : ∀ p ∈ P, 607 ∣ p + 1 → p = 1213 := fun p hp hd =>
    S2 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1213 h1213 hd (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999)))) else
      if p = 19 then 20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))) else
      if p = 607 then 608 / 607 * (1214 / 1213 * (20001 / 19999)) else
      if p = 1213 then 1214 / 1213 * (20001 / 19999) else
      if p = 7 then 8 / 7 * (434 / 433 * (6001 / 5999)) else
      if p = 433 then 434 / 433 * (6001 / 5999) else
      if p = 31 then 32 / 31 else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (1214 / 1213 * (20001 / 19999)) := by rw [hβ]; norm_num
  have b1213 : β 1213 = 1214 / 1213 * (20001 / 19999) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (434 / 433 * (6001 / 5999)) := by rw [hβ]; norm_num
  have b433 : β 433 = 434 / 433 * (6001 / 5999) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 1213 → c ≠ 7 → c ≠ 433 → c ≠ 31 → c ≠ 127 → 
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e1213 e7 e433 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e1213, if_neg e7, if_neg e433, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607
    · subst e607; rw [b607]; norm_num
    by_cases e1213 : p = 1213
    · subst e1213; rw [b1213]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e433 : p = 433
    · subst e433; rw [b433]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e1213 e7 e433 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterT hP hN hK hKr hNb hY E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : p = 607 := T19 p hp hd
      rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      obtain rfl : p = 1213 := T607u p hp hd
      rw [b607, b1213]; norm_num
    by_cases e1213 : c = 1213
    · subst e1213
      have hge : 20000 ≤ p := T1213 (hP p hp).1 hd (fun h => by
        have := hmin 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h
        omega)
      rw [b1213]
      exact step_ge (t := 20000) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 433 := T7 p hp hd
      rw [b7, b433]; norm_num
    by_cases e433 : c = 433
    · subst e433
      have hge : 6000 ≤ p := T433b (hP p hp).1 hd (fun h => h3463 (h ▸ hp))
      rw [b433]
      exact step_ge (t := 6000) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 433 := T31 p hp hd
      have := hmin 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) (by norm_num)
      omega
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e1213 e7 e433 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

-- Node D: 607, 1213 and 3463 divide n.
theorem node433_D {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 16 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h433 : 433 ∈ P) (h607 : 607 ∈ P) (h1213 : 1213 ∈ P) (h3463 : 3463 ∈ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 433 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 433 h433 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 433 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 433 h433 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T607u : ∀ p ∈ P, 607 ∣ p + 1 → p = 1213 := fun p hp hd =>
    S2 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1213 h1213 hd (by norm_num)
  have T433u : ∀ p ∈ P, 433 ∣ p + 1 → p = 3463 := fun p hp hd =>
    S2 433 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3463 h3463 hd (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999)))) else
      if p = 19 then 20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))) else
      if p = 607 then 608 / 607 * (1214 / 1213 * (20001 / 19999)) else
      if p = 1213 then 1214 / 1213 * (20001 / 19999) else
      if p = 7 then 8 / 7 * (434 / 433 * (3464 / 3463 * (20001 / 19999))) else
      if p = 433 then 434 / 433 * (3464 / 3463 * (20001 / 19999)) else
      if p = 3463 then 3464 / 3463 * (20001 / 19999) else
      if p = 31 then 32 / 31 else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (1214 / 1213 * (20001 / 19999)) := by rw [hβ]; norm_num
  have b1213 : β 1213 = 1214 / 1213 * (20001 / 19999) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (434 / 433 * (3464 / 3463 * (20001 / 19999))) := by rw [hβ]; norm_num
  have b433 : β 433 = 434 / 433 * (3464 / 3463 * (20001 / 19999)) := by rw [hβ]; norm_num
  have b3463 : β 3463 = 3464 / 3463 * (20001 / 19999) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 1213 → c ≠ 7 → c ≠ 433 → c ≠ 3463 → c ≠ 31 → c ≠ 127 → 
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e1213 e7 e433 e3463 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e1213, if_neg e7, if_neg e433, if_neg e3463, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607
    · subst e607; rw [b607]; norm_num
    by_cases e1213 : p = 1213
    · subst e1213; rw [b1213]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e433 : p = 433
    · subst e433; rw [b433]; norm_num
    by_cases e3463 : p = 3463
    · subst e3463; rw [b3463]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e1213 e7 e433 e3463 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterT hP hN hK hKr hNb hY E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : p = 607 := T19 p hp hd
      rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      obtain rfl : p = 1213 := T607u p hp hd
      rw [b607, b1213]; norm_num
    by_cases e1213 : c = 1213
    · subst e1213
      have hge : 20000 ≤ p := T1213 (hP p hp).1 hd (fun h => by
        have := hmin 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h
        omega)
      rw [b1213]
      exact step_ge (t := 20000) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 433 := T7 p hp hd
      rw [b7, b433]; norm_num
    by_cases e433 : c = 433
    · subst e433
      obtain rfl : p = 3463 := T433u p hp hd
      rw [b433, b3463]; norm_num
    by_cases e3463 : c = 3463
    · subst e3463
      have hge : 20000 ≤ p := T3463 (hP p hp).1 hd
      rw [b3463]
      exact step_ge (t := 20000) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 433 := T31 p hp hd
      have := hmin 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) (by norm_num)
      omega
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e1213 e7 e433 e3463 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

end Erdos1052C7

namespace Erdos1052C7

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open RepeatedSourceCore


-- The 433 family at the level of the balance equation.
theorem core433P {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 16 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h433 : 433 ∈ P) : False := by
  by_cases h607 : 607 ∈ P
  · by_cases h1213 : 1213 ∈ P
    · by_cases h3463 : 3463 ∈ P
      · exact node433_D hP hN hK hKr hNb hY E hm T3 T5 hs h433 h607 h1213 h3463
      · exact node433_C hP hN hK hKr hNb hY E hm T3 T5 hs h433 h607 h1213 h3463
    · exact node433_B hP hN hK hKr hNb hY E hm T3 T5 hs h433 h607 h1213
  · exact node433_A hP hN hK hKr hNb hY E hm T3 T5 hs h433 h607

end Erdos1052C7

-- ===== New: the 607 family without 223 and 433, and the exclusions in the 223 case =====

namespace Erdos1052C7

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open RepeatedSourceCore

-- The parent of 7: at least 2281 when none of 13, 223, 433 is in P and 607 is the parent of 19.
theorem par7_607 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h223 : 223 ∉ P) (h433 : 433 ∉ P) {p : ℕ} (hp : p ∈ P) (hd : 7 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 7 ≤ c') : 2281 ≤ p := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  exact Q7f (hP p hp).1 hd
    (fun h => by have := hmin 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h; omega)
    (fun h => by have := hmin 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h; omega)
    (fun h => by
      have := hs 11 (S1 11 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
      omega)
    (fun h => by
      have := hs 13 (S1 13 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
      omega)
    (fun h => by
      have := hs 23 (S1 23 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
      omega)
    (fun h => by
      have := hs 29 (S1 29 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
      omega)
    (fun h => by
      have := hs 43 (S1 43 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
      omega)
    (fun h => by
      have := hs 53 (S1 53 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
      omega)
    (fun h => by
      have := hs 61 (S1 61 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
      omega)
    (fun h => by
      have := hs 67 (S1 67 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
      omega)
    (fun h => by
      have := hs 71 (S1 71 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
      omega)
    (fun h => by
      have := hs 73 (S1 73 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
      omega)
    (fun h => by
      have := hs 127 (S1 127 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
      omega)
    (fun h => by
      have := hs 151 (S1 151 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp h) (by norm_num)
      omega)
    (S4b 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
    (fun h => by
      have := hs 13 (h ▸ hp) (by norm_num)
      omega)
    (fun h => h223 (h ▸ hp))
    (fun h => h433 (h ▸ hp))
    (fun h => by
      have := T19 p hp (by rw [h]; norm_num)
      omega)

-- The parent of 31 (when 31 is its least odd child): 991 or at least 3967.
theorem par31_607 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    {p : ℕ} (hp : p ∈ P) (hd : 31 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 31 ≤ c') :
    p = 991 ∨ 3967 ≤ p := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  by_cases e : p = 991
  · exact Or.inl e
  right
  exact R31f (hP p hp).1 hd
    (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
    (fun c' h1 h2 hne h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega else by
      have hle := hmin c' h1 h2 hcN h3
      by_contra hcon
      have := hs c' (S1 c' h1 h2 hcN p hp h3) (by omega)
      omega)
    (fun h => by
      have := hs 61 (h ▸ hp) (by norm_num)
      omega)
    e

-- Node A of the 607 family (223 and 433 not in P): 1213 is not in P.
theorem node607_A {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 16 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h607 : 607 ∈ P) (h223 : 223 ∉ P) (h433 : 433 ∉ P) (h1213 : 1213 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (3642 / 3640)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (3642 / 3640))) else
      if p = 19 then 20 / 19 * (608 / 607 * (3642 / 3640)) else
      if p = 607 then 608 / 607 * (3642 / 3640) else
      if p = 7 then 8 / 7 * (2282 / 2280) else
      if p = 31 then 32 / 31 * (992 / 990) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (3642 / 3640)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (3642 / 3640))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (3642 / 3640)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (3642 / 3640) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (2282 / 2280) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 990) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607
    · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e7 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterT hP hN hK hKr hNb hY E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : p = 607 := T19 p hp hd
      rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 3641 ≤ p := T607 (hP p hp).1 hd (fun h => h1213 (h ▸ hp))
      rw [b607]
      exact step_ge (t := 3641) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 2281 ≤ p := par7_607 hP hK hNb E T19 hs h223 h433 hp hd hmin
      rw [b7]
      exact step_ge (t := 2281) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 991 ≤ p := by
        rcases par31_607 hP hK hNb E hs hp hd hmin with h | h <;> omega
      rw [b31]
      exact step_ge (t := 991) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e7 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

-- Node B: 1213 in P, 991 not in P.
theorem node607_B {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 16 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h607 : 607 ∈ P) (h223 : 223 ∉ P) (h433 : 433 ∉ P) (h1213 : 1213 ∈ P) (h991 : 991 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T607u : ∀ p ∈ P, 607 ∣ p + 1 → p = 1213 := fun p hp hd =>
    S2 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1213 h1213 hd (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999)))) else
      if p = 19 then 20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))) else
      if p = 607 then 608 / 607 * (1214 / 1213 * (20001 / 19999)) else
      if p = 1213 then 1214 / 1213 * (20001 / 19999) else
      if p = 7 then 8 / 7 * (2282 / 2280) else
      if p = 31 then 32 / 31 * (3968 / 3966) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (1214 / 1213 * (20001 / 19999)) := by rw [hβ]; norm_num
  have b1213 : β 1213 = 1214 / 1213 * (20001 / 19999) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (2282 / 2280) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3966) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 1213 → c ≠ 7 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e1213 e7 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e1213, if_neg e7, if_neg e31,
        if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607
    · subst e607; rw [b607]; norm_num
    by_cases e1213 : p = 1213
    · subst e1213; rw [b1213]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e1213 e7 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterT hP hN hK hKr hNb hY E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : p = 607 := T19 p hp hd
      rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      obtain rfl : p = 1213 := T607u p hp hd
      rw [b607, b1213]; norm_num
    by_cases e1213 : c = 1213
    · subst e1213
      have hge : 20000 ≤ p := T1213 (hP p hp).1 hd (fun h => by
        have := hmin 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h
        omega)
      rw [b1213]
      exact step_ge (t := 20000) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 2281 ≤ p := par7_607 hP hK hNb E T19 hs h223 h433 hp hd hmin
      rw [b7]
      exact step_ge (t := 2281) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 3967 ≤ p := by
        rcases par31_607 hP hK hNb E hs hp hd hmin with h | h
        · exact absurd (h ▸ hp) h991
        · exact h
      rw [b31]
      exact step_ge (t := 3967) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e1213 e7 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

-- Node C: 1213 and 991 in P.
theorem node607_C {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 16 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h607 : 607 ∈ P) (h223 : 223 ∉ P) (h433 : 433 ∉ P) (h1213 : 1213 ∈ P) (h991 : 991 ∈ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T607u : ∀ p ∈ P, 607 ∣ p + 1 → p = 1213 := fun p hp hd =>
    S2 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1213 h1213 hd (by norm_num)
  have T31u : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999)))) else
      if p = 19 then 20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))) else
      if p = 607 then 608 / 607 * (1214 / 1213 * (20001 / 19999)) else
      if p = 1213 then 1214 / 1213 * (20001 / 19999) else
      if p = 7 then 8 / 7 * (2282 / 2280) else
      if p = 31 then 32 / 31 * (992 / 991 * (3964 / 3962)) else
      if p = 991 then 992 / 991 * (3964 / 3962) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (1214 / 1213 * (20001 / 19999))) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (1214 / 1213 * (20001 / 19999)) := by rw [hβ]; norm_num
  have b1213 : β 1213 = 1214 / 1213 * (20001 / 19999) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (2282 / 2280) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (3964 / 3962)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (3964 / 3962) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 1213 → c ≠ 7 → c ≠ 31 → c ≠ 991 →
      c ≠ 127 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e1213 e7 e31 e991 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e1213, if_neg e7, if_neg e31,
        if_neg e991, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607
    · subst e607; rw [b607]; norm_num
    by_cases e1213 : p = 1213
    · subst e1213; rw [b1213]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e1213 e7 e31 e991 e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterT hP hN hK hKr hNb hY E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : p = 607 := T19 p hp hd
      rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      obtain rfl : p = 1213 := T607u p hp hd
      rw [b607, b1213]; norm_num
    by_cases e1213 : c = 1213
    · subst e1213
      have hge : 20000 ≤ p := T1213 (hP p hp).1 hd (fun h => by
        have := hmin 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h
        omega)
      rw [b1213]
      exact step_ge (t := 20000) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 2281 ≤ p := par7_607 hP hK hNb E T19 hs h223 h433 hp hd hmin
      rw [b7]
      exact step_ge (t := 2281) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31u p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 3963 ≤ p := R991 (hP p hp).1 hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun c' h1 h2 _ h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega else
          hmin c' h1 h2 hcN h3)
      rw [b991]
      exact step_ge (t := 3963) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e1213 e7 e31 e991 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

-- The 607 family without 223 at the level of the balance equation.
theorem core607P {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 16 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h607 : 607 ∈ P) (h223 : 223 ∉ P) : False := by
  by_cases h433 : 433 ∈ P
  · exact core433P hP hN hK hKr hNb hY E hm T3 T5 hs h433
  by_cases h1213 : 1213 ∈ P
  · by_cases h991 : 991 ∈ P
    · exact node607_C hP hN hK hKr hNb hY E hm T3 T5 hs h607 h223 h433 h1213 h991
    · exact node607_B hP hN hK hKr hNb hY E hm T3 T5 hs h607 h223 h433 h1213 h991
  · exact node607_A hP hN hK hKr hNb hY E hm T3 T5 hs h607 h223 h433 h1213

-- The common setup at the level of n: either a = 0, or the balance data with m = a at least 16.
theorem setup607 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h16 : 16 ∣ padicValNat 2 n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) :
    padicValNat 2 n = 0 ∨ ∃ (K K' : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∀ c : ℕ, c.Prime → c ∣ K → c ∈ S) ∧ K ≤ K' ∧
      ((K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) ∧
      (∀ z ∈ S, 2100 ≤ z) ∧ (∏ z ∈ S, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097) ∧
      ((2 ^ padicValNat 2 n + 1) * K' * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * K * ∏ p ∈ P, p) ∧ 16 ≤ padicValNat 2 n ∧
      (∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P) ∧
      (∀ p ∈ P, 3 ∣ p + 1 → p = 5) ∧ (∀ p ∈ P, 5 ∣ p + 1 → p = 19) ∧
      (∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) ∧
      (∀ q ∈ P, q ∣ n) := by
  by_cases h0 : padicValNat 2 n = 0
  · exact Or.inl h0
  right
  have hm : 16 ≤ padicValNat 2 n := by
    obtain ⟨k, hk⟩ := h16
    omega
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := fun q hq hlt => by
    obtain ⟨hqp, hq2, hqn, _⟩ := (hmem q).mp hq
    rcases hsmall q hqp hqn hlt with e | e | e | e | e | e
    · exact absurd e hq2
    all_goals (subst e; norm_num)
  exact ⟨K, K', P, hP, hNS, hK, hKK, hKr, hNb, hY, E, hm, mem, T3, T5, hs,
    fun q hq => ((hmem q).mp hq).2.2.1⟩

-- The 607 family without 223: a = 0.
theorem family607 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h16 : 16 ∣ padicValNat 2 n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h607 : 607 ∣ n) (h223 : ¬ 223 ∣ n) : padicValNat 2 n = 0 := by
  rcases setup607 h hS hadm1 hadm2 h5 h19 h16 hsmall with h0 | ⟨K, K', P, hP, hNS, hK, hKK, hKr,
    hNb, hY, E, hm, mem, T3, T5, hs, hdvd⟩
  · exact h0
  exact (core607P hP hNS hK hKr hNb hY E hm T3 T5 hs
    (mem 607 (by norm_num) h607 (by norm_num) (by norm_num))
    (fun h' => h223 (hdvd 223 h'))).elim


end Erdos1052C7

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2 hiding H1 H2 main

theorem repeated_source_blocks_simple {n d z p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hd : d.Prime) (hd2 : d ≠ 2) (hdf : n.factorization d = 1)
    (hz : z ∈ S) (hzs : d ∣ 1+z^n.factorization z)
    (hpp : p.Prime) (hp2 : p ≠ 2) (hpS : p ∉ S) (hpd : d ∣ 1+p) : ¬ p ∣ n := by
  intro hpn
  obtain ⟨hpz,_,hpz2⟩ := (hS z).mp hz
  have hzn := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hpz2
  have hmz := Nat.mem_primeFactors.mpr ⟨hpz,hzn,hn.2.ne'⟩
  have hmp := Nat.mem_primeFactors.mpr ⟨hpp,hpn,hn.2.ne'⟩
  have hpf := factorization_eq_one_of_notMem hn.2 hS hpp hp2 hpn hpS
  obtain ⟨r,_,_,hu⟩ := unique_factor_of_simple_prime hn hd hd2 hdf
  have hzr : z = r := by
    by_contra hne
    exact hu _ (mem_erase.mpr ⟨hne,hmz⟩) hzs
  subst r
  have hpz' : p ≠ z := fun h => hpS (h ▸ hz)
  exact hu _ (mem_erase.mpr ⟨hpz',hmp⟩) (by simpa [hpf] using hpd)

theorem simple_no_square_shift {n d z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hz : z ∈ S) (hd : d.Prime) (hd2 : d ≠ 2) (hdS : d ∉ S) :
    ¬ d^2 ∣ 1+z^n.factorization z := by
  intro h
  obtain ⟨hpz,_,hpz2⟩ := (hS z).mp hz
  have hzn := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hpz2
  have hmz := Nat.mem_primeFactors.mpr ⟨hpz,hzn,hn.2.ne'⟩
  have hh := h.trans (Finset.dvd_prod_of_mem (fun x => 1+x^n.factorization x) hmz)
  rw [prod_eq_two_mul_up hn] at hh
  have hcop := (Nat.coprime_primes hd Nat.prime_two).mpr hd2
  exact hdS ((hS d).mpr ⟨hd,hd2,(hcop.pow_left 2).dvd_of_dvd_mul_left hh⟩)

set_option maxRecDepth 4096 in
theorem forced_nineteen_source {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hl : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (ha : 16 ≤ padicValNat 2 n) (h16 : 16 ∣ padicValNat 2 n)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (hsource : (∃ z ∈ S, 7 ∣ 1 + z ^ n.factorization z) ∨
      ∃ z ∈ S, 19 ∣ 1 + z ^ n.factorization z) :
    31 ∣ n ∧ 223 ∣ n ∧ ¬ 433 ∣ n ∧ ¬ 607 ∣ n ∧
      (∀ z ∈ S, ¬ 7 ∣ 1+z^n.factorization z) ∧
      ∃ z ∈ S, 19 ∣ 1+z^n.factorization z ∧ ¬ 19^2 ∣ 1+z^n.factorization z := by
  have hbig := RepeatedSourceCore.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,hl z hz⟩) hprod
  have hsmall (k : ℕ) (hlt : k < 2100) : k ∉ S :=
    fun hk => (Nat.not_lt_of_ge (hbig k hk)) hlt
  have f7 := factorization_eq_one_of_notMem hn.2 hS (by decide : Nat.Prime 7)
    (by decide) h7 (hsmall 7 (by decide))
  have f19 := factorization_eq_one_of_notMem hn.2 hS (by decide : Nat.Prime 19)
    (by decide) h19 (hsmall 19 (by decide))
  have h4 : 4 ∣ padicValNat 2 n := dvd_trans (by decide : 4 ∣ 16) h16
  rcases RepeatedSourceCore.core_with_19 hn hS hl hprod h4 h5 h7 h19 with
      hlowa | ⟨h31,hsupport,halts⟩
  · omega
  have no7 (z : ℕ) (hz : z ∈ S) : ¬ 7 ∣ 1+z^n.factorization z := by
    intro h
    have h223 := repeated_source_blocks_simple hn hS (by decide : Nat.Prime 7) (by decide)
      f7 hz h (by norm_num : Nat.Prime 223) (by decide) (hsmall 223 (by decide)) (by decide)
    have h433 := repeated_source_blocks_simple hn hS (by decide : Nat.Prime 7) (by decide)
      f7 hz h (by norm_num : Nat.Prime 433) (by decide) (hsmall 433 (by decide)) (by decide)
    have h607 := (halts.resolve_left h223).resolve_left h433
    have he := Erdos1052C7.family607 hn hS hl hprod h5 h19 h16 hsupport h607 h223
    omega
  obtain ⟨z,hz,hs⟩ := hsource.resolve_left (fun ⟨u,hu,hu'⟩ => no7 u hu hu')
  have h607 := repeated_source_blocks_simple hn hS (by decide : Nat.Prime 19) (by decide)
    f19 hz hs (by norm_num : Nat.Prime 607) (by decide) (hsmall 607 (by decide)) (by decide)
  have h433 : ¬ 433 ∣ n := by
    intro m
    rcases Erdos1052C7.setup607 hn hS hl hprod h5 h19 h16 hsupport with h0 |
      ⟨K,K',P,hP,hNS,hK,_,hKr,hNb,hY,E,hm,mem,T3,T5,hsp,_⟩
    · omega
    exact Erdos1052C7.core433P hP hNS hK hKr hNb hY E hm T3 T5 hsp
      (mem 433 (by norm_num) m (by decide) (by decide))
  have h223 := halts.resolve_right (fun h => h.elim h433 h607)
  exact ⟨h31,h223,h433,h607,no7,z,hz,hs,
    simple_no_square_shift hn hS hz (by decide : Nat.Prime 19) (by decide) (hsmall 19 (by decide))⟩

theorem kernel_seed {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hl : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (ha : 16 ≤ padicValNat 2 n) :
    (∃ r ∈ S, r ∣ 2 ^ padicValNat 2 n + 1 ∧ r % 3 = 2) ∧
      ∀ r ∈ S, r % 3 = 2 → Even (n.factorization r) := by
  by_contra hnot
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 :=
    fun r hr hr2 hrS => factorization_eq_one_of_notMem hn.2 hS (Nat.prime_of_mem_primeFactors hr)
      hr2 (Nat.dvd_of_mem_primeFactors hr) hrS
  have bound := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_adic_le_nine_of_sparse_nonsimple
    hn (fun z hz => ⟨((hS z).mp hz).1,hl z hz⟩) hprod hsimple (fun _ hex _ => by
      by_contra hno
      refine hnot ⟨hex,fun z hz hz3 => ?_⟩
      by_contra hodd
      exact hno ⟨z,hz,hz3,Nat.not_even_iff_odd.mp hodd⟩)
  omega

namespace UnitaryNineteen

theorem supplier_valuation_one {z e : ℕ} (h19 : 19 ∣ 1+z^e) (h361 : ¬361 ∣ 1+z^e) :
    Odd e ∧ ¬19 ∣ e ∧ (z%19 ≠ 18 →
      ((z%19 = 8 ∨ z%19 = 12) ∧ 3 ∣ e) ∨ 9 ∣ e) := by
  have hprime : Nat.Prime 19 := by decide
  have hpos : 0 < e := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at h19
  have hz : ¬19 ∣ z := by
    intro hd
    have hpow : 19 ∣ z^e := dvd_pow hd hpos.ne'
    omega
  have heul := Nat.ModEq.pow_totient (hprime.coprime_iff_not_dvd.mpr hz).symm
  have h18 : z^18 ≡ 1 [MOD 19] := by simpa [Nat.totient_prime hprime] using heul
  have hperiod : z^e ≡ (z%19)^(e%18) [MOD 19] := by
    calc
      _ = z^(e%18)*((z^18)^(e/18)) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ (z%19)^(e%18)*1^(e/18) [MOD 19] :=
        ((Nat.mod_modEq z 19).symm.pow _).mul (h18.pow _)
      _ = _ := by simp
  have hs : 19 ∣ 1 + (z%19)^(e%18) :=
    Nat.modEq_zero_iff_dvd.mp (((Nat.ModEq.refl 1).add hperiod).symm.trans (Nat.modEq_zero_iff_dvd.mpr h19))
  have small : ∀ a : Fin 19, ∀ b : Fin 18, 19 ∣ 1+a.val^b.val →
      b.val%2=1 ∧ (a.val ≠ 18 → ((a.val=8 ∨ a.val=12) ∧ 3 ∣ b.val) ∨ 9 ∣ b.val) := by decide +kernel
  obtain ⟨hodd,hcases⟩ := small ⟨z%19, by omega⟩ ⟨e%18, by omega⟩ hs
  change e%18%2=1 at hodd
  refine ⟨Nat.odd_iff.mpr (by omega), ?_, ?_⟩
  · rintro ⟨j,rfl⟩
    let x := z^j
    have hrewrite : z^(19*j) = x^19 := by rw [Nat.mul_comm, pow_mul]
    rw [hrewrite] at h19 h361
    have first : 19 ∣ 1+(x%361)^19 := by
      have h := (Nat.mod_modEq x 361).of_dvd (by decide : 19 ∣ 361)
      exact Nat.modEq_zero_iff_dvd.mp (((Nat.ModEq.refl 1).add (h.pow 19)).trans (Nat.modEq_zero_iff_dvd.mpr h19))
    have lift : ∀ b : Fin 361, 19 ∣ 1+b.val^19 → 361 ∣ 1+b.val^19 := by decide +kernel
    have second := lift ⟨x%361,by omega⟩ first
    have h := (Nat.ModEq.refl 1).add ((Nat.mod_modEq x 361).pow 19)
    exact h361 (Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr second)))
  · intro hne
    rcases hcases hne with ⟨ha,hb⟩|hb
    · exact Or.inl ⟨ha,by change 3 ∣ e%18 at hb; omega⟩
    · exact Or.inr (by change 9 ∣ e%18 at hb; omega)

end UnitaryNineteen

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1+u^n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1+z^n.factorization z → ¬ 19^2 ∣ 1+z^n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    (∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2^padicValNat 2 n + 1) →
    z % 19 = 18 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1+u^n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1+z^n.factorization z → ¬ 19^2 ∣ 1+z^n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    (∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2^padicValNat 2 n + 1) →
    (z % 19 = 8 ∨ z % 19 = 12) → 3 ∣ n.factorization z → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1+u^n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1+z^n.factorization z → ¬ 19^2 ∣ 1+z^n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    (∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2^padicValNat 2 n + 1) →
    z % 19 ≠ 18 → z % 19 ≠ 8 → z % 19 ≠ 12 → 9 ∣ n.factorization z → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro hLinear hSix hEighteen
  obtain ⟨A, hA⟩ := hLinear
  obtain ⟨B, hB⟩ := hSix
  obtain ⟨C, hC⟩ := hEighteen
  refine ⟨max A (max B C),?_⟩
  intro n hn hns S hS hl hprod ha h16 h3 h5 h7 h19 n13 hrest hsource
  obtain ⟨h31,h223,n433,n607,no7,z,hz,hsq,nsq⟩ :=
    forced_nineteen_source hn hS hl hprod ha h16 h5 h7 h19 hsource
  obtain ⟨ho,hn19,classification⟩ := UnitaryNineteen.supplier_valuation_one hsq nsq
  obtain ⟨⟨r,hr,hd,hr3⟩,heven⟩ := kernel_seed hn hS hl hprod ha
  have he := heven r hr hr3
  have hn2 : z % 3 ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr ho) (heven z hz h)
  have hn0 : z % 3 ≠ 0 := by
    intro h
    have eq := (((hS z).mp hz).1.dvd_iff_eq (by decide : 3 ≠ 1)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    have := (hl z hz).1
    omega
  have hz3 : z % 3 = 1 := by omega
  have hseed : ∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧
      r ∣ 2^padicValNat 2 n + 1 := ⟨r,hr,by omega,hr3,he,hd⟩
  by_cases h18 : z % 19 = 18
  · exact (hA n hn hns S hS hl hprod ha h16 h3 h5 h7 h19 n13 hrest h31 h223
      n433 n607 no7 z hz hsq nsq hz3 ho hn19 hseed h18).trans (le_max_left _ _)
  have hh := classification h18
  by_cases hmid : z % 19 = 8 ∨ z % 19 = 12
  · have he3 : 3 ∣ n.factorization z := hh.elim (fun h => h.2)
      (fun h => dvd_trans (by decide : 3 ∣ 9) h)
    exact (hB n hn hns S hS hl hprod ha h16 h3 h5 h7 h19 n13 hrest h31 h223
      n433 n607 no7 z hz hsq nsq hz3 ho hn19 hseed hmid he3).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have he9 := hh.resolve_left (fun h => hmid h.1)
    exact (hC n hn hns S hS hl hprod ha h16 h3 h5 h7 h19 n13 hrest h31 h223
      n433 n607 no7 z hz hsq nsq hz3 ho hn19 hseed h18 (fun h => hmid (Or.inl h))
      (fun h => hmid (Or.inr h)) he9).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1
