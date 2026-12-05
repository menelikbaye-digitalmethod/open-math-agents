import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# For `k = 3, 4` every solution contains the prime 5

Suppose `5 ∉ T`. Then the members of `T` up to 127 lie in a set of ten primes (`small_members`).
The leaf bound (`leaf_product_bound`) bounds the weight `∏ (r + 1) / r` over `T` by the product of
three terms: the exact weights of the members up to 127, each times a penalty `gpen c ≥ 1` that
covers a possible parent of `c` above 127; a factor `129 / 127` for each leaf `l > 127` with
`3 ∣ l + 1`; and `64 / 63` for all Mersenne leaves together. The 3-adic budget `2 * k - 1`
(`three_budget`) limits these factors, and the numeric bound (`final_num`) then contradicts the
weight identity (`weight_eq`).
-/

open Finset

namespace OMA.K5

/-- A prime other than 2 and 3 that divides `2 ^ n * 9 ^ k * ∏ T` is a member of `T`. -/
lemma g1_mem_of_prime_dvd {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r) {n k d : ℕ}
    (hd : d.Prime) (hd2 : d ≠ 2) (hd3 : d ≠ 3) (h : d ∣ 2 ^ n * 9 ^ k * ∏ r ∈ T, r) :
    d ∈ T := by
  rcases hd.dvd_mul.mp h with h1 | h1
  · rcases hd.dvd_mul.mp h1 with h2 | h2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow h2)) hd2
    · have h9 : d ∣ 3 * 3 := hd.dvd_of_dvd_pow h2
      have h3 : d ∣ 3 := by rcases hd.dvd_mul.mp h9 with h | h <;> exact h
      exact absurd ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_three).mp h3) hd3
  · obtain ⟨r, hr, hdr⟩ := (Prime.dvd_finsetProd_iff hd.prime _).mp h1
    rwa [(Nat.prime_dvd_prime_iff_eq hd (hT r hr).1).mp hdr]

/-- The square of a member of `T` does not divide `2 ^ n * 9 ^ k * ∏ T`. -/
lemma g1_no_sq {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r) {n k c : ℕ} (hc : c ∈ T)
    (h : c * c ∣ 2 ^ n * 9 ^ k * ∏ r ∈ T, r) : False := by
  have hcp := (hT c hc).1
  have hc3 := (hT c hc).2
  have hR : ∏ r ∈ T, r = c * ∏ r ∈ T.erase c, r := (mul_prod_erase T (fun r => r) hc).symm
  rw [hR, mul_left_comm] at h
  have h' : c ∣ 2 ^ n * 9 ^ k * ∏ r ∈ T.erase c, r := Nat.dvd_of_mul_dvd_mul_left hcp.pos h
  exact notMem_erase c T
    (g1_mem_of_prime_dvd (fun r hr => hT r (mem_of_mem_erase hr)) hcp (by omega) (by omega) h')

theorem closure {p k : ℕ} {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T := by
  intro r hr s hs hs3 hsr
  refine g1_mem_of_prime_dvd hT hs (by omega) (by omega) (n := p - 3 * k) (k := k) ?_
  rw [← E]
  exact (hsr.trans (dvd_prod_of_mem (fun r => r + 1) hr)).mul_left _

theorem uniq_parent {p k : ℕ} {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    ∀ r ∈ T, ∀ a ∈ T, ∀ b ∈ T, r ∣ a + 1 → r ∣ b + 1 → a = b := by
  intro r hr a ha b hb hra hrb
  by_contra hab
  have hsub : ({a, b} : Finset ℕ) ⊆ T := by simp [insert_subset_iff, ha, hb]
  have h := prod_dvd_prod_of_subset _ _ (fun r => r + 1) hsub
  rw [prod_pair hab] at h
  refine g1_no_sq hT hr (n := p - 3 * k) (k := k) ?_
  rw [← E]
  exact ((mul_dvd_mul hra hrb).trans h).mul_left _

theorem weight_eq {p k : ℕ} {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r) (hk : 3 * k ≤ p)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    (∏ r ∈ T, ((r : ℚ) + 1) / r) * ((2 : ℚ) ^ p + 1) * 8 ^ k = 9 ^ k * 2 ^ p := by
  have hY : (∏ r ∈ T, (r : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun r hr => by exact_mod_cast (hT r hr).1.ne_zero
  have EQ : ((2 : ℚ) ^ p + 1) * (∏ r ∈ T, ((r : ℚ) + 1)) =
      2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, (r : ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e2 : (2 : ℚ) ^ p = 2 ^ (p - 3 * k) * 8 ^ k := by
    rw [show (8 : ℚ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add, Nat.sub_add_cancel hk]
  rw [prod_div_distrib, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hY]
  linear_combination (8 : ℚ) ^ k * EQ - 9 ^ k * (∏ r ∈ T, (r : ℚ)) * e2

theorem three_budget {p k : ℕ} {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r) (hp : Odd p)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r))
    (C : Finset ℕ) (hC : C ⊆ T) (b : ℕ → ℕ) (hb : ∀ c ∈ C, 3 ^ b c ∣ c + 1) :
    (∑ c ∈ C, b c) + 1 ≤ 2 * k := by
  have h3s : 3 ∣ 2 ^ p + 1 := by simpa using hp.nat_add_dvd_pow_add_pow 2 1
  have hC3 : 3 ^ (∑ c ∈ C, b c) ∣ ∏ c ∈ C, (c + 1) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ hb
  have hCT : ∏ c ∈ C, (c + 1) ∣ ∏ r ∈ T, (r + 1) :=
    prod_dvd_prod_of_subset _ _ (fun r => r + 1) hC
  have h : 3 ^ ((∑ c ∈ C, b c) + 1) ∣ 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r) := by
    rw [← E, pow_succ']
    exact mul_dvd_mul h3s (hC3.trans hCT)
  have hcopP : Nat.Coprime (3 ^ ((∑ c ∈ C, b c) + 1)) (∏ r ∈ T, r) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes Nat.prime_three (hT r hr).1).mpr (by have := (hT r hr).2; omega))
  have hcop2 : Nat.Coprime (3 ^ ((∑ c ∈ C, b c) + 1)) (2 ^ (p - 3 * k)) :=
    Nat.Coprime.pow _ _ (by norm_num)
  have h9 : 3 ^ ((∑ c ∈ C, b c) + 1) ∣ 3 ^ (2 * k) := by
    have := hcop2.dvd_of_dvd_mul_left (hcopP.dvd_of_dvd_mul_right h)
    rwa [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul] at this
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h9

set_option maxHeartbeats 1000000 in
theorem small_members (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h5 : 5 ∉ T) :
    ∀ r ∈ T, r ≤ 127 → r ∈ ({11, 23, 31, 43, 47, 53, 61, 71, 107, 127} : Finset ℕ) := by
  -- primes excluded by hT
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  have n17 : 17 ∉ T := fun h => (hT 17 h).2.2 (by simp)
  have n67 : 67 ∉ T := fun h => (hT 67 h).2.2 (by simp)
  have n83 : 83 ∉ T := fun h => (hT 83 h).2.2 (by simp)
  -- primes excluded by closure: a prime above 3 dividing r + 1 would be a member
  have n13 : 13 ∉ T := fun h => n7 (hcl 13 h 7 (by norm_num) (by norm_num) (by norm_num))
  have n19 : 19 ∉ T := fun h => h5 (hcl 19 h 5 (by norm_num) (by norm_num) (by norm_num))
  have n29 : 29 ∉ T := fun h => h5 (hcl 29 h 5 (by norm_num) (by norm_num) (by norm_num))
  have n37 : 37 ∉ T := fun h => n19 (hcl 37 h 19 (by norm_num) (by norm_num) (by norm_num))
  have n41 : 41 ∉ T := fun h => n7 (hcl 41 h 7 (by norm_num) (by norm_num) (by norm_num))
  have n59 : 59 ∉ T := fun h => h5 (hcl 59 h 5 (by norm_num) (by norm_num) (by norm_num))
  have n73 : 73 ∉ T := fun h => n37 (hcl 73 h 37 (by norm_num) (by norm_num) (by norm_num))
  have n79 : 79 ∉ T := fun h => h5 (hcl 79 h 5 (by norm_num) (by norm_num) (by norm_num))
  have n89 : 89 ∉ T := fun h => h5 (hcl 89 h 5 (by norm_num) (by norm_num) (by norm_num))
  have n97 : 97 ∉ T := fun h => n7 (hcl 97 h 7 (by norm_num) (by norm_num) (by norm_num))
  have n101 : 101 ∉ T := fun h => n17 (hcl 101 h 17 (by norm_num) (by norm_num) (by norm_num))
  have n103 : 103 ∉ T := fun h => n13 (hcl 103 h 13 (by norm_num) (by norm_num) (by norm_num))
  have n109 : 109 ∉ T := fun h => h5 (hcl 109 h 5 (by norm_num) (by norm_num) (by norm_num))
  have n113 : 113 ∉ T := fun h => n19 (hcl 113 h 19 (by norm_num) (by norm_num) (by norm_num))
  intro r hr hle
  have hp := (hT r hr).1
  have h3 := (hT r hr).2.1
  -- 124 cases: excluded prime, or not a prime, or one of the ten listed values
  interval_cases r <;> first | contradiction | (norm_num at hp; done) | simp

theorem parent_31 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 31 ∣ l + 1 → 557 ≤ l := by
  intro l hl h127 hd
  have hp := (hT l hl).1
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 31 * m - 1 := by omega
  have hm1 : 5 ≤ m := by omega
  have hm2 : m ≤ 17 := by omega
  -- m = 14 gives the prime 433, and 434 = 7 * 62 puts 7 in T; every other value is not a prime
  interval_cases m <;>
    first
    | (norm_num at hp; done)
    | exact n7 (hcl _ hl 7 (by norm_num) (by norm_num) (by norm_num))

theorem parent_43 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 43 ∣ l + 1 → 257 ≤ l := by
  intro l hl h127 hd
  -- hcl is not needed here: no candidate below the bound is a prime.
  -- The next line only stops the unused-variable warning, so that the compile output stays empty.
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 43 * m - 1 := by omega
  have hm1 : 3 ≤ m := by omega
  have hm2 : m ≤ 5 := by omega
  interval_cases m <;> exact absurd hp (by norm_num)

theorem parent_61 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 61 ∣ l + 1 → 487 ≤ l := by
  intro l hl h127 hd
  -- hcl is not needed here: no candidate below the bound is a prime.
  -- The next line only stops the unused-variable warning, so that the compile output stays empty.
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 61 * m - 1 := by omega
  have hm1 : 3 ≤ m := by omega
  have hm2 : m ≤ 7 := by omega
  interval_cases m <;> exact absurd hp (by norm_num)

theorem parent_127 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 127 ∣ l + 1 → 761 ≤ l := by
  intro l hl h127 hd
  -- hcl is not needed here: no candidate below the bound is a prime.
  -- The next line only stops the unused-variable warning, so that the compile output stays empty.
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 127 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 5 := by omega
  interval_cases m <;> exact absurd hp (by norm_num)

def gpen (c : ℕ) : ℚ :=
  if c = 31 then 558 / 556 else if c = 43 then 258 / 256 else if c = 61 then 488 / 486
  else if c = 127 then 762 / 760 else 129 / 127

def bud (c : ℕ) : ℕ :=
  if c = 53 ∨ c = 107 then 3 else if c = 71 then 2 else if c = 11 ∨ c = 23 ∨ c = 47 then 1 else 0

theorem gpen_one_le (c : ℕ) : 1 ≤ gpen c := by
  unfold gpen
  split_ifs <;> norm_num

theorem bud_dvd (c : ℕ) (hc : c ∈ ({11, 23, 31, 43, 47, 53, 61, 71, 107, 127} : Finset ℕ)) : 3 ^ bud c ∣ c + 1 := by
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [bud]

/-- The part of the weight `(c + 1) / c * gpen c` that the budget does not pay for:
the weight is at most `g3_a c * (129 / 127) ^ bud c` (lemma `g3_w_le`). -/
def g3_a (c : ℕ) : ℚ :=
  if c = 11 then 12 / 11 else if c = 23 then 24 / 23 else if c = 47 then 48 / 47
  else if c = 31 then 144 / 139 else if c = 43 then 33 / 32 else if c = 61 then 248 / 243
  else if c = 127 then 96 / 95 else 1

lemma g3_a_one_le (c : ℕ) : 1 ≤ g3_a c := by
  unfold g3_a
  split_ifs <;> norm_num

/-- Equality holds for seven members; the inequality is strict for 53, 71 and 107. -/
lemma g3_w_le (c : ℕ) (hc : c ∈ ({11, 23, 31, 43, 47, 53, 61, 71, 107, 127} : Finset ℕ)) :
    ((c : ℚ) + 1) / c * gpen c ≤ g3_a c * (129 / 127) ^ bud c := by
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [gpen, bud, g3_a]

/-- The exact value of the product is `18284544 / 14274605`, about `1.280914`. -/
lemma g3_a_prod :
    ∏ c ∈ ({11, 23, 31, 43, 47, 53, 61, 71, 107, 127} : Finset ℕ), g3_a c ≤ 1281 / 1000 := by
  norm_num [g3_a]

theorem final_num (k p e : ℕ) (S : Finset ℕ)
    (hS : S ⊆ ({11, 23, 31, 43, 47, 53, 61, 71, 107, 127} : Finset ℕ))
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hp : 400 < p) (hb : (∑ c ∈ S, bud c) + e + 1 ≤ 2 * k) :
    (64 / 63 : ℚ) * (∏ c ∈ S, (((c : ℚ) + 1) / c * gpen c)) * (129 / 127) ^ e * ((2 : ℚ) ^ p + 1) * 8 ^ k
      < 9 ^ k * 2 ^ p := by
  have hx : (2 : ℚ) ^ 12 ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
  have hx1 : (0 : ℚ) ≤ 2 ^ p + 1 := by positivity
  -- each weight is at most `g3_a c * (129 / 127) ^ bud c`
  have h1 : ∏ c ∈ S, (((c : ℚ) + 1) / c * gpen c) ≤
      (∏ c ∈ S, g3_a c) * (129 / 127 : ℚ) ^ (∑ c ∈ S, bud c) := by
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_le_prod (fun c _ => by have := gpen_one_le c; positivity)
      (fun c hc => g3_w_le c (hS hc))
  -- every `g3_a c` is at least 1, so the product over `S` is at most the product over all ten
  have h2 : ∏ c ∈ S, g3_a c ≤ 1281 / 1000 :=
    (prod_le_prod_of_subset_of_one_le hS (fun c _ => zero_le_one.trans (g3_a_one_le c))
      (fun c _ _ => g3_a_one_le c)).trans g3_a_prod
  -- an upper bound `n` for the spent budget bounds the exponent of `129 / 127`
  have h3 : ∀ n, (∑ c ∈ S, bud c) + e ≤ n →
      (∏ c ∈ S, (((c : ℚ) + 1) / c * gpen c)) * (129 / 127) ^ e ≤ 1281 / 1000 * (129 / 127) ^ n :=
    fun n hn =>
    calc (∏ c ∈ S, (((c : ℚ) + 1) / c * gpen c)) * (129 / 127) ^ e
        ≤ (∏ c ∈ S, g3_a c) * (129 / 127 : ℚ) ^ (∑ c ∈ S, bud c) * (129 / 127) ^ e :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (∏ c ∈ S, g3_a c) * (129 / 127 : ℚ) ^ ((∑ c ∈ S, bud c) + e) := by
          rw [mul_assoc, ← pow_add]
      _ ≤ 1281 / 1000 * (129 / 127) ^ n :=
          mul_le_mul h2 (pow_le_pow_right₀ (by norm_num) hn) (by positivity) (by norm_num)
  -- `k = 3` allows exponent 5, `k = 4` allows exponent 7; what is left is linear in `2 ^ p`
  interval_cases k
  · linarith [mul_le_mul_of_nonneg_right (h3 5 (by omega)) hx1]
  · linarith [mul_le_mul_of_nonneg_right (h3 7 (by omega)) hx1]

/-- Two odd primes: if `r ∣ p + 1` then `p + 1` is an even multiple of `r`, so `2 * r ≤ p + 1`. -/
lemma g4_tail_bound_two_mul_le {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : r.Prime) (hr3 : 3 < r)
    (hd : r ∣ p + 1) : 2 * r ≤ p + 1 := by
  obtain ⟨k, hk⟩ := hd
  have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hro := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> omega
  calc 2 * r = r * 2 := Nat.mul_comm 2 r
    _ ≤ r * k := Nat.mul_le_mul_left r hk2
    _ = p + 1 := hk.symm

/-- The edge inequality `C x ≤ A y`, where `C x = (x + 1) / (x - 1)` and `A y = y / (y - 1)`. -/
lemma g4_tail_bound_edge {x y : ℚ} (hy : 3 < y) (h : 2 * y ≤ x + 1) :
    (x + 1) / (x - 1) ≤ y / (y - 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Leaf bound: the product of `(p + 1) / p` over `T` is at most the product of
`(p + 1) / (p - 1)` over the members of `T` that have no child in `T`. -/
theorem g4_tail_bound (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r ∣ p + 1 → r ∣ q + 1 → p = q) :
    (∏ p ∈ T, ((p : ℚ) + 1) / p) ≤
      ∏ p ∈ T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1), ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have h3 : ∀ p ∈ T, (3 : ℚ) < p := fun p h => by exact_mod_cast (hp p h).2
  have hC0 : ∀ p ∈ T, (0 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p h =>
    div_nonneg (by linarith [h3 p h]) (by linarith [h3 p h])
  have hA1 : ∀ r ∈ T, (1 : ℚ) ≤ (r : ℚ) / ((r : ℚ) - 1) := fun r h => by
    rw [one_le_div₀ (by linarith [h3 r h])]
    linarith
  -- leaves times non-leaves: `(∏_L C) * (∏_U C) = ∏_T C`
  have hsplit := prod_filter_mul_prod_filter_not T (fun p => ∀ r ∈ T, ¬ r ∣ p + 1)
    (fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 1))
  set U := T.filter (fun p => ¬ ∀ r ∈ T, ¬ r ∣ p + 1)
  have hUT : ∀ p ∈ U, p ∈ T := fun p h => (mem_filter.mp h).1
  -- every non-leaf `p` has a parent `f p ∈ T` dividing `p + 1`
  have hpar : ∀ p ∈ U, ∃ r, r ∈ T ∧ r ∣ p + 1 := by
    intro p hpU
    by_contra hno
    exact (mem_filter.mp hpU).2 fun r hr hd => hno ⟨r, hr, hd⟩
  choose! f hfT hfd using hpar
  have hinj : Set.InjOn f U := fun p hpU q hqU he =>
    uniq (f p) (hfT p hpU) p (hUT p hpU) q (hUT q hqU) (hfd p hpU) (he ▸ hfd q hqU)
  have himg : U.image f ⊆ T := image_subset_iff.mpr hfT
  have hedge : ∀ p ∈ U, ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (f p : ℚ) / ((f p : ℚ) - 1) := by
    intro p hpU
    have h2 := g4_tail_bound_two_mul_le (hp p (hUT p hpU)).1 (hp p (hUT p hpU)).2
      (hp _ (hfT p hpU)).1 (hp _ (hfT p hpU)).2 (hfd p hpU)
    exact g4_tail_bound_edge (h3 _ (hfT p hpU)) (by exact_mod_cast h2)
  -- charge each non-leaf to its parent: `∏_U C ≤ ∏_T A`
  have hcharge : ∏ p ∈ U, ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ∏ r ∈ T, (r : ℚ) / ((r : ℚ) - 1) :=
    calc ∏ p ∈ U, ((p : ℚ) + 1) / ((p : ℚ) - 1)
        ≤ ∏ p ∈ U, (f p : ℚ) / ((f p : ℚ) - 1) :=
          prod_le_prod (fun p hpU => hC0 p (hUT p hpU)) hedge
      _ = ∏ r ∈ U.image f, (r : ℚ) / ((r : ℚ) - 1) :=
          (prod_image (f := fun r : ℕ => (r : ℚ) / ((r : ℚ) - 1)) hinj).symm
      _ ≤ ∏ r ∈ T, (r : ℚ) / ((r : ℚ) - 1) :=
          prod_le_prod_of_subset_of_one_le himg
            (fun r hr => zero_le_one.trans (hA1 r (himg hr))) (fun r hr _ => hA1 r hr)
  -- `(p + 1) / p = C p / A p`, so `∏_T (p + 1) / p = (∏_T C) / (∏_T A)`
  have hratio : ∏ p ∈ T, ((p : ℚ) + 1) / p =
      (∏ p ∈ T, ((p : ℚ) + 1) / ((p : ℚ) - 1)) / ∏ r ∈ T, (r : ℚ) / ((r : ℚ) - 1) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hpT => (div_div_div_cancel_right₀ ?_ _ _).symm
    exact sub_ne_zero.mpr (by linarith [h3 p hpT] : (1 : ℚ) < p).ne'
  have hApos : (0 : ℚ) < ∏ r ∈ T, (r : ℚ) / ((r : ℚ) - 1) :=
    prod_pos fun r hr => zero_lt_one.trans_le (hA1 r hr)
  rw [hratio, div_le_iff₀ hApos, ← hsplit]
  exact mul_le_mul_of_nonneg_left hcharge
    (prod_nonneg fun p hpL => hC0 p (mem_filter.mp hpL).1)

/-- Weierstrass product inequality: for numbers in [0,1], 1 - sum ≤ product of (1 - x). -/
theorem g4_one_sub_sum_le_prod (s : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hxa := hx a (mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := fun i hi => hx i (mem_insert_of_mem hi)
    have hS : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => (hs i hi).1
    rw [prod_insert ha, sum_insert ha]
    linarith [mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hxa.2), mul_nonneg hxa.1 hS]

/-- Distinct exponents, all at least 8: the sum of (1/2)^e is at most 1/128. -/
theorem g4_half_pow_sum_le (G : Finset ℕ) (hG : ∀ e ∈ G, 8 ≤ e) :
    ∑ e ∈ G, (1 / 2 : ℚ) ^ e ≤ 1 / 128 := by
  have hA : G ⊆ Ico 8 (G.sup id + 1) := fun e he =>
    mem_Ico.mpr ⟨hG e he, Nat.lt_succ_of_le (le_sup (f := id) he)⟩
  calc ∑ e ∈ G, (1 / 2 : ℚ) ^ e ≤ ∑ e ∈ Ico 8 (G.sup id + 1), (1 / 2 : ℚ) ^ e :=
        sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => by positivity)
    _ ≤ (1 / 2 : ℚ) ^ 8 / (1 - 1 / 2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 1 / 128 := by norm_num

/-- Distinct exponents, all at least 8: the product of 2^e / (2^e - 2) is at most 64/63. -/
theorem g4_mersenne_prod (G : Finset ℕ) (hG : ∀ e ∈ G, 8 ≤ e) :
    ∏ e ∈ G, ((2 : ℚ) ^ e / ((2 : ℚ) ^ e - 2)) ≤ 64 / 63 := by
  have h256 : ∀ e ∈ G, (256 : ℚ) ≤ 2 ^ e := fun e he => by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (hG e he)
    linarith
  have hx : ∀ e ∈ G, 0 ≤ 2 * (1 / 2 : ℚ) ^ e ∧ 2 * (1 / 2 : ℚ) ^ e ≤ 1 := fun e he => by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num) (hG e he)
    exact ⟨by positivity, by linarith⟩
  have hQ := g4_one_sub_sum_le_prod G (fun e => 2 * (1 / 2 : ℚ) ^ e) hx
  rw [← mul_sum] at hQ
  have hS := g4_half_pow_sum_le G hG
  have hPQ : (∏ e ∈ G, ((2 : ℚ) ^ e / ((2 : ℚ) ^ e - 2))) *
      ∏ e ∈ G, (1 - 2 * (1 / 2 : ℚ) ^ e) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun e he => ?_
    have h1 : (2 : ℚ) ^ e - 2 ≠ 0 := by linarith [h256 e he]
    rw [one_div_pow]
    field_simp
  have hP0 : 0 ≤ ∏ e ∈ G, ((2 : ℚ) ^ e / ((2 : ℚ) ^ e - 2)) :=
    prod_nonneg fun e he => div_nonneg (by positivity) (by linarith [h256 e he])
  have hQ' : (63 / 64 : ℚ) ≤ ∏ e ∈ G, (1 - 2 * (1 / 2 : ℚ) ^ e) := by linarith
  linarith [mul_le_mul_of_nonneg_left hQ' hP0]

/-- If `l > 127` and 2 is the only prime factor of `l + 1`, then `l + 1 = 2 ^ e` with `e ≥ 8`. -/
theorem g4_pow_two_leaf (l : ℕ) (h127 : 127 < l)
    (h : ∀ s : ℕ, s.Prime → s ∣ l + 1 → s = 2) : ∃ e : ℕ, 8 ≤ e ∧ l + 1 = 2 ^ e := by
  have e := Nat.eq_prime_pow_of_unique_prime_dvd (n := l + 1) (p := 2) (by omega)
    (fun hs hd => h _ hs hd)
  refine ⟨_, ?_, e⟩
  by_contra hlt
  generalize (l + 1).primeFactorsList.length = k at e hlt
  have h2 : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Mersenne leaves above 127: the product of `(l + 1) / (l - 1)` is at most 64/63. -/
theorem g4_mer_bound (M : Finset ℕ)
    (hM : ∀ l ∈ M, 127 < l ∧ ∀ s : ℕ, s.Prime → s ∣ l + 1 → s = 2) :
    ∏ l ∈ M, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ 64 / 63 := by
  have hpow : ∀ l ∈ M, ∃ e : ℕ, 8 ≤ e ∧ l + 1 = 2 ^ e := fun l hl =>
    g4_pow_two_leaf l (hM l hl).1 (hM l hl).2
  choose! e he8 hee using hpow
  have hinj : Set.InjOn e M := fun a ha b hb hab =>
    Nat.add_right_cancel ((hee a ha).trans ((congrArg (fun x => 2 ^ x) hab).trans (hee b hb).symm))
  have he : ∀ l ∈ M, ((l : ℚ) + 1) / ((l : ℚ) - 1) = (2 : ℚ) ^ e l / ((2 : ℚ) ^ e l - 2) :=
    fun l hl => by
      have h : (l : ℚ) + 1 = 2 ^ e l := by exact_mod_cast hee l hl
      have h2 : (l : ℚ) - 1 = 2 ^ e l - 2 := by linarith
      rw [h, h2]
  calc ∏ l ∈ M, ((l : ℚ) + 1) / ((l : ℚ) - 1)
      = ∏ l ∈ M, (2 : ℚ) ^ e l / ((2 : ℚ) ^ e l - 2) := prod_congr rfl he
    _ = ∏ x ∈ M.image e, (2 : ℚ) ^ x / ((2 : ℚ) ^ x - 2) :=
        (prod_image (f := fun x : ℕ => (2 : ℚ) ^ x / ((2 : ℚ) ^ x - 2)) hinj).symm
    _ ≤ 64 / 63 := g4_mersenne_prod _ fun x hx => by
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
        exact he8 l hl

/-- Leaves above 127: each factor `(l + 1) / (l - 1)` is at most 129/127. -/
theorem g4_car_bound (C : Finset ℕ) (hC : ∀ l ∈ C, 127 < l) :
    ∏ l ∈ C, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ (129 / 127) ^ C.card := by
  have h128 : ∀ l ∈ C, (128 : ℚ) ≤ l := fun l hl => by
    have h := hC l hl
    exact_mod_cast (show 128 ≤ l by omega)
  rw [← prod_const]
  refine prod_le_prod (fun l hl => ?_) (fun l hl => ?_)
  · exact div_nonneg (by linarith [h128 l hl]) (by linarith [h128 l hl])
  · rw [div_le_div_iff₀ (by linarith [h128 l hl]) (by norm_num)]
    linarith [h128 l hl]

/-- Leaves with a child in `S`: charge each leaf to one child. Distinct leaves get distinct
children, so the product of `(l + 1) / (l - 1)` is at most the product of `g` over `S`. -/
theorem g4_sup_bound (P S : Finset ℕ) (g : ℕ → ℚ) (hg1 : ∀ c, 1 ≤ g c)
    (hP : ∀ l ∈ P, 1 < l)
    (hex : ∀ l ∈ P, ∃ c, c ∈ S ∧ c ∣ l + 1 ∧ ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ g c)
    (uniq : ∀ c ∈ S, ∀ a ∈ P, ∀ b ∈ P, c ∣ a + 1 → c ∣ b + 1 → a = b) :
    ∏ l ∈ P, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ ∏ c ∈ S, g c := by
  choose! f hfS hfd hfg using hex
  have hinj : Set.InjOn f P := fun a ha b hb he =>
    uniq (f a) (hfS a ha) a ha b hb (hfd a ha) (he ▸ hfd b hb)
  have himg : P.image f ⊆ S := image_subset_iff.mpr hfS
  have h0 : ∀ l ∈ P, (0 : ℚ) ≤ ((l : ℚ) + 1) / ((l : ℚ) - 1) := fun l hl => by
    have h : (1 : ℚ) < l := by exact_mod_cast hP l hl
    exact div_nonneg (by linarith) (by linarith)
  calc ∏ l ∈ P, ((l : ℚ) + 1) / ((l : ℚ) - 1)
      ≤ ∏ l ∈ P, g (f l) := prod_le_prod h0 hfg
    _ = ∏ c ∈ P.image f, g c := (prod_image (f := fun c : ℕ => g c) hinj).symm
    _ ≤ ∏ c ∈ S, g c :=
        prod_le_prod_of_subset_of_one_le himg
          (fun c _ => zero_le_one.trans (hg1 c)) (fun c _ _ => hg1 c)

theorem leaf_product_bound (T : Finset ℕ) (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (uniq : ∀ r ∈ T, ∀ a ∈ T, ∀ b ∈ T, r ∣ a + 1 → r ∣ b + 1 → a = b)
    (g : ℕ → ℚ) (hg1 : ∀ c, 1 ≤ g c)
    (hg : ∀ c ∈ T, c ≤ 127 → ∀ l ∈ T, 127 < l → c ∣ l + 1 → ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ g c) :
    ∃ Car : Finset ℕ, Car ⊆ T ∧ (∀ l ∈ Car, 127 < l ∧ 3 ∣ l + 1) ∧
      (∏ r ∈ T, ((r : ℚ) + 1) / r) ≤
        (64 / 63) * (∏ c ∈ T.filter (fun c => c ≤ 127), (((c : ℚ) + 1) / c * g c)) * (129 / 127) ^ Car.card := by
  -- S: members up to 127, F: members above 127
  have hsplitT := prod_filter_mul_prod_filter_not T (fun c => c ≤ 127)
    (fun r : ℕ => ((r : ℚ) + 1) / r)
  set S := T.filter (fun c => c ≤ 127)
  set F := T.filter (fun c => ¬ c ≤ 127)
  have hS : ∀ c ∈ S, c ∈ T ∧ c ≤ 127 := fun c h => mem_filter.mp h
  have hF : ∀ l ∈ F, l ∈ T ∧ 127 < l := fun l h =>
    ⟨(mem_filter.mp h).1, not_le.mp (mem_filter.mp h).2⟩
  -- step 1: leaf bound on F
  have hW := g4_tail_bound F (fun p hp => hT p (hF p hp).1)
    (fun r hr p hp q hq => uniq r (hF r hr).1 p (hF p hp).1 q (hF q hq).1)
  set LF := F.filter (fun l => ∀ r ∈ F, ¬ r ∣ l + 1)
  have hLF : ∀ l ∈ LF, l ∈ F ∧ ∀ r ∈ F, ¬ r ∣ l + 1 := fun l h => mem_filter.mp h
  have hLT : ∀ l ∈ LF, l ∈ T ∧ 127 < l := fun l h => hF l (hLF l h).1
  -- step 2: split the leaves of F into Sup, Car, Mer
  have hsplit1 := prod_filter_mul_prod_filter_not LF (fun l => ∃ c ∈ S, c ∣ l + 1)
    (fun l : ℕ => ((l : ℚ) + 1) / ((l : ℚ) - 1))
  set Sup := LF.filter (fun l => ∃ c ∈ S, c ∣ l + 1)
  set Rest := LF.filter (fun l => ¬ ∃ c ∈ S, c ∣ l + 1)
  have hSup : ∀ l ∈ Sup, l ∈ LF ∧ ∃ c ∈ S, c ∣ l + 1 := fun l h => mem_filter.mp h
  have hRest : ∀ l ∈ Rest, l ∈ LF ∧ ¬ ∃ c ∈ S, c ∣ l + 1 := fun l h => mem_filter.mp h
  have hsplit2 := prod_filter_mul_prod_filter_not Rest (fun l => 3 ∣ l + 1)
    (fun l : ℕ => ((l : ℚ) + 1) / ((l : ℚ) - 1))
  set Car := Rest.filter (fun l => 3 ∣ l + 1)
  set Mer := Rest.filter (fun l => ¬ 3 ∣ l + 1)
  have hCar : ∀ l ∈ Car, l ∈ Rest ∧ 3 ∣ l + 1 := fun l h => mem_filter.mp h
  have hMer : ∀ l ∈ Mer, l ∈ Rest ∧ ¬ 3 ∣ l + 1 := fun l h => mem_filter.mp h
  -- step 3: Mer
  have hmer : ∏ l ∈ Mer, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ 64 / 63 := by
    refine g4_mer_bound Mer fun l hl => ?_
    have hlR := hRest l (hMer l hl).1
    have hlT := hLT l hlR.1
    refine ⟨hlT.2, fun s hs hd => ?_⟩
    by_contra hs2
    have hs3 : s ≠ 3 := fun h => (hMer l hl).2 (h ▸ hd)
    have hs4 : 3 < s := by
      have := hs.two_le
      omega
    have hsT : s ∈ T := hcl l hlT.1 s hs hs4 hd
    by_cases h127 : s ≤ 127
    · exact hlR.2 ⟨s, mem_filter.mpr ⟨hsT, h127⟩, hd⟩
    · exact (hLF l hlR.1).2 s (mem_filter.mpr ⟨hsT, h127⟩) hd
  -- step 4: Car
  have hcar : ∏ l ∈ Car, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ (129 / 127) ^ Car.card :=
    g4_car_bound Car fun l hl => (hLT l (hRest l (hCar l hl).1).1).2
  -- step 5: Sup
  have hsup : ∏ l ∈ Sup, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ ∏ c ∈ S, g c := by
    refine g4_sup_bound Sup S g hg1 (fun l hl => ?_) (fun l hl => ?_) (fun c hc a ha b hb => ?_)
    · have := (hLT l (hSup l hl).1).2
      omega
    · obtain ⟨c, hc, hd⟩ := (hSup l hl).2
      have hl' := hLT l (hSup l hl).1
      exact ⟨c, hc, hd, hg c (hS c hc).1 (hS c hc).2 l hl'.1 hl'.2 hd⟩
    · exact uniq c (hS c hc).1 a (hLT a (hSup a ha).1).1 b (hLT b (hSup b hb).1).1
  -- step 6: combine
  have hC0 : ∀ l ∈ LF, (0 : ℚ) ≤ ((l : ℚ) + 1) / ((l : ℚ) - 1) := fun l hl => by
    have h : (127 : ℚ) < l := by exact_mod_cast (hLT l hl).2
    exact div_nonneg (by linarith) (by linarith)
  have hmer0 : (0 : ℚ) ≤ ∏ l ∈ Mer, ((l : ℚ) + 1) / ((l : ℚ) - 1) :=
    prod_nonneg fun l hl => hC0 l (hRest l (hMer l hl).1).1
  have hrest0 : (0 : ℚ) ≤ ∏ l ∈ Rest, ((l : ℚ) + 1) / ((l : ℚ) - 1) :=
    prod_nonneg fun l hl => hC0 l (hRest l hl).1
  have hG0 : (0 : ℚ) ≤ ∏ c ∈ S, g c := prod_nonneg fun c _ => zero_le_one.trans (hg1 c)
  have hA0 : (0 : ℚ) ≤ ∏ c ∈ S, ((c : ℚ) + 1) / c := prod_nonneg fun c _ => by positivity
  have hrest : ∏ l ∈ Rest, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤
      (129 / 127) ^ Car.card * (64 / 63) := by
    rw [← hsplit2]
    exact mul_le_mul hcar hmer hmer0 (by positivity)
  have hleaf : ∏ l ∈ LF, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤
      (∏ c ∈ S, g c) * ((129 / 127) ^ Car.card * (64 / 63)) := by
    rw [← hsplit1]
    exact mul_le_mul hsup hrest hrest0 hG0
  refine ⟨Car, fun l hl => (hLT l (hRest l (hCar l hl).1).1).1,
    fun l hl => ⟨(hLT l (hRest l (hCar l hl).1).1).2, (hCar l hl).2⟩, ?_⟩
  rw [← hsplitT]
  calc (∏ c ∈ S, ((c : ℚ) + 1) / c) * ∏ r ∈ F, ((r : ℚ) + 1) / r
      ≤ (∏ c ∈ S, ((c : ℚ) + 1) / c) *
          ((∏ c ∈ S, g c) * ((129 / 127) ^ Car.card * (64 / 63))) :=
        mul_le_mul_of_nonneg_left (hW.trans hleaf) hA0
    _ = 64 / 63 * (∏ c ∈ S, (((c : ℚ) + 1) / c * g c)) * (129 / 127) ^ Car.card := by
        rw [prod_mul_distrib]
        ring

end OMA.K5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hp h400 _ k hk3 hk4 T hT E
  by_contra h5
  have hT' : ∀ r ∈ T, r.Prime ∧ 3 < r := fun r hr => ⟨(hT r hr).1, (hT r hr).2.1⟩
  -- step 1: T is closed under prime divisors above 3 of r + 1, and parents are unique
  have hcl := OMA.K5.closure hT' E
  have uniq := OMA.K5.uniq_parent hT' E
  -- step 2: the members up to 127 lie in the ten-element set
  have hSU := OMA.K5.small_members T hT hcl h5
  -- step 3: a member l > 127 with the child c has (l + 1) / (l - 1) ≤ gpen c
  have hg : ∀ c ∈ T, c ≤ 127 → ∀ l ∈ T, 127 < l → c ∣ l + 1 →
      ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ OMA.K5.gpen c := by
    intro c hc hc127 l hl hl127 hd
    -- x ↦ (x + 1) / (x - 1) is decreasing for x > 1
    have key : ∀ L : ℕ, 1 < L → L ≤ l →
        ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := by
      intro L hL hLl
      have h1 : (1 : ℚ) < L := by exact_mod_cast hL
      have h2 : (L : ℚ) ≤ l := by exact_mod_cast hLl
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have h128 : 128 ≤ l := hl127
    have hc10 := hSU c hc hc127
    simp only [mem_insert, mem_singleton] at hc10
    rcases hc10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (key 128 (by norm_num) h128).trans (by norm_num [OMA.K5.gpen])
    · exact (key 128 (by norm_num) h128).trans (by norm_num [OMA.K5.gpen])
    · exact (key 557 (by norm_num) (OMA.K5.parent_31 T hT hcl l hl hl127 hd)).trans
        (by norm_num [OMA.K5.gpen])
    · exact (key 257 (by norm_num) (OMA.K5.parent_43 T hT hcl l hl hl127 hd)).trans
        (by norm_num [OMA.K5.gpen])
    · exact (key 128 (by norm_num) h128).trans (by norm_num [OMA.K5.gpen])
    · exact (key 128 (by norm_num) h128).trans (by norm_num [OMA.K5.gpen])
    · exact (key 487 (by norm_num) (OMA.K5.parent_61 T hT hcl l hl hl127 hd)).trans
        (by norm_num [OMA.K5.gpen])
    · exact (key 128 (by norm_num) h128).trans (by norm_num [OMA.K5.gpen])
    · exact (key 128 (by norm_num) h128).trans (by norm_num [OMA.K5.gpen])
    · exact (key 761 (by norm_num) (OMA.K5.parent_127 T hT hcl l hl hl127 hd)).trans
        (by norm_num [OMA.K5.gpen])
  -- step 4: the leaf bound, with the set Car of leaves that carry a factor 3
  obtain ⟨Car, hCarT, hCar, hW⟩ :=
    OMA.K5.leaf_product_bound T hT' hcl uniq OMA.K5.gpen OMA.K5.gpen_one_le hg
  set S := T.filter (fun c => c ≤ 127)
  have hS : S ⊆ ({11, 23, 31, 43, 47, 53, 61, 71, 107, 127} : Finset ℕ) := fun c hc =>
    hSU c (mem_filter.mp hc).1 (mem_filter.mp hc).2
  -- step 5: the 3-adic budget over S ∪ Car
  have hdisj : Disjoint S Car := disjoint_left.mpr fun c hcS hcC => by
    have h1 := (mem_filter.mp hcS).2
    have h2 := (hCar c hcC).1
    omega
  have hbud := OMA.K5.three_budget hT' (hp.odd_of_ne_two (by omega)) E (S ∪ Car)
    (union_subset (filter_subset _ _) hCarT) (fun c => if c ≤ 127 then OMA.K5.bud c else 1)
    (fun c hc => by
      rcases mem_union.mp hc with h | h
      · simp only [if_pos (mem_filter.mp h).2]
        exact OMA.K5.bud_dvd c (hS h)
      · simp only [if_neg (not_le.mpr (hCar c h).1), pow_one]
        exact (hCar c h).2)
  have e1 : ∑ c ∈ S, (if c ≤ 127 then OMA.K5.bud c else 1) = ∑ c ∈ S, OMA.K5.bud c :=
    sum_congr rfl fun c hc => if_pos (mem_filter.mp hc).2
  have e2 : ∑ c ∈ Car, (if c ≤ 127 then OMA.K5.bud c else 1) = Car.card := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun c hc => if_neg (not_le.mpr (hCar c hc).1)
  rw [sum_union hdisj, e1, e2] at hbud
  -- step 6: the weight identity contradicts the numeric inequality
  have hweq := OMA.K5.weight_eq hT' (by omega : 3 * k ≤ p) E
  have hfin := OMA.K5.final_num k p Car.card S hS hk3 hk4 h400 hbud
  have hpos : (0 : ℚ) ≤ ((2 : ℚ) ^ p + 1) * 8 ^ k := by positivity
  have hmul := mul_le_mul_of_nonneg_right hW hpos
  linarith
