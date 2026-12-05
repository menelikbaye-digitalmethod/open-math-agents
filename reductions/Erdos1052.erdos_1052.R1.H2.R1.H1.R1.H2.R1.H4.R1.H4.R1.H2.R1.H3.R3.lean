import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3
-- Credit: @Tomabana

/-!
# Tightened reduction for `z = 257`, `32 ∣ e`, `a ≡ 8 (mod 16)`

Proves that for `a = v₂(n) ≥ 24` with `a ≡ 8 (mod 16)` and `z = 257` the unique repeated odd
prime (with `32 ∣ e`):
1. `3, 5, 7` all divide `n`, and `5` is the unique simple prime `p` with `3 ∣ p + 1`.
2. At least one of `13, 19, 31` divides `n`.
3. In the `13 ∣ n` branch, both `79 ∣ n` and `631 ∣ n` are forced (raising the known simple-prime
   abundancy product to `≥ 1.9973`).
4. In the `¬ 13 ∣ n ∧ ¬ 19 ∣ n ∧ 31 ∣ n` branch, at least one of `61, 79, 127` divides `n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one
  master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (kk_le lower_kill
  far_step nx7 nx13 nx31 nx61 nx103 nx127 zleaves_one)

/-- Branch 1: `13 ∣ n`, where `79 ∣ n` and `631 ∣ n` are forced. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → 79 ∣ n → 631 ∣ n →
    padicValNat 2 n ≤ A

/-- Branch 2: `19 ∣ n` and `¬ 13 ∣ n`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n →
    padicValNat 2 n ≤ A

/-- Branch 3: `31 ∣ n`, `¬ 13 ∣ n`, `¬ 19 ∣ n`, where one of `61, 79, 127` divides `n`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → ¬ 19 ∣ n → 31 ∣ n →
    (61 ∣ n ∨ 79 ∣ n ∨ 127 ∣ n) →
    padicValNat 2 n ≤ A

-- Section 1. Common tail bound and master weight wrapper for z = 257.

section

private theorem zleaves_257 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257) :
    ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3) *
        ((((4111 : ℕ) : ℚ) + 1) / (((4111 : ℕ) : ℚ) - 1) *
          (((2 ^ 5 * 257 : ℕ) : ℚ) / (((2 ^ 5 * 257 : ℕ) : ℚ) - 2))) := by
  refine zleaves_one (z := 257) (s := 5) (q0 := 4111) (by norm_num) (by norm_num) (by norm_num)
    ?_ hLp hleaf
  intro k hk1 hk5 hp
  interval_cases k <;> first | rfl | (norm_num at hp)

private theorem close_257 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hM : (1 + 1 / (2 : ℚ) ^ 24) * ((1 + (257 : ℚ) ^ 2) / (257 : ℚ) ^ 2) *
      ((β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
        ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3) *
          ((((4111 : ℕ) : ℚ) + 1) / (((4111 : ℕ) : ℚ) - 1) *
            (((2 ^ 5 * 257 : ℕ) : ℚ) / (((2 ^ 5 * 257 : ℕ) : ℚ) - 2))))) < 2) :
    False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hMb : ∏ x ∈ L.filter (fun x => ¬ 257 ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro x hx
      exact (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨hpos x hxL, hBq x hxL⟩
    · exact h1
  have hZ1 : ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x ≤
      ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp hx).1)
  have hZ2 := zleaves_257 (fun x hx => hP x (hLP hx)) hleaf
  have hZ := hZ1.trans hZ2
  have hZ0 : (0 : ℚ) ≤ ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x :=
    Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    have := h1.1; have := h1.2.1; have := h1.2.2.1; have := h1.2.2.2; positivity
  have hLprod : ∏ x ∈ L, β x ≤
      (β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
        ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3) *
          ((((4111 : ℕ) : ℚ) + 1) / (((4111 : ℕ) : ℚ) - 1) *
            (((2 ^ 5 * 257 : ℕ) : ℚ) / (((2 ^ 5 * 257 : ℕ) : ℚ) - 2)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hMb hZ hZ0 hM0
  have hpow : (1 + 1 / (2 : ℚ) ^ m) ≤ 1 + 1 / (2 : ℚ) ^ 24 := by
    have hle : (2 : ℚ) ^ 24 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hdiv : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 24 := one_div_le_one_div_of_le (by positivity) hle
    linarith
  have hkk : (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) ≤
      (1 + (257 : ℚ) ^ 2) / (257 : ℚ) ^ 2 := by
    have hpow2 : (257 : ℚ) ^ 2 ≤ (257 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he
    have hpos2 : (0 : ℚ) < (257 : ℚ) ^ 2 := by positivity
    have hpose : (0 : ℚ) < (257 : ℚ) ^ e := by positivity
    push_cast
    rw [div_le_div_iff₀ hpose hpos2]
    nlinarith
  have hfront : (1 + 1 / (2 : ℚ) ^ m) * (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 24) * ((1 + (257 : ℚ) ^ 2) / (257 : ℚ) ^ 2) :=
    mul_le_mul hpow hkk (by positivity) (by positivity)
  have hL0 : (0 : ℚ) ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have htot := hmain.trans (mul_le_mul hfront hLprod hL0 (by positivity))
  linarith

-- Section 2. Arithmetic helpers and kept-parent lower bounds.

private theorem not_three_dvd_two_pow_add_one {m : ℕ} (hm : m % 2 = 0) : ¬ 3 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  intro h
  have hmod : (2 ^ (2 * k) + 1) % 3 = 2 := by
    rw [pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  omega

private theorem not_three_dvd_one_add_257_pow {e : ℕ} (he : e % 2 = 0) : ¬ 3 ∣ 1 + 257 ^ e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
  intro h
  have hmod : (1 + 257 ^ (2 * k)) % 3 = 2 := by
    rw [pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  omega

private theorem exists_three_supplier {m e : ℕ} {P : Finset ℕ}
    (hm : m % 2 = 0) (he : e % 2 = 0)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3P : 3 ∈ P) : ∃ q ∈ P, 3 ∣ q + 1 := by
  have h3rhs : 3 ∣ 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p :=
    (Finset.dvd_prod_of_mem _ h3P).mul_left _
  rw [← E] at h3rhs
  have h3p : Nat.Prime 3 := by norm_num
  rcases h3p.dvd_mul.mp h3rhs with h12 | hprod
  · rcases h3p.dvd_mul.mp h12 with h1 | h2
    · exact absurd h1 (not_three_dvd_two_pow_add_one hm)
    · exact absurd h2 (not_three_dvd_one_add_257_pow he)
  · exact (Prime.dvd_finset_prod_iff h3p.prime _).mp hprod

private theorem mod_three_one_of_unique {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hno3 : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  have h1 : p % 3 ≠ 0 := fun h0 => hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
    (Nat.dvd_of_mod_eq_zero h0)).symm
  have h2 : p % 3 ≠ 2 := fun h2 => hno3 (Nat.dvd_of_mod_eq_zero (by omega))
  omega

private theorem nx47 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 47 ∣ p + 1) : 751 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hke : k % 2 = 0 := by
    have hodd := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨u, hu⟩
    omega
  have hk3 : k % 3 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = 6 * j + 4 := ⟨k / 6, by omega⟩
  have hjlt : j < 2 := by omega
  obtain rfl : p = 47 * (6 * j + 4) - 1 := by omega
  interval_cases j <;> norm_num at hp

private theorem nx23 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 23 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 23 ≤ c') :
    367 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hke : k % 2 = 0 := by
    have hodd := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨u, hu⟩
    omega
  have hk3 : k % 3 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = 6 * j + 4 := ⟨k / 6, by omega⟩
  have hjlt : j < 2 := by omega
  obtain rfl : p = 23 * (6 * j + 4) - 1 := by omega
  interval_cases j
  · norm_num at hp
  · have := hl 5 (by norm_num) (by norm_num) (by decide) (by decide); omega

private theorem nx11 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 11 ∣ p + 1)
    (hsq : ¬ 11 * 11 ∣ p + 1)
    (hno17 : ¬ 17 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 11 ≤ c') :
    p = 43 ∨ 571 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hke : k % 2 = 0 := by
    have hodd := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨u, hu⟩
    omega
  have hk3 : k % 3 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = 6 * j + 4 := ⟨k / 6, by omega⟩
  have hjlt : j < 9 := by omega
  obtain rfl : p = 11 * (6 * j + 4) - 1 := by omega
  interval_cases j <;>
    first
    | omega
    | (norm_num at hp; done)
    | (exact hsq (by decide))
    | (exact hno17 (by decide))
    | (have := hl 5 (by norm_num) (by norm_num) (by decide) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by decide) (by decide); omega)

private theorem nx43 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 43 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 43 ≤ c') :
    1000 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hke : k % 2 = 0 := by
    have hodd := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨u, hu⟩
    omega
  have hk3 : k % 3 = 2 := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = 6 * j + 2 := ⟨k / 6, by omega⟩
  have hjlt : j < 4 := by omega
  obtain rfl : p = 43 * (6 * j + 2) - 1 := by omega
  interval_cases j <;>
    first
    | (norm_num at hp; done)
    | (have := hl 5 (by norm_num) (by norm_num) (by decide) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by decide) (by decide); omega)

private theorem nx5_79 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 5 ∣ p + 1) :
    p = 19 ∨ 79 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hke : k % 2 = 0 := by
    have hodd := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨u, hu⟩
    omega
  have hk3 : k % 3 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = 6 * j + 4 := ⟨k / 6, by omega⟩
  have hjlt : j < 2 := by omega
  obtain rfl : p = 5 * (6 * j + 4) - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

private theorem nx5_139 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 5 ∣ p + 1)
    (hno11 : ¬ 11 ∣ p + 1) : p = 19 ∨ p = 79 ∨ 139 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hke : k % 2 = 0 := by
    have hodd := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨u, hu⟩
    omega
  have hk3 : k % 3 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = 6 * j + 4 := ⟨k / 6, by omega⟩
  have hjlt : j < 4 := by omega
  obtain rfl : p = 5 * (6 * j + 4) - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp) | (exact hno11 (by decide))

private theorem nx5_1039 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 5 ∣ p + 1)
    (hsq : ¬ 5 * 5 ∣ p + 1)
    (hno : ∀ r ∈ ({7, 11, 19, 23, 31, 37, 41, 43, 71, 83, 101} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 19 ∨ p = 79 ∨ 1039 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hke : k % 2 = 0 := by
    have hodd := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨u, hu⟩
    omega
  have hk3 : k % 3 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = 6 * j + 4 := ⟨k / 6, by omega⟩
  have hjlt : j < 34 := by omega
  obtain rfl : p = 5 * (6 * j + 4) - 1 := by omega
  have hne : ∀ r ∈ ({7, 11, 19, 23, 31, 37, 41, 43, 71, 83, 101} : Finset ℕ),
      ¬ r ∣ 5 * (6 * j + 4) := fun r hr hdv => hno r hr (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ 5 * (6 * j + 4))] using hdv)
  have hsq' : ¬ 25 ∣ 5 * (6 * j + 4) := fun hdv => hsq (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ 5 * (6 * j + 4))] using hdv)
  interval_cases j <;>
    first
    | omega
    | (norm_num at hp; done)
    | (exact hsq' (by decide))
    | (exact hne 7 (by decide) (by decide))
    | (exact hne 11 (by decide) (by decide))
    | (exact hne 19 (by decide) (by decide))
    | (exact hne 23 (by decide) (by decide))
    | (exact hne 31 (by decide) (by decide))
    | (exact hne 37 (by decide) (by decide))
    | (exact hne 41 (by decide) (by decide))
    | (exact hne 43 (by decide) (by decide))
    | (exact hne 71 (by decide) (by decide))
    | (exact hne 83 (by decide) (by decide))
    | (exact hne 101 (by decide) (by decide))

private theorem nx5_1279 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 5 ∣ p + 1)
    (hsq : ¬ 5 * 5 ∣ p + 1)
    (hno : ∀ r ∈ ({7, 11, 13, 19, 23, 31, 37, 41, 43, 71, 83, 101, 107, 113} : Finset ℕ),
      ¬ r ∣ p + 1) :
    p = 19 ∨ p = 79 ∨ 1279 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hke : k % 2 = 0 := by
    have hodd := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨u, hu⟩
    omega
  have hk3 : k % 3 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = 6 * j + 4 := ⟨k / 6, by omega⟩
  have hjlt : j < 42 := by omega
  obtain rfl : p = 5 * (6 * j + 4) - 1 := by omega
  have hne : ∀ r ∈ ({7, 11, 13, 19, 23, 31, 37, 41, 43, 71, 83, 101, 107, 113} : Finset ℕ),
      ¬ r ∣ 5 * (6 * j + 4) := fun r hr hdv => hno r hr (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ 5 * (6 * j + 4))] using hdv)
  have hsq' : ¬ 25 ∣ 5 * (6 * j + 4) := fun hdv => hsq (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ 5 * (6 * j + 4))] using hdv)
  interval_cases j <;>
    first
    | omega
    | (norm_num at hp; done)
    | (exact hsq' (by decide))
    | (exact hne 7 (by decide) (by decide))
    | (exact hne 11 (by decide) (by decide))
    | (exact hne 13 (by decide) (by decide))
    | (exact hne 19 (by decide) (by decide))
    | (exact hne 23 (by decide) (by decide))
    | (exact hne 31 (by decide) (by decide))
    | (exact hne 37 (by decide) (by decide))
    | (exact hne 41 (by decide) (by decide))
    | (exact hne 43 (by decide) (by decide))
    | (exact hne 71 (by decide) (by decide))
    | (exact hne 83 (by decide) (by decide))
    | (exact hne 101 (by decide) (by decide))
    | (exact hne 107 (by decide) (by decide))
    | (exact hne 113 (by decide) (by decide))

private theorem nx13_1663 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 13 ∣ p + 1)
    (hsq : ¬ 13 * 13 ∣ p + 1)
    (hno17 : ¬ 17 ∣ p + 1) (hno43 : ¬ 43 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 13 ≤ c') :
    p = 103 ∨ 1663 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hke : k % 2 = 0 := by
    have hodd := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨u, hu⟩
    omega
  have hk3 : k % 3 = 2 := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = 6 * j + 2 := ⟨k / 6, by omega⟩
  have hjlt : j < 21 := by omega
  obtain rfl : p = 13 * (6 * j + 2) - 1 := by omega
  interval_cases j <;>
    first
    | omega
    | (norm_num at hp; done)
    | (exact hsq (by decide))
    | (exact hno17 (by decide))
    | (exact hno43 (by decide))
    | (have := hl 5 (by norm_num) (by norm_num) (by decide) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by decide) (by decide); omega)
    | (have := hl 11 (by norm_num) (by norm_num) (by decide) (by decide); omega)

set_option maxHeartbeats 2000000 in
private theorem nx79_10111 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 79 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 79 ≤ c') :
    p = 157 ∨ p = 631 ∨ 10111 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hke : k % 2 = 0 := by
    have hodd := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨u, hu⟩
    omega
  have hk3 : k % 3 = 2 := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = 6 * j + 2 := ⟨k / 6, by omega⟩
  have hjlt : j < 21 := by omega
  obtain rfl : p = 79 * (6 * j + 2) - 1 := by omega
  interval_cases j <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 5 (by norm_num) (by norm_num) (by decide) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by decide) (by decide); omega)
    | (have := hl 13 (by norm_num) (by norm_num) (by decide) (by decide); omega)
    | (have := hl 19 (by norm_num) (by norm_num) (by decide) (by decide); omega)
    | (have := hl 43 (by norm_num) (by norm_num) (by decide) (by decide); omega)

-- Section 3. Structural forcing lemmas for z = 257, 24 <= m, 2 <= e, m and e even.

private theorem three_mem {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p) :
    3 ∈ P := by
  by_contra h3
  let β : ℕ → ℚ := fun x => if x = 3 then 1 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ hp)
    simp only [β, hp3, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p _ c hc _ _ hne
    have hc3 : c ≠ 3 := fun h => h3 (h ▸ hc)
    simp only [β, hc3, ↓reduceIte] at hne
    exact absurd rfl hne
  exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

private theorem five_mem {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 24 ≤ m) (he : 2 ≤ e) (hm2 : m % 2 = 0) (he2 : e % 2 = 0)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p) :
    5 ∈ P := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have h3P := three_mem hP hm he E
  obtain ⟨q, hqP, h3q⟩ := exists_three_supplier hm2 he2 E h3P
  have hqpr := (hP q hqP).1
  have hq2 := (hP q hqP).2
  have hq3 : q ≠ 3 := fun h => by subst h; norm_num at h3q
  have huniq : ∀ p ∈ P, 3 ∣ p + 1 → p = q := fun p hp h3p =>
    F3 3 (by norm_num) (by norm_num) (by decide) p hp q hqP h3p h3q
  have hno2mod3 : ∀ p ∈ P, p ≠ 3 → p ≠ q → p % 3 = 1 := fun p hp hp3 hpq =>
    mod_three_one_of_unique (hP p hp).1 hp3 (fun h3p => hpq (huniq p hp h3p))
  have hqmod : q % 3 = 2 := by
    have : (q + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3q
    omega
  -- Rule out q >= 71.
  by_cases hq71 : 71 ≤ q
  · let β : ℕ → ℚ := fun x => if x = 3 then 48 / 35 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases hp3 : p = 3
      · subst hp3; simp [β]; norm_num
      · simp only [β, hp3, ↓reduceIte]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      intro p hp c hc hd _ hne
      have hc3 : c = 3 := by
        by_contra h
        simp only [β, h, ↓reduceIte] at hne
        exact hne rfl
      subst hc3
      have hpq : p = q := huniq p hp hd
      subst hpq
      simp only [β, hq3, ↓reduceIte]
      exact far_step (c := 3) (N := 71) (by norm_num) hq71 le_rfl (by norm_num)
    exact absurd (close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)) id
  -- Now q < 71, q prime, q % 3 = 2, and ¬ 9 ∣ q + 1 (by F6).
  have hq9 : ¬ 3 * 3 ∣ q + 1 := F6 3 (by norm_num) (by norm_num) (by decide) q hqP
  have hqcases : q = 5 ∨ q = 11 ∨ q = 23 ∨ q = 29 ∨ q = 41 ∨ q = 47 ∨ q = 59 := by
    interval_cases q <;>
      first
      | omega
      | (norm_num at hqpr; done)
      | (exact absurd (by decide : 3 * 3 ∣ _ + 1) hq9)
  rcases hqcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hqP
  · -- q = 11
    exfalso
    have h11_no17 : ∀ p ∈ P, ¬ 17 ∣ p + 1 := fun p hp hd => by
      have h17P := F1 17 (by norm_num) (by norm_num) (by decide) p hp hd
      have := huniq 17 h17P (by decide)
      omega
    by_cases h13P : 13 ∈ P
    · by_cases h43P : 43 ∈ P
      · by_cases h103P : 103 ∈ P
        · by_cases h61P : 61 ∈ P
          · -- q=11, 13, 43, 103, 61 in P
            let β : ℕ → ℚ := fun x =>
              if x = 3 then 4 / 3 * (12 / 11 * (44 / 43 * (1001 / 999)))
              else if x = 11 then 12 / 11 * (44 / 43 * (1001 / 999))
              else if x = 43 then 44 / 43 * (1001 / 999)
              else if x = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822)))
              else if x = 13 then 14 / 13 * (104 / 103 * (824 / 822))
              else if x = 103 then 104 / 103 * (824 / 822)
              else if x = 31 then 32 / 31 * (62 / 61 * (488 / 486))
              else if x = 61 then 62 / 61 * (488 / 486)
              else ((x : ℚ) + 1) / ((x : ℚ) - 1)
            have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
              intro p hp
              by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
              by_cases e2 : p = 11; · subst e2; simp [β]; norm_num
              by_cases e3 : p = 43; · subst e3; simp [β]; norm_num
              by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
              by_cases e5 : p = 13; · subst e5; simp [β]; norm_num
              by_cases e6 : p = 103; · subst e6; simp [β]; norm_num
              by_cases e7 : p = 31; · subst e7; simp [β]; norm_num
              by_cases e8 : p = 61; · subst e8; simp [β]; norm_num
              simp only [β, e1, e2, e3, e4, e5, e6, e7, e8, ↓reduceIte]
              exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
            have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
                (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
                β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
              intro p hp c hc hd hl hne
              have hc' : c = 3 ∨ c = 11 ∨ c = 43 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 31 ∨ c = 61 := by
                by_contra hcon; push Not at hcon
                simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1,
                  hcon.2.2.2.2.2.1, hcon.2.2.2.2.2.2.1, hcon.2.2.2.2.2.2.2, ↓reduceIte] at hne
                exact hne rfl
              rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [huniq p hp hd]; simp [β]; norm_num
              · have := F3 11 (by norm_num) (by norm_num) (by decide) p hp 43 h43P hd (by decide)
                subst this; simp [β]; norm_num
              · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
                have hp11 : p ≠ 11 := fun h => by subst h; norm_num at hd
                have hfar := nx43 (hP p hp).1 (hno2mod3 p hp hp3 hp11) hd hl
                exact far_step (c := 43) (N := 1000) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
              · have := F3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13P hd (by decide)
                subst this; simp [β]; norm_num
              · have := F3 13 (by norm_num) (by norm_num) (by decide) p hp 103 h103P hd (by decide)
                subst this; simp [β]; norm_num
              · have hfar := nx103 (z := 257) (by norm_num) (hP p hp).1 hd hl
                exact far_step (c := 103) (N := 823) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
              · have := F3 31 (by norm_num) (by norm_num) (by decide) p hp 61 h61P hd (by decide)
                subst this; simp [β]; norm_num
              · have hfar := nx61 (hP p hp).1 hd
                exact far_step (c := 61) (N := 487) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
            exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)
          · -- q=11, 13, 43, 103 in P, 61 not in P
            let β : ℕ → ℚ := fun x =>
              if x = 3 then 4 / 3 * (12 / 11 * (44 / 43 * (1001 / 999)))
              else if x = 11 then 12 / 11 * (44 / 43 * (1001 / 999))
              else if x = 43 then 44 / 43 * (1001 / 999)
              else if x = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822)))
              else if x = 13 then 14 / 13 * (104 / 103 * (824 / 822))
              else if x = 103 then 104 / 103 * (824 / 822)
              else if x = 31 then 32 / 31 * (992 / 990)
              else ((x : ℚ) + 1) / ((x : ℚ) - 1)
            have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
              intro p hp
              by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
              by_cases e2 : p = 11; · subst e2; simp [β]; norm_num
              by_cases e3 : p = 43; · subst e3; simp [β]; norm_num
              by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
              by_cases e5 : p = 13; · subst e5; simp [β]; norm_num
              by_cases e6 : p = 103; · subst e6; simp [β]; norm_num
              by_cases e7 : p = 31; · subst e7; simp [β]; norm_num
              simp only [β, e1, e2, e3, e4, e5, e6, e7, ↓reduceIte]
              exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
            have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
                (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
                β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
              intro p hp c hc hd hl hne
              have hc' : c = 3 ∨ c = 11 ∨ c = 43 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 31 := by
                by_contra hcon; push Not at hcon
                simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1,
                  hcon.2.2.2.2.2.1, hcon.2.2.2.2.2.2, ↓reduceIte] at hne
                exact hne rfl
              rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [huniq p hp hd]; simp [β]; norm_num
              · have := F3 11 (by norm_num) (by norm_num) (by decide) p hp 43 h43P hd (by decide)
                subst this; simp [β]; norm_num
              · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
                have hp11 : p ≠ 11 := fun h => by subst h; norm_num at hd
                have hfar := nx43 (hP p hp).1 (hno2mod3 p hp hp3 hp11) hd hl
                exact far_step (c := 43) (N := 1000) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
              · have := F3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13P hd (by decide)
                subst this; simp [β]; norm_num
              · have := F3 13 (by norm_num) (by norm_num) (by decide) p hp 103 h103P hd (by decide)
                subst this; simp [β]; norm_num
              · have hfar := nx103 (z := 257) (by norm_num) (hP p hp).1 hd hl
                exact far_step (c := 103) (N := 823) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
              · rcases nx31 (z := 257) (by norm_num) (hP p hp).1 hd hl with rfl | hfar
                · exact absurd hp h61P
                · exact far_step (c := 31) (N := 991) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
            exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)
        · -- q=11, 13, 43 in P, 103 not in P
          let β : ℕ → ℚ := fun x =>
            if x = 3 then 4 / 3 * (12 / 11 * (44 / 43 * (1001 / 999)))
            else if x = 11 then 12 / 11 * (44 / 43 * (1001 / 999))
            else if x = 43 then 44 / 43 * (1001 / 999)
            else if x = 7 then 8 / 7 * (14 / 13 * (884 / 882))
            else if x = 13 then 14 / 13 * (884 / 882)
            else ((x : ℚ) + 1) / ((x : ℚ) - 1)
          have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
            intro p hp
            by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
            by_cases e2 : p = 11; · subst e2; simp [β]; norm_num
            by_cases e3 : p = 43; · subst e3; simp [β]; norm_num
            by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
            by_cases e5 : p = 13; · subst e5; simp [β]; norm_num
            simp only [β, e1, e2, e3, e4, e5, ↓reduceIte]
            exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
          have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
              (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
              β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
            intro p hp c hc hd hl hne
            have hc' : c = 3 ∨ c = 11 ∨ c = 43 ∨ c = 7 ∨ c = 13 := by
              by_contra hcon; push Not at hcon
              simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2, ↓reduceIte] at hne
              exact hne rfl
            rcases hc' with rfl | rfl | rfl | rfl | rfl
            · rw [huniq p hp hd]; simp [β]; norm_num
            · have := F3 11 (by norm_num) (by norm_num) (by decide) p hp 43 h43P hd (by decide)
              subst this; simp [β]; norm_num
            · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
              have hp11 : p ≠ 11 := fun h => by subst h; norm_num at hd
              have hfar := nx43 (hP p hp).1 (hno2mod3 p hp hp3 hp11) hd hl
              exact far_step (c := 43) (N := 1000) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
            · have := F3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13P hd (by decide)
              subst this; simp [β]; norm_num
            · rcases nx13 (z := 257) (by norm_num) (hP p hp).1 hd
                (F6 13 (by norm_num) (by norm_num) (by decide) p hp) hl with rfl | hfar
              · exact absurd hp h103P
              · exact far_step (c := 13) (N := 883) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
          exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)
      · -- q=11, 13 in P, 43 not in P
        let β : ℕ → ℚ := fun x =>
          if x = 3 then 4 / 3 * (12 / 11 * (572 / 570))
          else if x = 11 then 12 / 11 * (572 / 570)
          else if x = 7 then 8 / 7 * (14 / 13 * (104 / 102))
          else if x = 13 then 14 / 13 * (104 / 102)
          else ((x : ℚ) + 1) / ((x : ℚ) - 1)
        have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
          by_cases e2 : p = 11; · subst e2; simp [β]; norm_num
          by_cases e3 : p = 7; · subst e3; simp [β]; norm_num
          by_cases e4 : p = 13; · subst e4; simp [β]; norm_num
          simp only [β, e1, e2, e3, e4, ↓reduceIte]
          exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
        have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
            (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
            β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
          intro p hp c hc hd hl hne
          have hc' : c = 3 ∨ c = 11 ∨ c = 7 ∨ c = 13 := by
            by_contra hcon; push Not at hcon
            simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2, ↓reduceIte] at hne
            exact hne rfl
          rcases hc' with rfl | rfl | rfl | rfl
          · rw [huniq p hp hd]; simp [β]; norm_num
          · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
            have hp11 : p ≠ 11 := fun h => by subst h; norm_num at hd
            rcases nx11 (hP p hp).1 (hno2mod3 p hp hp3 hp11) hd
              (F6 11 (by norm_num) (by norm_num) (by decide) p hp) (h11_no17 p hp) hl with rfl | hfar
            · exact absurd hp h43P
            · exact far_step (c := 11) (N := 571) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
          · have := F3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13P hd (by decide)
            subst this; simp [β]; norm_num
          · have h103 : 103 ≤ p := by
              rcases nx13 (z := 257) (by norm_num) (hP p hp).1 hd
                (F6 13 (by norm_num) (by norm_num) (by decide) p hp) hl with rfl | hfar
              · exact le_rfl
              · omega
            exact far_step (c := 13) (N := 103) (by norm_num) h103 (hBd p hp).2 (by simp [β]; norm_num)
        exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)
    · -- q=11, 13 not in P
      let β : ℕ → ℚ := fun x =>
        if x = 3 then 32 / 21
        else if x = 11 then 8 / 7
        else if x = 7 then 8 / 7 * (182 / 180)
        else ((x : ℚ) + 1) / ((x : ℚ) - 1)
      have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
        by_cases e2 : p = 11; · subst e2; simp [β]; norm_num
        by_cases e3 : p = 7; · subst e3; simp [β]; norm_num
        simp only [β, e1, e2, e3, ↓reduceIte]
        exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
      have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
          (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
          β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
        intro p hp c hc hd hl hne
        have hc' : c = 3 ∨ c = 11 ∨ c = 7 := by
          by_contra hcon; push Not at hcon
          simp only [β, hcon.1, hcon.2.1, hcon.2.2, ↓reduceIte] at hne
          exact hne rfl
        rcases hc' with rfl | rfl | rfl
        · rw [huniq p hp hd]; simp [β]; norm_num
        · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
          have hp11 : p ≠ 11 := fun h => by subst h; norm_num at hd
          have h43 : 43 ≤ p := by
            rcases nx11 (hP p hp).1 (hno2mod3 p hp hp3 hp11) hd
              (F6 11 (by norm_num) (by norm_num) (by decide) p hp) (h11_no17 p hp) hl with rfl | hfar
            · exact le_rfl
            · omega
          exact far_step (c := 11) (N := 43) (by norm_num) h43 (hBd p hp).2 (by simp [β]; norm_num)
        · rcases nx7 (z := 257) (by norm_num) (hP p hp).1 hd
            (F6 7 (by norm_num) (by norm_num) (by decide) p hp) hl with rfl | hfar
          · exact absurd hp h13P
          · exact far_step (c := 7) (N := 181) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
      exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)
  · -- q = 23
    exfalso
    by_cases h13P : 13 ∈ P
    · let β : ℕ → ℚ := fun x =>
        if x = 3 then 4 / 3 * (24 / 23 * (368 / 366))
        else if x = 23 then 24 / 23 * (368 / 366)
        else if x = 7 then 8 / 7 * (14 / 13 * (104 / 102))
        else if x = 13 then 14 / 13 * (104 / 102)
        else ((x : ℚ) + 1) / ((x : ℚ) - 1)
      have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
        by_cases e2 : p = 23; · subst e2; simp [β]; norm_num
        by_cases e3 : p = 7; · subst e3; simp [β]; norm_num
        by_cases e4 : p = 13; · subst e4; simp [β]; norm_num
        simp only [β, e1, e2, e3, e4, ↓reduceIte]
        exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
      have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
          (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
          β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
        intro p hp c hc hd hl hne
        have hc' : c = 3 ∨ c = 23 ∨ c = 7 ∨ c = 13 := by
          by_contra hcon; push Not at hcon
          simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2, ↓reduceIte] at hne
          exact hne rfl
        rcases hc' with rfl | rfl | rfl | rfl
        · rw [huniq p hp hd]; simp [β]; norm_num
        · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
          have hp23 : p ≠ 23 := fun h => by subst h; norm_num at hd
          have hfar := nx23 (hP p hp).1 (hno2mod3 p hp hp3 hp23) hd hl
          exact far_step (c := 23) (N := 367) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
        · have := F3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13P hd (by decide)
          subst this; simp [β]; norm_num
        · have h103 : 103 ≤ p := by
            rcases nx13 (z := 257) (by norm_num) (hP p hp).1 hd
              (F6 13 (by norm_num) (by norm_num) (by decide) p hp) hl with rfl | hfar
            · exact le_rfl
            · omega
          exact far_step (c := 13) (N := 103) (by norm_num) h103 (hBd p hp).2 (by simp [β]; norm_num)
      exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)
    · let β : ℕ → ℚ := fun x =>
        if x = 3 then 4 / 3 * (24 / 23 * (368 / 366))
        else if x = 23 then 24 / 23 * (368 / 366)
        else if x = 7 then 8 / 7 * (182 / 180)
        else ((x : ℚ) + 1) / ((x : ℚ) - 1)
      have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
        by_cases e2 : p = 23; · subst e2; simp [β]; norm_num
        by_cases e3 : p = 7; · subst e3; simp [β]; norm_num
        simp only [β, e1, e2, e3, ↓reduceIte]
        exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
      have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
          (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
          β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
        intro p hp c hc hd hl hne
        have hc' : c = 3 ∨ c = 23 ∨ c = 7 := by
          by_contra hcon; push Not at hcon
          simp only [β, hcon.1, hcon.2.1, hcon.2.2, ↓reduceIte] at hne
          exact hne rfl
        rcases hc' with rfl | rfl | rfl
        · rw [huniq p hp hd]; simp [β]; norm_num
        · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
          have hp23 : p ≠ 23 := fun h => by subst h; norm_num at hd
          have hfar := nx23 (hP p hp).1 (hno2mod3 p hp hp3 hp23) hd hl
          exact far_step (c := 23) (N := 367) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
        · rcases nx7 (z := 257) (by norm_num) (hP p hp).1 hd
            (F6 7 (by norm_num) (by norm_num) (by decide) p hp) hl with rfl | hfar
          · exact absurd hp h13P
          · exact far_step (c := 7) (N := 181) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
      exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)
  · -- q = 29: 5 | 29 + 1 forces 5 in P
    exact F1 5 (by norm_num) (by norm_num) (by decide) 29 hqP (by decide)
  · -- q = 41: 7 | 41 + 1 forces 41 to be the unique supplier of 7, and 3 < 7 so 41 is kept for 3, not 7
    exfalso
    let β : ℕ → ℚ := fun x =>
      if x = 3 then 7 / 5
      else if x = 7 then 8 / 7
      else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
      by_cases e2 : p = 7; · subst e2; simp [β]; norm_num
      simp only [β, e1, e2, ↓reduceIte]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      intro p hp c hc hd hl hne
      have hc' : c = 3 ∨ c = 7 := by
        by_contra hcon; push Not at hcon
        simp only [β, hcon.1, hcon.2, ↓reduceIte] at hne
        exact hne rfl
      rcases hc' with rfl | rfl
      · rw [huniq p hp hd]; simp [β]; norm_num
      · have hp41 := F3 7 (by norm_num) (by norm_num) (by decide) p hp 41 hqP hd (by decide)
        subst hp41
        have := hl 3 (by norm_num) (by norm_num) (by decide) (by decide)
        omega
    exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)
  · -- q = 47
    exfalso
    let β : ℕ → ℚ := fun x =>
      if x = 3 then 4 / 3 * (48 / 47 * (752 / 750))
      else if x = 47 then 48 / 47 * (752 / 750)
      else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
      by_cases e2 : p = 47; · subst e2; simp [β]; norm_num
      simp only [β, e1, e2, ↓reduceIte]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      intro p hp c hc hd _ hne
      have hc' : c = 3 ∨ c = 47 := by
        by_contra hcon; push Not at hcon
        simp only [β, hcon.1, hcon.2, ↓reduceIte] at hne
        exact hne rfl
      rcases hc' with rfl | rfl
      · rw [huniq p hp hd]; simp [β]; norm_num
      · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
        have hp47 : p ≠ 47 := fun h => by subst h; norm_num at hd
        have hfar := nx47 (hP p hp).1 (hno2mod3 p hp hp3 hp47) hd
        exact far_step (c := 47) (N := 751) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)
  · -- q = 59: 5 | 59 + 1 forces 5 in P
    exact F1 5 (by norm_num) (by norm_num) (by decide) 59 hqP (by decide)

private theorem seven_mem {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 24 ≤ m) (he : 2 ≤ e) (hm2 : m % 2 = 0) (he2 : e % 2 = 0)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) : 7 ∈ P := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, -, -, -⟩ := facts hP hK E
  have huniq : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp h3p =>
    F3 3 (by norm_num) (by norm_num) (by decide) p hp 5 h5P h3p (by decide)
  have hno2mod3 : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 := fun p hp hp3 hp5 =>
    mod_three_one_of_unique (hP p hp).1 hp3 (fun h3p => hp5 (huniq p hp h3p))
  by_contra h7P
  by_cases h19P : 19 ∈ P
  · let β : ℕ → ℚ := fun x =>
      if x = 3 then 8 / 5 * (20 / 19 * (38 / 36))
      else if x = 5 then 6 / 5 * (20 / 19 * (38 / 36))
      else if x = 19 then 20 / 19 * (38 / 36)
      else if x = 7 then 1
      else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      have hp7 : p ≠ 7 := fun h => h7P (h ▸ hp)
      by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
      by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
      by_cases e3 : p = 19; · subst e3; simp [β]; norm_num
      simp only [β, e1, e2, e3, hp7, ↓reduceIte]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      intro p hp c hc hd _ hne
      have hc7 : c ≠ 7 := fun h => h7P (h ▸ hc)
      have hc' : c = 3 ∨ c = 5 ∨ c = 19 := by
        by_contra hcon; push Not at hcon
        simp only [β, hcon.1, hcon.2.1, hcon.2.2, hc7, ↓reduceIte] at hne
        exact hne rfl
      rcases hc' with rfl | rfl | rfl
      · rw [huniq p hp hd]; simp [β]; norm_num
      · have := F3 5 (by norm_num) (by norm_num) (by decide) p hp 19 h19P hd (by decide)
        subst this; simp [β]; norm_num
      · have h37 : 37 ≤ p := by
          obtain ⟨k, hk⟩ := hd
          have hodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
          rcases hodd with ⟨u, hu⟩
          have hk2 : 2 ≤ k := by omega
          omega
        exact far_step (c := 19) (N := 37) (by norm_num) h37 (hBd p hp).2 (by simp [β]; norm_num)
    exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)
  · let β : ℕ → ℚ := fun x =>
      if x = 3 then 8 / 5 * (80 / 78)
      else if x = 5 then 6 / 5 * (80 / 78)
      else if x = 7 then 1
      else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      have hp7 : p ≠ 7 := fun h => h7P (h ▸ hp)
      by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
      by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
      simp only [β, e1, e2, hp7, ↓reduceIte]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      intro p hp c hc hd _ hne
      have hc7 : c ≠ 7 := fun h => h7P (h ▸ hc)
      have hc' : c = 3 ∨ c = 5 := by
        by_contra hcon; push Not at hcon
        simp only [β, hcon.1, hcon.2, hc7, ↓reduceIte] at hne
        exact hne rfl
      rcases hc' with rfl | rfl
      · rw [huniq p hp hd]; simp [β]; norm_num
      · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
        have hp5 : p ≠ 5 := fun h => by subst h; norm_num at hd
        rcases nx5_79 (hP p hp).1 (hno2mod3 p hp hp3 hp5) hd with rfl | hfar
        · exact absurd hp h19P
        · exact far_step (c := 5) (N := 79) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

private theorem mem_13_19_31 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) : 13 ∈ P ∨ 19 ∈ P ∨ 31 ∈ P := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have huniq : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp h3p =>
    F3 3 (by norm_num) (by norm_num) (by decide) p hp 5 h5P h3p (by decide)
  have hno2mod3 : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 := fun p hp hp3 hp5 =>
    mod_three_one_of_unique (hP p hp).1 hp3 (fun h3p => hp5 (huniq p hp h3p))
  by_contra hcon
  push Not at hcon
  obtain ⟨h13P, h19P, h31P⟩ := hcon
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5 * (80 / 78)
    else if x = 5 then 6 / 5 * (80 / 78)
    else if x = 7 then 8 / 7 * (182 / 180)
    else if x = 31 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
    by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
    by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
    by_cases e3 : p = 7; · subst e3; simp [β]; norm_num
    simp only [β, e1, e2, e3, hp31, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 := by
      by_contra hcon; push Not at hcon
      simp only [β, hcon.1, hcon.2.1, hcon.2.2, hc31, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl
    · rw [huniq p hp hd]; simp [β]; norm_num
    · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
      have hp5 : p ≠ 5 := fun h => by subst h; norm_num at hd
      rcases nx5_79 (hP p hp).1 (hno2mod3 p hp hp3 hp5) hd with rfl | hfar
      · exact absurd hp h19P
      · exact far_step (c := 5) (N := 79) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · rcases nx7 (z := 257) (by norm_num) (hP p hp).1 hd
        (F6 7 (by norm_num) (by norm_num) (by decide) p hp) hl with rfl | hfar
      · exact absurd hp h13P
      · exact far_step (c := 7) (N := 181) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

private theorem branch31_forces_61_79_127 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h13P : 13 ∉ P) (h19P : 19 ∉ P) :
    61 ∈ P ∨ 79 ∈ P ∨ 127 ∈ P := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have huniq : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp h3p =>
    F3 3 (by norm_num) (by norm_num) (by decide) p hp 5 h5P h3p (by decide)
  have hno2mod3 : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 := fun p hp hp3 hp5 =>
    mod_three_one_of_unique (hP p hp).1 hp3 (fun h3p => hp5 (huniq p hp h3p))
  have hno11 : ∀ p ∈ P, ¬ 11 ∣ p + 1 := fun p hp hd => by
    have h11P := F1 11 (by norm_num) (by norm_num) (by decide) p hp hd
    have := huniq 11 h11P (by decide)
    omega
  by_contra hcon
  push Not at hcon
  obtain ⟨h61P, h79P, h127P⟩ := hcon
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5 * (140 / 138)
    else if x = 5 then 6 / 5 * (140 / 138)
    else if x = 7 then 8 / 7 * (182 / 180)
    else if x = 31 then 32 / 31 * (992 / 990)
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp127 : p ≠ 127 := fun h => h127P (h ▸ hp)
    by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
    by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
    by_cases e3 : p = 7; · subst e3; simp [β]; norm_num
    by_cases e4 : p = 31; · subst e4; simp [β]; norm_num
    simp only [β, e1, e2, e3, e4, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc127 : c ≠ 127 := fun h => h127P (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 31 := by
      by_contra hcon; push Not at hcon
      simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl
    · rw [huniq p hp hd]; simp [β]; norm_num
    · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
      have hp5 : p ≠ 5 := fun h => by subst h; norm_num at hd
      rcases nx5_139 (hP p hp).1 (hno2mod3 p hp hp3 hp5) hd (hno11 p hp) with rfl | rfl | hfar
      · exact absurd hp h19P
      · exact absurd hp h79P
      · exact far_step (c := 5) (N := 139) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · rcases nx7 (z := 257) (by norm_num) (hP p hp).1 hd
        (F6 7 (by norm_num) (by norm_num) (by decide) p hp) hl with rfl | hfar
      · exact absurd hp h13P
      · exact far_step (c := 7) (N := 181) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · rcases nx31 (z := 257) (by norm_num) (hP p hp).1 hd hl with rfl | hfar
      · exact absurd hp h61P
      · exact far_step (c := 31) (N := 991) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

-- Section 4. The 13-in-P branch forces 79 and 631.

private theorem branch13_forces_79_631 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) :
    79 ∈ P ∧ 631 ∈ P := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have huniq : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp h3p =>
    F3 3 (by norm_num) (by norm_num) (by decide) p hp 5 h5P h3p (by decide)
  have hno2mod3 : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 := fun p hp hp3 hp5 =>
    mod_three_one_of_unique (hP p hp).1 hp3 (fun h3p => hp5 (huniq p hp h3p))
  have hkill64 : ∀ r ∈ ({19, 31, 37, 43} : Finset ℕ), r ∉ P := fun r hr hrP => by
    have hsub : ({3, 5, 7, 13, r} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    refine lower_kill hP hz E hsub ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  have h31P : 31 ∉ P := hkill64 31 (by decide)
  have h19P : 19 ∉ P := hkill64 19 (by decide)
  have hno_div_13 : ∀ p ∈ P, p ≠ 13 →
      ∀ r ∈ ({7, 11, 19, 23, 31, 37, 41, 43, 71, 83, 101} : Finset ℕ),
      ¬ r ∣ p + 1 := by
    intro p hp hne13 r hr hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne13 (F3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13P hd (by decide))
    · have := huniq 11 (F1 11 (by norm_num) (by norm_num) (by decide) p hp hd) (by decide); omega
    · exact hkill64 19 (by decide) (F1 19 (by norm_num) (by norm_num) (by decide) p hp hd)
    · have := huniq 23 (F1 23 (by norm_num) (by norm_num) (by decide) p hp hd) (by decide); omega
    · exact hkill64 31 (by decide) (F1 31 (by norm_num) (by norm_num) (by decide) p hp hd)
    · exact hkill64 37 (by decide) (F1 37 (by norm_num) (by norm_num) (by decide) p hp hd)
    · have := huniq 41 (F1 41 (by norm_num) (by norm_num) (by decide) p hp hd) (by decide); omega
    · exact hkill64 43 (by decide) (F1 43 (by norm_num) (by norm_num) (by decide) p hp hd)
    · have := huniq 71 (F1 71 (by norm_num) (by norm_num) (by decide) p hp hd) (by decide); omega
    · have := huniq 83 (F1 83 (by norm_num) (by norm_num) (by decide) p hp hd) (by decide); omega
    · have := huniq 101 (F1 101 (by norm_num) (by norm_num) (by decide) p hp hd) (by decide); omega
  have hno17 : ∀ p ∈ P, ¬ 17 ∣ p + 1 := fun p hp hd => by
    have := huniq 17 (F1 17 (by norm_num) (by norm_num) (by decide) p hp hd) (by decide); omega
  have hno43 : ∀ p ∈ P, ¬ 43 ∣ p + 1 := fun p hp hd =>
    hkill64 43 (by decide) (F1 43 (by norm_num) (by norm_num) (by decide) p hp hd)
  -- Step 1: prove 79 ∈ P.
  have h79P : 79 ∈ P := by
    by_contra h79
    by_cases h103P : 103 ∈ P
    · have h127P : 127 ∉ P := fun h127 => by
        have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ P := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        exact lower_kill hP hz E hsub (by norm_num)
      let β : ℕ → ℚ := fun x =>
        if x = 3 then 8 / 5 * (1280 / 1278)
        else if x = 5 then 6 / 5 * (1280 / 1278)
        else if x = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822)))
        else if x = 13 then 14 / 13 * (104 / 103 * (824 / 822))
        else if x = 103 then 104 / 103 * (824 / 822)
        else if x = 31 then 1
        else if x = 127 then 1
        else ((x : ℚ) + 1) / ((x : ℚ) - 1)
      have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
        have hp127 : p ≠ 127 := fun h => h127P (h ▸ hp)
        by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
        by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
        by_cases e3 : p = 7; · subst e3; simp [β]; norm_num
        by_cases e4 : p = 13; · subst e4; simp [β]; norm_num
        by_cases e5 : p = 103; · subst e5; simp [β]; norm_num
        simp only [β, e1, e2, e3, e4, e5, hp31, hp127, ↓reduceIte]
        exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
      have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
          (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
          β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
        intro p hp c hc hd hl hne
        have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
        have hc127 : c ≠ 127 := fun h => h127P (h ▸ hc)
        have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 ∨ c = 103 := by
          by_contra hcon; push Not at hcon
          simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2,
            hc31, hc127, ↓reduceIte] at hne
          exact hne rfl
        rcases hc' with rfl | rfl | rfl | rfl | rfl
        · rw [huniq p hp hd]; simp [β]; norm_num
        · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
          have hp5 : p ≠ 5 := fun h => by subst h; norm_num at hd
          have hp13 : p ≠ 13 := fun h => by subst h; norm_num at hd
          have hno' : ∀ r ∈ ({7, 11, 13, 19, 23, 31, 37, 41, 43, 71, 83, 101, 107, 113} : Finset ℕ),
              ¬ r ∣ p + 1 := by
            intro r hr hdv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hno_div_13 p hp hp13 7 (by decide) hdv
            · exact hno_div_13 p hp hp13 11 (by decide) hdv
            · have hp103 := F3 13 (by norm_num) (by norm_num) (by decide) p hp 103 h103P hdv (by decide)
              subst hp103; norm_num at hd
            · exact hno_div_13 p hp hp13 19 (by decide) hdv
            · exact hno_div_13 p hp hp13 23 (by decide) hdv
            · exact hno_div_13 p hp hp13 31 (by decide) hdv
            · exact hno_div_13 p hp hp13 37 (by decide) hdv
            · exact hno_div_13 p hp hp13 41 (by decide) hdv
            · exact hno_div_13 p hp hp13 43 (by decide) hdv
            · exact hno_div_13 p hp hp13 71 (by decide) hdv
            · exact hno_div_13 p hp hp13 83 (by decide) hdv
            · exact hno_div_13 p hp hp13 101 (by decide) hdv
            · have := huniq 107 (F1 107 (by norm_num) (by norm_num) (by decide) p hp hdv) (by decide); omega
            · have := huniq 113 (F1 113 (by norm_num) (by norm_num) (by decide) p hp hdv) (by decide); omega
          rcases nx5_1279 (hP p hp).1 (hno2mod3 p hp hp3 hp5) hd
            (F6 5 (by norm_num) (by norm_num) (by decide) p hp) hno' with rfl | rfl | hfar
          · exact absurd hp h19P
          · exact absurd hp h79
          · exact far_step (c := 5) (N := 1279) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
        · have := F3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13P hd (by decide)
          subst this; simp [β]; norm_num
        · have := F3 13 (by norm_num) (by norm_num) (by decide) p hp 103 h103P hd (by decide)
          subst this; simp [β]; norm_num
        · have hfar := nx103 (z := 257) (by norm_num) (hP p hp).1 hd hl
          exact far_step (c := 103) (N := 823) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
      exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)
    · -- 79 ∉ P, 103 ∉ P (covers both 127 ∈ P and 127 ∉ P at once!)
      let β : ℕ → ℚ := fun x =>
        if x = 3 then 8 / 5 * (1040 / 1038)
        else if x = 5 then 6 / 5 * (1040 / 1038)
        else if x = 7 then 8 / 7 * (14 / 13 * (1664 / 1662))
        else if x = 13 then 14 / 13 * (1664 / 1662)
        else if x = 31 then 1
        else if x = 127 then 128 / 127 * (4064 / 4062)
        else ((x : ℚ) + 1) / ((x : ℚ) - 1)
      have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
        by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
        by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
        by_cases e3 : p = 7; · subst e3; simp [β]; norm_num
        by_cases e4 : p = 13; · subst e4; simp [β]; norm_num
        by_cases e5 : p = 127; · subst e5; simp [β]; norm_num
        simp only [β, e1, e2, e3, e4, e5, hp31, ↓reduceIte]
        exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
      have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
          (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
          β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
        intro p hp c hc hd hl hne
        have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
        have hc' : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 ∨ c = 127 := by
          by_contra hcon; push Not at hcon
          simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2,
            hc31, ↓reduceIte] at hne
          exact hne rfl
        rcases hc' with rfl | rfl | rfl | rfl | rfl
        · rw [huniq p hp hd]; simp [β]; norm_num
        · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
          have hp5 : p ≠ 5 := fun h => by subst h; norm_num at hd
          have hp13 : p ≠ 13 := fun h => by subst h; norm_num at hd
          rcases nx5_1039 (hP p hp).1 (hno2mod3 p hp hp3 hp5) hd
            (F6 5 (by norm_num) (by norm_num) (by decide) p hp) (hno_div_13 p hp hp13) with rfl | rfl | hfar
          · exact absurd hp h19P
          · exact absurd hp h79
          · exact far_step (c := 5) (N := 1039) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
        · have := F3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13P hd (by decide)
          subst this; simp [β]; norm_num
        · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
          have hp5 : p ≠ 5 := fun h => by subst h; norm_num at hd
          rcases nx13_1663 (hP p hp).1 (hno2mod3 p hp hp3 hp5) hd
            (F6 13 (by norm_num) (by norm_num) (by decide) p hp)
            (hno17 p hp) (hno43 p hp) hl with rfl | hfar
          · exact absurd hp h103P
          · exact far_step (c := 13) (N := 1663) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
        · have hfar := nx127 (z := 257) (by norm_num) (hP p hp).1 hd hl
          exact far_step (c := 127) (N := 4063) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
      exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)
  -- Step 2: with 79 ∈ P, prove 631 ∈ P.
  have h631P : 631 ∈ P := by
    by_contra h631
    have hkill79 : ∀ r ∈ ({103, 127, 157} : Finset ℕ), r ∉ P := fun r hr hrP => by
      have hsub : ({3, 5, 7, 13, 79, r} : Finset ℕ) ⊆ P := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      refine lower_kill hP hz E hsub ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> norm_num
    have h103P : 103 ∉ P := hkill79 103 (by decide)
    have h127P : 127 ∉ P := hkill79 127 (by decide)
    have h157P : 157 ∉ P := hkill79 157 (by decide)
    let β : ℕ → ℚ := fun x =>
      if x = 3 then 8 / 5 * (80 / 79 * (10112 / 10110))
      else if x = 5 then 6 / 5 * (80 / 79 * (10112 / 10110))
      else if x = 79 then 80 / 79 * (10112 / 10110)
      else if x = 7 then 8 / 7 * (14 / 13 * (1664 / 1662))
      else if x = 13 then 14 / 13 * (1664 / 1662)
      else if x = 31 then 1
      else if x = 127 then 1
      else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
      have hp127 : p ≠ 127 := fun h => h127P (h ▸ hp)
      by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
      by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
      by_cases e3 : p = 79; · subst e3; simp [β]; norm_num
      by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
      by_cases e5 : p = 13; · subst e5; simp [β]; norm_num
      simp only [β, e1, e2, e3, e4, e5, hp31, hp127, ↓reduceIte]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      intro p hp c hc hd hl hne
      have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
      have hc127 : c ≠ 127 := fun h => h127P (h ▸ hc)
      have hc' : c = 3 ∨ c = 5 ∨ c = 79 ∨ c = 7 ∨ c = 13 := by
        by_contra hcon; push Not at hcon
        simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2,
          hc31, hc127, ↓reduceIte] at hne
        exact hne rfl
      rcases hc' with rfl | rfl | rfl | rfl | rfl
      · rw [huniq p hp hd]; simp [β]; norm_num
      · have := F3 5 (by norm_num) (by norm_num) (by decide) p hp 79 h79P hd (by decide)
        subst this; simp [β]; norm_num
      · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
        have hp5 : p ≠ 5 := fun h => by subst h; norm_num at hd
        rcases nx79_10111 (hP p hp).1 (hno2mod3 p hp hp3 hp5) hd hl with rfl | rfl | hfar
        · exact absurd hp h157P
        · exact absurd hp h631
        · exact far_step (c := 79) (N := 10111) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
      · have := F3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13P hd (by decide)
        subst this; simp [β]; norm_num
      · have hp3 : p ≠ 3 := fun h => by subst h; norm_num at hd
        have hp5 : p ≠ 5 := fun h => by subst h; norm_num at hd
        rcases nx13_1663 (hP p hp).1 (hno2mod3 p hp hp3 hp5) hd
          (F6 13 (by norm_num) (by norm_num) (by decide) p hp)
          (hno17 p hp) (hno43 p hp) hl with rfl | hfar
        · exact absurd hp h103P
        · exact far_step (c := 13) (N := 1663) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    exact close_257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)
  exact ⟨h79P, h631P⟩

-- Section 5. Main reduction theorem.

end

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max 23 (max A1 (max A2 A3)), ?_⟩
  intro n hn hS he32 ha16
  by_cases ha24 : 24 ≤ padicValNat 2 n
  · obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
    have hz : Nat.Prime 257 := by norm_num
    have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
    obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by norm_num) hs
    rw [Nat.factorization_def n Nat.prime_two] at E
    have he2 : 2 ≤ n.factorization 257 :=
      (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 257).mpr rfl).2.2
    have hm2 : padicValNat 2 n % 2 = 0 := by omega
    have he2mod : n.factorization 257 % 2 = 0 := by omega
    have hmem_dvd : ∀ p, p ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) →
        p ∣ n := fun p hp =>
      Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
    have hdvd_mem : ∀ p, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n →
        p ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) := fun p hp h2 h257 hd =>
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,
        Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩⟩, by simpa using h257⟩
    have h3P := three_mem hP ha24 he2 E
    have h5P := five_mem hP ha24 he2 hm2 he2mod E
    have h7P := seven_mem hP ha24 he2 hm2 he2mod E h5P
    have h3 : 3 ∣ n := hmem_dvd 3 h3P
    have h5 : 5 ∣ n := hmem_dvd 5 h5P
    have h7 : 7 ∣ n := hmem_dvd 7 h7P
    have hle1 : A1 ≤ max 23 (max A1 (max A2 A3)) := le_max_of_le_right (le_max_left _ _)
    have hle2 : A2 ≤ max 23 (max A1 (max A2 A3)) := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    have hle3 : A3 ≤ max 23 (max A1 (max A2 A3)) := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
    rcases mem_13_19_31 hP ha24 he2 E h5P with h13P | h19P | h31P
    · obtain ⟨h79P, h631P⟩ := branch13_forces_79_631 hP ha24 he2 E h3P h5P h7P h13P
      exact (hA1 n hn hS he32 ha16 ha24 h3 h5 h7 (hmem_dvd 13 h13P)
        (hmem_dvd 79 h79P) (hmem_dvd 631 h631P)).trans hle1
    · by_cases h13 : 13 ∣ n
      · have h13P := hdvd_mem 13 (by norm_num) (by norm_num) (by norm_num) h13
        obtain ⟨h79P, h631P⟩ := branch13_forces_79_631 hP ha24 he2 E h3P h5P h7P h13P
        exact (hA1 n hn hS he32 ha16 ha24 h3 h5 h7 h13
          (hmem_dvd 79 h79P) (hmem_dvd 631 h631P)).trans hle1
      · exact (hA2 n hn hS he32 ha16 ha24 h3 h5 h7 h13 (hmem_dvd 19 h19P)).trans hle2
    · by_cases h13 : 13 ∣ n
      · have h13P := hdvd_mem 13 (by norm_num) (by norm_num) (by norm_num) h13
        obtain ⟨h79P, h631P⟩ := branch13_forces_79_631 hP ha24 he2 E h3P h5P h7P h13P
        exact (hA1 n hn hS he32 ha16 ha24 h3 h5 h7 h13
          (hmem_dvd 79 h79P) (hmem_dvd 631 h631P)).trans hle1
      · by_cases h19 : 19 ∣ n
        · exact (hA2 n hn hS he32 ha16 ha24 h3 h5 h7 h13 h19).trans hle2
        · have h13P : 13 ∉ (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) :=
            fun h => h13 (hmem_dvd 13 h)
          have h19P : 19 ∉ (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) :=
            fun h => h19 (hmem_dvd 19 h)
          have h6179 : 61 ∣ n ∨ 79 ∣ n ∨ 127 ∣ n := by
            rcases branch31_forces_61_79_127 hP ha24 he2 E h5P h13P h19P with h61P | h79P | h127P
            · exact Or.inl (hmem_dvd 61 h61P)
            · exact Or.inr (Or.inl (hmem_dvd 79 h79P))
            · exact Or.inr (Or.inr (hmem_dvd 127 h127P))
          exact (hA3 n hn hS he32 ha16 ha24 h3 h5 h7 h13 h19 (hmem_dvd 31 h31P) h6179).trans hle3
  · exact (Nat.le_of_lt_succ (Nat.lt_of_not_ge ha24)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3
