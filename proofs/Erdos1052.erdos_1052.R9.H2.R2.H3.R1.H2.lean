import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R2_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R9.H2.R2.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R9.H2.R2.H3.R1
-- Credit: @dotneet
-- H2 := ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → 5 ≤ padicValNat 2 n → 5 ≤ n.primeFactors.card ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧ (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1

/-!
Write a for the exponent of 2 in n, S for the odd primes of n, X for the product of
1 + p ^ e over S and Y for the product of p ^ e over S. Then (1 + 2 ^ a) * X = 2 * n and
2 ^ a * Y = n.

* 1 + 2 ^ a is odd and divides 2 ^ (a + 1) * Y, hence divides Y = n / 2 ^ a.
* Every factor of X is even, so 2 ^ |S| divides X, which divides 2 * n; hence |S| ≤ a + 1.
* If |S| ≤ 3 then 35 * X ≤ 64 * Y, because the prime powers are at least three distinct odd
  numbers 3, 5, 7. With 2 ^ a ≥ 32 this contradicts (1 + 2 ^ a) * X = 2 * 2 ^ a * Y.
-/

namespace DNStep_Erdos1052_erdos_1052_R9_H2_R2_H3_R1_H2

lemma key2 (A B : ℕ) (hA : 3 ≤ A) (hB : 5 ≤ B) :
    35 * ((1 + A) * (1 + B)) ≤ 64 * (A * B) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hA
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hB
  nlinarith [Nat.zero_le (a * b)]

lemma key3 (A B C : ℕ) (hA : 3 ≤ A) (hB : 5 ≤ B) (hC : 7 ≤ C) :
    35 * ((1 + A) * (1 + B) * (1 + C)) ≤ 64 * (A * B * C) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hA
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hB
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hC
  nlinarith [Nat.zero_le (a * b), Nat.zero_le (a * c), Nat.zero_le (b * c),
    Nat.zero_le (a * b * c)]

/-- Two distinct odd numbers that are at least 3. -/
lemma pair_bound (x y A B : ℕ) (hx : 3 ≤ x) (hx2 : x % 2 = 1) (hy : 3 ≤ y) (hy2 : y % 2 = 1)
    (hxy : x ≠ y) (hA : x ≤ A) (hB : y ≤ B) :
    35 * ((1 + A) * (1 + B)) ≤ 64 * (A * B) := by
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · exact key2 A B (by omega) (by omega)
  · have h1 := key2 B A (by omega) (by omega)
    calc 35 * ((1 + A) * (1 + B)) = 35 * ((1 + B) * (1 + A)) := by ring
      _ ≤ 64 * (B * A) := h1
      _ = 64 * (A * B) := by ring

/-- Three distinct odd numbers that are at least 3. -/
lemma triple_bound (x y z A B C : ℕ) (hx : 3 ≤ x) (hx2 : x % 2 = 1) (hy : 3 ≤ y)
    (hy2 : y % 2 = 1) (hz : 3 ≤ z) (hz2 : z % 2 = 1) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hA : x ≤ A) (hB : y ≤ B) (hC : z ≤ C) :
    35 * ((1 + A) * (1 + B) * (1 + C)) ≤ 64 * (A * B * C) := by
  rcases Nat.lt_or_gt_of_ne hxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hyz with h3 | h3
  · -- x < y < z
    exact key3 A B C (by omega) (by omega) (by omega)
  · -- x < z < y
    have h := key3 A C B (by omega) (by omega) (by omega)
    calc 35 * ((1 + A) * (1 + B) * (1 + C)) = 35 * ((1 + A) * (1 + C) * (1 + B)) := by ring
      _ ≤ 64 * (A * C * B) := h
      _ = 64 * (A * B * C) := by ring
  · exfalso
    omega
  · -- z < x < y
    have h := key3 C A B (by omega) (by omega) (by omega)
    calc 35 * ((1 + A) * (1 + B) * (1 + C)) = 35 * ((1 + C) * (1 + A) * (1 + B)) := by ring
      _ ≤ 64 * (C * A * B) := h
      _ = 64 * (A * B * C) := by ring
  · -- y < x < z
    have h := key3 B A C (by omega) (by omega) (by omega)
    calc 35 * ((1 + A) * (1 + B) * (1 + C)) = 35 * ((1 + B) * (1 + A) * (1 + C)) := by ring
      _ ≤ 64 * (B * A * C) := h
      _ = 64 * (A * B * C) := by ring
  · exfalso
    omega
  · -- y < z < x
    have h := key3 B C A (by omega) (by omega) (by omega)
    calc 35 * ((1 + A) * (1 + B) * (1 + C)) = 35 * ((1 + B) * (1 + C) * (1 + A)) := by ring
      _ ≤ 64 * (B * C * A) := h
      _ = 64 * (A * B * C) := by ring
  · -- z < y < x
    have h := key3 C B A (by omega) (by omega) (by omega)
    calc 35 * ((1 + A) * (1 + B) * (1 + C)) = 35 * ((1 + C) * (1 + B) * (1 + A)) := by ring
      _ ≤ 64 * (C * B * A) := h
      _ = 64 * (A * B * C) := by ring

/-- At most three distinct odd numbers, each at least 3, with weights `g p ≥ p`. -/
lemma small_set_bound (S : Finset ℕ) (g : ℕ → ℕ)
    (h : ∀ p ∈ S, 3 ≤ p ∧ p % 2 = 1 ∧ p ≤ g p) (hc : S.card ≤ 3) :
    35 * ∏ p ∈ S, (1 + g p) ≤ 64 * ∏ p ∈ S, g p := by
  have h0 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases h0 with h0 | h0 | h0 | h0
  · rw [Finset.card_eq_zero] at h0
    subst h0
    simp
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h0
    have hx := h x (Finset.mem_singleton_self x)
    simp only [Finset.prod_singleton]
    omega
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h0
    have hx := h x (by simp)
    have hy := h y (by simp)
    rw [Finset.prod_pair hxy, Finset.prod_pair hxy]
    exact pair_bound x y (g x) (g y) hx.1 hx.2.1 hy.1 hy.2.1 hxy hx.2.2 hy.2.2
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h0
    have hx := h x (by simp)
    have hy := h y (by simp)
    have hz := h z (by simp)
    have hx_not : x ∉ ({y, z} : Finset ℕ) := by simp [hxy, hxz]
    rw [Finset.prod_insert hx_not, Finset.prod_insert hx_not, Finset.prod_pair hyz,
      Finset.prod_pair hyz]
    have hb := triple_bound x y z (g x) (g y) (g z) hx.1 hx.2.1 hy.1 hy.2.1 hz.1 hz.2.1
      hxy hxz hyz hx.2.2 hy.2.2 hz.2.2
    calc 35 * ((1 + g x) * ((1 + g y) * (1 + g z)))
        = 35 * ((1 + g x) * (1 + g y) * (1 + g z)) := by ring
      _ ≤ 64 * (g x * g y * g z) := hb
      _ = 64 * (g x * (g y * g z)) := by ring

/-- The arithmetic contradiction behind `5 ≤ ω(n)`. -/
lemma no_small (T X Y : ℕ) (hT : 32 ≤ T) (hX : 0 < X) (h35 : 35 * X ≤ 64 * Y)
    (heq : (1 + T) * X = 2 * (T * Y)) : False := by
  have h1 : 35 * X * T ≤ 64 * Y * T := Nat.mul_le_mul_right T h35
  have h2 : 32 * X ≤ T * X := Nat.mul_le_mul_right X hT
  nlinarith [h1, h2, heq, hX]

end DNStep_Erdos1052_erdos_1052_R9_H2_R2_H3_R1_H2

open DNStep_Erdos1052_erdos_1052_R9_H2_R2_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H3_R1.H2 := by
  intro n hcond ha5
  obtain ⟨hn, hprod⟩ := hcond
  have hn0 : n ≠ 0 := by omega
  have hfa : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  rw [hfa] at ha5 ⊢
  have h2n : 2 ∣ n := by
    have hpow : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
    exact dvd_trans (dvd_pow_self 2 (by omega)) hpow
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  -- split the factor of 2 off both products
  have hXeq : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n :=
    (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem).trans hprod
  have hnprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.factorization_prod_pow_eq_self hn0
  have hYeq : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n :=
    (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem).trans hnprod
  -- every factor of X is even
  have h2X : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [Finset.mem_erase, Nat.mem_primeFactors] at hp
    obtain ⟨hne, hpp, -, -⟩ := hp
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hne).pow
    exact (Odd.add_odd odd_one hodd).two_dvd
  -- the weights of the odd primes
  have hS : ∀ p ∈ n.primeFactors.erase 2, 3 ≤ p ∧ p % 2 = 1 ∧ p ≤ p ^ n.factorization p := by
    intro p hp
    rw [Finset.mem_erase, Nat.mem_primeFactors] at hp
    obtain ⟨hne, hpp, hpn, -⟩ := hp
    have h2le := hpp.two_le
    have hodd := hpp.eq_two_or_odd
    have hpos : n.factorization p ≠ 0 := (hpp.factorization_pos_of_dvd hn0 hpn).ne'
    refine ⟨by omega, by omega, Nat.le_self_pow hpos p⟩
  have hcard : (n.primeFactors.erase 2).card = n.primeFactors.card - 1 :=
    Finset.card_erase_of_mem h2mem
  have hcardpos : 0 < n.primeFactors.card := Finset.card_pos.mpr ⟨2, h2mem⟩
  -- name the quantities
  obtain ⟨a, ha⟩ : ∃ a, a = n.factorization 2 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := ⟨_, rfl⟩
  rw [← ha] at ha5 hXeq hYeq ⊢
  rw [← hX] at hXeq h2X
  rw [← hY] at hYeq
  have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hXpos : 0 < X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · rw [h, Nat.mul_zero] at hXeq
      omega
    · exact h
  have hT32 : 32 ≤ 2 ^ a := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha5
  have hmain : (1 + 2 ^ a) * X = 2 * (2 ^ a * Y) := by rw [hXeq, hYeq]
  refine ⟨?_, ?_, ?_⟩
  · -- at least five primes
    by_contra hlt
    have hc3 : (n.primeFactors.erase 2).card ≤ 3 := by omega
    have h35 : 35 * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≤
        64 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
      small_set_bound (n.primeFactors.erase 2) (fun p => p ^ n.factorization p) hS hc3
    rw [← hX, ← hY] at h35
    exact no_small (2 ^ a) X Y hT32 hXpos h35 hmain
  · -- 2 ^ a + 1 divides the odd part
    have hdiv : n / 2 ^ a = Y := by
      rw [← hYeq]
      exact Nat.mul_div_cancel_left Y (by positivity)
    rw [hdiv, show 2 ^ a + 1 = 1 + 2 ^ a by ring]
    have hdvd : (1 + 2 ^ a) ∣ 2 ^ (a + 1) * Y := by
      refine ⟨X, ?_⟩
      rw [hmain]
      ring
    have hnd : ¬ 2 ∣ 1 + 2 ^ a := by
      intro h
      omega
    have hcop2 : Nat.Coprime (1 + 2 ^ a) 2 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd)
    exact (Nat.Coprime.pow_right (a + 1) hcop2).dvd_of_dvd_mul_left hdvd
  · -- at most a + 1 odd primes
    by_contra hlt
    have h1 : 2 * 2 ^ (a + 1) ∣ 2 * n := by
      have e : 2 * 2 ^ (a + 1) = 2 ^ (a + 2) := by ring
      rw [e]
      refine dvd_trans (pow_dvd_pow 2 (by omega)) (dvd_trans h2X ⟨1 + 2 ^ a, ?_⟩)
      rw [← hXeq]
      ring
    have h2 : 2 ^ (a + 1) ∣ n := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
    rw [ha] at h2
    exact Nat.pow_succ_factorization_not_dvd hn0 Nat.prime_two h2
