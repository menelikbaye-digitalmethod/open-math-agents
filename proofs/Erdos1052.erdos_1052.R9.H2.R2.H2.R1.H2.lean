import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R9.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R9.H2.R2.H2.R1
-- Credit: @dotneet
-- H2 := ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → 5 ≤ padicValNat 2 n → ¬ 3 ∣ n → 12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧ 10 ≤ (n.primeFactors.erase 2).card

/-!
Write a for the exponent of 2 in n, S for the odd primes of n, X for the product of
1 + p ^ e over S and Y for the product of p ^ e over S. Then (1 + 2 ^ a) * X = 2 * n and
2 ^ a * Y = n.

* If a were odd then 3 would divide 1 + 2 ^ a, hence 2 * n, hence n.
* Every odd prime power q = p ^ e of n is odd, is not divisible by 3, and 1 + q is not
  divisible by 3 (it divides 2 * n). So q is 1 modulo 6 and q ≥ 7.
* The q are pairwise distinct, so the i-th smallest is at least 6 * i + 7 and
  X / Y is at most the product of (6 * i + 8) / (6 * i + 7) over i < |S|.
  For |S| ≤ 12 that product is below 64 / 33 ≤ 2 ^ (a + 1) / (2 ^ a + 1). Hence |S| ≥ 13.
* Every factor of X is even, so 2 ^ |S| divides 2 * n and |S| ≤ a + 1. Hence a ≥ 12.
-/

namespace DNStep_Erdos1052_erdos_1052_R9_H2_R2_H2_R1_H2

/-- Numerator of the extremal product. -/
def Nk : ℕ → ℕ
  | 0 => 1
  | (k + 1) => Nk k * (6 * k + 8)

/-- Denominator of the extremal product. -/
def Dk : ℕ → ℕ
  | 0 => 1
  | (k + 1) => Dk k * (6 * k + 7)

lemma num_check : ∀ k < 13, 33 * Nk k < 64 * Dk k := by decide +kernel

/-- Among `k + 1` distinct numbers that are 1 modulo 6 and at least 7, the largest is at
least `6 * k + 7`. -/
lemma max_large (k m : ℕ) (Q : Finset ℕ) (hc : Q.card = k + 1)
    (hQ : ∀ q ∈ Q, q % 6 = 1 ∧ 7 ≤ q) (hle : ∀ q ∈ Q, q ≤ m) : 6 * k + 7 ≤ m := by
  have himg : (Q.image fun q => (q - 7) / 6) ⊆ Finset.range ((m - 7) / 6 + 1) := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨q, hq, rfl⟩ := hj
    have h1 := hle q hq
    simp only [Finset.mem_range]
    omega
  have hcard : (Q.image fun q => (q - 7) / 6).card = Q.card := by
    apply Finset.card_image_of_injOn
    intro q hq q' hq' h
    have h1 := hQ q (Finset.mem_coe.mp hq)
    have h2 := hQ q' (Finset.mem_coe.mp hq')
    have h' : (q - 7) / 6 = (q' - 7) / 6 := h
    omega
  have h3 := Finset.card_le_card himg
  rw [hcard, Finset.card_range, hc] at h3
  have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q0, hq0⟩ := hne
  have h4 := hQ q0 hq0
  have h5 := hle q0 hq0
  omega

/-- Distinct numbers that are 1 modulo 6 and at least 7. -/
lemma prod_bound : ∀ (k : ℕ) (Q : Finset ℕ), Q.card = k → (∀ q ∈ Q, q % 6 = 1 ∧ 7 ≤ q) →
    (∏ q ∈ Q, (1 + q)) * Dk k ≤ Nk k * ∏ q ∈ Q, q := by
  intro k
  induction k with
  | zero =>
    intro Q hc _
    rw [Finset.card_eq_zero] at hc
    subst hc
    simp [Nk, Dk]
  | succ k ih =>
    intro Q hc hQ
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    have hm : Q.max' hne ∈ Q := Finset.max'_mem Q hne
    have hle : ∀ q ∈ Q, q ≤ Q.max' hne := fun q hq => Finset.le_max' Q q hq
    have hbig := max_large k (Q.max' hne) Q hc hQ hle
    obtain ⟨m, hmdef⟩ : ∃ m, m = Q.max' hne := ⟨_, rfl⟩
    rw [← hmdef] at hm hbig
    have hc' : (Q.erase m).card = k := by
      have h0 := Finset.card_erase_of_mem hm
      omega
    have hQ' : ∀ q ∈ Q.erase m, q % 6 = 1 ∧ 7 ≤ q := fun q hq => hQ q (Finset.mem_of_mem_erase hq)
    have hih := ih (Q.erase m) hc' hQ'
    have e1 : (1 + m) * ∏ q ∈ Q.erase m, (1 + q) = ∏ q ∈ Q, (1 + q) :=
      Finset.mul_prod_erase Q (fun q => 1 + q) hm
    have e2 : m * ∏ q ∈ Q.erase m, q = ∏ q ∈ Q, q :=
      Finset.mul_prod_erase Q (fun q => q) hm
    rw [← e1, ← e2]
    have hstep : (1 + m) * (6 * k + 7) ≤ (6 * k + 8) * m := by nlinarith [hbig]
    have hmul := Nat.mul_le_mul hih hstep
    have eN : Nk (k + 1) = Nk k * (6 * k + 8) := rfl
    have eD : Dk (k + 1) = Dk k * (6 * k + 7) := rfl
    rw [eN, eD]
    calc (1 + m) * (∏ q ∈ Q.erase m, (1 + q)) * (Dk k * (6 * k + 7))
        = (∏ q ∈ Q.erase m, (1 + q)) * Dk k * ((1 + m) * (6 * k + 7)) := by ring
      _ ≤ Nk k * (∏ q ∈ Q.erase m, q) * ((6 * k + 8) * m) := hmul
      _ = Nk k * (6 * k + 8) * (m * ∏ q ∈ Q.erase m, q) := by ring

/-- The arithmetic contradiction behind `13 ≤ |S|`. -/
lemma no_small (T X Y N D : ℕ) (hT : 32 ≤ T) (hY : 0 < Y) (hB : X * D ≤ N * Y)
    (hnum : 33 * N < 64 * D) (heq : (1 + T) * X = 2 * (T * Y)) : False := by
  have h1 : 33 * (X * D) ≤ 33 * (N * Y) := Nat.mul_le_mul_left 33 hB
  have h2 : 33 * N * Y < 64 * D * Y := mul_lt_mul_of_pos_right hnum hY
  have h3 : 33 * X < 64 * Y := by
    have h : D * (33 * X) < D * (64 * Y) := by nlinarith [h1, h2]
    exact Nat.lt_of_mul_lt_mul_left h
  have hTpos : 0 < T := by omega
  have h4 : T * (33 * X) < T * (64 * Y) := mul_lt_mul_of_pos_left h3 hTpos
  have h5 : 32 * X ≤ T * X := Nat.mul_le_mul_right X hT
  nlinarith [h4, h5, heq]

end DNStep_Erdos1052_erdos_1052_R9_H2_R2_H2_R1_H2

open DNStep_Erdos1052_erdos_1052_R9_H2_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H2_R1.H2 := by
  intro n hcond ha5 h3n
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
    exact Nat.prod_factorization_pow_eq_self hn0
  have hYeq : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n :=
    (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem).trans hnprod
  have hXdvd : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ 2 * n := by
    refine ⟨1 + 2 ^ n.factorization 2, ?_⟩
    rw [← hXeq]
    ring
  have h3of : ∀ m : ℕ, 3 ∣ m → m ∣ 2 * n → False := by
    intro m h3 hm
    have h32 : Nat.Coprime 3 2 := by decide
    exact h3n (h32.dvd_of_dvd_mul_left (dvd_trans h3 hm))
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
  -- the odd prime powers are 1 modulo 6 and at least 7
  have hS : ∀ p ∈ n.primeFactors.erase 2,
      p ^ n.factorization p % 6 = 1 ∧ 7 ≤ p ^ n.factorization p := by
    intro p hpS
    have hp := hpS
    rw [Finset.mem_erase, Nat.mem_primeFactors] at hp
    obtain ⟨hne, hpp, hpn, -⟩ := hp
    have h2le := hpp.two_le
    have hpos : n.factorization p ≠ 0 := (hpp.factorization_pos_of_dvd hn0 hpn).ne'
    have hge : p ≤ p ^ n.factorization p := Nat.le_self_pow hpos p
    have hodd : p ^ n.factorization p % 2 = 1 :=
      Nat.odd_iff.mp (hpp.odd_of_ne_two hne).pow
    have hn3 : ¬ 3 ∣ p ^ n.factorization p := by
      intro h
      have h3p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow h
      have e : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h3p
      rw [← e] at hpn
      exact h3n hpn
    have hn3' : ¬ 3 ∣ 1 + p ^ n.factorization p := by
      intro h
      have hd : 1 + p ^ n.factorization p ∣
          ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
        Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hpS
      exact h3of _ h (dvd_trans hd hXdvd)
    generalize p ^ n.factorization p = q at hge hodd hn3 hn3' ⊢
    have hdm : 6 * (q / 6) + q % 6 = q := Nat.div_add_mod q 6
    have hr : q % 6 < 6 := Nat.mod_lt q (by norm_num)
    generalize q % 6 = r at hdm hr
    generalize q / 6 = i at hdm
    subst hdm
    interval_cases r <;> constructor <;> omega
  -- distinct primes give distinct prime powers
  have hinj : ∀ x ∈ n.primeFactors.erase 2, ∀ y ∈ n.primeFactors.erase 2,
      x ^ n.factorization x = y ^ n.factorization y → x = y := by
    intro x hx y hy h
    rw [Finset.mem_erase, Nat.mem_primeFactors] at hx hy
    obtain ⟨-, hxp, hxn, -⟩ := hx
    obtain ⟨-, hyp, -, -⟩ := hy
    have hpos : n.factorization x ≠ 0 := (hxp.factorization_pos_of_dvd hn0 hxn).ne'
    have hd : x ∣ y ^ n.factorization y := by
      rw [← h]
      exact dvd_pow_self x hpos
    exact (Nat.prime_dvd_prime_iff_eq hxp hyp).mp (hxp.dvd_of_dvd_pow hd)
  have hcardimg : ((n.primeFactors.erase 2).image fun p => p ^ n.factorization p).card =
      (n.primeFactors.erase 2).card :=
    Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h)
  have hQ : ∀ q ∈ (n.primeFactors.erase 2).image fun p => p ^ n.factorization p,
      q % 6 = 1 ∧ 7 ≤ q := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact hS p hp
  have hB := prod_bound (n.primeFactors.erase 2).card
    ((n.primeFactors.erase 2).image fun p => p ^ n.factorization p) hcardimg hQ
  rw [Finset.prod_image hinj, Finset.prod_image hinj] at hB
  -- name the quantities
  obtain ⟨a, ha⟩ : ∃ a, a = n.factorization 2 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (n.primeFactors.erase 2).card := ⟨_, rfl⟩
  rw [← ha] at ha5 hXeq hYeq ⊢
  rw [← hX] at hXeq h2X hB
  rw [← hY] at hYeq hB
  rw [← hk] at h2X hB ⊢
  have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hYpos : 0 < Y := by
    rcases Nat.eq_zero_or_pos Y with h | h
    · rw [h, Nat.mul_zero] at hYeq
      omega
    · exact h
  have hT32 : 32 ≤ 2 ^ a := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha5
  have hmain : (1 + 2 ^ a) * X = 2 * (2 ^ a * Y) := by rw [hXeq, hYeq]
  -- at least thirteen odd primes
  have hk13 : 13 ≤ k := by
    by_contra hlt
    exact no_small (2 ^ a) X Y (Nk k) (Dk k) hT32 hYpos hB (num_check k (by omega)) hmain
  -- at most a + 1 odd primes
  have hka : k ≤ a + 1 := by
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
  refine ⟨by omega, ?_, by omega⟩
  -- a is even
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨j, hj⟩ := hodd
  have h4 : (2 ^ 2) ^ j % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hpow : 2 ^ a = (2 ^ 2) ^ j * 2 := by
    rw [hj, pow_succ, pow_mul]
  have h3 : 3 ∣ 1 + 2 ^ a := by omega
  exact h3of _ h3 ⟨X, by rw [← hXeq]⟩
