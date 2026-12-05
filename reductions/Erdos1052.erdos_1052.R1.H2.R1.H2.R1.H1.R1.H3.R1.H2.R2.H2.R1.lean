import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H2.R1

Step H2 of the parent reduction is the thick 607 branch with `padicValNat 2 n % 128 = 64`, where both prime
factors of the Fermat number `F_6 = 2 ^ 64 + 1 = 274177 * 67280421310721` divide `n`.

Write `e z = n.factorization z`. For a prime `z` dividing `n`, the unitary factor `z ^ e z + 1` divides `2 * n`
(balance equation), and if `e z % (2 * d) = d` then `z ^ d + 1` divides `z ^ e z + 1`. Hence an odd prime `c`
dividing `z ^ d + 1` divides `n`. In this branch the only primes of `n` below 2100 are 2, 3, 5, 7, 19, 31, 223, 607,
and 5 already has the source 19 (20 = 4 * 5), so a second source of 5 gives `25 ∣ n`, against the kernel floor.

Proved here, with no extra hypothesis:
1. every repeated odd prime of `n` is at least 2626 (from admissibility and `2 ≤ S.card`);
2. `r = 67280421310721`: `8 ∣ e r`, `r ^ 8 ∣ n`, `e r % 32 ≠ 16`, `e r % 128 ≠ 64`
   (109 ∣ r + 1, 13 ∣ r ^ 2 + 1, 17 ∣ r ^ 4 + 1, 449 ∣ r ^ 16 + 1, 257 ∣ r ^ 64 + 1);
3. if `137089 ^ 2 ∣ n` then with `t = 137089`: `8 ∣ e t`, `t ^ 8 ∣ n`, `e t % 32 ≠ 16`, `e t % 256 ≠ 128`
   (5 ∣ t + 1, 109 ∣ t ^ 2 + 1, 313 ∣ t ^ 4 + 1, 97 ∣ t ^ 16 + 1, 257 ∣ t ^ 128 + 1);
4. if `¬ 137089 ^ 2 ∣ n` then with `f = 274177`: `8 ∣ e f`, `f ^ 8 ∣ n`, `e f % 32 ≠ 16`, `e f % 64 ≠ 32`,
   `e f % 128 ≠ 64` (an odd exponent gives 137089 ∣ n simple, and 5 ∣ 137090; 5 ∣ f ^ 2 + 1;
   2617 ∣ f ^ 4 + 1 where 2617 is below the kernel floor and 11 ∣ 2618; 97 ∣ f ^ 16 + 1; 193 ∣ f ^ 32 + 1;
   257 ∣ f ^ 64 + 1).

`H1` is the branch of item 3 and `H2` the branch of item 4, each with items 1 and 2 added.
The Lucas certificate pattern follows the earlier files of this tree (@jaredsaintaubin, @adammcarter).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1

theorem zmod_cast_ne_one {p c : ℕ} (h1 : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h
  apply h1
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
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
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

-- The unitary factor of a prime of n divides 2 * n.
theorem ufactor_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzn : z ∣ n) :
    z ^ n.factorization z + 1 ∣ 2 * n := by
  have hn : n ≠ 0 := h.2.ne'
  have hmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn⟩
  have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hd
  have e : z ^ n.factorization z + 1 = 1 + z ^ n.factorization z := add_comm _ _
  rw [e]
  exact hd

theorem odd_prime_dvd {n c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ 2 * n) : c ∣ n := by
  rcases (Nat.Prime.dvd_mul hc).mp hd with h2 | hn
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h2) hc2
  · exact hn

theorem pow_layer {z e d : ℕ} (hl : e % (2 * d) = d) : z ^ d + 1 ∣ z ^ e + 1 := by
  have hdm := Nat.div_add_mod e (2 * d)
  rw [hl] at hdm
  obtain ⟨j, hj⟩ : ∃ j, 2 * d * j + d = e := ⟨_, hdm⟩
  have e2 : e = d * (2 * j + 1) := by rw [← hj]; ring
  rw [e2, pow_mul]
  simpa using (show Odd (2 * j + 1) from ⟨j, rfl⟩).nat_add_dvd_pow_add_pow (z ^ d) 1

theorem layer_dvd {n z c d : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzn : z ∣ n)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ z ^ d + 1) (hl : n.factorization z % (2 * d) = d) : c ∣ n :=
  odd_prime_dvd hc hc2 ((hcd.trans (pow_layer hl)).trans (ufactor_dvd h hz hzn))

-- Two different primes of n whose unitary factors share a divisor c give c * c ∣ 2 * n.
theorem two_sources {n p q c : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) (hcp : c ∣ p ^ n.factorization p + 1)
    (hcq : c ∣ q ^ n.factorization q + 1) : c * c ∣ 2 * n := by
  have hn : n ≠ 0 := h.2.ne'
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x ^ n.factorization x) hsub
  rw [Finset.prod_pair hpq, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hd
  have e1 : 1 + p ^ n.factorization p = p ^ n.factorization p + 1 := add_comm _ _
  have e2 : 1 + q ^ n.factorization q = q ^ n.factorization q + 1 := add_comm _ _
  rw [e1, e2] at hd
  exact (mul_dvd_mul hcp hcq).trans hd

theorem simple_fact {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hsq : ¬ p ^ 2 ∣ n) :
    n.factorization p = 1 := by
  have pos := hp.factorization_pos_of_dvd hn hpn
  have small : ¬ 2 ≤ n.factorization p := fun big => hsq ((hp.pow_dvd_iff_le_factorization hn).mpr big)
  omega

-- A prime below 2100 outside the list cannot divide a layer of a prime of n.
theorem wl_layer {n z c d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hz : z.Prime) (hzn : z ∣ n) (hc : c.Prime) (hlt : c < 2100)
    (hne : c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31 ∧ c ≠ 223 ∧ c ≠ 607)
    (hcd : c ∣ z ^ d + 1) : n.factorization z % (2 * d) ≠ d := by
  intro hl
  have hcn := layer_dvd h hz hzn hc hne.1 hcd hl
  rcases hw c hc hcn hlt with e | e | e | e | e | e | e | e <;> omega

-- 5 has the source 19; a layer divisible by 5 of another prime would give 25 ∣ n.
theorem five_layer {n z d : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) (h19 : 19 ∣ n)
    (hz : z.Prime) (hz19 : z ≠ 19) (hzn : z ∣ n) (hcd : 5 ∣ z ^ d + 1) :
    n.factorization z % (2 * d) ≠ d := by
  intro hl
  have hn : n ≠ 0 := h.2.ne'
  have h19sq : ¬ 19 ^ 2 ∣ n := fun hd => by
    have h128 := (hadm1 19 ((hS 19).mpr ⟨by norm_num, by norm_num, hd⟩)).1
    omega
  have f19 : n.factorization 19 = 1 := simple_fact hn (by norm_num) h19 h19sq
  have hts := two_sources h (p := 19) (q := z) (c := 5) (by norm_num) hz (Ne.symm hz19) h19 hzn
    (by rw [f19]; norm_num) (hcd.trans (pow_layer hl))
  have hcop : Nat.Coprime (5 * 5) 2 := by norm_num
  have h25 : 5 * 5 ∣ n := hcop.dvd_of_dvd_mul_left hts
  have h128 := (hadm1 5 ((hS 5).mpr ⟨by norm_num, by norm_num, by rw [pow_two]; exact h25⟩)).1
  omega

-- Every repeated odd prime is at least 2626.
theorem kernel_floor {S : Finset ℕ} (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hc2 : 2 ≤ S.card) : ∀ z ∈ S, 2626 ≤ z := by
  intro z hz
  have h1 : ∏ w ∈ ({z} : Finset ℕ), (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_le_prod_of_subset_of_one_le
      (f := fun w : ℕ => ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)))
      (Finset.singleton_subset_iff.mpr hz)
      (fun w hw => by
        have hwS : w ∈ S := (Finset.mem_singleton.mp hw) ▸ hz
        have hw1 : (128 : ℚ) ≤ w := by exact_mod_cast (hadm1 w hwS).1
        have hwk : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm1 w hwS).2
        exact div_nonneg (by linarith) (by linarith))
      (fun w hw _ => by
        have hwk : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm1 w hw).2
        have hk0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
        rw [one_le_div (by linarith)]
        linarith)
  rw [Finset.prod_singleton] at h1
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := h1.trans hadm2
  have hzk : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
  have hc2q : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hc2
  rw [div_le_iff₀ (by linarith)] at hle
  have h2625 : (2625 : ℚ) < (z : ℚ) := by linarith
  have h2625n : 2625 < z := by exact_mod_cast h2625
  omega

theorem pow8_dvd {n z : ℕ} (hn : n ≠ 0) (hz : z.Prime) (hzn : z ∣ n)
    (k0 : n.factorization z % 2 ≠ 1) (k1 : n.factorization z % 4 ≠ 2) (k2 : n.factorization z % 8 ≠ 4) :
    8 ∣ n.factorization z ∧ z ^ 8 ∣ n := by
  have pos := hz.factorization_pos_of_dvd hn hzn
  have h8 : 8 ∣ n.factorization z := by omega
  exact ⟨h8, (hz.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩

-- The larger prime of F_6.
theorem r_facts {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hr : 67280421310721 ∣ n) :
    8 ∣ n.factorization 67280421310721 ∧ 67280421310721 ^ 8 ∣ n ∧
    n.factorization 67280421310721 % 32 ≠ 16 ∧ n.factorization 67280421310721 % 128 ≠ 64 := by
  have k0 : n.factorization 67280421310721 % 2 ≠ 1 := wl_layer h hw prime_67280421310721 hr (c := 109) (d := 1) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k1 : n.factorization 67280421310721 % 4 ≠ 2 := wl_layer h hw prime_67280421310721 hr (c := 13) (d := 2) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k2 : n.factorization 67280421310721 % 8 ≠ 4 := wl_layer h hw prime_67280421310721 hr (c := 17) (d := 4) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k4 : n.factorization 67280421310721 % 32 ≠ 16 := wl_layer h hw prime_67280421310721 hr (c := 449) (d := 16) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k6 : n.factorization 67280421310721 % 128 ≠ 64 := wl_layer h hw prime_67280421310721 hr (c := 257) (d := 64) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨h8, hp⟩ := pow8_dvd h.2.ne' prime_67280421310721 hr k0 k1 k2
  exact ⟨h8, hp, k4, k6⟩

-- The prime 137089 = (274177 + 1) / 2, when repeated.
theorem t_facts {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h19 : 19 ∣ n) (ht : 137089 ∣ n) :
    8 ∣ n.factorization 137089 ∧ 137089 ^ 8 ∣ n ∧
    n.factorization 137089 % 32 ≠ 16 ∧ n.factorization 137089 % 256 ≠ 128 := by
  have pt : Nat.Prime 137089 := by norm_num
  have k0 : n.factorization 137089 % 2 ≠ 1 :=
    five_layer h hS hadm1 h19 pt (by norm_num) ht (d := 1) (by decide)
  have k1 : n.factorization 137089 % 4 ≠ 2 := wl_layer h hw pt ht (c := 109) (d := 2) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k2 : n.factorization 137089 % 8 ≠ 4 := wl_layer h hw pt ht (c := 313) (d := 4) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k4 : n.factorization 137089 % 32 ≠ 16 := wl_layer h hw pt ht (c := 97) (d := 16) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k7 : n.factorization 137089 % 256 ≠ 128 := wl_layer h hw pt ht (c := 257) (d := 128) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨h8, hp⟩ := pow8_dvd h.2.ne' pt ht k0 k1 k2
  exact ⟨h8, hp, k4, k7⟩

-- The smaller prime of F_6, when 137089 is not repeated.
set_option maxHeartbeats 1600000 in
theorem f_facts {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 2626 ≤ z)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h19 : 19 ∣ n) (hf : 274177 ∣ n) (hnt : ¬ 137089 ^ 2 ∣ n) :
    8 ∣ n.factorization 274177 ∧ 274177 ^ 8 ∣ n ∧
    n.factorization 274177 % 32 ≠ 16 ∧ n.factorization 274177 % 64 ≠ 32 ∧
    n.factorization 274177 % 128 ≠ 64 := by
  have hn : n ≠ 0 := h.2.ne'
  have pf : Nat.Prime 274177 := by norm_num
  have pt : Nat.Prime 137089 := by norm_num
  have k0 : n.factorization 274177 % 2 ≠ 1 := by
    intro hl
    have ht : 137089 ∣ n := layer_dvd h pf hf pt (by norm_num) (d := 1) (by decide) hl
    have ft : n.factorization 137089 = 1 := simple_fact hn pt ht hnt
    have k := five_layer h hS hadm1 h19 pt (by norm_num) ht (d := 1) (by decide)
    omega
  have k1 : n.factorization 274177 % 4 ≠ 2 :=
    five_layer h hS hadm1 h19 pf (by norm_num) hf (d := 2) (by decide)
  have k2 : n.factorization 274177 % 8 ≠ 4 := by
    intro hl
    have p2617 : Nat.Prime 2617 := by norm_num
    have hd : 2617 ∣ n := layer_dvd h pf hf p2617 (by norm_num) (d := 4) (by decide) hl
    by_cases hsq : 2617 ^ 2 ∣ n
    · have hge := hfloor 2617 ((hS 2617).mpr ⟨p2617, by norm_num, hsq⟩)
      exact absurd hge (by norm_num)
    · have f1 : n.factorization 2617 = 1 := simple_fact hn p2617 hd hsq
      have hu := ufactor_dvd h p2617 hd
      rw [f1] at hu
      have h11 : 11 ∣ n := odd_prime_dvd (by norm_num) (by norm_num)
        ((show 11 ∣ 2617 ^ 1 + 1 by decide).trans hu)
      rcases hw 11 (by norm_num) h11 (by norm_num) with e | e | e | e | e | e | e | e <;>
        exact absurd e (by norm_num)
  have k4 : n.factorization 274177 % 32 ≠ 16 := wl_layer h hw pf hf (c := 97) (d := 16) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k5 : n.factorization 274177 % 64 ≠ 32 := wl_layer h hw pf hf (c := 193) (d := 32) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k6 : n.factorization 274177 % 128 ≠ 64 := wl_layer h hw pf hf (c := 257) (d := 64) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨h8, hp⟩ := pow8_dvd hn pf hf k0 k1 k2
  exact ⟨h8, hp, k4, k5, k6⟩

-- Branch: 137089 is a repeated prime of n, to the power 8 at least.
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
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 128 = 64 →
    274177 ∣ n → 67280421310721 ∣ n →
    (∀ z ∈ S, 2626 ≤ z) →
    8 ∣ n.factorization 67280421310721 → 67280421310721 ^ 8 ∣ n →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    8 ∣ n.factorization 137089 → 137089 ^ 8 ∣ n →
    n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
    padicValNat 2 n ≤ A

-- Branch: 137089 is not repeated, and 274177 is a repeated prime of n, to the power 8 at least.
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
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 128 = 64 →
    274177 ∣ n → 67280421310721 ∣ n →
    (∀ z ∈ S, 2626 ≤ z) →
    8 ∣ n.factorization 67280421310721 → 67280421310721 ^ 8 ∣ n →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    ¬ 137089 ^ 2 ∣ n →
    8 ∣ n.factorization 274177 → 274177 ^ 8 ∣ n →
    n.factorization 274177 % 32 ≠ 16 → n.factorization 274177 % 64 ≠ 32 →
    n.factorization 274177 % 128 ≠ 64 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hw h607 h223 n3967 h48 hthick
    hc2 hc44 h128 hf hr _
  have hfloor := kernel_floor hadm1 hadm2 hc2
  obtain ⟨r8, rp, r32, r128⟩ := r_facts h hw hr
  by_cases ht2 : 137089 ^ 2 ∣ n
  · have ht : 137089 ∣ n := (dvd_pow_self 137089 two_ne_zero).trans ht2
    obtain ⟨t8, tp, t32, t256⟩ := t_facts h hS hadm1 hw h19 ht
    exact (hA n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hw h607 h223 n3967 h48 hthick
      hc2 hc44 h128 hf hr hfloor r8 rp r32 r128 t8 tp t32 t256).trans (le_max_left A B)
  · obtain ⟨f8, fp, f32, f64, f128⟩ := f_facts h hS hadm1 hfloor hw h19 hf ht2
    exact (hB n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hw h607 h223 n3967 h48 hthick
      hc2 hc44 h128 hf hr hfloor r8 rp r32 r128 ht2 f8 fp f32 f64 f128).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1
