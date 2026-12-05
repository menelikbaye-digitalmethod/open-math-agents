import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3

Proves hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1
unconditionally with bound A = 0.

In branch H3 (7933, 63463, 524287, 1048573 simple; 8191, 19423, 131071 not simple; every kernel
prime at least 25000; every simple prime below 18507 in the known 9-prime odd set):
1. Any simple prime parent of 1048573 is at least 2147477503.
2. Every simple prime c >= 18507 satisfies 3 does not divide c, 3 does not divide c + 1, 5 does
   not divide c, and 5 does not divide c + 1, leaving c mod 15 in {1, 7, 13}. When c mod 15 = 13,
   both 2c - 1 (divisible by 5) and 4c - 1 (divisible by 3) are composite, so any parent p of c
   satisfies p >= 8c - 1, sharpening its tree weight to (4c + 4)/(4c - 1). When c mod 15 = 7, any
   parent p = 2c - 1 has p mod 15 = 13, sharpening the weight at c to (8c + 8)/(8c - 5).
3. Applying these mod-15 weights to each N-leaf fiber q = 2^k u - 1 reduces the per-unit leaf
   coefficient from 4/3 = 1.3333... below 129/100 = 1.29 across all residue classes of u mod 15,
   pushing the total product in the master weight inequality strictly below 2 (to 1.99999794).
-/

namespace OMA.P_Erdos1052_H2R1H3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18

/-- Mod-15 sharpened default tree weight for primes at least 18507. -/
def β_base (p : ℕ) : ℚ :=
  if p % 15 = 13 then (4 * (p : ℚ) + 4) / (4 * (p : ℚ) - 1)
  else if p % 15 = 7 then (8 * (p : ℚ) + 8) / (8 * (p : ℚ) - 5)
  else ((p : ℚ) + 1) / ((p : ℚ) - 1)

theorem β_base_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ β_base p ∧ β_base p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold β_base
  split_ifs with h13 h7
  · constructor
    · rw [one_add_div (by positivity), div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  · constructor
    · rw [one_add_div (by positivity), div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  · exact ⟨one_add_le_B hp, le_refl _⟩

theorem prime_63463 : Nat.Prime 63463 := by norm_num
theorem prime_524287 : Nat.Prime 524287 := by norm_num
theorem prime_1048573 : Nat.Prime 1048573 := by norm_num

theorem eight_mul_sub_one_le_parent {c p : ℕ} (hc_prime : c.Prime) (hc2 : c ≠ 2)
    (hc_ge : 18507 ≤ c) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) (T3 : 3 ∣ p + 1 → p = 5) (hc3 : c % 3 = 1) (hp_ne : p ≠ 2 * c - 1) :
    8 * c - 1 ≤ p := by
  have hcop : Nat.Coprime 2 c :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2c =>
      hc2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hc_prime).mp h2c).symm
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 hcop hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    rcases e with _ | _ | e
    · exfalso
      apply hp_ne
      omega
    · exfalso
      have h3p : 3 ∣ p := by omega
      have hp3 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h3p
      omega
    · have h4 : 2 ^ 2 ≤ 2 ^ (e + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : 2 * c * 4 ≤ 2 * c * 2 ^ (e + 1 + 1) := Nat.mul_le_mul_left _ h4
      omega
  · by_cases hm3 : m = 3
    · subst hm3
      have h3d : 3 ∣ p + 1 := ⟨2 * c * 2 ^ e, by rw [hj]; ring⟩
      have hp5 := T3 h3d
      have hge : 2 * c * 3 ≤ p + 1 := by
        rw [hj]
        exact Nat.mul_le_mul_left (2 * c) (Nat.le_mul_of_pos_left 3 he0)
      omega
    · have hm5 : 5 ≤ m := by
        obtain ⟨k, rfl⟩ := hmo
        omega
      have hge : 2 * c * 5 ≤ p + 1 := by
        rw [hj]
        exact Nat.mul_le_mul_left (2 * c) (le_trans hm5 (Nat.le_mul_of_pos_left m he0))
      omega

theorem step_eight {c p : ℕ} (hc : 2 ≤ c) (hge : 8 * c - 1 ≤ p) {bp : ℚ}
    (hbp : bp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) :
    (1 + 1 / (c : ℚ)) * bp ≤ (4 * (c : ℚ) + 4) / (4 * (c : ℚ) - 1) := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hpq : 8 * (c : ℚ) - 1 ≤ p := by
    have h1 : (8 * c - 1 : ℕ) ≤ p := hge
    have h2 : ((8 * c - 1 : ℕ) : ℚ) ≤ p := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega), Nat.cast_mul] at h2
    simpa using h2
  have hB : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 4 * (c : ℚ) / (4 * (c : ℚ) - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h0 : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  calc (1 + 1 / (c : ℚ)) * bp
      ≤ (1 + 1 / (c : ℚ)) * (4 * (c : ℚ) / (4 * (c : ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left (hbp.trans hB) h0
    _ = (4 * (c : ℚ) + 4) / (4 * (c : ℚ) - 1) := by
        rw [one_add_div (by positivity), div_mul_div_comm,
          div_eq_div_iff (by nlinarith) (by linarith)]
        ring

/-- Parent of 1048573 under gap >= 13947 is at least 2147477503. -/
theorem T1048573_13947 {p : ℕ} (hp : p.Prime) (hd : 1048573 ∣ p + 1)
    (hsq : ¬ 1048573 * 1048573 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 1048573 ∨ 13947 ≤ r) :
    2147477503 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 10 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 10 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 1048573 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 419429) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 1398097) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 7) (b := 1198369) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 5592389) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 6710867) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 22369557) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 13) (b := 10324411) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 89478229) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 107373875) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 357912917) (by norm_num) (by norm_num) (by norm_num))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 1048573 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with h | h
    · subst h; exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

/-- One fiber (fixed odd part u >= 25000, gcd(u, 15) = 1) of leaves q = 2^k u - 1 under β_base. -/
theorem fiber15 {u : ℕ} (hu : 25000 ≤ u) (hu3 : u % 3 ≠ 0) (hu5 : u % 5 ≠ 0) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q % 5 ≠ 0 ∧ (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, β_base q ≤ 1 + 129 / 100 * (1 / (u : ℚ)) := by
  have hq_ge2 : ∀ q ∈ Q, 2 ≤ q := by
    intro q hq
    obtain ⟨_, _, k, hk, he⟩ := hQ q hq
    have h1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h2 : 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right u h1
    omega
  have hq4 : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1 := by
    intro q hq q' hq' hlt
    obtain ⟨_, h3, k, _, he⟩ := hQ q hq
    obtain ⟨_, h3', k', _, he'⟩ := hQ q' hq'
    have hkk : k < k' := by
      by_contra hcon
      have hpow : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ hpow
      omega
    by_cases h1 : k' = k + 1
    · subst h1
      rw [pow_succ] at he'
      have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
      omega
    · have hpow : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : 2 ^ (k + 2) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ hpow
      have e : 2 ^ (k + 2) * u = 4 * (2 ^ k * u) := by ring
      omega
  have huq : (25000 : ℚ) ≤ u := by exact_mod_cast hu
  set w : ℚ := 1 / (u : ℚ)
  have hw0 : 0 ≤ w := by positivity
  have hw_le : w ≤ 1 / 25000 := one_div_le_one_div_of_le (by norm_num) huq
  have huw : (u : ℚ) * w = 1 := mul_one_div_cancel (by positivity)
  by_cases h1 : u % 3 = 1
  · by_cases h5 : u % 5 = 1
    · -- Worst residue u = 1 mod 15: peel off q1 = 2u - 1 and q3 = 8u - 1, quad_tail from 32u.
      set q1 := 2 * u - 1
      set q3 := 8 * u - 1
      set Q2 := (Q.erase q1).erase q3
      have hQ2_sub : Q2 ⊆ Q := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hQ2_ge : ∀ q ∈ Q2, 32 * u ≤ q + 1 := by
        intro q hq
        have hne3 : q ≠ q3 := (Finset.mem_erase.mp hq).1
        have hne1 : q ≠ q1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
        obtain ⟨_, h3m, k, hk, he⟩ := hQ q (hQ2_sub hq)
        have hk5 : 5 ≤ k := by
          by_contra hlt5
          interval_cases k
          · exact hne1 (by omega)
          · omega
          · exact hne3 (by omega)
          · omega
        have hpow : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk5
        have hmul : 32 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right u hpow
        omega
      have htail : ∏ q ∈ Q2, β_base q ≤ 1 + 84 / 1000 * w := by
        have hle1 : ∏ q ∈ Q2, β_base q ≤ ∏ q ∈ Q2, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_le_prod
            (fun q hq => by
              have := (β_base_bounds (hq_ge2 q (hQ2_sub hq))).1
              have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
              linarith)
            (fun q hq => (β_base_bounds (hq_ge2 q (hQ2_sub hq))).2)
        have hqt := quad_tail Q2.card Q2 (32 * u) rfl (by omega) hQ2_ge
          (fun x hx y hy => hq4 x (hQ2_sub hx) y (hQ2_sub hy))
        refine hle1.trans (hqt.trans ?_)
        push_cast
        have hden : (0 : ℚ) < 3 * (32 * (u : ℚ)) - 8 := by linarith
        rw [div_le_iff₀ hden]
        nlinarith
      have hq3_bound : (if q3 ∈ Q.erase q1 then β_base q3 else 1) ≤ 1 + 204 / 1000 * w := by
        split_ifs with hm3
        · have hq3_eq : q3 = 8 * u - 1 := rfl
          have hq3_mod : q3 % 15 = 7 := by omega
          have hq3_ne13 : q3 % 15 ≠ 13 := by omega
          have hb3 : β_base q3 = (8 * (q3 : ℚ) + 8) / (8 * (q3 : ℚ) - 5) := by
            unfold β_base
            rw [if_neg hq3_ne13, if_pos hq3_mod]
          have hq3_cast : (q3 : ℚ) = 8 * (u : ℚ) - 1 := by
            dsimp only [q3]
            rw [Nat.cast_sub (by omega), Nat.cast_mul]
            norm_num
          rw [hb3, hq3_cast, div_le_iff₀ (by linarith)]
          nlinarith
        · linarith
      have hq1_bound : (if q1 ∈ Q then β_base q1 else 1) ≤ 1 + 1001 / 1000 * w := by
        split_ifs with hm1
        · have hle := (β_base_bounds (hq_ge2 q1 hm1)).2
          have hq1_cast : (q1 : ℚ) = 2 * (u : ℚ) - 1 := by
            dsimp only [q1]
            rw [Nat.cast_sub (by omega), Nat.cast_mul]
            norm_num
          refine hle.trans ?_
          rw [hq1_cast, div_le_iff₀ (by linarith)]
          nlinarith
        · linarith
      have hprod_Q1 : ∏ q ∈ Q.erase q1, β_base q =
          (if q3 ∈ Q.erase q1 then β_base q3 else 1) * ∏ q ∈ Q2, β_base q := by
        by_cases hm3 : q3 ∈ Q.erase q1
        · rw [if_pos hm3, ← Finset.mul_prod_erase (Q.erase q1) β_base hm3]
        · dsimp only [Q2]
          rw [if_neg hm3, one_mul, Finset.erase_eq_of_notMem hm3]
      have hprod_Q : ∏ q ∈ Q, β_base q =
          (if q1 ∈ Q then β_base q1 else 1) * ∏ q ∈ Q.erase q1, β_base q := by
        by_cases hm1 : q1 ∈ Q
        · rw [if_pos hm1, ← Finset.mul_prod_erase Q β_base hm1]
        · rw [if_neg hm1, one_mul, Finset.erase_eq_of_notMem hm1]
      have hQ2_nn : 0 ≤ ∏ q ∈ Q2, β_base q :=
        Finset.prod_nonneg fun q hq => by
          have := (β_base_bounds (hq_ge2 q (hQ2_sub hq))).1
          have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
          linarith
      have hq3_nn : 0 ≤ (if q3 ∈ Q.erase q1 then β_base q3 else 1) := by
        split_ifs with hm3
        · have := (β_base_bounds (hq_ge2 q3 (Finset.mem_of_mem_erase hm3))).1
          have : (0 : ℚ) ≤ 1 / (q3 : ℚ) := by positivity
          linarith
        · norm_num
      have hstepA : ∏ q ∈ Q.erase q1, β_base q ≤
          (1 + 204 / 1000 * w) * (1 + 84 / 1000 * w) := by
        rw [hprod_Q1]
        exact mul_le_mul hq3_bound htail hQ2_nn (by positivity)
      have hstepA' : (1 + 204 / 1000 * w) * (1 + 84 / 1000 * w) ≤ 1 + 2881 / 10000 * w := by
        nlinarith
      have hQ1_nn : 0 ≤ ∏ q ∈ Q.erase q1, β_base q := by
        rw [hprod_Q1]
        exact mul_nonneg hq3_nn hQ2_nn
      have hstepB : ∏ q ∈ Q, β_base q ≤
          (1 + 1001 / 1000 * w) * (1 + 2881 / 10000 * w) := by
        rw [hprod_Q]
        exact mul_le_mul hq1_bound (hstepA.trans hstepA') hQ1_nn (by positivity)
      refine hstepB.trans ?_
      nlinarith
    · -- u % 3 = 1 and u % 5 in {2, 3, 4}: peel off q1 = 2u - 1, quad_tail from 8u.
      set q1 := 2 * u - 1
      set Q1 := Q.erase q1
      have hQ1_sub : Q1 ⊆ Q := Finset.erase_subset _ _
      have hQ1_ge : ∀ q ∈ Q1, 8 * u ≤ q + 1 := by
        intro q hq
        have hne1 : q ≠ q1 := (Finset.mem_erase.mp hq).1
        obtain ⟨_, h3m, k, hk, he⟩ := hQ q (hQ1_sub hq)
        have hk3 : 3 ≤ k := by
          by_contra hlt3
          interval_cases k
          · exact hne1 (by omega)
          · omega
        have hpow : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
        have hmul : 8 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right u hpow
        omega
      have htail : ∏ q ∈ Q1, β_base q ≤ 1 + 334 / 1000 * w := by
        have hle1 : ∏ q ∈ Q1, β_base q ≤ ∏ q ∈ Q1, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_le_prod
            (fun q hq => by
              have := (β_base_bounds (hq_ge2 q (hQ1_sub hq))).1
              have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
              linarith)
            (fun q hq => (β_base_bounds (hq_ge2 q (hQ1_sub hq))).2)
        have hqt := quad_tail Q1.card Q1 (8 * u) rfl (by omega) hQ1_ge
          (fun x hx y hy => hq4 x (hQ1_sub hx) y (hQ1_sub hy))
        refine hle1.trans (hqt.trans ?_)
        push_cast
        have hden : (0 : ℚ) < 3 * (8 * (u : ℚ)) - 8 := by linarith
        rw [div_le_iff₀ hden]
        nlinarith
      have hq1_bound : (if q1 ∈ Q then β_base q1 else 1) ≤ 1 + 813 / 1000 * w := by
        split_ifs with hm1
        · have hq1_5 : (2 * u - 1) % 5 ≠ 0 := (hQ q1 hm1).1
          have hq1_cast : (q1 : ℚ) = 2 * (u : ℚ) - 1 := by
            dsimp only [q1]
            rw [Nat.cast_sub (by omega), Nat.cast_mul]
            norm_num
          by_cases hu5_2 : u % 5 = 2
          · have h13 : (2 * u - 1) % 15 = 13 := by omega
            have hb1 : β_base q1 = (4 * (q1 : ℚ) + 4) / (4 * (q1 : ℚ) - 1) := by
              dsimp only [q1]; unfold β_base; rw [if_pos h13]
            rw [hb1, hq1_cast, div_le_iff₀ (by linarith)]
            nlinarith
          · have hu5_4 : u % 5 = 4 := by omega
            have h7 : (2 * u - 1) % 15 = 7 := by omega
            have hne13 : (2 * u - 1) % 15 ≠ 13 := by omega
            have hb1 : β_base q1 = (8 * (q1 : ℚ) + 8) / (8 * (q1 : ℚ) - 5) := by
              dsimp only [q1]; unfold β_base; rw [if_neg hne13, if_pos h7]
            rw [hb1, hq1_cast, div_le_iff₀ (by linarith)]
            nlinarith
        · linarith
      have hprod_Q : ∏ q ∈ Q, β_base q =
          (if q1 ∈ Q then β_base q1 else 1) * ∏ q ∈ Q1, β_base q := by
        by_cases hm1 : q1 ∈ Q
        · rw [if_pos hm1, ← Finset.mul_prod_erase Q β_base hm1]
        · dsimp only [Q1]
          rw [if_neg hm1, one_mul, Finset.erase_eq_of_notMem hm1]
      have hQ1_nn : 0 ≤ ∏ q ∈ Q1, β_base q :=
        Finset.prod_nonneg fun q hq => by
          have := (β_base_bounds (hq_ge2 q (hQ1_sub hq))).1
          have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
          linarith
      have hstep : ∏ q ∈ Q, β_base q ≤
          (1 + 813 / 1000 * w) * (1 + 334 / 1000 * w) := by
        rw [hprod_Q]
        exact mul_le_mul hq1_bound htail hQ1_nn (by positivity)
      refine hstep.trans ?_
      nlinarith
  · -- u % 3 = 2: standard fiber3 already gives 1 + 2 / (3u - 2) <= 1 + 1.29 / u.
    have hle1 : ∏ q ∈ Q, β_base q ≤ ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun q hq => by
          have := (β_base_bounds (hq_ge2 q hq)).1
          have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
          linarith)
        (fun q hq => (β_base_bounds (hq_ge2 q hq)).2)
    have hf3 := fiber3 (by omega : 3 ≤ u) hu3 Q (fun q hq => ⟨(hQ q hq).2.1, (hQ q hq).2.2⟩)
    rw [if_neg h1] at hf3
    refine hle1.trans (hf3.trans ?_)
    have hden : (0 : ℚ) < 3 * (u : ℚ) - 2 := by linarith
    have hsub : 2 / (3 * (u : ℚ) - 2) ≤ 129 / 100 * w := by
      rw [div_le_iff₀ hden]
      nlinarith
    linarith

/-- Product of β_base over all N-leaves under thin kernel Y <= 5001/5000. -/
theorem nleaf15 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 25000 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) (L : Finset ℕ)
    (hL : ∀ q ∈ L, q % 5 ≠ 0 ∧ 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
      (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, β_base q ≤ 1 / (1 - 129 / 100 * (1 / 24999)) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨_, h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have hU_props : ∀ u ∈ U, 25000 ≤ u ∧ u % 3 ≠ 0 ∧ u % 5 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, _, _⟩ := hu q hq
    obtain ⟨_, _, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    have hmin_mem := hr _ (Nat.minFac_prime hne1) (Nat.minFac_dvd u)
    have hmin_ge := (hN _ hmin_mem).2
    have hmin_le := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    refine ⟨by omega, fun h30 => ?_, fun h50 => ?_, h0, hne1, hr⟩
    · have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2; omega
    · have := (hN 5 (hr 5 (by norm_num) (Nat.dvd_of_mod_eq_zero h50))).2; omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ 129 / 100 * (1 / (u : ℚ)) := fun u _ => by positivity
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + 129 / 100 * (1 / (u : ℚ)))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨_, h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx2 : 2 ≤ x := by
      by_cases hx1 : x = 1
      · subst hx1
        have := (hL 1 (Finset.mem_filter.mp hx).1).2.2.2.1
        norm_num at this
      · omega
    have := (β_base_bounds hx2).1
    have : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  · obtain ⟨hu25, hu3, hu5, _⟩ := hU_props u hu'
    exact fiber15 hu25 hu3 hu5 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, _, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).1, (hL q hqL).2.2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ : ∑ u ∈ U, 1 / (u : ℚ) ≤ 1 / 24999 := by
    have h1U : 1 ∉ U := fun h => (hU_props 1 h).2.2.2.2.1 rfl
    have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le; omega)⟩
      · exact ⟨(hU_props u hu').2.2.2.1, (hU_props u hu').2.2.2.2.2⟩)
    rw [Finset.sum_insert h1U] at hs
    simp only [Nat.cast_one, div_one] at hs
    have hp := prod_recip_25000 (fun z hz => (hN z hz).2) hY5
    linarith
  have hsum_x : ∑ u ∈ U, (129 / 100 * (1 / (u : ℚ))) ≤ 129 / 100 * (1 / 24999) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hσ (by norm_num)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => 129 / 100 * (1 / (u : ℚ))) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + 129 / 100 * (1 / (u : ℚ))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by norm_num)]
  have hcmp : (1 : ℚ) - 129 / 100 * (1 / 24999) ≤
      1 - ∑ u ∈ U, (129 / 100 * (1 / (u : ℚ))) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

/-- Master inequality using β_base on N-leaves. -/
theorem masterU_48_mod15 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hB15 : ∀ q ∈ P, 49999 ≤ q → β q ≤ β_base q)
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 281474976710657 / 281474976710656 * (β 3 * β 7 * β 31 * β 127) *
      (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - 129 / 100 * (1 / 24999)))) < 2) :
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
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  set D : ℚ := 129 / 100 * (1 / 24999)
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    have hq_big : ∀ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), 49999 ≤ q := by
      intro q hq
      obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
      have hqP := hP q (hLP q hqL)
      have h2 : 2 ∣ q + 1 := by
        rcases hqP.1.eq_two_or_odd with h | h
        · exact absurd h hqP.2
        · omega
      have hN0 : q + 1 ≠ 0 := by omega
      set u := (q + 1) / 2 ^ (q + 1).factorization 2
      have hu0 : u ≠ 0 := (Nat.ordCompl_pos 2 hN0).ne'
      have hodd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hN0
      have hk : 1 ≤ (q + 1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd hN0 h2
      have he : q + 1 = 2 ^ (q + 1).factorization 2 * u :=
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm
      have hdvd : u ∣ q + 1 := Nat.ordCompl_dvd (q + 1) 2
      have hmin_mem : u.minFac ∈ N := hleaf q hqL u.minFac (Nat.minFac_prime hne)
        (fun h2' => hodd (h2' ▸ Nat.minFac_dvd u)) ((Nat.minFac_dvd u).trans hdvd)
      have hmin_ge := hN25 u.minFac hmin_mem
      have hmin_le := Nat.minFac_le (Nat.pos_of_ne_zero hu0)
      have hpow : 2 ^ 1 ≤ 2 ^ (q + 1).factorization 2 := Nat.pow_le_pow_right (by norm_num) hk
      have hmul : 2 * 25000 ≤ 2 ^ (q + 1).factorization 2 * u :=
        Nat.mul_le_mul hpow (by omega)
      omega
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => hB15 q (hLP q (Finset.mem_filter.mp hq).1) (hq_big q hq))).trans ?_
    refine nleaf15 (fun z hz => ⟨(hN z hz).1, hN25 z hz⟩) hY5 _ (fun q hq => ?_)
    have h49 := hq_big q hq
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have hq5 : q % 5 ≠ 0 := fun h50 => by
      have h5q := (Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp (Nat.dvd_of_mod_eq_zero h50)
      omega
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have hp5 := T3 q (hLP q hqL) h3
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hp3 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3
      omega
    exact ⟨hq5, h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := by dsimp only [D]; norm_num
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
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
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 281474976710657 / 281474976710656 := by
    have h2 : (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hinv : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 48 := one_div_le_one_div_of_le (by positivity) h2
    have h48 : (2 : ℚ) ^ 48 = 281474976710656 := by norm_num
    rw [h48] at hinv
    linarith
  have hP0 : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
  have hP_le : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) :=
    hpath.trans hprodL
  have hstep1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
      281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000)) :=
    mul_le_mul hT hKr (div_nonneg (Nat.cast_nonneg _) hKq.le) (by norm_num)
  have hstep2 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000))) *
        ((1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
          (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) :=
    mul_le_mul hstep1 hP_le hP0 (by norm_num)
  dsimp only [D] at hstep2
  linarith

/-- Contradiction on leaf H3. -/
theorem node_H3_dead {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hPN : ∀ p ∈ P, p ∉ N)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h7933 : 7933 ∈ P)
    (h63463 : 63463 ∈ P) (h524287 : 524287 ∈ P) (h1048573 : 1048573 ∈ P)
    (h8191 : 8191 ∉ P) (h19423 : 19423 ∉ P) (h131071 : 131071 ∉ P)
    (hgap18 : ∀ q ∈ P, q < 18507 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by have := hs 127 h (by norm_num); omega
  have h3967N : 3967 ∉ N := fun h => by have := hN25 3967 h; omega
  have h7933N : 7933 ∉ N := fun h => by have := hN25 7933 h; omega
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3967 h3967 hd (by norm_num)
  have T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933 := fun p hp hd =>
    S2 3967 (by norm_num) (by norm_num) h3967N p hp 7933 h7933 hd (by norm_num)
  have T7933 : ∀ p ∈ P, 7933 ∣ p + 1 → p = 63463 := fun p hp hd =>
    S2 7933 (by norm_num) (by norm_num) h7933N p hp 63463 h63463 hd (by norm_num)
  have T524 : ∀ p ∈ P, 524287 ∣ p + 1 → p = 1048573 := fun p hp hd =>
    S2 524287 (hP 524287 h524287).1 (by norm_num) (hPN 524287 h524287) p hp 1048573 h1048573 hd
      (by norm_num)
  have gap := gap9 hP hN hK hKK1 E m3 m5 m7 m19 m31 h223 h607 h3967 h7933
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      25000 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
        r = 3967 ∨ r = 7933 ∨ 13947 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hN25 r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      by_cases e3967 : r = 3967; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3967)))))))
      by_cases e7933 : r = 7933; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e7933))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e7933)))))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16931658 / 16931656)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (16931658 / 16931656))) else
      if p = 19 then 20 / 19 * (608 / 607 * (16931658 / 16931656)) else
      if p = 607 then 608 / 607 * (16931658 / 16931656) else
      if p = 7 then 8 / 7 * (224 / 223 * (6220362 / 6220360)) else
      if p = 223 then 224 / 223 * (6220362 / 6220360) else
      if p = 31 then 32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920)))) else
      if p = 3967 then 3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920))) else
      if p = 7933 then 7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920)) else
      if p = 63463 then 63464 / 63463 * (1770236922 / 1770236920) else
      if p = 127 then 1 else
      if p = 8191 then 1 else
      if p = 131071 then 1 else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048573 * (2147477504 / 2147477502)) else
      if p = 1048573 then 1048574 / 1048573 * (2147477504 / 2147477502) else
      β_base p := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16931658 / 16931656)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (16931658 / 16931656))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (16931658 / 16931656)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (16931658 / 16931656) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (6220362 / 6220360)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (6220362 / 6220360) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920)))) := by rw [hβ]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920))) := by rw [hβ]; norm_num
  have b7933 : β 7933 = 7934 / 7933 * (63464 / 63463 * (1770236922 / 1770236920)) := by rw [hβ]; norm_num
  have b63463 : β 63463 = 63464 / 63463 * (1770236922 / 1770236920) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 1 := by rw [hβ]; norm_num
  have b131071 : β 131071 = 1 := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048573 * (2147477504 / 2147477502)) := by rw [hβ]; norm_num
  have b1048573 : β 1048573 = 1048574 / 1048573 * (2147477504 / 2147477502) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 3967 →
      c ≠ 7933 → c ≠ 63463 → c ≠ 127 → c ≠ 8191 → c ≠ 131071 → c ≠ 524287 → c ≠ 1048573 →
      β c = β_base c :=
    fun c e3 e5 e19 e607 e7 e223 e31 e3967 e7933 e63463 e127 e8191 e131 e524 e104 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e3967, if_neg e7933, if_neg e63463, if_neg e127, if_neg e8191, if_neg e131,
        if_neg e524, if_neg e104]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e3967 : p = 3967; · subst e3967; rw [b3967]; norm_num
    by_cases e7933 : p = 7933; · subst e7933; rw [b7933]; norm_num
    by_cases e63463 : p = 63463; · subst e63463; rw [b63463]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191; · subst e8191; exact absurd hp h8191
    by_cases e131 : p = 131071; · subst e131; exact absurd hp h131071
    by_cases e524 : p = 524287; · subst e524; rw [b524287]; norm_num
    by_cases e104 : p = 1048573; · subst e104; rw [b1048573]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e3967 e7933 e63463 e127 e8191 e131 e524 e104]
    exact β_base_bounds (hP p hp).1.two_le
  have hB15 : ∀ q ∈ P, 49999 ≤ q → β q ≤ β_base q := by
    intro q hq hq49
    by_cases e63463 : q = 63463; · subst e63463; rw [b63463, β_base]; norm_num
    by_cases e131 : q = 131071; · subst e131; exact absurd hq h131071
    by_cases e524 : q = 524287; · subst e524; rw [b524287, β_base]; norm_num
    by_cases e104 : q = 1048573; · subst e104; rw [b1048573, β_base]; norm_num
    rw [bd q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) e63463 (by omega) (by omega) e131 e524 e104]
  refine masterU_48_mod15 hP hN hK hKr hN25 hY5 E hm T3 β hB hB15 ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 16931657 ≤ p := T607_13947 (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            by_cases e3967 : r = 3967
            · subst e3967; obtain rfl := T3967 p hp hrd; norm_num at hd
            by_cases e7933 : r = 7933
            · subst e7933; obtain rfl := T7933 p hp hrd; norm_num at hd
            · omega)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h19423 (h ▸ hp))
      rw [b607]
      exact step_ge (t := 16931657) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 6220361 ≤ p := T223_13947 (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            by_cases e3967 : r = 3967
            · subst e3967; obtain rfl := T3967 p hp hrd; norm_num at hd
            · omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
      rw [b223]
      exact step_ge (t := 6220361) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31; · subst e31; obtain rfl : p = 3967 := T31 p hp hd; rw [b31, b3967]; norm_num
    by_cases e3967 : c = 3967; · subst e3967; obtain rfl : p = 7933 := T3967 p hp hd; rw [b3967, b7933]; norm_num
    by_cases e7933 : c = 7933; · subst e7933; obtain rfl : p = 63463 := T7933 p hp hd; rw [b7933, b63463]; norm_num
    by_cases e63463 : c = 63463
    · subst e63463
      have hge : 1770236921 ≤ p := T63463_13947 (hP p hp).1 hd
        (S4b 63463 (hP 63463 hc).1 (by norm_num) (hPN 63463 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b63463]
      exact step_ge (t := 1770236921) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191; · subst e8191; exact absurd hc h8191
    by_cases e131 : c = 131071; · subst e131; exact absurd hc h131071
    by_cases e524 : c = 524287; · subst e524; obtain rfl : p = 1048573 := T524 p hp hd; rw [b524287, b1048573]; norm_num
    by_cases e104 : c = 1048573
    · subst e104
      have hge : 2147477503 ≤ p := T1048573_13947 (hP p hp).1 hd
        (S4b 1048573 (hP 1048573 hc).1 (by norm_num) (hPN 1048573 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b1048573]
      exact step_ge (t := 2147477503) (by norm_num) hge (hB p hp).2 (by norm_num)
    -- Remaining primes c in P have c >= 18507 and β c = β_base c.
    have hc_ge : 18507 ≤ c := by
      by_contra hlt
      rcases hgap18 c hc (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact e3 rfl
      · exact e5 rfl
      · exact e7 rfl
      · exact e19 rfl
      · exact e31 rfl
      · exact e223 rfl
      · exact e607 rfl
      · exact e3967 rfl
      · exact e7933 rfl
    have hbc := bd c e3 e5 e19 e607 e7 e223 e31 e3967 e7933 e63463 e127 e8191 e131 e524 e104
    rw [hbc] at hne ⊢
    unfold β_base at hne ⊢
    split_ifs at hne ⊢ with hc13 hc7
    · have hp_ne : p ≠ 2 * c - 1 := fun hp_eq => by
        have h5p : 5 ∣ p := by omega
        have hp5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp h5p
        omega
      have hge8 := eight_mul_sub_one_le_parent (hP c hc).1 (hP c hc).2 hc_ge (hP p hp).1
        (hP p hp).2 hd (T3 p hp) (by omega) hp_ne
      exact step_eight (by omega) hge8 (hB p hp).2
    · by_cases hp2c : p = 2 * c - 1
      · have hcodd : c % 2 = 1 := by
          rcases (hP c hc).1.eq_two_or_odd with h2 | hodd
          · exact absurd h2 (hP c hc).2
          · exact hodd
        have hp13 : p % 15 = 13 := by omega
        have hp_bd : β p = β_base p := bd p (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        have hp_val : β p = (4 * (p : ℚ) + 4) / (4 * (p : ℚ) - 1) := by
          rw [hp_bd, β_base, if_pos hp13]
        have hp_cast : (p : ℚ) = 2 * (c : ℚ) - 1 := by
          rw [hp2c, Nat.cast_sub (by omega), Nat.cast_mul]
          norm_num
        have hcq : (18507 : ℚ) ≤ c := by exact_mod_cast hc_ge
        rw [hp_val, hp_cast, one_add_div (by positivity), div_mul_div_comm,
          div_le_div_iff₀ (by nlinarith) (by linarith)]
        nlinarith
      · have hge8 := eight_mul_sub_one_le_parent (hP c hc).1 (hP c hc).2 hc_ge (hP p hp).1
          (hP p hp).2 hd (T3 p hp) (by omega) hp2c
        have hst := step_eight (by omega) hge8 (hB p hp).2
        have hcq : (2 : ℚ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
        refine hst.trans ?_
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    · exact absurd rfl hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]
  · rw [b131071]
  · rw [b524287]; norm_num
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]; norm_num

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  refine ⟨0, fun n h _ S hS hadm1 hadm2 _ h3 h5 h7 h19 _ _ _ h31 h223 h607 h3967 h48 hthin hge
    hn8191 h7933 hn19423 h63 h63n h131i h524 h524n h104 h104n _ hgap => False.elim ?_⟩
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hPN : ∀ p ∈ P, p ∉ S := fun p hp => ((hmem p).mp hp).2.2.2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (kk_bound_25000 hge hthin)
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => absurd (hge q hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m7933 := mem 7933 (by norm_num) h7933 (by norm_num) (by norm_num)
  have m63463 : 63463 ∈ P :=
    (hmem 63463).mpr ⟨prime_63463, by norm_num, h63, fun hx => h63n ((hS 63463).mp hx).2.2⟩
  have m524287 : 524287 ∈ P :=
    (hmem 524287).mpr ⟨prime_524287, by norm_num, h524, fun hx => h524n ((hS 524287).mp hx).2.2⟩
  have m1048573 : 1048573 ∈ P :=
    (hmem 1048573).mpr ⟨prime_1048573, by norm_num, h104, fun hx => h104n ((hS 1048573).mp hx).2.2⟩
  have n8191 : 8191 ∉ P := fun hx => hn8191 ((hmem 8191).mp hx).2.2.1
  have n19423 : 19423 ∉ P := fun hx => hn19423 ((hmem 19423).mp hx).2.2.1
  have n131071 : 131071 ∉ P := fun hx => by
    obtain ⟨hp131, h2_131, hd131, hnotS⟩ := (hmem 131071).mp hx
    exact hnotS ((hS 131071).mpr ⟨hp131, h2_131, h131i hd131⟩)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have hgap18 : ∀ q ∈ P, q < 18507 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933 := by
    intro q hq hlt
    obtain ⟨hqp, hq2, hqn, _⟩ := (hmem q).mp hq
    rcases hgap q hqp hqn hlt with rfl | h'
    · exact absurd rfl hq2
    · exact h'
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q hq hlt
    rcases hgap18 q hq (lt_trans hlt (by norm_num)) with e | e | e | e | e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
  exact node_H3_dead hP hPN hNS hK hKr hKK1 hNb hge hthin E h48 T3 hs m3 m5 m7 m19 m31 m223 m607
    m3967 m7933 m63463 m524287 m1048573 n8191 n19423 n131071 hgap18

end OMA.P_Erdos1052_H2R1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Erdos1052_H2R1H3.step_proof
