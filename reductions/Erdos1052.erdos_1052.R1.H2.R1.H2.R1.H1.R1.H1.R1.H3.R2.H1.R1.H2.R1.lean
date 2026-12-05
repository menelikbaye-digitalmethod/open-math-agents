import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1
import Mathlib.Algebra.BigOperators.Associated

/-!
Split the 64 mod 128 direct-supplier branch by the parity of the exponent
of 274177. An odd exponent supplies 137089, which must have an even exponent
or it and the simple factor 19 would both supply 5. If 274177 is itself
simple, a distinct odd component must supply another copy of 137089.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1

private theorem two_power_neg_one {r a : ℕ} (hd : r ∣ 2 ^ a + 1) :
    (2 : ZMod r) ^ a = -1 := by
  have hz : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem neg_one_ne_one {r : ℕ} (hr : 2 < r) : (-1 : ZMod r) ≠ 1 := by
  intro h
  have hz : (2 : ZMod r) = 0 := by linear_combination -h
  have h2 : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast hz
  exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp h2))

private theorem excludes_odd_period {r a t : ℕ} (hr : 2 < r) (ha : 64 ∣ a)
    (ht : t % 2 = 1) (hpow : (2 : ZMod r) ^ (64 * t) = 1)
    (hd : r ∣ 2 ^ a + 1) : False := by
  obtain ⟨s, rfl⟩ := ha
  have haNeg := two_power_neg_one hd
  have hh : ((2 : ZMod r) ^ (64 * s)) ^ t = -1 := by
    rw [haNeg, (Nat.odd_iff.mpr ht).neg_one_pow]
  have h1 : ((2 : ZMod r) ^ (64 * s)) ^ t = 1 := by
    rw [← pow_mul, mul_assoc, mul_comm s t, ← mul_assoc, pow_mul, hpow, one_pow]
  exact neg_one_ne_one hr (hh.symm.trans h1)

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem two_le_of_even_pos {e : ℕ} (hp : 0 < e) (he : Even e) : 2 ≤ e := by
  obtain ⟨b, hb⟩ := he
  omega

private theorem repeat_min {S : Finset ℕ} (hcard : 2 ≤ S.card)
    (hdom : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097) :
    ∀ p ∈ S, 2626 ≤ p := by
  let w := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))
  have hcardQ : (2 : ℚ) ≤ S.card := by exact_mod_cast hcard
  have hden {p : ℕ} (hp : p ∈ S) : 0 < (p : ℚ) - 2 - (S.card : ℚ) := by
    have hl : (S.card : ℚ) + 3 ≤ p := by exact_mod_cast hdom p hp
    linarith only [hl]
  have hw : ∀ p ∈ S, 1 ≤ w p := by
    intro p hp
    apply (le_div_iff₀ (hden hp)).2
    linarith only [hcardQ]
  intro p hp
  have hwp : w p ≤ (2101 : ℚ) / 2097 := calc
    _ ≤ ∏ q ∈ S, w q := by
      rw [← Finset.mul_prod_erase S w hp]
      exact le_mul_of_one_le_right (le_trans zero_le_one (hw p hp))
        (Finset.one_le_prod fun q hq => hw q (Finset.mem_of_mem_erase hq))
    _ ≤ _ := hcap
  have hineq : (p : ℚ) + 1 ≤ 2101 / 2097 * ((p : ℚ) - 2 - (S.card : ℚ)) :=
    (div_le_iff₀ (hden hp)).1 hwp
  by_contra! hsmallP
  have hb : (p : ℚ) ≤ 2625 := by exact_mod_cast (Nat.le_of_lt_succ hsmallP)
  linarith only [hineq, hcardQ, hb]

private theorem member_of_even_component {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (he : Even (n.factorization q)) : q ∈ S := by
  have hpos := hq.factorization_pos_of_dvd hn hd
  exact (hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr (two_le_of_even_pos hpos he)⟩

private theorem exponent_one_of_not_mem {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hmem : q ∉ S) : n.factorization q = 1 := by
  have hpos := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q := fun hge =>
    hmem ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr hge⟩)
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)) hpos

private theorem even_of_spent_five {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ p ∈ S, 2626 ≤ p) (h19 : 19 ∣ n) (h137 : 137089 ∣ n) :
    Even (n.factorization 137089) := by
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  have hn0 := hn.2.ne'
  have h19p : Nat.Prime 19 := by norm_num
  have h19m : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h19p, h19, hn0⟩
  have h137m : 137089 ∈ n.primeFactors.erase 19 := Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨prime_137089, h137, hn0⟩⟩
  have h19e := exponent_one_of_not_mem hn0 hS h19p (by decide) h19
    (fun hx => (by decide : ¬2626 ≤ (19 : ℕ)) (hmin _ hx))
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have h5a : 5 ∣ f 19 := by simp only [f, h19e, pow_one]; decide
  have h5b : 5 ∣ f 137089 := by
    rw [show f 137089 = 137089 ^ n.factorization 137089 + 1 by simp [f, add_comm]]
    exact dvd_trans (by decide : 5 ∣ 137089 + 1) (by simpa using ho.nat_add_dvd_pow_add_pow 137089 1)
  have hprod := h5b.trans (Finset.dvd_prod_of_mem f h137m)
  have h5sq : 5^2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase n.primeFactors f h19m]
    simpa only [pow_two] using Nat.mul_dvd_mul h5a hprod
  have h5sqN : 5^2 ∣ n := (by decide : (5^2 : ℕ).Coprime 2).dvd_of_dvd_mul_left h5sq
  exact (by decide : ¬2626 ≤ (5 : ℕ)) (hmin 5 ((hS 5).mpr ⟨by norm_num, by decide, h5sqN⟩))

private theorem no_137089_seed {a : ℕ} (h64 : 64 ∣ a) : ¬ 137089 ∣ 2 ^ a + 1 := by
  intro hseed
  have hpow : (2 : ZMod 137089) ^ (64 * 1071) = 1 :=
    zmod_pow_one_bits (p := 137089) (a := 2) [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  exact excludes_odd_period (by decide) h64 (by decide : 1071 % 2 = 1) hpow hseed

/-- When 274177 occurs only once, its contribution supplies one copy of
137089. A repeated 137089 then has a distinct supplier other than 2. -/
private theorem extra_supplier {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hF : 274177 ∣ n) (hQ : 137089 ∈ S) (hFout : 274177 ∉ S)
    (ha : 64 ∣ padicValNat 2 n) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 274177 ∧ p ≠ 137089 ∧ 137089 ∣ 1 + p^n.factorization p := by
  have hn := h.2.ne'
  have hb := exponent_one_of_not_mem hn hS prime_274177 (by decide) hF hFout
  have hm : 274177 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_274177, hF, hn⟩
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  let T := n.primeFactors.erase 274177
  let q := 137089
  have hqpos : 0 < q := by decide
  have hpref : f 274177 = 2 * q := by simp only [f, hb, pow_one]; decide
  have hd : q^2 ∣ (2 * q) * ∏ p ∈ T, f p := by
    rw [← hpref, Finset.mul_prod_erase n.primeFactors f hm, prod_eq_two_mul h]
    exact ((hS q).mp hQ).2.2.trans (dvd_mul_left _ _)
  have hcan : q*q ∣ q * (2 * ∏ p ∈ T, f p) := by
    simpa only [pow_two, mul_assoc, mul_left_comm] using hd
  have hin : q ∣ ∏ p ∈ T, f p :=
    (by decide : q.Coprime 2).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hqpos hcan)
  obtain ⟨p, hp, hpd⟩ := (prime_137089.prime.dvd_finsetProd_iff f).mp hin
  have hx := Finset.mem_erase.mp hp
  have hne2 : p ≠ 2 := by
    rintro rfl
    apply no_137089_seed ha
    simpa [f, Nat.factorization_def n Nat.prime_two, add_comm] using hpd
  have hneq : p ≠ q := by
    rintro rfl
    have he := prime_137089.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hx.2)
    have hd0 : q ∣ q ^ n.factorization q := dvd_pow_self _ he.ne'
    have hc : q ∣ q ^ n.factorization q + 1 := by simpa [f, add_comm] using hpd
    exact prime_137089.not_dvd_one ((Nat.dvd_add_right hd0).mp hc)
  exact ⟨p, hx.2, hne2, hx.1, hneq, hpd⟩

set_option maxHeartbeats 600000 in
private theorem support_of_three {r s t : ℕ} {S : Finset ℕ}
    (hS : ({r,s,t} : Finset ℕ) ⊆ S) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hs : 67280421310721 ≤ s) (ht : 137089 ≤ t)
    (hthick : (2501 : ℚ)/2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ))) :
    3 ≤ S.card ∧ (14081 ≤ r → 4 ≤ S.card) := by
  have hpc : ({r,s,t} : Finset ℕ).card = 3 := by simp [Finset.card_insert_of_notMem, hrs, hrt, hst]
  have hcard : 3 ≤ S.card := hpc ▸ Finset.card_le_card hS
  refine ⟨hcard, fun hr => ?_⟩
  by_contra! hlt
  have hEq : ({r,s,t} : Finset ℕ) = S := Finset.eq_of_subset_of_card_le hS (hpc.symm ▸ Nat.le_of_lt_succ hlt)
  rw [← hEq] at hthick
  have hnot : r ∉ ({s,t} : Finset ℕ) := by simp [hrs, hrt]
  have hnot' : s ∉ ({t} : Finset ℕ) := by simp [hst]
  simp only [Finset.prod_insert hnot, Finset.prod_insert hnot', Finset.prod_singleton] at hthick
  have hmono (a b : ℕ) (hpos : 0 < a) (hab : a ≤ b) :
      1 + (5 : ℚ) / b ≤ 1 + 5 / a := by
    have hl : (0 : ℚ) < a := by exact_mod_cast hpos
    have hle : (a : ℚ) ≤ b := by exact_mod_cast hab
    have hd : (5 : ℚ) / b ≤ 5 / a := div_le_div_of_nonneg_left (by norm_num) hl hle
    exact add_le_add le_rfl hd
  have hsb := hmono _ _ (by decide) hs
  have htb := hmono _ _ (by decide) ht
  have hrb := hmono _ _ (by decide) hr
  have hm := mul_le_mul_of_nonneg' hsb htb (by positivity) (by positivity)
  have hb := mul_le_mul_of_nonneg' hrb hm (by positivity) (by positivity)
  have hcut : (1 + (5 : ℚ) / 14081) * ((1 + 5 / 67280421310721) * (1 + 5 / 137089)) ≤ 2501/2500 := by
    norm_num
  exact (not_lt_of_ge (hb.trans hcut)) hthick


private theorem half_mod_dvd {a : ℕ} (ha : a % 128 = 64) : 64 ∣ a := by omega

def H1 : Prop :=
  ∀ r : ℕ,
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 64 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 →
      padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n →
      67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
      8 ∣ n.factorization 67280421310721 →
      n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
      Odd (n.factorization 274177) → 137089 ∈ S → 8 ∣ n.factorization 137089 →
      n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
      (274177 ∉ S → ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 274177 ∧ p ≠ 137089 ∧
        137089 ∣ 1 + p ^ n.factorization p) →
      3 ≤ S.card → (14081 ≤ r → 4 ≤ S.card) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r : ℕ,
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 64 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 →
      padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n →
      67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
      8 ∣ n.factorization 67280421310721 →
      n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
      Even (n.factorization 274177) → 274177 ∈ S → n.factorization 274177 % 32 ≠ 16 →
      n.factorization 274177 % 64 ≠ 32 → n.factorization 274177 % 128 ≠ 64 →
      3 ≤ S.card → (14081 ≤ r → 4 ≤ S.card) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.H2 := by
  intro oddBranch evenBranch r hrmax _ _ _ _ _
  obtain ⟨A1, b1⟩ := oddBranch r
  obtain ⟨A2, b2⟩ := evenBranch r
  refine ⟨max A1 A2, ?_⟩
  intro n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64mod h31 hsmall
    h223 h991 h1783 hamin hthick hcard hrS hseed ha hno3 hFbig hsplit hcard2 he8 he32 he128
  have hminS := repeat_min hcard2 (fun p hp => (hSmin p hp).2) hcap
  have h64 := half_mod_dvd ha
  have hr137 : r ≠ 137089 := by
    rintro rfl
    exact no_137089_seed h64 hseed
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by
    rw [Nat.factorization_def n Nat.prime_two]
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 64) hamin))
  have hF1 : 274177 ∣ n := component_dvd hn Nat.prime_two h2 prime_274177 (by decide) (by
    rw [Nat.factorization_def n Nat.prime_two]
    exact lift_odd_dvd (d := 64) ha ⟨67280421310721, by decide +kernel⟩)
  have hn0 := hn.2.ne'
  have hrF : r ≠ 67280421310721 := ne_of_lt (hrmax.trans (by decide))
  by_cases heven : Even (n.factorization 274177)
  · have hF1S := member_of_even_component hn0 hS prime_274177 (by decide) hF1 heven
    have hsupp : ({r,67280421310721,274177} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff, hrS, hFbig, hF1S]
    have hrf : r ≠ 274177 := ne_of_lt (hrmax.trans (by decide))
    obtain ⟨hcard3, hcard4⟩ := support_of_three hsupp hrF hrf (by decide)
      (by decide) (by decide) hthick
    have hEven16 : n.factorization 274177 % 32 ≠ 16 :=
      not_mod_of_witness (d := 16) hn prime_274177 hF1 (q := 97)
        (by norm_num) (by decide) (by decide) (by decide) hsmall
        (dvd_pow_add_one_bits (p := 97) (b := 274177) (a := 16) (by decide)
          [true, false, false, false, false] (by decide +kernel) (by decide +kernel))
    have hEven32 : n.factorization 274177 % 64 ≠ 32 :=
      not_mod_of_witness (d := 32) hn prime_274177 hF1 (q := 193)
        (by norm_num) (by decide) (by decide) (by decide) hsmall
        (dvd_pow_add_one_bits (p := 193) (b := 274177) (a := 32) (by decide)
          [true, false, false, false, false, false] (by decide +kernel) (by decide +kernel))
    have hEven64 : n.factorization 274177 % 128 ≠ 64 :=
      not_mod_of_witness (d := 64) hn prime_274177 hF1 (q := 257)
        (by norm_num) (by decide) (by decide) (by decide) hsmall
        (dvd_pow_add_one_bits (p := 257) (b := 274177) (a := 64) (by decide)
          [true, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel))
    exact (b2 n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64mod h31 hsmall
      h223 h991 h1783 hamin hthick hcard hrS hseed ha hno3 hFbig hsplit hcard2 he8 he32 he128
      heven hF1S hEven16 hEven32 hEven64 hcard3 hcard4).trans (le_max_right ..)
  · have hodd := Nat.not_even_iff_odd.mp heven
    have h137n : 137089 ∣ n := component_dvd hn prime_274177 hF1 prime_137089 (by decide) (by
      exact dvd_trans (by decide : 137089 ∣ 274177 + 1)
        (by simpa using hodd.nat_add_dvd_pow_add_pow 274177 1))
    have h137even := even_of_spent_five hn hS hminS h19 h137n
    have h137S := member_of_even_component hn0 hS prime_137089 (by decide) h137n h137even
    have hsupp : ({r,67280421310721,137089} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff, hrS, hFbig, h137S]
    obtain ⟨hcard3, hcard4⟩ := support_of_three hsupp hrF hr137 (by decide)
      (by decide) (by decide) hthick
    have hOdd2 : n.factorization 137089 % 4 ≠ 2 :=
      not_mod_of_witness (d := 2) hn prime_137089 h137n (q := 109)
        (by norm_num) (by decide) (by decide) (by decide) hsmall
        (dvd_pow_add_one_bits (p := 109) (b := 137089) (a := 2) (by decide)
          [true, false] (by decide +kernel) (by decide +kernel))
    have hOdd4 : n.factorization 137089 % 8 ≠ 4 :=
      not_mod_of_witness (d := 4) hn prime_137089 h137n (q := 313)
        (by norm_num) (by decide) (by decide) (by decide) hsmall
        (dvd_pow_add_one_bits (p := 313) (b := 137089) (a := 4) (by decide)
          [true, false, false] (by decide +kernel) (by decide +kernel))
    have hOdd16 : n.factorization 137089 % 32 ≠ 16 :=
      not_mod_of_witness (d := 16) hn prime_137089 h137n (q := 97)
        (by norm_num) (by decide) (by decide) (by decide) hsmall
        (dvd_pow_add_one_bits (p := 97) (b := 137089) (a := 16) (by decide)
          [true, false, false, false, false] (by decide +kernel) (by decide +kernel))
    have hOdd128 : n.factorization 137089 % 256 ≠ 128 :=
      not_mod_of_witness (d := 128) hn prime_137089 h137n (q := 257)
        (by norm_num) (by decide) (by decide) (by decide) hsmall
        (dvd_pow_add_one_bits (p := 257) (b := 137089) (a := 128) (by decide)
          [true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel))
    have he8new := eight_of_even_mod h137even hOdd2 hOdd4
    have hsource := fun hOut => extra_supplier hn hS hF1 h137S hOut h64
    exact (b1 n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64mod h31 hsmall
      h223 h991 h1783 hamin hthick hcard hrS hseed ha hno3 hFbig hsplit hcard2 he8 he32 he128
      hodd h137S he8new hOdd16 hOdd128 hsource hcard3 hcard4).trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1
