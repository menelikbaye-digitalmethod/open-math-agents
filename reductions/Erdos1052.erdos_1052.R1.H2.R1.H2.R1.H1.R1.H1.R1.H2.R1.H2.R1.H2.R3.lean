import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Kernel Band Tightening and Mersenne Split for the 63463-131071 Branch

In the thin-kernel branch with simple primes `63463` and `131071`, the eleven
known simple odd primes contribute `51` factors of `2` to `∏ (p + 1)`, so
divisibility of the 2-adic valuation by `16` boosts the lower bound from `48`
to `64`. Moreover, refining the `524287` parent chain through `1048573` up to
`2147477503` eliminates the sub-band `∏ (1 + 5 / z) ≤ 6001 / 6000` via the
master weight inequality, leaving `6001 / 6000 < ∏ (1 + 5 / z) ≤ 5001 / 5000`
split into `524287 ∣ n` and `¬ 524287 ∣ n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3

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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    6001 / 6000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n → (∃ z ∈ S, z % 3 = 1) →
    524287 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    padicValNat 2 n ≤ A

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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    6001 / 6000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n → (∃ z ∈ S, z % 3 = 1) →
    ¬ 524287 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    padicValNat 2 n ≤ A

section Helpers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18

lemma ge_30000 {N : Finset ℕ} (hN0 : ∀ z ∈ N, z ≠ 0)
    (hY6 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 6001 / 6000) : ∀ z ∈ N, 30000 ≤ z := by
  intro z hz
  have h1 : ∏ w ∈ ({z} : Finset ℕ), (1 + 5 / (w : ℚ)) ≤ ∏ w ∈ N, (1 + 5 / (w : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz)
      (fun w _ => by positivity)
      (fun w _ _ => by
        have : (0 : ℚ) ≤ 5 / (w : ℚ) := by positivity
        linarith)
  rw [Finset.prod_singleton] at h1
  by_contra hlt
  have hz' : (z : ℚ) ≤ 29999 := by exact_mod_cast (by omega : z ≤ 29999)
  have hzpos : (0 : ℚ) < z := by exact_mod_cast Nat.pos_of_ne_zero (hN0 z hz)
  have : (5 : ℚ) / 29999 ≤ 5 / (z : ℚ) := div_le_div_of_nonneg_left (by norm_num) hzpos hz'
  linarith

lemma prod_recip_30000 {N : Finset ℕ} (hN : ∀ z ∈ N, 30000 ≤ z)
    (hY6 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 6001 / 6000) :
    ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 + 1 / 29999 := by
  have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤
      ∏ z ∈ N, (1 + 1 / 5 * (30000 / 29999) * (5 / (z : ℚ))) := by
    refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
    · have : (30000 : ℚ) ≤ z := by exact_mod_cast hN z hz
      exact div_nonneg (by linarith) (by linarith)
    · have h : (30000 : ℚ) ≤ z := by exact_mod_cast hN z hz
      have e : (1 : ℚ) / 5 * (30000 / 29999) * (5 / (z : ℚ)) = 30000 / (29999 * (z : ℚ)) := by
        field_simp
      rw [e, div_le_iff₀ (by linarith)]
      have : (1 + 30000 / (29999 * (z : ℚ))) * ((z : ℚ) - 1) = (z : ℚ) - 1 + 30000 / 29999 -
          30000 / (29999 * (z : ℚ)) := by
        field_simp
        ring
      rw [this]
      have : 30000 / (29999 * (z : ℚ)) ≤ 1 / 29999 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
  have hL2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 5 * (30000 / 29999))
    (by norm_num) (by norm_num) (fun z _ => by positivity)
  have hfin := hprod.trans hL2
  have h0 : (0 : ℚ) ≤ 1 / 5 * (30000 / 29999) := by norm_num
  have := mul_le_mul_of_nonneg_left (show ∏ z ∈ N, (1 + 5 / (z : ℚ)) - 1 ≤ 6001 / 6000 - 1 by
    linarith) h0
  linarith

lemma sumD_thin30 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 30000 ≤ z)
    (hY6 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 6001 / 6000) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (90000 / 89996) * (1 / 29999) := by
  have hUge : ∀ u ∈ U, 30000 ≤ u := fun u hu' => by
    obtain ⟨h0, h1, hr⟩ := hU u hu'
    have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    have := (hN _ hmem).2
    have := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    omega
  have hstep : ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      ∑ u ∈ U, 4 / 3 * (90000 / 89996) * (1 / (u : ℚ)) := by
    refine Finset.sum_le_sum fun u hu' => ?_
    have h := xw_le (c := 30000) (by norm_num) (hUge u hu')
    norm_num at h ⊢
    exact h
  rw [← Finset.mul_sum] at hstep
  have hσ : ∑ u ∈ U, 1 / (u : ℚ) ≤ 1 / 29999 := by
    have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
    have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le; omega)⟩
      · exact ⟨(hU u hu').1, (hU u hu').2.2⟩)
    rw [Finset.sum_insert h1U] at hs
    simp only [Nat.cast_one, div_one] at hs
    have hp := prod_recip_30000 (fun z hz => (hN z hz).2) hY6
    linarith
  have h0 : (0 : ℚ) ≤ 4 / 3 * (90000 / 89996) := by norm_num
  have := mul_le_mul_of_nonneg_left hσ h0
  linarith

lemma m_ge_64 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hN2 : 2 ∉ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hA : ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ) ⊆ P)
    (h16 : 16 ∣ m) :
    64 ≤ m := by
  have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ), (p + 1) =
      2 ^ 51 * 1946275199295 := by decide
  have h51 := two_pow_le hP hK hN2 E hA (Dvd.intro _ e1.symm)
  omega

lemma T1048573_13947 {p : ℕ} (hp : p.Prime) (hd : 1048573 ∣ p + 1)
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

lemma node_thin6000 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hPN : ∀ p ∈ P, p ∉ N)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        4 / 3 * (90000 / 89996) * (1 / 29999))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (h127 : 127 ∉ P)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h7933 : 7933 ∈ P)
    (h63463 : 63463 ∈ P) (h8191 : 8191 ∉ P) (h19423 : 19423 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h3967N : 3967 ∉ N := fun h => by have := hN25 3967 h; omega
  have h7933N : 7933 ∉ N := fun h => by have := hN25 7933 h; omega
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
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048573 * (2147477504 / 2147477502)) else
      if p = 1048573 then 1048574 / 1048573 * (2147477504 / 2147477502) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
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
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048573 * (2147477504 / 2147477502)) := by rw [hβ]; norm_num
  have b1048573 : β 1048573 = 1048574 / 1048573 * (2147477504 / 2147477502) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 3967 →
      c ≠ 7933 → c ≠ 63463 → c ≠ 127 → c ≠ 8191 → c ≠ 131071 → c ≠ 524287 → c ≠ 1048573 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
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
    by_cases e131 : p = 131071; · subst e131; rw [b131071]; norm_num
    by_cases e524 : p = 524287; · subst e524; rw [b524287]; norm_num
    by_cases e104 : p = 1048573; · subst e104; rw [b1048573]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e3967 e7933 e63463 e127 e8191 e131 e524 e104]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterU_48 hP hN hK hKr hNb (4 / 3 * (90000 / 89996) * (1 / 29999)) (by norm_num) hD E
    hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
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
    by_cases e131 : c = 131071
    · subst e131
      have hge : 4194271 ≤ p := T131071_13947 (hP p hp).1 hd
        (S4b 131071 (hP 131071 hc).1 (by norm_num) (hPN 131071 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b131071]
      exact step_ge (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e524 : c = 524287
    · subst e524
      by_cases hp104 : p = 1048573
      · subst hp104; rw [b524287, b1048573]; norm_num
      · have hge : 16777183 ≤ p := T524287_no104 (hP p hp).1 hd
          (S4b 524287 (hP 524287 hc).1 (by norm_num) (hPN 524287 hc) p hp)
          (fun r hr hr2 hrd => by
            rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
            · omega
            · have := hmin r hr hr2 hrN hrd; omega)
          hp104
        rw [b524287]
        exact step_ge (t := 16777183) (by norm_num) hge (hB p hp).2 (by norm_num)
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
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e3967 e7933 e63463 e127 e8191 e131 e524 e104) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]
  · rw [b131071]; norm_num
  · rw [b524287]; norm_num
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]; norm_num

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
    h3967 h48 hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n hex1 hgap2 => ?_⟩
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
  have m63463 : 63463 ∈ P := (hmem 63463).mpr ⟨by norm_num, by norm_num, h63, fun hx =>
    h63n ((hS 63463).mp hx).2.2⟩
  have m131071 : 131071 ∈ P := (hmem 131071).mpr ⟨prime_131071, by norm_num, h131, fun hx =>
    h131n ((hS 131071).mp hx).2.2⟩
  have hA11 : ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact m223
    · exact m607
    · exact m3967
    · exact m7933
    · exact m63463
    · exact m131071
  have hm64 : 64 ≤ padicValNat 2 n := m_ge_64 hP hK (big_notMem hNb (by norm_num)) E hA11 h16
  have hy6000 : 6001 / 6000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by
    by_contra hle6
    push Not at hle6
    have hge30 := ge_30000 (fun w hw => (hNS w hw).1.ne_zero) hle6
    have hD30 : ∀ U : Finset ℕ,
        (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) →
        ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
          4 / 3 * (90000 / 89996) * (1 / 29999) :=
      fun U hU => sumD_thin30 (fun w hw => ⟨(hNS w hw).1, hge30 w hw⟩) hle6 U hU
    have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
      S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
    have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
      S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
    have h127 : 127 ∉ P := fun hx => by
      rcases hgap2 127 (by norm_num) ((hmem 127).mp hx).2.2.1 (by norm_num) with
        e | e | e | e | e | e | e | e | e | e <;> norm_num at e
    have n8191 : 8191 ∉ P := fun hx => hn8191 ((hmem 8191).mp hx).2.2.1
    have n19423 : 19423 ∉ P := fun hx => hn19423 ((hmem 19423).mp hx).2.2.1
    exact node_thin6000 hP hPN hNS hK hKr hKK1 hNb hge hD30 E h48 T3 T5 h127 m3 m5 m7 m19 m31
      m223 m607 m3967 m7933 m63463 n8191 n19423
  by_cases h524 : 524287 ∣ n
  · exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 hm64
      hy6000 hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n hex1 h524 hgap2).trans
      (le_max_left _ _)
  · exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 hm64
      hy6000 hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n hex1 h524 hgap2).trans
      (le_max_right _ _)

end Helpers

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3
