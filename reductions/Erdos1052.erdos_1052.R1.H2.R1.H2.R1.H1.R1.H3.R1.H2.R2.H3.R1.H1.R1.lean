import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1

/-! The Fermat-7 branch reduces to a repeated-prime budget and a restricted exponent bound. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H3.R1.H1
-- Credit: @i-kacba

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1

-- The abundancy budget narrows the repeated-prime kernel and forces the 8191 chain.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    ¬ 3967 ∣ n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) →
    128 ≤ padicValNat 2 n →
    59649589127497217 ^ 16 ∣ n → 5704689200685129054721 ^ 8 ∣ n →
    3 ≤ S.card ∧ S.card ≤ 11 ∧ 8191 ∣ n ∧ ¬ 8191 ^ 2 ∣ n ∧
      (¬ (16381 ∣ n ∧ ¬ 16381 ^ 2 ∣ n) → S.card ≤ 7)

-- It remains to bound the exponent in the smaller kernel and congruence ranges.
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
    2 ≤ S.card → S.card ≤ 44 → 128 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2626 ≤ z) →
    padicValNat 2 n % 256 = 128 →
    16 ∣ n.factorization 59649589127497217 → 59649589127497217 ^ 16 ∣ n →
    n.factorization 59649589127497217 % 128 ≠ 64 → n.factorization 59649589127497217 % 256 ≠ 128 →
    8 ∣ n.factorization 5704689200685129054721 → 5704689200685129054721 ^ 8 ∣ n →
    n.factorization 5704689200685129054721 % 128 ≠ 64 → n.factorization 5704689200685129054721 % 256 ≠ 128 →
    3 ≤ S.card → S.card ≤ 11 → 8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    (¬ (16381 ∣ n ∧ ¬ 16381 ^ 2 ∣ n) → S.card ≤ 7) →
    ¬ 105 ∣ (padicValNat 2 n / 128) →
    padicValNat 2 n ≤ A

theorem repeatedOfForbidden {n r c d : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hl : padicValNat 2 n % (2 * d) = d) (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : r ∣ 2 ^ d + 1) (hc : c.Prime) (hclt : c < 2100)
    (hcw : c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31 ∧ c ≠ 223 ∧ c ≠ 607)
    (hcr : c ∣ r + 1) : r ∈ S := by
  have hrn := fermat_layer_dvd h h2 hl ((Nat.coprime_primes hr Nat.prime_two).mpr hr2) hd
  have hodd := wl_layer h hw hr hrn hc hclt hcw (d := 1) (by simpa using hcr)
  have hpos := hr.factorization_pos_of_dvd h.2.ne' hrn
  exact (hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

theorem not_dvd_105 {n t : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (ha : padicValNat 2 n = 128 * t) (ht : Odd t)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hq1 : 59649589127497217 ∈ S) (hq2 : 5704689200685129054721 ∈ S) :
    ¬ 105 ∣ t := by
  rintro ⟨k, hk⟩
  obtain ⟨u, hu⟩ := ht
  have hl1 : padicValNat 2 n % (2 * 1920) = 1920 := by omega
  have hl2 : padicValNat 2 n % (2 * 896) = 896 := by omega
  have hl3 : padicValNat 2 n % (2 * 4480) = 4480 := by omega
  have h1 : 7681 ∈ S := repeatedOfForbidden h h2 hS hw hl1
    (by norm_num) (by norm_num) (by
      rw [show 1920 = 128 * 15 by decide, pow_mul]
      norm_num [Nat.dvd_iff_mod_eq_zero]) (c := 23)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h2' : 10753 ∈ S := repeatedOfForbidden h h2 hS hw hl2
    (by norm_num) (by norm_num) (by
      rw [show 896 = 128 * 7 by decide, pow_mul]
      norm_num [Nat.dvd_iff_mod_eq_zero]) (c := 283)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h3 : 17921 ∈ S := repeatedOfForbidden h h2 hS hw hl3
    (by norm_num) (by norm_num) (by
      rw [show 4480 = 128 * 35 by decide, pow_mul]
      norm_num [Nat.dvd_iff_mod_eq_zero]) (c := 29)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hset : ({7681, 10753, 17921, 59649589127497217, 5704689200685129054721} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2'
    · exact h3
    · exact hq1
    · exact hq2
  have h5 : 5 ≤ S.card := by
    have hc : ({7681, 10753, 17921, 59649589127497217, 5704689200685129054721} : Finset ℕ).card = 5 := by decide
    exact hc ▸ Finset.card_le_card hset
  let U : Finset ℕ := {7681, 10753, 17921}
  have hU : U ⊆ S := by
    intro z hz
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact h1
    · exact h2'
    · exact h3
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hdpos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hsize z hz
    linarith
  have hf (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    dsimp [f]
    rw [one_le_div (hdpos z hz)]
    have hcard : (0 : ℚ) ≤ (S.card : ℚ) := by positivity
    linarith
  have hu_le := Finset.prod_le_prod_of_subset_of_one_le hU
    (fun z hz => (zero_le_one.trans (hf z (hU hz)))) (fun z hz _ => hf z hz)
  have hsmall : ∏ z ∈ U, (((z : ℚ) + 1) / ((z : ℚ) - 7)) ≤ ∏ z ∈ U, f z := by
    apply Finset.prod_le_prod
    · intro z hz
      have hz' : (7 : ℚ) < z := by
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> norm_num
      positivity
    · intro z hz
      dsimp [f]
      apply div_le_div_of_nonneg_left (by positivity) (hdpos z (hU hz))
      have hb : (5 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast h5
      linarith
  have hbig : (2101 : ℚ) / 2097 < ∏ z ∈ U, (((z : ℚ) + 1) / ((z : ℚ) - 7)) := by
    norm_num [U, Finset.prod_insert]
  exact (not_lt_of_ge (hu_le.trans hcap)) (hbig.trans_le hsmall)

theorem odd_of_fermat_layer (a t : ℕ) (ha : a = 128*t) (hm : a % 256 = 128) : Odd t := by
  refine ⟨t / 2, ?_⟩
  omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1.H1 := by
  intro hkernel hbound
  obtain ⟨A, hA⟩ := hbound
  refine ⟨A, ?_⟩
  intro n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hU h16 h64 h31 hw h607 h223
    h3967 h48 hthick hS2 hS44 h128 hfloor hmod hq1a hq1b hq1c hq1d
    hq2a hq2b hq2c hq2d
  have ha : 128 ≤ padicValNat 2 n := by
    simpa only [hmod] using Nat.mod_le (padicValNat 2 n) 256
  obtain ⟨hS3, hS11, hd8191, hs8191, hS7⟩ :=
    hkernel n hn S hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hw h3967
      hthick hS2 hS44 hfloor ha hq1b hq2b
  have hn2 : 2 ∣ n := by
    have hd : 2^1 ∣ 2^padicValNat 2 n := pow_dvd_pow 2 ((by decide : 1 ≤ 128).trans ha)
    simpa only [pow_one] using hd.trans pow_padicValNat_dvd
  have hdvd := h128
  obtain ⟨t, ht⟩ := hdvd
  have htodd := odd_of_fermat_layer _ _ ht hmod
  have hq1S : 59649589127497217 ∈ S := (hS _).mpr
    ⟨prime_59649589127497217, by decide,
      (pow_dvd_pow _ (by decide : 2 ≤ 16)).trans hq1b⟩
  have hq2S : 5704689200685129054721 ∈ S := (hS _).mpr
    ⟨prime_5704689200685129054721, by decide,
      (pow_dvd_pow _ (by decide : 2 ≤ 8)).trans hq2b⟩
  have hex := not_dvd_105 hn hn2 ht htodd hS hw (fun z hz => (hadm z hz).2) hcap hq1S hq2S
  have hquot : padicValNat 2 n / 128 = t := by rw [ht]; simp
  rw [← hquot] at hex
  exact hA n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hU h16 h64 h31 hw h607 h223
    h3967 h48 hthick hS2 hS44 h128 hfloor hmod hq1a hq1b hq1c hq1d
    hq2a hq2b hq2c hq2d hS3 hS11 hd8191 hs8191 hS7 hex

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1
