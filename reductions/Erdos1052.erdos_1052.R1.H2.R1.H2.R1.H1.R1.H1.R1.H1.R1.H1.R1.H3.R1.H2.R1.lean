import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Tactic.ReduceModChar

/-! Sieve the exponents of 87121 in the unitary-perfect-number branch. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2
-- Credit: @ZenithRains

-- The prime 3457 excludes v_87121(n) = 32 mod 64.
-- The 64 mod 128 case forces 6529 into S and at most seven repeated odd primes.
-- The remaining cases retain the finite congruence and product restrictions.

namespace Erdos1052V87121

open Finset Erdos1052Forced4365089

lemma subprod_bound {S U : Finset ℕ} {c : ℕ}
    (hU : U ⊆ S) (hc : c ≤ S.card) (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101/2097) :
    (∏ z ∈ U, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (c : ℚ)))) ≤ 2101/2097 := by
  have hden (z : ℕ) (hz' : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have h : (↑S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hz z hz'
    linarith
  have hco : (c : ℚ) ≤ S.card := by exact_mod_cast hc
  have one_le (z : ℕ) (hm : z ∈ S) : 1 ≤ (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    apply (le_div_iff₀ (hden z hm)).mpr
    have : (0 : ℚ) ≤ S.card := by positivity
    linarith
  calc
    _ ≤ ∏ z ∈ U, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
      apply Finset.prod_le_prod
      · intro z hzu
        have hds := hden z (hU hzu)
        exact div_nonneg (by positivity) (by linarith : 0 ≤ (z : ℚ) - 2 - c)
      · intro z hzu
        have hds := hden z (hU hzu)
        have hdc : 0 < (z : ℚ) - 2 - c := by linarith
        exact (div_le_div_iff₀ hdc hds).mpr
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ ≤ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
      Finset.prod_le_prod_of_subset_of_one_le hU
        (fun z hz' => zero_le_one.trans (one_le z (hU hz')))
        (fun z hz' _ => one_le z hz')
    _ ≤ _ := hprod

lemma mem_forced_repeated {n p q k r : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)) (hs : (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607))
    (hp : p ∈ S) (hmod : n.factorization p % (2*k) = k)
    (hq : q.Prime) (hq2 : Nat.Coprime q 2) (hqz : (p : ZMod q)^k+1=0)
    (hr : r.Prime) (hr2 : Nat.Coprime r 2) (hrl : r<2100)
    (hrn : ¬ (r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607))
    (hrq : r ∣ q+1) : q ∈ S := by
  obtain ⟨hpp,_,hp2⟩ := (hS p).mp hp
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2
  have hqv := (dvd_pow_add_one_of_zmod hqz).trans (odd_mult_dvd hmod)
  have hqdn : q ∣ n := (Nat.Coprime.dvd_mul_left hq2).mp
    (hqv.trans (UnitaryForcedKernelPrime.component_dvd h hpp hpn))
  exact mem_S_of_dvd_and_succ_bad h hS hs hq (by
    intro he
    rw [he] at hq2
    exact (by decide : ¬ Nat.Coprime 2 2) hq2) hqdn hr hr2 hrl hrn hrq

lemma forbid_exponent {n p q k : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)) (hs : (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607))
    (hp : p ∈ S) (hq : q.Prime) (hq2 : Nat.Coprime q 2) (hqz : (p : ZMod q)^k+1=0)
    (hqs : q<2100)
    (hqno : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)) :
    n.factorization p % (2*k) ≠ k := by
  obtain ⟨hpp,_,hp2⟩ := (hS p).mp hp
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2
  exact UnitaryExponentSieve.no_residue (dvd_pow_add_one_of_zmod hqz)
    (exclude_small h hpp hpn hs hq hq2 hqs hqno)

lemma repeated_3457_and_23873 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)) (hs : (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607))
    (hp : 87121 ∈ S) (hmod : n.factorization 87121 % 64 = 32) :
    3457 ∈ S ∧ 23873 ∈ S := by
  exact ⟨mem_forced_repeated (k:=32) (r:=13) h hS hs hp hmod
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide), mem_forced_repeated (k:=32) (r:=23) h hS hs hp hmod
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide)⟩

lemma repeated_6529 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)) (hs : (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607))
    (hp : 87121 ∈ S) (hmod : n.factorization 87121 % 128 = 64) : 6529 ∈ S := by
  exact mem_forced_repeated (k:=64) (r:=653) h hS hs hp hmod
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
    (by decide) (by decide)

lemma repeated_12289 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)) (hs : (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607))
    (hp : 87121 ∈ S) (hmod : n.factorization 87121 % 4096 = 2048) : 12289 ∈ S := by
  refine mem_forced_repeated (k:=2048) (r:=1229) h hS hs hp hmod
    (by norm_num) (by decide) ?_ (by norm_num) (by decide) (by decide) (by decide) (by decide)
  reduce_mod_char

lemma no_87121_residue_32 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)) (hs : (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607))
    (h87 : 87121 ∈ S) (h43 : 4365089 ∈ S) (h65 : 65537 ∈ S)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101/2097) :
    n.factorization 87121 % 64 ≠ 32 := by
  intro he
  have h34 := (repeated_3457_and_23873 h hS hs h87 he).1
  have hcard : 4 ≤ S.card := by
    have hsub : ({3457,65537,87121,4365089} : Finset ℕ) ⊆ S := by
      simp [insert_subset_iff, h34, h65, h87, h43]
    exact (show 4 ≤ ({3457,65537,87121,4365089} : Finset ℕ).card by decide).trans
      (card_le_card hsub)
  have hbad := subprod_bound (singleton_subset_iff.mpr h34) hcard hz hprod
  norm_num at hbad

lemma constraint_87121_residue_64 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)) (hs : (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607))
    (h87 : 87121 ∈ S) (h43 : 4365089 ∈ S) (h65 : 65537 ∈ S)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101/2097)
    (he : n.factorization 87121 % 128 = 64) :
    6529 ∈ S ∧ 6763 ∉ S ∧ S.card ≤ 7 := by
  have h6529 := repeated_6529 h hS hs h87 he
  have hcard : 4 ≤ S.card := by
    have hsub : ({6529,65537,87121,4365089} : Finset ℕ) ⊆ S := by
      simp [insert_subset_iff,h6529,h65,h87,h43]
    exact (show 4 ≤ ({6529,65537,87121,4365089} : Finset ℕ).card by decide).trans
      (card_le_card hsub)
  refine ⟨h6529, ?_, ?_⟩
  · intro h6763
    have hsub : ({6529,6763} : Finset ℕ) ⊆ S := by
      simp [insert_subset_iff,h6529,h6763]
    have hbad := subprod_bound hsub hcard hz hprod
    norm_num [Finset.prod_insert] at hbad
  · by_contra! h8
    have hsub : ({6529,65537,87121} : Finset ℕ) ⊆ S := by
      simp [insert_subset_iff,h6529,h65,h87]
    have hbad := subprod_bound hsub (show 8 ≤ S.card by omega) hz hprod
    norm_num [Finset.prod_insert] at hbad

lemma no_6529_residue_2 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)) (hs : (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607))
    (h65 : 6529 ∈ S) (hc : 2 ≤ S.card)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101/2097) :
    n.factorization 6529 % 4 ≠ 2 := by
  intro he
  have h2273 : 2273 ∈ S := mem_forced_repeated (k:=2) (r:=379) h hS hs h65 he
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
    (by decide) (by decide)
  have hbad := subprod_bound (singleton_subset_iff.mpr h2273) hc hz hprod
  norm_num at hbad

lemma small_odd_exponent_exclusions {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)) (hs : (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607))
    (h87 : 87121 ∈ S) :
    n.factorization 87121 % 96 ≠ 48 ∧
    n.factorization 87121 % 928 ≠ 464 ∧
    n.factorization 87121 % 1696 ≠ 848 := by
  refine ⟨forbid_exponent (q:=97) (k:=48) h hS hs h87 (by norm_num) (by decide)
    (by decide) (by decide) (by decide), ?_, ?_⟩
  · refine forbid_exponent (q:=929) (k:=464) h hS hs h87 (by norm_num) (by decide)
      ?_ (by decide) (by decide)
    rw [show (464 : ℕ)=16*29 by decide, pow_mul]
    decide
  · refine forbid_exponent (q:=1697) (k:=848) h hS hs h87 (by norm_num) (by decide)
      ?_ (by decide) (by decide)
    rw [show (848 : ℕ)=16*53 by decide, pow_mul]
    decide

lemma constraints_6529 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)) (hs : (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607))
    (h65 : 6529 ∈ S) (hc : 2 ≤ S.card)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101/2097) :
    4 ∣ n.factorization 6529 ∧
    n.factorization 6529 % 32 ≠ 16 ∧
    n.factorization 6529 % 64 ≠ 32 ∧ n.factorization 6529 % 128 ≠ 64 := by
  have h1 := forbid_exponent (q:=653) (k:=1) h hS hs h65 (by norm_num) (by decide) (by decide)
    (by decide) (by decide)
  have h2 := no_6529_residue_2 h hS hs h65 hc hz hprod
  refine ⟨by omega, ?_, ?_, ?_⟩
  · exact forbid_exponent (q:=97) (k:=16) h hS hs h65 (by norm_num) (by decide)
      (by decide) (by decide) (by decide)
  · exact forbid_exponent (q:=193) (k:=32) h hS hs h65 (by norm_num) (by decide)
      (by decide) (by decide) (by decide)
  · exact forbid_exponent (q:=257) (k:=64) h hS hs h65 (by norm_num) (by decide)
      (by decide) (by decide) (by decide)

lemma constraint_87121_residue_2048 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)) (hs : (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607))
    (h87 : 87121 ∈ S) (h43 : 4365089 ∈ S) (h65 : 65537 ∈ S)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101/2097)
    (he : n.factorization 87121 % 4096 = 2048) :
    12289 ∈ S ∧ 6763 ∉ S ∧ S.card ≤ 14 := by
  have h12289 := repeated_12289 h hS hs h87 he
  refine ⟨h12289, ?_, ?_⟩
  · intro h6763
    have hsub : ({12289,65537,87121,6763,4365089} : Finset ℕ) ⊆ S := by
      simp [insert_subset_iff,h12289,h65,h87,h6763,h43]
    have hc : 5 ≤ S.card :=
      (show 5 ≤ ({12289,65537,87121,6763,4365089} : Finset ℕ).card by decide).trans
        (card_le_card hsub)
    have hsub' : ({12289,65537,87121,6763} : Finset ℕ) ⊆ S := by
      simp [insert_subset_iff,h12289,h65,h87,h6763]
    have hbad := subprod_bound hsub' hc hz hprod
    norm_num [Finset.prod_insert] at hbad
  · by_contra! h15
    have hsub : ({12289,65537,87121} : Finset ℕ) ⊆ S := by
      simp [insert_subset_iff,h12289,h65,h87]
    have hbad := subprod_bound hsub (show 15 ≤ S.card by omega) hz hprod
    norm_num [Finset.prod_insert] at hbad

lemma remaining_87121_residue (e : ℕ) (h : 16 ∣ e)
    (h16 : e%32 ≠ 16) (h32 : e%64 ≠ 32) (h64 : e%128 ≠ 64) : 128 ∣ e := by
  omega

end Erdos1052V87121

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1

open Erdos1052V87121

def H1 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    ((6763 ∈ S ∧ (n.factorization 6763 % 8 = 4 ∨ 64 ∣ n.factorization 6763)) ∨
      (58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313))) →
    n.factorization 4365089 % 8 = 4 → 87121 ∈ S → 16 ∣ n.factorization 87121 →
    n.factorization 87121 % 32 = 16 →
    n.factorization 87121 % 96 ≠ 48 →
    n.factorization 87121 % 928 ≠ 464 →
    n.factorization 87121 % 1696 ≠ 848 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    ((6763 ∈ S ∧ (n.factorization 6763 % 8 = 4 ∨ 64 ∣ n.factorization 6763)) ∨
      (58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313))) →
    n.factorization 4365089 % 8 = 4 → 87121 ∈ S → 16 ∣ n.factorization 87121 →
    n.factorization 87121 % 128 = 64 → 6529 ∈ S → 58689313 ∈ S → S.card ≤ 7 →
    4 ∣ n.factorization 6529 →
    n.factorization 6529 % 32 ≠ 16 → n.factorization 6529 % 64 ≠ 32 →
    n.factorization 6529 % 128 ≠ 64 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    ((6763 ∈ S ∧ (n.factorization 6763 % 8 = 4 ∨ 64 ∣ n.factorization 6763)) ∨
      (58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313))) →
    n.factorization 4365089 % 8 = 4 → 87121 ∈ S → 16 ∣ n.factorization 87121 →
    128 ∣ n.factorization 87121 →
    (n.factorization 87121 % 4096 = 2048 → 12289 ∈ S ∧ 6763 ∉ S ∧ S.card ≤ 14) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h₁ h₂ h₃ j
  obtain ⟨A, h₁⟩ := h₁ j
  obtain ⟨B, h₂⟩ := h₂ j
  obtain ⟨C, h₃⟩ := h₃ j
  refine ⟨max A (max B C), ?_⟩
  intro n h hn S hS hz hp ha4 h3 h5 h7 h19 hN ha16 ha64 h31 hall h223 h607
    ha80 hna3 hna7 hlower hcard ha32 h65 j₁ hEq hj₂ hJ h65e h43 hcase h43e h87 he
  have h65S : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num, by decide, h65⟩
  have hden : ∀ z ∈ S, S.card + 3 ≤ z := fun z hz' => (hz z hz').2
  have hn32 := no_87121_residue_32 h hS hall h87 h43 h65S hden hp
  by_cases he16 : n.factorization 87121 % 32 = 16
  · obtain ⟨h48, h464, h848⟩ := small_odd_exponent_exclusions h hS hall h87
    exact (h₁ n h hn S hS hz hp ha4 h3 h5 h7 h19 hN ha16 ha64 h31 hall h223 h607
      ha80 hna3 hna7 hlower hcard ha32 h65 j₁ hEq hj₂ hJ h65e h43 hcase h43e h87 he
      he16 h48 h464 h848).trans (le_max_left _ _)
  · by_cases he64 : n.factorization 87121 % 128 = 64
    · obtain ⟨h65sub, hn6763, hcard7⟩ := constraint_87121_residue_64 h hS hall h87 h43 h65S hden hp he64
      have h586 : 58689313 ∈ S := hcase.elim (fun hh => (hn6763 hh.1).elim) And.left
      obtain ⟨hb4, hb32, hb64, hb128⟩ := constraints_6529 h hS hall h65sub hcard hden hp
      exact (h₂ n h hn S hS hz hp ha4 h3 h5 h7 h19 hN ha16 ha64 h31 hall h223 h607
        ha80 hna3 hna7 hlower hcard ha32 h65 j₁ hEq hj₂ hJ h65e h43 hcase h43e h87 he
        he64 h65sub h586 hcard7 hb4 hb32 hb64 hb128).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have he128 := remaining_87121_residue _ he he16 hn32 he64
      have h2048 := constraint_87121_residue_2048 h hS hall h87 h43 h65S hden hp
      exact (h₃ n h hn S hS hz hp ha4 h3 h5 h7 h19 hN ha16 ha64 h31 hall h223 h607
        ha80 hna3 hna7 hlower hcard ha32 h65 j₁ hEq hj₂ hJ h65e h43 hcase h43e h87 he
        he128 h2048).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
