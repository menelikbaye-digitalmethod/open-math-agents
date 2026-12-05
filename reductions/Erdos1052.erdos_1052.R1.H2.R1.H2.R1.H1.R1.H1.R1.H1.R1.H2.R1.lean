import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-! Successor divisibility and admissibility in the Fermat-6 case. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

namespace Erdos1052FermatBranch

theorem oddPrimeFromPower {n b p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ b ^ n.factorization b + 1) : p ∣ n := by
  have hbmem : b ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hb, hbn, h.2.ne'⟩
  have hfactor : (1 + b ^ n.factorization b) ∣
      ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
    Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hbmem
  rw [prod_eq_two_mul h] at hfactor
  have hdiv : p ∣ 2 * n := (show p ∣ 1 + b ^ n.factorization b by simpa [add_comm] using hd).trans hfactor
  exact (hp.dvd_mul.mp hdiv).resolve_left fun hp_two =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_two)

theorem fromResidue {b d e p : ℕ} (hmod : e % (2 * d) = d) (hd : p ∣ b ^ d + 1) :
    p ∣ b ^ e + 1 := by
  let k := e / (2 * d)
  have he : e = d * (2 * k + 1) := by
    have h := Nat.mod_add_div e (2 * d)
    rw [hmod] at h
    calc
      e = d + 2 * d * k := h.symm
      _ = d * (2 * k + 1) := by ring
  rw [he, pow_mul]
  exact hd.trans (by
    simpa using (Odd.nat_add_dvd_pow_add_pow (x := b ^ d) (y := 1)
      (show Odd (2 * k + 1) from ⟨k, rfl⟩)))

theorem simpleOfNotSquare {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n)
    (hs : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hp1 := (hp.pow_dvd_iff_le_factorization hn).mp (show p ^ 1 ∣ n by simpa using hd)
  have hp2 := mt (hp.pow_dvd_iff_le_factorization hn).mpr hs
  omega

theorem admissibleExcludes2617 {S : Finset ℕ} (hcard : 3 ≤ S.card) (hmem : 2617 ∈ S)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hadm : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097) :
    False := by
  let f : ℕ → ℚ := fun z => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hd (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have hq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hsize z hz
    linarith
  have hterms (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (le_div_iff₀ (hd z hz)).mpr
    have hnonneg : (0 : ℚ) ≤ S.card := by positivity
    linarith
  have hprod : f 2617 ≤ ∏ z ∈ S, f z := by
    have hsub : ({2617} : Finset ℕ) ⊆ S := singleton_subset_iff.mpr hmem
    simpa using prod_le_prod_of_subset_of_one_le (f := f) hsub
      (fun z hz => zero_le_one.trans (hterms z (hsub hz)))
      (fun z hz _ => hterms z hz)
  have hcardQ : (3 : ℚ) ≤ S.card := by exact_mod_cast hcard
  have hbad : (2101 : ℚ) / 2097 < f 2617 := by
    apply (lt_div_iff₀ (hd 2617 hmem)).mpr
    linarith
  exact (not_lt_of_ge (hprod.trans hadm)) hbad

theorem nontrivialResidue {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hadm : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097)
    (hres : ∃ z ∈ S, z % 3 = 2) (h11 : ¬ 11 ∣ n) (hM : 274177 ^ 2 ∣ n) :
    n.factorization 274177 % 8 ≠ 4 := by
  intro hmod
  have hMp : Nat.Prime 274177 := by norm_num
  have hMdiv : 274177 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hM
  have h2617p : Nat.Prime 2617 := by norm_num
  have h2617div : 2617 ∣ n :=
    oddPrimeFromPower h hMp hMdiv h2617p (by decide)
      (fromResidue (d := 4) (by simpa using hmod) (by decide +kernel))
  have hzSq : 2617 ^ 2 ∣ n := by
    by_contra hnot
    have hsimple := simpleOfNotSquare h.2.ne' h2617p h2617div hnot
    apply h11
    exact oddPrimeFromPower h h2617p h2617div (by norm_num) (by decide)
      (by rw [hsimple]; decide)
  have hzmem := (hS 2617).mpr ⟨h2617p, by decide, hzSq⟩
  have hMmem := (hS 274177).mpr ⟨hMp, by decide, hM⟩
  obtain ⟨z, hz, hzmod⟩ := hres
  have hz1 : z ≠ 2617 := by intro he; subst z; norm_num at hzmod
  have hz2 : z ≠ 274177 := by intro he; subst z; norm_num at hzmod
  have hsubset : ({2617, 274177, z} : Finset ℕ) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hzmem
    · exact hMmem
    · exact hz
  have hcard := card_le_card hsubset
  have heq : ({2617, 274177, z} : Finset ℕ).card = 3 := by
    simp [card_insert_of_notMem, hz1.symm, hz2.symm]
  rw [heq] at hcard
  exact admissibleExcludes2617 hcard hzmem hsize hadm


theorem forbiddenResidue {n b p d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hsq : b ^ 2 ∣ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hblocked : ¬ p ∣ n) (hd : p ∣ b ^ d + 1) : n.factorization b % (2 * d) ≠ d := by
  intro hmod
  have hbn : b ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hsq
  exact hblocked (oddPrimeFromPower h hb hbn hp hp2 (fromResidue hmod hd))

end Erdos1052FermatBranch

open Erdos1052FermatBranch

/-- The branch where 274177 is repeated, with four impossible exponent classes removed. -/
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
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    n.factorization 274177 % 8 ≠ 4 →
    n.factorization 274177 % 32 ≠ 16 →
    n.factorization 274177 % 64 ≠ 32 →
    n.factorization 274177 % 128 ≠ 64 →
    padicValNat 2 n ≤ A

/-- The remaining branch where 137089 is repeated, with four impossible exponent classes removed. -/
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
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    ¬ 274177 ^ 2 ∣ n → 137089 ^ 2 ∣ n →
    n.factorization 137089 % 4 ≠ 2 →
    n.factorization 137089 % 8 ≠ 4 →
    n.factorization 137089 % 32 ≠ 16 →
    n.factorization 137089 % 256 ≠ 128 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  rintro ⟨A, boundM⟩ ⟨B, boundR⟩
  refine ⟨max A B, ?_⟩
  intro n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hthick hcard h128 hcases
  have hres : ∃ z ∈ S, z % 3 = 2 := by
    obtain ⟨⟨z, hz, _, hzmod⟩, _⟩ := hN S (by simp)
      (fun z hz => ⟨((hS z).mp hz).1, hadm1 z hz⟩) hadm2
    exact ⟨z, hz, hzmod⟩
  have blocked (p : ℕ) (hp : p.Prime) (hlt : p < 2100)
      (hne : ¬ (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)) :
      ¬ p ∣ n := fun hd => hne (hsmall p hp hd hlt)
  by_cases hm : 274177 ^ 2 ∣ n
  · have hp : Nat.Prime 274177 := by norm_num
    have h8 := nontrivialResidue h hS (fun z hz => (hadm1 z hz).2) hadm2 hres
      (blocked 11 (by norm_num) (by decide) (by decide)) hm
    have h32 := forbiddenResidue (d := 16) h hp hm (by norm_num : Nat.Prime 97) (by decide)
      (blocked 97 (by norm_num) (by decide) (by decide)) (by decide +kernel)
    have h64' := forbiddenResidue (d := 32) h hp hm (by norm_num : Nat.Prime 193) (by decide)
      (blocked 193 (by norm_num) (by decide) (by decide)) (by decide +kernel)
    have h128' := forbiddenResidue (d := 64) h hp hm (by norm_num : Nat.Prime 257) (by decide)
      (blocked 257 (by norm_num) (by decide) (by decide)) (by decide +kernel)
    exact (boundM n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h607 h48 hthick hcard h128 hm h8 h32 h64' h128').trans (le_max_left _ _)
  · have hr : 137089 ^ 2 ∣ n := hcases.resolve_left hm
    have hp : Nat.Prime 137089 := by norm_num
    have h4' := forbiddenResidue (d := 2) h hp hr (by norm_num : Nat.Prime 109) (by decide)
      (blocked 109 (by norm_num) (by decide) (by decide)) (by decide +kernel)
    have h8 := forbiddenResidue (d := 4) h hp hr (by norm_num : Nat.Prime 313) (by decide)
      (blocked 313 (by norm_num) (by decide) (by decide)) (by decide +kernel)
    have h32 := forbiddenResidue (d := 16) h hp hr (by norm_num : Nat.Prime 97) (by decide)
      (blocked 97 (by norm_num) (by decide) (by decide)) (by decide +kernel)
    have h256 := forbiddenResidue (d := 128) h hp hr (by norm_num : Nat.Prime 257) (by decide)
      (blocked 257 (by norm_num) (by decide) (by decide)) (by decide +kernel)
    exact (boundR n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h607 h48 hthick hcard h128 hm hr h4' h8 h32 h256).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
