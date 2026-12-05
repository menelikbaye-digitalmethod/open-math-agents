import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @Pasx71

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2

private theorem simple {n q : ℕ} (hn : n ≠ 0) (hp : q.Prime) (hd : q ∣ n)
    (h : ¬ q^2 ∣ n) : n.factorization q = 1 := by
  have h₁ := (hp.pow_dvd_iff_le_factorization hn).mp (show q^1 ∣ n by simpa using hd)
  have h₂ := mt (hp.pow_dvd_iff_le_factorization hn).mpr h
  omega

private theorem seed_prime_repeated {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (h9 : ¬ 9 ∣ n) (h25 : ¬ 25 ∣ n)
    (hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    {q : ℕ} (hp : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hm : q % 3 = 2)
    (hd : q ∣ 2 ^ n.factorization 2 + 1) : q ^ 2 ∣ n := by
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have mem {p : ℕ} (h : p.Prime) (d : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h,d,hn⟩
  have hseed : f 2 ∣ 2 * n := by
    rw [← hbal]
    exact Finset.dvd_prod_of_mem f (mem Nat.prime_two h2)
  have hd' : q ∣ f 2 := by simpa [f, add_comm] using hd
  have hqn := (hp.dvd_mul.mp (hd'.trans hseed)).resolve_left
    (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  by_contra hsq
  have hqone := simple hn hp hqn hsq
  have h5one := simple hn (by decide : Nat.Prime 5) h5 h25
  have hpair : ({q,5} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [insert_subset_iff, singleton_subset_iff] using And.intro (mem hp hqn) (mem (by decide : Nat.Prime 5) h5)
  have hdiv := Finset.prod_dvd_prod_of_subset _ _ f hpair
  rw [Finset.prod_pair hq5] at hdiv
  change f q * f 5 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) at hdiv
  rw [hbal] at hdiv
  have h3q : 3 ∣ f q := by dsimp [f]; rw [hqone, pow_one]; omega
  have h35 : 3 ∣ f 5 := by dsimp [f]; rw [h5one]; decide
  have h9n : 3*3 ∣ 2*n := (mul_dvd_mul h3q h35).trans hdiv
  omega

private theorem card_lt_four {S : Finset ℕ} (hm : 3329 ∈ S)
    (hs : ∀ z ∈ S, S.card + 3 ≤ z)
    (h : (∏ z ∈ S, ((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097) :
    S.card < 4 := by
  let f (z : ℕ) : ℚ := (z+1)/((z : ℚ)-2-S.card)
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ)-2-S.card := by
    have h' : (S.card : ℚ)+3 ≤ z := by exact_mod_cast hs z hz
    linarith
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (le_div_iff₀ (pos z hz)).mpr
    have : (0 : ℚ) ≤ S.card := by positivity
    linarith
  have aux (T : Finset ℕ) (hT : T ⊆ S) : 1 ≤ ∏ z ∈ T, f z := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      rw [prod_insert hp]
      have hp1 := one p (hT (mem_insert_self p T))
      have hT1 := ih (fun _ hz => hT (mem_insert_of_mem hz))
      exact one_le_mul_of_one_le_of_one_le hp1 hT1
  have hle : f 3329 ≤ ∏ z ∈ S, f z := by
    rw [← mul_prod_erase S f hm]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (aux _ (erase_subset 3329 S)) (zero_le_one.trans (one 3329 hm))
  have hmul := (div_le_iff₀ (pos 3329 hm)).mp (hle.trans h)
  by_contra! hc
  have h4 : (4 : ℚ) ≤ S.card := by exact_mod_cast hc
  norm_num at hmul
  linarith


private theorem seed_dvd {a : ℕ} (hm : a % 128 = 64) (hd : 13 ∣ a) :
    ((((2 : ℕ)^64)^13+1) : ℕ) ∣ 2^a+1 := by
  have he : a = 64*(13*(2*(a/1664)+1)) := by omega
  rw [he, pow_mul, pow_mul]
  simpa only [one_pow] using (Odd.nat_add_dvd_pow_add_pow (x := ((2 : ℕ)^64)^13) (y := 1)
    (show Odd (2*(a/1664)+1) from ⟨_, rfl⟩))

private theorem four_of_thirteen {S : Finset ℕ}
    (hex : ∀ m : ℕ, m % 3 = 2 → ∃ p, p.Prime ∧ p ∣ m ∧ p % 3 = 2)
    (hseed : ∀ p : ℕ, p.Prime → p ∣ ((((2 : ℕ)^64)^13+1) : ℕ) → p % 3 = 2 → p ∈ S)
    (ha : ∃ q ∈ S, q % 3 = 1) : 4 ≤ S.card := by
  obtain ⟨p,hp,hd,hm⟩ := hex ((2^64+1) : ℕ) (by decide)
  obtain ⟨r,hr,hrd,hrm⟩ := hex (((((2 : ℕ)^64)^13+1) / ((2^64+1)*3329)) : ℕ) (by decide)
  obtain ⟨q,hq,hqm⟩ := ha
  have hpS := hseed p hp (hd.trans (by decide : ((2^64+1) : ℕ) ∣ ((((2 : ℕ)^64)^13+1) : ℕ))) hm
  have hrS := hseed r hr (hrd.trans (by decide : (((((2 : ℕ)^64)^13+1) / ((2^64+1)*3329)) : ℕ) ∣ ((((2 : ℕ)^64)^13+1) : ℕ))) hrm
  have h3S := hseed 3329 (by norm_num) (by decide) (by decide)
  have hp3 : p ≠ 3329 := by rintro rfl; exact (by decide : ¬3329 ∣ ((2^64+1) : ℕ)) hd
  have hr3 : r ≠ 3329 := by rintro rfl; exact (by decide : ¬3329 ∣ (((((2 : ℕ)^64)^13+1) / ((2^64+1)*3329)) : ℕ)) hrd
  have hpr : p ≠ r := by
    rintro rfl
    have hg := Nat.dvd_gcd hd hrd
    rw [show ((2^64+1) : ℕ).gcd (((((2 : ℕ)^64)^13+1) / ((2^64+1)*3329)) : ℕ) = 1 by decide, Nat.dvd_one] at hg
    exact hp.ne_one hg
  have hpq : p ≠ q := by rintro rfl; rw [hm] at hqm; contradiction
  have hrq : r ≠ q := by rintro rfl; rw [hrm] at hqm; contradiction
  have h3q : 3329 ≠ q := by rintro rfl; norm_num at hqm
  have hsub : ({p,r,3329,q} : Finset ℕ) ⊆ S := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hpS,hrS,h3S,hq⟩
  have hc := card_le_card hsub
  simpa [hpr,hp3,hpq,hr3,hrq,h3q] using hc

theorem thirteen_not_dvd {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hs : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm : (∏ z ∈ S, ((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (hres : padicValNat 2 n % 128 = 64)
    (halt : 274177^2 ∣ n ∨ 137089^2 ∣ n)
    (hex : ∀ m : ℕ, m % 3 = 2 → ∃ p, p.Prime ∧ p ∣ m ∧ p % 3 = 2) :
    ¬ 13 ∣ padicValNat 2 n := by
  intro hd
  have small (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hlt : p < 128) : ¬ p^2 ∣ n := by
    intro h
    exact (Nat.not_le_of_lt hlt) (hs p ((hS p).mpr ⟨hp,h2,h⟩)).1
  have h9 := small 3 (by decide) (by decide) (by decide)
  have h25 := small 5 (by decide) (by decide) (by decide)
  have raw := seed_dvd hres hd
  rw [← Nat.factorization_def n Nat.prime_two] at raw
  have members (p : ℕ) (hp : p.Prime) (hpd : p ∣ ((((2 : ℕ)^64)^13+1) : ℕ)) (hm : p % 3 = 2) : p ∈ S := by
    have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬2 ∣ ((((2 : ℕ)^64)^13+1) : ℕ)) hpd
    have hp5 : p ≠ 5 := by rintro rfl; exact (by decide : ¬5 ∣ ((((2 : ℕ)^64)^13+1) : ℕ)) hpd
    exact (hS p).mpr ⟨hp,hp2,seed_prime_repeated hn h2 h5 h9 h25 hbal hp hp2 hp5 hm (hpd.trans raw)⟩
  have ha : ∃ q ∈ S, q % 3 = 1 := by
    rcases halt with hh|hh
    · exact ⟨274177,(hS _).mpr ⟨by norm_num, by decide, hh⟩,by decide⟩
    · exact ⟨137089,(hS _).mpr ⟨by norm_num, by decide, hh⟩,by decide⟩
  have hc := four_of_thirteen hex members ha
  have hlt := card_lt_four (members 3329 (by norm_num) (by decide) (by decide))
    (fun z hz => (hs z hz).2) hadm
  omega



private theorem three_not_dvd {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n)
    (hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hres : padicValNat 2 n % 128 = 64) (hf : ¬769 ∣ n) : ¬3 ∣ padicValNat 2 n := by
  let a := padicValNat 2 n
  change ¬3 ∣ a
  intro hd
  change a % 128 = 64 at hres
  have he : a = 192 * (2 * (a / 384) + 1) := by omega
  have hdv : 769 ∣ 2^a+1 := by
    rw [he, pow_mul]
    have hh := Odd.nat_add_dvd_pow_add_pow (x := (2:ℕ)^192) (y := 1)
      (show Odd (2*(a/384)+1) from ⟨_,rfl⟩)
    exact (show 769 ∣ (2:ℕ)^192+1 by decide).trans (by simpa using hh)
  change 769 ∣ 2 ^ padicValNat 2 n + 1 at hdv
  rw [← Nat.factorization_def n Nat.prime_two, add_comm] at hdv
  have ht : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hbal]
    exact dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p)
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn⟩)
  exact hf (((show Nat.Prime 769 by norm_num).dvd_mul.mp (hdv.trans ht)).resolve_left (by decide))

private theorem even_of_residue {n : ℕ} (hn : n ≠ 0) (hres : padicValNat 2 n % 128 = 64) :
    2 ∣ n := by
  apply (Nat.prime_two.dvd_iff_one_le_factorization hn).mpr
  rw [Nat.factorization_def n Nat.prime_two]
  omega

private theorem assemble_bounds {a P : ℕ} {E : ℕ → ℕ}
    (ha : a % 128 = 64) (h3 : ¬3 ∣ a) (h13 : ¬13 ∣ a)
    (hP : ∀ p, p.Prime → p ∣ a → p ≠ 2 → p ≠ 3 → p ≠ 13 → p ≤ P)
    (hE : ∀ p, p.Prime → p ∣ a → p ≠ 2 → p ≠ 3 → p ≠ 13 → a.factorization p ≤ E p) :
    a ≤ ∏ p ∈ range (P+3), (p+1)^(E p+6) := by
  have ha0 : a ≠ 0 := by omega
  have hfac : (∏ p ∈ a.primeFactors, p^a.factorization p) = a := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self ha0
  have bounds (p : ℕ) (hp : p ∈ a.primeFactors) : p < P+3 ∧ a.factorization p ≤ E p+6 := by
    obtain ⟨hpri,hd,-⟩ := Nat.mem_primeFactors.mp hp
    by_cases h : p = 2
    · subst p
      have hval : a.factorization 2 < 7 := by
        by_contra! h7
        have h128 : 128 ∣ a := (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mpr h7
        omega
      omega
    · have hne3 : p ≠ 3 := by rintro rfl; exact h3 hd
      have hne13 : p ≠ 13 := by rintro rfl; exact h13 hd
      exact ⟨by have := hP p hpri hd h hne3 hne13; omega,
        by have := hE p hpri hd h hne3 hne13; omega⟩
  calc
    a = ∏ p ∈ a.primeFactors, p^a.factorization p := hfac.symm
    _ ≤ ∏ p ∈ a.primeFactors, (p+1)^(E p+6) := by
      apply prod_le_prod'
      intro p hp
      exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans
        (Nat.pow_le_pow_right (by omega) (bounds p hp).2)
    _ ≤ ∏ p ∈ range (P+3), (p+1)^(E p+6) := by
      apply prod_le_prod_of_subset_of_one_le'
      · exact fun p hp => mem_range.mpr (bounds p hp).1
      · exact fun p _ _ => Nat.one_le_pow _ _ (by omega)

-- Bound the odd primes that divide the seed index, apart from the two excluded primes.
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    ∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p ≠ 2 → p ≠ 3 → p ≠ 13 → p ≤ P

-- For each remaining odd prime separately, bound its multiplicity in the seed index.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 13 → ∃ E : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    p ∣ padicValNat 2 n → (padicValNat 2 n).factorization p ≤ E

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  rintro ⟨P, hP⟩ hE
  let E (p : ℕ) : ℕ :=
    if h : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 13 then
      Classical.choose (hE p h.1 h.2.1 h.2.2.1 h.2.2.2)
    else 0
  refine ⟨∏ p ∈ range (P+3), (p+1)^(E p+6), ?_⟩
  intro n hn hodd S hS hs hadm h4 h3n h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hthick hcard hres halt
  have hn0 := hn.2.ne'
  have h2 := even_of_residue hn0 hres
  have hbal := prod_eq_two_mul hn
  have h769 : ¬769 ∣ n := by
    intro hd
    have h := hsmall 769 (by norm_num) hd (by decide)
    norm_num at h
  have h3 := three_not_dvd hn0 h2 hbal hres h769
  have h13 := thirteen_not_dvd hn0 h2 h5 hbal hS hs hadm hres halt exists_prime_mod3
  apply assemble_bounds (P := P) (E := E) hres h3 h13
  · exact hP n hn hodd S hS hs hadm h4 h3n h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hthick hcard hres halt
  · intro p hp hd hp2 hp3 hp13
    have hspec := Classical.choose_spec (hE p hp hp2 hp3 hp13) n hn hodd S hS hs hadm h4 h3n h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hthick hcard hres halt hd
    have hEeq : E p = Classical.choose (hE p hp hp2 hp3 hp13) :=
      dif_pos ⟨hp, hp2, hp3, hp13⟩
    rw [hEeq]
    exact hspec

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2
