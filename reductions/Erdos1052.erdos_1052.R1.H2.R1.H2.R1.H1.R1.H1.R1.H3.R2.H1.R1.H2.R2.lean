import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1

/-! Restrictions on the multiplicities of direct prime divisors of the seed. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2
-- Credit: @Pasx71

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2


private theorem odd_multiple {r d e q : ℕ} (hm : e % (2*d) = d) (hd : q ∣ r^d+1) :
    q ∣ r^e+1 := by
  have he : e = d*(2*(e/(2*d))+1) := by
    calc
      e = e % (2*d) + 2*d*(e/(2*d)) := (Nat.mod_add_div e (2*d)).symm
      _ = d*(2*(e/(2*d))+1) := by rw [hm]; ring
  rw [he,pow_mul]
  have ho : Odd (2*(e/(2*d))+1) := ⟨_,rfl⟩
  have hh := Odd.nat_add_dvd_pow_add_pow (x := r^d) (y := 1) ho
  exact hd.trans (by simpa only [one_pow] using hh)

-- A forbidden small prime dividing a component successor would also divide n.
theorem residue_obstruction {n r : ℕ} (hn : n ≠ 0)
    (hr : r.Prime) (hd : r ∣ n)
    (balance : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)
    (gap : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    : ∀ d q : ℕ, q.Prime → q < 1899 →
      ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
      q ∣ r^d+1 → n.factorization r % (2*d) ≠ d := by
  have part : 1 + r^n.factorization r ∣ 2*n := by
    rw [← balance]
    exact dvd_prod_of_mem (fun p => 1+p^n.factorization p) (Nat.mem_primeFactors.mpr ⟨hr,hd,hn⟩)
  intro d q hq hlt no cert hm
  have hw : q ∣ 1+r^n.factorization r := by
    simpa only [Nat.add_comm] using odd_multiple hm cert
  rcases hq.dvd_mul.mp (hw.trans part) with h|h
  · exact no (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  · exact no (gap q hq h hlt)

set_option maxRecDepth 8192 in
theorem multiplicity_of_direct_supplier {n r : ℕ} (hn : n ≠ 0)
    (hr : r.Prime) (hd : r ∣ n)
    (balance : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)
    (gap : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (even : Even (n.factorization r)) (caseR : r=110849 ∨ r=143873) :
    64 ∣ n.factorization r ∧ n.factorization r % 256 ≠ 128 := by
  have exclude := residue_obstruction hn hr hd balance gap
  obtain ⟨k,hk⟩ := even
  rcases caseR with h|h <;> subst r
  · have h2 := exclude 2 97 (by norm_num) (by decide) (by decide) (by decide)
    have h4 := exclude 4 17 (by norm_num) (by decide) (by decide) (by decide)
    have h8 := exclude 8 577 (by norm_num) (by decide) (by decide) (by decide)
    have h16 := exclude 16 193 (by norm_num) (by decide) (by decide) (by decide)
    have h32 := exclude 32 769 (by norm_num) (by decide) (by decide) (by decide)
    exact ⟨by omega, exclude 128 257 (by norm_num) (by decide) (by decide) (by decide)⟩
  · have h2 := exclude 2 97 (by norm_num) (by decide) (by decide) (by decide)
    have h4 := exclude 4 17 (by norm_num) (by decide) (by decide) (by decide)
    have h8 := exclude 8 1409 (by norm_num) (by decide) (by decide) (by decide)
    have h16 := exclude 16 673 (by norm_num) (by decide) (by decide) (by decide)
    have h32 := exclude 32 193 (by norm_num) (by decide) (by decide) (by decide)
    exact ⟨by omega, exclude 128 257 (by norm_num) (by decide) (by decide) (by decide)⟩


set_option maxRecDepth 8192 in
theorem other_multiplicities {n r : ℕ} (even : r%3=2 → Even (n.factorization r))
    (exclude : ∀ d q : ℕ, q.Prime → q < 1899 →
      ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
      q ∣ r^d+1 → n.factorization r % (2*d) ≠ d) :
    ((r=75521 ∨ r=184577 ∨ r=224513) → 32 ∣ n.factorization r) ∧
    (r=98561 → 16 ∣ n.factorization r) ∧
    ((r=7937 ∨ r=11777) → 8 ∣ n.factorization r) := by
  refine ⟨?_,?_,?_⟩
  · rintro (rfl|rfl|rfl)
    · obtain ⟨k,hk⟩ := even (by decide)
      have h2 := exclude 2 173 (by norm_num) (by decide) (by decide) (by decide)
      have h4 := exclude 4 1193 (by norm_num) (by decide) (by decide) (by decide)
      have h8 := exclude 8 17 (by norm_num) (by decide) (by decide) (by decide)
      have h16 := exclude 16 97 (by norm_num) (by decide) (by decide) (by decide)
      omega
    · obtain ⟨k,hk⟩ := even (by decide)
      have h2 := exclude 2 353 (by norm_num) (by decide) (by decide) (by decide)
      have h4 := exclude 4 17 (by norm_num) (by decide) (by decide) (by decide)
      have h8 := exclude 8 113 (by norm_num) (by decide) (by decide) (by decide)
      have h16 := exclude 16 193 (by norm_num) (by decide) (by decide) (by decide)
      omega
    · obtain ⟨k,hk⟩ := even (by decide)
      have h2 := exclude 2 89 (by norm_num) (by decide) (by decide) (by decide)
      have h4 := exclude 4 41 (by norm_num) (by decide) (by decide) (by decide)
      have h8 := exclude 8 17 (by norm_num) (by decide) (by decide) (by decide)
      have h16 := exclude 16 97 (by norm_num) (by decide) (by decide) (by decide)
      omega
  · rintro rfl
    obtain ⟨k,hk⟩ := even (by decide)
    have h2 := exclude 2 13 (by norm_num) (by decide) (by decide) (by decide)
    have h4 := exclude 4 41 (by norm_num) (by decide) (by decide) (by decide)
    have h8 := exclude 8 17 (by norm_num) (by decide) (by decide) (by decide)
    omega
  · rintro (rfl|rfl)
    · obtain ⟨k,hk⟩ := even (by decide)
      have h2 := exclude 2 373 (by norm_num) (by decide) (by decide) (by decide)
      have h4 := exclude 4 17 (by norm_num) (by decide) (by decide) (by decide)
      omega
    · obtain ⟨k,hk⟩ := even (by decide)
      have h2 := exclude 2 17 (by norm_num) (by decide) (by decide) (by decide)
      have h4 := exclude 4 521 (by norm_num) (by decide) (by decide) (by decide)
      omega



private theorem repeated_if_three {n q : ℕ} (hn : n ≠ 0) (h5 : 5 ∣ n)
    (h9 : ¬9 ∣ n) (h25 : ¬25 ∣ n)
    (balance : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)
    (hq : q.Prime) (hd : q ∣ n) (hne : q ≠ 5) (hm : q % 3 = 2) : q^2 ∣ n := by
  have simple {p : ℕ} (hp : p.Prime) (h : p ∣ n) (hs : ¬p^2 ∣ n) : n.factorization p = 1 := by
    have lo := (hp.dvd_iff_one_le_factorization hn).mp h
    have hi := mt (hp.pow_dvd_iff_le_factorization hn).mpr hs
    omega
  by_contra hh
  have eq5 := simple (by norm_num : Nat.Prime 5) h5 h25
  have eqq := simple hq hd hh
  let f (p : ℕ) := 1+p^n.factorization p
  have sub : ({q,5} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [insert_subset_iff,singleton_subset_iff,Nat.mem_primeFactors]
    exact ⟨⟨hq,hd,hn⟩,by norm_num,h5,hn⟩
  have dvdP := Finset.prod_dvd_prod_of_subset _ _ f sub
  rw [prod_pair hne] at dvdP
  change _ ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) at dvdP
  rw [balance] at dvdP
  have d1 : 3 ∣ f q := by dsimp [f]; rw [eqq,pow_one]; omega
  have d2 : 3 ∣ f 5 := by dsimp [f]; rw [eq5]; decide
  have d9 : 3*3 ∣ 2*n := (mul_dvd_mul d1 d2).trans dvdP
  omega

-- The odd part of 110849^64+1 splits into 163841 and a coprime cofactor. Both are 2 modulo 3.
theorem two_more {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0) (h5 : 5 ∣ n)
    (balance : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hs : ∀ z ∈ S, 128 ≤ z)
    (mem : 110849 ∈ S) (hm : n.factorization 110849 % 128 = 64)
    (hex : ∀ m : ℕ, m % 3 = 2 → ∃ p, p.Prime ∧ p ∣ m ∧ p % 3 = 2) :
    163841 ∈ S ∧ ∃ p ∈ S, p % 3 = 2 ∧ p ≠ 163841 ∧ p ≠ 110849 ∧ p ≠ 67280421310721 := by
  let B : ℕ := 110849^64+1
  let C : ℕ := B/(2*163841)
  have primeR := ((hS _).mp mem).1
  have divR : 110849 ∣ n := (dvd_pow_self 110849 (by decide : 2 ≠ 0)).trans ((hS _).mp mem).2.2
  have part : 1+110849^n.factorization 110849 ∣ 2*n := by
    rw [← balance]
    exact dvd_prod_of_mem (fun p => 1+p^n.factorization p)
      (Nat.mem_primeFactors.mpr ⟨primeR,divR,hn⟩)
  have baseD : B ∣ 2*n := by
    have d := odd_multiple (d:=64) (r:=110849) hm (dvd_refl B)
    exact (show B ∣ 1+110849^n.factorization 110849 by simpa only [Nat.add_comm] using d).trans part
  have small (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hlt : p < 128) : ¬p^2 ∣ n := by
    intro h
    exact (Nat.not_le_of_lt hlt) (hs p ((hS _).mpr ⟨hp,h2,h⟩))
  have h9 := small 3 (by norm_num) (by decide) (by decide)
  have h25 := small 5 (by norm_num) (by decide) (by decide)
  have useP (p : ℕ) (hp : p.Prime) (hd : p ∣ B/2) (hmod : p%3=2) : p ∈ S := by
    have h2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬2 ∣ B/2) hd
    have h5' : p ≠ 5 := by rintro rfl; exact (by decide : ¬5 ∣ B/2) hd
    have hd' := (hp.dvd_mul.mp (hd.trans ((by decide : B/2 ∣ B).trans baseD))).resolve_left
      (fun d => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d))
    exact (hS p).mpr ⟨hp,h2,repeated_if_three hn h5 h9 h25 balance hp hd' h5' hmod⟩
  obtain ⟨p,hp,hd,hmod⟩ := hex C (by decide)
  exact ⟨useP 163841 (by norm_num) (by decide) (by decide),
    p,useP p hp (hd.trans (by decide : C ∣ B/2)) hmod,hmod,
    by rintro rfl; exact (by decide : ¬163841 ∣ C) hd,
    by rintro rfl; exact (by decide : ¬110849 ∣ C) hd,
    by rintro rfl; exact (by decide : ¬67280421310721 ∣ C) hd⟩


-- The two direct suppliers whose exponent is certified to be a multiple of 64.
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → 1899 ≤ r → r % 128 = 1 →
    128 ∣ orderOf (2 : ZMod r) → ¬ 256 ∣ orderOf (2 : ZMod r) → ¬ 3 ∣ orderOf (2 : ZMod r) →
    (r=110849 ∨ r=143873) →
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
      (64 ∣ n.factorization r ∧ n.factorization r % 256 ≠ 128 ∧
       (r=110849 → n.factorization r % 128 = 64 →
        163841 ∈ S ∧ ∃ p ∈ S, p%3=2 ∧ p≠163841 ∧ p≠110849 ∧ p≠67280421310721)) → padicValNat 2 n ≤ A

-- Other suppliers retain the arithmetic test for every exponent residue and six explicit multiplicity bounds.
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → 1899 ≤ r → r % 128 = 1 →
    128 ∣ orderOf (2 : ZMod r) → ¬ 256 ∣ orderOf (2 : ZMod r) → ¬ 3 ∣ orderOf (2 : ZMod r) →
    ¬(r=110849 ∨ r=143873) →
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
      ((∀ d q : ℕ, q.Prime → q < 1899 →
      ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
      q ∣ r^d+1 → n.factorization r % (2*d) ≠ d) ∧
       ((r=75521 ∨ r=184577 ∨ r=224513) → 32 ∣ n.factorization r) ∧
       (r=98561 → 16 ∣ n.factorization r) ∧
       ((r=7937 ∨ r=11777) → 8 ∣ n.factorization r)) → padicValNat 2 n ≤ A

section

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.H2 := by
  intro h1 h2 r hrlo hrhi hrmod ho ho' ho3
  by_cases key : r=110849 ∨ r=143873
  · obtain ⟨A,bound⟩ := h1 r hrlo hrhi hrmod ho ho' ho3 key
    refine ⟨A, ?_⟩
    intro n hn hodd S hS hs hadm h4 h3n h5 h7 h19 hN h16 h64 h31 hgap h223 h991 h1783 ha hthick hcard hmem hseed hres h3 hQ hab htwo h8 h32 h128
    apply bound n hn hodd S hS hs hadm h4 h3n h5 h7 h19 hN h16 h64 h31 hgap h223 h991 h1783 ha hthick hcard hmem hseed hres h3 hQ hab htwo h8 h32 h128
    obtain ⟨hp, -, hsq⟩ := (hS r).mp hmem
    have hd : r ∣ n := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hsq
    have ev (hm : r%3=2) : Even (n.factorization r) :=
      (hN S (by rfl) (fun z hz => ⟨((hS _).mp hz).1,hs z hz⟩) hadm).2 r hmem hm
    have hm : r%3=2 := by rcases key with h|h <;> rw [h]
    obtain ⟨v,w⟩ := multiplicity_of_direct_supplier hn.2.ne' hp hd
      (prod_eq_two_mul hn) hgap (ev hm) key
    refine ⟨v,w,?_⟩
    rintro rfl he
    exact two_more hn.2.ne' h5 (prod_eq_two_mul hn) hS (fun z hz => (hs z hz).1)
      hmem he exists_prime_mod3
  · obtain ⟨A,bound⟩ := h2 r hrlo hrhi hrmod ho ho' ho3 key
    refine ⟨A, ?_⟩
    intro n hn hodd S hS hs hadm h4 h3n h5 h7 h19 hN h16 h64 h31 hgap h223 h991 h1783 ha hthick hcard hmem hseed hres h3 hQ hab htwo h8 h32 h128
    apply bound n hn hodd S hS hs hadm h4 h3n h5 h7 h19 hN h16 h64 h31 hgap h223 h991 h1783 ha hthick hcard hmem hseed hres h3 hQ hab htwo h8 h32 h128
    obtain ⟨hp, -, hsq⟩ := (hS r).mp hmem
    have hd : r ∣ n := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hsq
    have ev (hm : r%3=2) : Even (n.factorization r) :=
      (hN S (by rfl) (fun z hz => ⟨((hS _).mp hz).1,hs z hz⟩) hadm).2 r hmem hm
    have ex := residue_obstruction hn.2.ne' hp hd (prod_eq_two_mul hn) hgap
    exact ⟨ex,other_multiplicities ev ex⟩

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2
