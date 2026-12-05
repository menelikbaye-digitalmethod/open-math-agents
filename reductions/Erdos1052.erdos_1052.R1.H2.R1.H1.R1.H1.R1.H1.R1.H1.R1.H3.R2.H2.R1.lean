import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2
import Mathlib.NumberTheory.Fermat

/-!
Remove a large prime divisor of the binary seed and eight forced simple primes.
The first residual equation has no factor of three in its shifted product.
The second allows at most one. The small support cut has a separate kernel
certificate using the frontier of @chrisneeley, @ryansolves and @aroth01.
The extraction of a large binary-seed prime follows their PR 46431.

Credit: @billylubanski
-/
-- uses note #228764

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1

open Finset Nat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow exists_prime_mod3)

set_option maxHeartbeats 1600000 in
private theorem split_seed {m : ℕ} (hm : 64 ≤ m) (hb : 1048576 ∣ m) :
    ∃ r t : ℕ, r.Prime ∧ r % 3 = 2 ∧ r % 2097152 = 1 ∧ r*t=2^m+1 := by
  obtain ⟨b,hb⟩ := hb
  have hpar : 2 ∣ m := (by decide : 2 ∣ 1048576).trans ⟨b,hb⟩
  obtain ⟨z,hz⟩ := hpar
  have hmod : 2^m % 3 = 1 := by
    rw [hz,pow_mul,Nat.pow_mod (2^2) z]
    norm_num
  obtain ⟨r,hr,hd,hr3⟩ := exists_prime_mod3 (2^m+1) (by rw [Nat.add_mod,hmod])
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h := dvd_pow_self 2 (show m ≠ 0 by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right h).mp hd)
  have hd' : r ∣ (2^b)^(2^20)+1 := by
    rw [← pow_mul, Nat.mul_comm b]
    change r ∣ 2^(1048576*b)+1
    rwa [← hb]
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 hd'
  norm_num at hk
  obtain ⟨t,ht⟩ := hd
  have rem (x y : ℕ) (hx : x=y*2097152+1) : x%2097152=1 := by simp [hx,Nat.add_mod]
  exact ⟨r,t,hr,hr3,rem r k hk,ht.symm⟩

private theorem large_residue {r : ℕ} (hr : r.Prime) (h : r%2097152=1) : 61 < r := by
  by_contra! small
  rw [Nat.mod_eq_of_lt (by omega : r < 2097152)] at h
  exact hr.ne_one h

private theorem plus_one_three {r : ℕ} (h : r%3=2) : 3 ∣ r+1 := by omega

private theorem peel {P S : Finset ℕ} {m r t A B g v w : ℕ}
    (hr : r ∈ P) (hr0 : 0 < r) (hS : S ⊆ P.erase r)
    (ht : r*t=2^m+1) (h3 : 3 ∣ r+1)
    (hbal : (2^m+1)*244*(∏ p ∈ P, (p+1)) = 2^(m+1)*243*(∏ p ∈ P, p))
    (hlim : ¬3^6 ∣ ∏ p ∈ P, (p+1))
    (ha : 244*(∏ p ∈ S, (p+1))=g*A) (hb : 243*(∏ p ∈ S,p)=g*B)
    (hg : 0 < g) (hv : v ∣ ∏ p ∈ S, (p+1)) (hw : 3*v*w=3^6) :
    let Q := P.erase r \ S
    (¬w ∣ ∏ p ∈ Q, (p+1)) ∧
    A*(2^m+1+t)*(∏ p ∈ Q, (p+1))=B*2^(m+1)*(∏ p ∈ Q,p) := by
  let Q := P.erase r \ S
  change (¬w ∣ ∏ p ∈ Q, (p+1)) ∧ _
  have part (f : ℕ → ℕ) :
      (∏ p ∈ P, f p) = f r*(∏ p ∈ S,f p)*(∏ p ∈ Q,f p) := by
    have hx := prod_sdiff (f:=f) hS
    change (∏ p ∈ Q,f p)*(∏ p ∈ S,f p) = ∏ p ∈ P.erase r,f p at hx
    rw [← mul_prod_erase P f hr,← hx]
    ring
  have hplus := part (fun p => p+1)
  have hplain := part (fun p => p)
  constructor
  · intro hd
    apply hlim
    rw [hplus,←hw]
    exact mul_dvd_mul (mul_dvd_mul h3 hv) hd
  · have hrt : t*(r+1)=2^m+1+t := by rw [← ht]; ring
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hr0 hg)
    change r*g*(A*(2^m+1+t)*(∏ p ∈ Q,(p+1)))=r*g*(B*2^(m+1)*(∏ p ∈ Q,p))
    rw [← hrt]
    calc
      _ = r*t*(244*(∏ p ∈ S,(p+1)))*(r+1)*(∏ p ∈ Q,(p+1)) := by rw [ha]; ring
      _ = (2^m+1)*244*(∏ p ∈ P,(p+1)) := by rw [ht,hplus]; ring
      _ = 2^(m+1)*243*(∏ p ∈ P,p) := hbal
      _ = r*(243*(∏ p ∈ S,p))*2^(m+1)*(∏ p ∈ Q,p) := by rw [hplain]; ring
      _ = _ := by rw [hb]; ring

/-- The finite support cut for the high binary exponent. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) → n.factorization 3 = 5 →
    64 ≤ padicValNat 2 n → 1048576 ∣ padicValNat 2 n →
    5 ∣ n → 7 ∣ n → 19 ∣ n → 11 ∣ n ∧ 13 ∣ n ∧ (17 ∣ n ∨ 23 ∣ n)

/-- Removing the 17 support leaves only primes congruent to one modulo three. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ m r t : ℕ, ∀ Q : Finset ℕ, 64 ≤ m → 1048576 ∣ m →
    r.Prime → r % 3 = 2 → r % 2097152 = 1 → r*t = 2^m+1 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ r ∧
      q ∉ ({5,7,11,13,17,19,31,61} : Finset ℕ)) →
    ¬ (3 ∣ ∏ q ∈ Q, (q+1)) →
    262144*(2^m+1+t)*(∏ q ∈ Q, (q+1)) = 138567*2^(m+1)*(∏ q ∈ Q, q) →
    m ≤ A

/-- Removing the 23 support leaves at most one single factor of three. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ m r t : ℕ, ∀ Q : Finset ℕ, 64 ≤ m → 1048576 ∣ m →
    r.Prime → r % 3 = 2 → r % 2097152 = 1 → r*t = 2^m+1 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ r ∧
      q ∉ ({5,7,11,13,19,23,31,61} : Finset ℕ)) →
    ¬ (9 ∣ ∏ q ∈ Q, (q+1)) →
    1048576*(2^m+1+t)*(∏ q ∈ Q, (q+1)) = 562419*2^(m+1)*(∏ q ∈ Q, q) →
    m ≤ A

section
set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2.H2 := by
  intro cut ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 64 (max A B),?_⟩
  intro n hn hu he hbig h5 h7 h19
  let m := padicValNat 2 n
  change m ≤ _
  by_cases hm : 64 ≤ m
  swap
  · omega
  obtain ⟨h11,h13,hcase⟩ := cut n hn hu he hm hbig h5 h7 h19
  have hn0 := hn.2.ne'
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hn2 : ¬2 ≤ n.factorization p := fun hc =>
      h3 ((hu p).mp ⟨hpr,h2,(hpr.pow_dvd_iff_le_factorization hn0).mpr hc⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; decide)
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,h3n,hn0⟩) (by decide) hs
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  rw [Nat.factorization_def n Nat.prime_two,he] at E
  change (2^m+1)*(1+3^5)*(∏ p ∈ P,(p+1))=2^(m+1)*3^5*(∏ p ∈ P,p) at E
  have hP3 {p : ℕ} (hp : p ∈ P) : p ≠ 3 := by
    exact fun hx => (mem_filter.mp hp).2 (mem_singleton.mpr hx)
  have mem {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (hd : p ∣ n) : p ∈ P := by
    simp [P,Finset.mem_filter,Nat.mem_primeFactors,hp,h2,h3,hd,hn0]
  obtain ⟨cl,seed,_,_,_,_,oddSeed,_⟩ :=
    facts hP (prime_dvd_prime_pow (z:=3) (e:=5) Nat.prime_three) E
  have h61 : 61 ∈ P := oddSeed 61 (by norm_num) (by decide) (by decide) (by decide)
  have h31 : 31 ∈ P := cl 31 (by norm_num) (by decide) (by decide) 61 h61 (by decide)
  obtain ⟨r,t,hr,hr3,hr21,ht⟩ := split_seed hm hbig
  have hrbig := large_residue hr hr21
  have ne_small {c : ℕ} (hc : c ≤ 61) : c ≠ r := Nat.ne_of_lt (lt_of_le_of_lt hc hrbig)
  have hrP := seed r hr (ne_small (by decide)).symm
    (fun h => ne_small (c:=3) (by decide) (mem_singleton.mp h).symm) ⟨t,ht.symm⟩
  have h3r := plus_one_three hr3
  have hlim : ¬3^6 ∣ ∏ p ∈ P,(p+1) := by
    intro hd
    have hfull : 3 * 3^5 ∣ (2^m+1)*(1+3^5)*(∏ p ∈ P,(p+1)) := hd.mul_left _
    rw [E] at hfull
    have h2 : 3^5*3 ∣ 3^5*(2^(m+1)*(∏ p ∈ P,p)) := by
      have e : 3^5*(2^(m+1)*(∏ p ∈ P,p))=2^(m+1)*3^5*(∏ p ∈ P,p) := by ring
      rw [e,mul_comm (3^5) 3]
      exact hfull
    have hsmall := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3^5) h2
    rcases Nat.prime_three.dvd_mul.mp hsmall with hp | hp
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hp)
    · obtain ⟨q,hq,hdq⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hp
      exact hP3 hq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).mp hdq).symm
  have hcommon : ({5,7,11,13,19,31,61} : Finset ℕ) ⊆ P.erase r := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply mem_erase.mpr <;>
      refine ⟨ne_small (by decide),?_⟩ <;> first | assumption | apply mem (by norm_num) (by decide) (by decide); assumption
  have members (S : Finset ℕ) (q : ℕ) (hq : q ∈ P.erase r \ S) :
      q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ r ∧ q ∉ S := by
    obtain ⟨hq,hs⟩ := mem_sdiff.mp hq
    have hp := Finset.mem_of_mem_erase hq
    exact ⟨(hP q hp).1,(hP q hp).2,hP3 hp,ne_of_mem_erase hq,hs⟩
  change (2^m+1)*244*(∏ p ∈ P,(p+1))=2^(m+1)*243*(∏ p ∈ P,p) at E
  rcases hcase with h17 | h23
  · let S : Finset ℕ := {5,7,11,13,17,19,31,61}
    have hS : S ⊆ P.erase r := by
      intro p hp
      by_cases h : p=17
      · subst p; exact mem_erase.mpr ⟨ne_small (by decide),mem (by norm_num) (by decide) (by decide) h17⟩
      · apply hcommon
        simpa [S,h] using hp
    obtain ⟨hb,hh⟩ := peel (A:=262144) (B:=138567) (g:=5360985) (v:=81) (w:=3)
      hrP hr.pos hS ht h3r E hlim (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide)
    have := hA m r t (P.erase r \ S) hm hbig hr hr3 hr21 ht (members S) hb hh
    exact le_trans this (le_trans (le_max_left A B) (le_max_right 64 (max A B)))
  · let S : Finset ℕ := {5,7,11,13,19,23,31,61}
    have hS : S ⊆ P.erase r := by
      intro p hp
      by_cases h : p=23
      · subst p; exact mem_erase.mpr ⟨ne_small (by decide),mem (by norm_num) (by decide) (by decide) h23⟩
      · apply hcommon
        simpa [S,h] using hp
    obtain ⟨hb,hh⟩ := peel (A:=1048576) (B:=562419) (g:=1786995) (v:=27) (w:=9)
      hrP hr.pos hS ht h3r E hlim (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide)
    have := hB m r t (P.erase r \ S) hm hbig hr hr3 hr21 ht (members S) hb hh
    exact le_trans this (le_trans (le_max_right A B) (le_max_right 64 (max A B)))

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1
