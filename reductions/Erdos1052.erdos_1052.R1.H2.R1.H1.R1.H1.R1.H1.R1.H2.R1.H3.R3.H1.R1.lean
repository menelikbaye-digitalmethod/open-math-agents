import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3
import Mathlib.NumberTheory.Fermat

/-! The exact singleton-seed step follows from two fixed inequalities for sets
of primes. Neither inequality mentions unitary perfect numbers or an exponent
of two in such a number.

The first inequality concerns sets whose successors together spend at most six
factors of three. Removing the distinguished seed of an actual solution gives
such a set. A uniform gap below two then bounds that seed by 2^258. In the
second inequality the larger budget is seven, but the seed lies among prime
factors of Fermat numbers with indices from 20 through 256. The two gaps can
be checked with rational arithmetic and successor paths. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1
-- Credit: @nocluetoday

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow facts)

def H1 : Prop := ∀ P : Finset ℕ,
  (∀ p ∈ P, p.Prime ∧ 3 < p) →
  ({5,7,23,137,547} : Finset ℕ) ⊆ P →
  (∃ a : ℕ, (∏ p ∈ P, (p+1)) ∣ 2^a * 3^6 * ∏ p ∈ P.erase 547, p) →
  2188 * (∏ p ∈ P, (p+1)) < 4374 * ∏ p ∈ P, p →
  (2^256+1)*2188*(∏ p ∈ P, (p+1)) < 2^256*4374*∏ p ∈ P, p

def H2 : Prop := ∀ P : Finset ℕ,
  (∀ p ∈ P, p.Prime ∧ 3 < p) →
  ({5,7,23,137,547} : Finset ℕ) ⊆ P →
  (∃ a : ℕ, (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) →
  (∃ q ∈ P, q < 2^258 ∧ q % 3 = 2 ∧ q % 2097152 = 1 ∧
    ∃ t : ℕ, 20 ≤ t ∧ t ≤ 256 ∧ q ∣ 2^(2^t)+1) →
  2188 * (∏ p ∈ P, (p+1)) < 4374 * ∏ p ∈ P, p →
  (2^256+1)*2188*(∏ p ∈ P, (p+1)) < 2^256*4374*∏ p ∈ P, p

/-- Removing the seed changes the ratio by its single factor (q+1)/q.
Two multiplicative errors of size at most 1/(2B+1) fit inside 1/B. -/
theorem two_errors {B b q : ℕ} (hb : 2*B+1 ≤ b) (hq : 2*B+1 ≤ q) :
    B*(b+1)*(q+1) ≤ (B+1)*b*q := by
  have h₁ := Nat.mul_le_mul_right b hq
  have h₂ := Nat.mul_le_mul_left q hb
  nlinarith only [h₁,h₂,hb,hq]

theorem below_ratio {b q x y : ℕ} (hx : 0 < x) (h :
    (b+1)*(q+1)*x = b*q*y) : x < y := by
  by_contra! ge
  have le := Nat.mul_le_mul_left (b*q) ge
  nlinarith only [le,h,hx,Nat.zero_le (b*x),Nat.zero_le (q*x)]

theorem near_deleted {B b q x y : ℕ} (hb : 2*B+1 ≤ b) (hq : 2*B+1 ≤ q)
    (h : (b+1)*(q+1)*x = b*q*y) : B*y ≤ (B+1)*x := by
  have e := two_errors hb hq
  have hpos : 0 < b*q := Nat.mul_pos (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc
    b*q*(B*y) = B*((b+1)*(q+1)*x) := by rw [h]; ring
    _ = (B*(b+1)*(q+1))*x := by ring
    _ ≤ ((B+1)*b*q)*x := Nat.mul_le_mul_right x e
    _ = b*q*((B+1)*x) := by ring

theorem near_full {B b x y : ℕ} (hB : B ≤ b) (hb : 0 < b)
    (h : (b+1)*x=b*y) : B*y ≤ (B+1)*x := by
  have e : B*(b+1) ≤ (B+1)*b := by nlinarith only [hB]
  refine Nat.le_of_mul_le_mul_left ?_ hb
  calc
    b*(B*y) = B*((b+1)*x) := by rw [h]; ring
    _ = (B*(b+1))*x := by ring
    _ ≤ ((B+1)*b)*x := Nat.mul_le_mul_right x e
    _ = b*((B+1)*x) := by ring

/-- The inherited Fermat seed comes from one definite level. A bound on the
seed bounds that level without bounding the odd part of the exponent. -/
theorem fermat_window {m q : ℕ} (hm : 0 < m) (hm20 : 1048576 ∣ m)
    (hq : q.Prime) (hne : q ≠ 2)
    (hseed : ∀ d : ℕ, 2 ∣ d → m % (2*d) = d → q ∣ 2^d+1) :
    ∃ t, 20 ≤ t ∧ q ∣ 2^(2^t)+1 ∧ q % 2097152 = 1 ∧ (q < 2^258 → t ≤ 256) := by
  obtain ⟨t,b,hb,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m) hm.ne' 2 (by decide)
  have powpos : 0 < (2:ℕ)^t := by positivity
  have ht : 20 ≤ t := by
    by_contra! h
    have hd : 2^(t+1) ∣ m := (pow_dvd_pow 2 (by omega : t+1 ≤ 20)).trans hm20
    rw [e, pow_succ] at hd
    exact hb (Nat.dvd_of_mul_dvd_mul_left powpos hd)
  have hmres : m % (2*2^t) = 2^t := by
    rw [e,Nat.mul_comm 2 (2^t),Nat.mul_mod_mul_left,show b%2=1 by omega,Nat.mul_one]
  have hd := hseed (2^t) (dvd_pow_self 2 (by omega)) hmres
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hne hd
  have hkpos : 0 < k := by
    by_contra! hz
    have : k=0 := by omega
    rw [this,zero_mul,zero_add] at hk
    exact hq.ne_one hk
  have hcoef : 2097152 ∣ 2^(t+1) := pow_dvd_pow 2 (by omega : 21 ≤ t+1)
  have hmod : q % 2097152 = 1 := by
    obtain ⟨u,hu⟩ := hcoef
    have he : q = 2097152*(k*u)+1 := by rw [hk,hu]; ring
    omega
  refine ⟨t,ht,hd,hmod,fun bound => ?_⟩
  by_contra! too
  have hlarge : (2:ℕ)^258 ≤ 2^(t+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : 2^(t+1) ≤ k*2^(t+1) := by simpa using Nat.mul_le_mul_right (2^(t+1)) hkpos
  omega

theorem value_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 3 ∉ P ∧
      (2 ^ padicValNat 2 n + 1) * (1 + 3^7) * ∏ p ∈ P, (p+1) =
        2^(padicValNat 2 n+1)*3^7*∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  exact ⟨_, hP, (fun h3 => (Finset.mem_filter.mp h3).2 (Finset.mem_singleton_self 3)), E⟩

theorem support_points {P : Finset ℕ} {m : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P) (hm : 10 ≤ m)
    (E : (2^m+1)*(1+3^7)*∏ p ∈ P,(p+1) = 2^(m+1)*3^7*∏ p ∈ P,p) :
    ({5,7,23,137,547} : Finset ℕ) ⊆ P ∧ (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
    ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ 2^m+1 → q ∈ P := by
  obtain ⟨S1,S2,_,_,_,_,S7,_⟩ := facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hz : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have p547 := S7 547 (by norm_num) (by norm_num) (hz (by norm_num)) (by norm_num)
  have p137 := S1 137 (by norm_num) (by norm_num) (hz (by norm_num)) 547 p547 (by norm_num)
  have p23 := S1 23 (by norm_num) (by norm_num) (hz (by norm_num)) 137 p137 (by norm_num)
  obtain ⟨p5,p7⟩ := ThreeSevenSmall.small_mem hP h3P E hm
  refine ⟨?_,?_,fun q hp h2 h3 hd => S2 q hp h2 (hz h3) hd⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hp
    obtain ⟨prime,h2⟩ := hP p hp
    have h3 : p ≠ 3 := fun he => h3P (he ▸ hp)
    have := prime.two_le
    exact ⟨prime,by omega⟩

theorem full_divisibility {P : Finset ℕ} {m : ℕ} (h547 : 547 ∈ P)
    (E : (2^m+1)*(1+3^7)*∏ p ∈ P,(p+1) = 2^(m+1)*3^7*∏ p ∈ P,p) :
    (∏ p ∈ P,(p+1)) ∣ 2^(m+1)*3^7*∏ p ∈ P.erase 547,p := by
  have hprod := Finset.mul_prod_erase P (fun p : ℕ => p) h547
  rw [← hprod] at E
  refine ⟨(2^m+1)*4, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n := 547) (by decide)
  calc
    547*(2^(m+1)*3^7*∏ p ∈ P.erase 547,p) =
      2^(m+1)*3^7*(547*∏ p ∈ P.erase 547,p) := by ring
    _ = (2^m+1)*(1+3^7)*∏ p ∈ P,(p+1) := E.symm
    _ = 547*((∏ p ∈ P,(p+1))*((2^m+1)*4)) := by ring

theorem deleted_divisibility {P : Finset ℕ} {m q : ℕ} (hq : q ∈ P) (hq0 : 0 < q)
    (h547 : 547 ∈ P.erase q) (hseed : q ∣ 2^m+1) (hshift : 3 ∣ q+1)
    (E : (2^m+1)*(1+3^7)*∏ p ∈ P,(p+1) = 2^(m+1)*3^7*∏ p ∈ P,p) :
    (∏ p ∈ P.erase q,(p+1)) ∣ 2^(m+1)*3^6*∏ p ∈ (P.erase q).erase 547,p := by
  have hs := Finset.mul_prod_erase P (fun p : ℕ => p+1) hq
  have hz := Finset.mul_prod_erase P (fun p : ℕ => p) hq
  have hc := Finset.mul_prod_erase (P.erase q) (fun p : ℕ => p) h547
  change (q+1)*(∏ p ∈ P.erase q,(p+1)) = _ at hs
  change q*(∏ p ∈ P.erase q,p) = _ at hz
  change 547*(∏ p ∈ (P.erase q).erase 547,p) = _ at hc
  rw [← hs,← hz,← hc] at E
  obtain ⟨k,hk⟩ := hseed
  obtain ⟨v,hv⟩ := hshift
  rw [hk,hv] at E
  refine ⟨4*k*v,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n := q*547*3) (by positivity)
  calc
    q*547*3*(2^(m+1)*3^6*∏ p ∈ (P.erase q).erase 547,p) =
      2^(m+1)*3^7*(q*(547*∏ p ∈ (P.erase q).erase 547,p)) := by ring
    _ = (q*k)*(1+3^7)*(3*v*(∏ p ∈ P.erase q,(p+1))) := E.symm
    _ = q*547*3*((∏ p ∈ P.erase q,(p+1))*(4*k*v)) := by ring

set_option maxHeartbeats 3500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3.H1 := by
  intro gap6 gap7
  refine ⟨0, ?_⟩
  intro n hn hcore hseven hbig _h5 _h7 _hsquare _hlevels hs
  obtain ⟨P,hP,h3P,E⟩ := value_balance hn hcore hseven
  generalize hv : padicValNat 2 n = m at hbig hs E ⊢
  by_cases hz : m = 0
  · exact hz.le
  exfalso
  have hm0 : 0 < m := Nat.pos_of_ne_zero hz
  have hm : 1048576 ≤ m := Nat.le_of_dvd hm0 hbig
  obtain ⟨q,hq,hmod3,hseed,_,hlayers⟩ := hs
  have hq2 : q ≠ 2 := by
    intro he
    have hpow := dvd_pow_self 2 hm0.ne'
    rw [he] at hseed
    omega
  have hq3 : q ≠ 3 := by omega
  obtain ⟨t,ht,hd,hmod,hcap⟩ := fermat_window hm0 hbig hq hq2 hlayers
  obtain ⟨anchors,primes,membership⟩ := support_points hP h3P (by omega) E
  have hqP := membership q hq hq2 hq3 hseed
  have h547 : 547 ∈ P := anchors (by decide)
  have hql : 547 < q := by
    by_contra! h
    have hsmall : q % 2097152 = q := Nat.mod_eq_of_lt (by omega)
    have := hq.two_le
    omega
  have xp : 0 < 2188*(∏ p ∈ P,(p+1)) := Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
  have efull : (2^m+1)*(2188*∏ p ∈ P,(p+1)) = 2^m*(4374*∏ p ∈ P,p) := by
    rw [pow_succ] at E
    calc
      _ = (2^m+1)*(1+3^7)*∏ p ∈ P,(p+1) := by ring
      _ = _ := E.trans (by ring)
  have bpow : (2:ℕ)^258 ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
  have big : 2*2^256+1 ≤ (2:ℕ)^258 := by decide +kernel
  by_cases bound : q < 2^258
  · have below : 2188*(∏ p ∈ P,(p+1)) < 4374*∏ p ∈ P,p := by
      by_contra! h
      have l := Nat.mul_le_mul_left (2^m) h
      nlinarith only [efull,l,xp]
    have gap := gap7 P primes anchors ⟨m+1,full_divisibility h547 E⟩
      ⟨q,hqP,bound,hmod3,hmod,t,ht,hcap bound,hd⟩ below
    have near := near_full (B := 2^256) (by omega : 2^256 ≤ 2^m) (by positivity) efull
    exact (not_lt_of_ge near) (by simpa only [mul_assoc] using gap)
  · have anchors' : ({5,7,23,137,547} : Finset ℕ) ⊆ P.erase q := by
      intro p hp
      refine Finset.mem_erase.mpr ⟨?_,anchors hp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      omega
    have primes' : ∀ p ∈ P.erase q, p.Prime ∧ 3 < p :=
      fun p hp => primes p (Finset.mem_of_mem_erase hp)
    have hsmall547 : 547 ∈ P.erase q := anchors' (by decide)
    have hdiv := deleted_divisibility hqP hq.pos hsmall547 hseed (by omega) E
    have hs' := Finset.mul_prod_erase P (fun p : ℕ => p+1) hqP
    have hz' := Finset.mul_prod_erase P (fun p : ℕ => p) hqP
    change (q+1)*(∏ p ∈ P.erase q,(p+1)) = _ at hs'
    change q*(∏ p ∈ P.erase q,p) = _ at hz'
    rw [← hs',← hz'] at efull
    have edel : (2^m+1)*(q+1)*(2188*∏ p ∈ P.erase q,(p+1)) =
        2^m*q*(4374*∏ p ∈ P.erase q,p) := by
      calc
        _ = (2^m+1)*(2188*((q+1)*∏ p ∈ P.erase q,(p+1))) := by ring
        _ = _ := efull.trans (by ring)
    have positive : 0 < 2188*(∏ p ∈ P.erase q,(p+1)) :=
      Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
    have gap := gap6 (P.erase q) primes' anchors' ⟨m+1,hdiv⟩ (below_ratio positive edel)
    have near := near_deleted (B := 2^256) (big.trans bpow) (big.trans (Nat.le_of_not_gt bound)) edel
    exact (not_lt_of_ge near) (by simpa only [mul_assoc] using gap)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1
