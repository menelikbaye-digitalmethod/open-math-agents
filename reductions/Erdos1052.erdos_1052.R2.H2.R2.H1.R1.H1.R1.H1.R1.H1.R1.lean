import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
For Erdős 1052, write t = v₂(a), F = 2^(2^t)+1 and U(c) for the
sum of the unitary divisors of c. At large t the seed forces a fresh
factor three from a support shift. This eliminates all cores for which
v₃(U(c)) ≥ max(1,v₃(c)). In particular, for a core prime to three
every prime congruent to two modulo three must have even exponent.

A composite Fermat divisor, squarefree by the fixed-core balance,
has two prime factors attaining the same minimum k = v₂(p−1).
The core congruences give t+2 ≤ k, 2k < 2^t. Linearizing the product of
the Fermat factors modulo 2^(2k) forces their gaps to sum to zero
modulo 2^(2k). Furthermore the two shifts have different children in
the simple support above any fixed cutoff when t is large. Therefore
the two remaining problems ask only for bounds on the smaller child
in this restricted configuration, for the two surviving classes of cores.

S. W. Graham, Unitary perfect numbers with squarefree odd part,
Fibonacci Quarterly 27 (1989), 317–322, uses the seed prime congruent
to two modulo three. The fixed-core factorization below is reused
from @mushfique-dgist's R2.H2.R2.H1.R1.H1.R4. The helper for the
residue of a prime divisor is from @adammcarter's Graham formalization, revised by @596050,
in R1.H1. The seed-residue budget already appears in R2.H2.R5,
and @ChristFollower873461 treats odd prime-power cores in
R2.H2.R1.H2.R1.H2.R1. Here the contribution of the fixed unitary sum
is retained for arbitrary composite cores. The parent is by @cbastean.
The development uses
the team's notes 275203 and 276061 on this problem.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

/-- In a squarefree composite one more than a power of two, the least
2-adic valuation of a prime factor minus one is attained at least twice. -/
theorem paired_minimum (e : ℕ) (hsq : Squarefree (2^e+1))
    (hcomp : ¬ (2^e+1).Prime) :
    ∃ p ∈ (2^e+1).primeFactors, ∃ r ∈ (2^e+1).primeFactors, p ≠ r ∧
      padicValNat 2 (p-1) = padicValNat 2 (r-1) ∧
      ∀ q ∈ (2^e+1).primeFactors, padicValNat 2 (p-1) ≤ padicValNat 2 (q-1) := by
  let F := 2^e+1
  have htwo : 1 < F := by dsimp [F]; have := Nat.two_pow_pos e; omega
  obtain ⟨q,hq,hqF⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt htwo)
  have hne : F.primeFactors.Nonempty :=
    ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqF, by omega⟩⟩
  obtain ⟨p,hp,hmin⟩ :=
    F.primeFactors.exists_min_image (fun p => padicValNat 2 (p-1)) hne
  have hh := Nat.mem_primeFactors.mp hp
  have ppos := hh.1.two_le
  have hpF : p < F := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hh.2.1) (by
    rintro rfl; exact hcomp hh.1)
  let k := padicValNat 2 (p-1)
  have hk_le : 2^k ≤ p-1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hk : k < e := by
    apply lt_of_not_ge
    intro he
    have := Nat.pow_le_pow_right (by decide : 0 < 2) he
    dsimp [F] at hpF
    omega
  by_cases hpair : ∃ r ∈ F.primeFactors, r ≠ p ∧ k = padicValNat 2 (r-1)
  · obtain ⟨r,hr,hrp,he⟩ := hpair
    exact ⟨p,hp,r,hr,Ne.symm hrp,he,hmin⟩
  exfalso
  have hunique (r : ℕ) (hr : r ∈ F.primeFactors) (hrp : r ≠ p) :
      k+1 ≤ padicValNat 2 (r-1) := by
    have hle := hmin r hr
    apply Nat.lt_of_le_of_ne hle
    intro heq
    exact hpair ⟨r,hr,hrp,heq⟩
  have hsingle : (∏ r ∈ F.primeFactors, r) ≡ p [MOD 2^(k+1)] :=
    Nat.prod_modEq_single (fun h => (h hp).elim) (fun r hr hrp => by
      have hrpos := (Nat.mem_primeFactors.mp hr).1.two_le
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mpr
      exact (pow_dvd_pow 2 (hunique r hr hrp)).trans pow_padicValNat_dvd)
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hsingle
  have hF : 1 ≡ F [MOD 2^(k+1)] := by
    apply (Nat.modEq_iff_dvd' (by omega : 1 ≤ F)).mpr
    simpa [F] using (pow_dvd_pow 2 hk : 2^(k+1) ∣ 2^e)
  exact (pow_succ_padicValNat_not_dvd (p := 2) (show p-1 ≠ 0 by omega))
    ((Nat.modEq_iff_dvd' (by omega)).mp (hF.trans hsingle))

/-- Two distinct Fermat factors at the same depth keep that depth below half
the exponent: both factors exceed the corresponding power of two. -/
theorem twice_valuation_lt (e p r : ℕ) (hp : p ∈ (2^e+1).primeFactors)
    (hr : r ∈ (2^e+1).primeFactors) (hne : p ≠ r)
    (heq : padicValNat 2 (p-1) = padicValNat 2 (r-1)) :
    2 * padicValNat 2 (p-1) < e := by
  have pp := (Nat.mem_primeFactors.mp hp).1
  have rp := (Nat.mem_primeFactors.mp hr).1
  have hprod : p*r ∣ 2^e+1 :=
    ((Nat.coprime_primes pp rp).mpr hne).mul_dvd_of_dvd_of_dvd
      (Nat.mem_primeFactors.mp hp).2.1 (Nat.mem_primeFactors.mp hr).2.1
  have hupper := Nat.le_of_dvd (Nat.succ_pos _) hprod
  let k := padicValNat 2 (p-1)
  have p2 := pp.two_le
  have r2 := rp.two_le
  have h1 : 2^k ≤ p-1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h2 : 2^k ≤ r-1 := by
    dsimp [k]; rw [heq]
    exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hlow := Nat.mul_le_mul (show 2^k+1 ≤ p by omega) (show 2^k+1 ≤ r by omega)
  by_contra! h
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) h
  change 2^e ≤ 2^(2*k) at he
  rw [Nat.mul_comm 2 k, pow_mul, pow_two] at he
  have := Nat.two_pow_pos k
  nlinarith

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1 (base_seed_dvd)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1
  (seed_factor_large squarefree_support seed_dvd_core_product seed_prime_mem)

/-- If a high Fermat level is composite in a balanced support, two distinct
members of the support attain the same minimum depth among all its prime
divisors. The common depth lies between the Fermat congruence bound and half
the exponent. -/
theorem balanced_pair {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (ht : 1 < padicValNat 2 a) (hlarge : c < 2^(padicValNat 2 a+1)+1)
    (hS : ∀ q ∈ S, q.Prime)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q))
    (hnp : ¬ (2^(2^padicValNat 2 a)+1).Prime) :
    let t := padicValNat 2 a
    let F := 2^(2^t)+1
    ∃ p ∈ S, ∃ r ∈ S, p ≠ r ∧ p ∣ F ∧ r ∣ F ∧
      padicValNat 2 (p-1) = padicValNat 2 (r-1) ∧
      t+2 ≤ padicValNat 2 (p-1) ∧ 2 * padicValNat 2 (p-1) < 2^t ∧
      Squarefree F ∧ ∀ q ∈ F.primeFactors, padicValNat 2 (p-1) ≤ padicValNat 2 (q-1) := by
  let t := padicValNat 2 a
  let F := 2^(2^t)+1
  have seed := base_seed_dvd ha
  have hout {q : ℕ} (hq : q.Prime) (hd : q ∣ 2^a+1) : ¬ q ∣ c := fun h =>
    (hlarge.trans_le (seed_factor_large ha hq hd)).not_ge (Nat.le_of_dvd hc.pos h)
  have hcop : (2^a+1).Coprime c := Nat.coprime_of_dvd fun q hq hd => hout hq hd
  have hsq : Squarefree F := ((squarefree_support hS).squarefree_of_dvd
    (hcop.dvd_of_dvd_mul_left (seed_dvd_core_product ha hc bal))).squarefree_of_dvd seed
  obtain ⟨p,hp,r,hr,hne,heq,hmin⟩ := paired_minimum (2^t) hsq hnp
  have mem {q : ℕ} (h : q ∈ F.primeFactors) : q ∈ S := by
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact seed_prime_mem ha hc hS bal hq (hout hq (hd.trans seed)) (hd.trans seed)
  have pp := Nat.mem_primeFactors.mp hp
  have rp := Nat.mem_primeFactors.mp hr
  obtain ⟨x,hx⟩ := Nat.fermat_primeFactors_one_lt t p ht pp.1 pp.2.1
  have p2 := pp.1.two_le
  have lower : t+2 ≤ padicValNat 2 (p-1) := by
    apply (padicValNat_dvd_iff_le (p := 2) (by omega : p-1 ≠ 0)).mp
    rw [hx, Nat.add_sub_cancel]
    exact dvd_mul_left _ _
  exact ⟨p,mem hp,r,mem hr,hne,pp.2.1,rp.2.1,heq,lower,
    twice_valuation_lt (2^t) p r hp hr hne heq,hsq,hmin⟩

/-- Linearize a product of integers congruent to one modulo d, retaining the
full congruence modulo d squared. -/
theorem linearized_product (s : Finset ℕ) (d : ℕ)
    (hs : ∀ p ∈ s, 0 < p ∧ d ∣ p-1) :
    (∏ p ∈ s, p) ≡ 1 + ∑ p ∈ s, (p-1) [MOD d^2] := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, Nat.add_zero]; exact Nat.ModEq.refl _
  | @insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self ..)
    have hold (q : ℕ) (hq : q ∈ s) := hs q (Finset.mem_insert_of_mem hq)
    let z := ∑ q ∈ s, (q-1)
    have hz : d ∣ z := Finset.dvd_sum fun q hq => (hold q hq).2
    have hd : d^2 ∣ (p-1)*z := by simpa only [pow_two] using Nat.mul_dvd_mul hp.2 hz
    rw [Finset.prod_insert hps, Finset.sum_insert hps]
    apply ((Nat.ModEq.refl p).mul (ih hold)).trans
    change p*(1+z) ≡ 1+(p-1+z) [MOD d^2]
    have hpm : p = (p-1)+1 := by omega
    have he : p*(1+z) = 1+(p-1+z)+(p-1)*z := by nlinarith
    symm
    rw [he]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simpa using hd)

/-- The sum of all prime-factor gaps has a stronger divisibility condition
than any individual gap. -/
theorem sum_gaps {e k : ℕ} (hsq : Squarefree (2^e+1)) (hk : 2*k ≤ e)
    (hmin : ∀ q ∈ (2^e+1).primeFactors, k ≤ padicValNat 2 (q-1)) :
    2^(2*k) ∣ ∑ q ∈ (2^e+1).primeFactors, (q-1) := by
  let F := 2^e+1
  have hs (q : ℕ) (hq : q ∈ F.primeFactors) : 0 < q ∧ 2^k ∣ q-1 :=
    ⟨(Nat.mem_primeFactors.mp hq).1.pos, (pow_dvd_pow 2 (hmin q hq)).trans pow_padicValNat_dvd⟩
  have h := linearized_product F.primeFactors (2^k) hs
  rw [Nat.prod_primeFactors_of_squarefree hsq, ← pow_mul, Nat.mul_comm k 2] at h
  have he : 1 ≡ F [MOD 2^(2*k)] := by
    apply (Nat.modEq_iff_dvd' (by dsimp [F]; exact Nat.le_add_left 1 _)).mpr
    simpa [F] using pow_dvd_pow 2 hk
  simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right 1 _)).mp (he.trans h)

/-- A divisor larger than the entire fixed core times all the small support
primes has a support prime above the cutoff, even when it meets the core. -/
theorem large_support_factor {m c D : ℕ} {S : Finset ℕ} (hc : 0 < c)
    (hS : ∀ q ∈ S, q.Prime) (hd : m ∣ c * ∏ q ∈ S, q)
    (hbound : c * (∏ q ∈ Finset.Icc 1 D, q) < m) :
    ∃ q ∈ S, D < q ∧ q ∣ m := by
  by_contra! hnone
  let small := S.filter (· ≤ D)
  let large := S.filter (fun q => ¬ q ≤ D)
  have hparts : (∏ q ∈ small, q) * (∏ q ∈ large, q) = ∏ q ∈ S, q :=
    Finset.prod_filter_mul_prod_filter_not S (· ≤ D) _
  have hcop : m.Coprime (∏ q ∈ large, q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hr,hl⟩ := Finset.mem_filter.mp hq
    exact ((hS q hr).coprime_iff_not_dvd.mpr (hnone q hr (by omega))).symm
  rw [← hparts, ← Nat.mul_assoc] at hd
  have hsmall : m ∣ c * ∏ q ∈ small, q := hcop.dvd_of_dvd_mul_right hd
  have hsub : small ⊆ Finset.Icc 1 D := by
    intro q hq
    obtain ⟨hr,hl⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨(hS q hr).one_le,hl⟩
  have hdiv := Finset.prod_dvd_prod_of_subset small (Finset.Icc 1 D) (fun q => q) hsub
  have hpos : 0 < c * ∏ q ∈ Finset.Icc 1 D, q :=
    Nat.mul_pos hc (Finset.prod_pos fun q hq => (Finset.mem_Icc.mp hq).1)
  exact hbound.not_ge (Nat.le_of_dvd hpos (hsmall.trans (Nat.mul_dvd_mul_left c hdiv)))

/-- Every sufficiently large prime divisor of a deep Fermat seed has a
large prime child in its shift. No coprimality of its shift with c is needed. -/
theorem large_shift_child {a c p D : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : p ∈ S) (hS : ∀ q ∈ S, q.Prime) (ht : 1 < padicValNat 2 a)
    (hF : p ∣ 2^(2^padicValNat 2 a)+1)
    (hbound : 2 * (c * (∏ q ∈ Finset.Icc 1 D, q)) < p)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q)) :
    ∃ q ∈ S, D < q ∧ q ∣ p+1 := by
  obtain ⟨x,hx⟩ := Nat.fermat_primeFactors_one_lt (padicValNat 2 a) p ht (hS p hp) hF
  obtain ⟨w, hw⟩ : 4 ∣ p-1 := by
    rw [hx, Nat.add_sub_cancel]
    exact (pow_dvd_pow 2 (show 2 ≤ padicValNat 2 a+2 by omega)).trans (dvd_mul_left _ _)
  let m := 2*w+1
  have ppos := (hS p hp).pos
  have hpm : p+1 = 2*m := by dsimp [m]; omega
  have hm : m ∣ p+1 := ⟨2, by omega⟩
  have hm2 : m.Coprime 2 :=
    Nat.coprime_two_right.mpr (show Odd m from ⟨w,rfl⟩)
  have hshift : p+1 ∣ (2*(2^a*c)) * ∏ q ∈ S, q := by
    rw [← bal, Nat.add_comm p 1]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => 1+q) hp) _
  have hdiv := hm.trans hshift
  rw [show (2*(2^a*c))*(∏ q ∈ S, q) = 2^(a+1)*(c*(∏ q ∈ S, q)) by rw [pow_succ]; ring] at hdiv
  have hoff := (hm2.pow_right (a+1)).dvd_of_dvd_mul_left hdiv
  obtain ⟨q,hq,hbig,hqd⟩ := large_support_factor hc.pos hS hoff (by omega : c * (∏ q ∈ Finset.Icc 1 D, q) < m)
  exact ⟨q,hq,hbig,hqd.trans hm⟩

/-- An odd simple prime outside the core cannot divide the shifts of two
different support primes. -/
theorem unique_parent {a c p r q : ℕ} {S : Finset ℕ} (hp : p ∈ S) (hr : r ∈ S)
    (hq : q ∈ S) (hq2 : 2 < q) (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2^a*c)
    (bal : (∏ s ∈ (2^a*c).primeFactors, (1+s^(2^a*c).factorization s)) *
      (∏ s ∈ S, (1+s)) = (2*(2^a*c)) * (∏ s ∈ S, s))
    (hdp : q ∣ p+1) (hdr : q ∣ r+1) : p = r := by
  by_contra hn
  have hsub : ({p,r}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,hp,hr]
  have hd : (p+1)*(r+1) ∣ ∏ s ∈ S, (1+s) := by
    simpa [hn, Nat.add_comm 1] using
      Finset.prod_dvd_prod_of_subset {p,r} S (fun s => 1+s) hsub
  have hsquare : q*q ∣ (2*(2^a*c)) * (∏ s ∈ S, s) := by
    rw [← bal]
    exact dvd_mul_of_dvd_right ((Nat.mul_dvd_mul hdp hdr).trans hd) _
  have hleft := (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.squarefree_support
    (fun s hs => (hS s hs).1)).dvd_of_squarefree_of_mul_dvd_mul_left hsquare
  rcases (hS q hq).1.dvd_mul.mp hleft with ht | hb
  · exact (Nat.not_dvd_of_pos_of_lt (by decide) hq2) ht
  · exact (hS q hq).2 hb

/-- If a Fermat seed is composite at sufficiently great depth, its two
equal-minimum factors have distinct large support primes in their shifts.
The cutoff for their children is arbitrary and depends only on the core and
the lower bound for the depth. -/
theorem paired_large_children {a c D : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (ht : 1 < padicValNat 2 a) (hD : 2 ≤ D)
    (hsize : 2*(c*(∏ q ∈ Finset.Icc 1 D, q)) < 2^(padicValNat 2 a+1)+1)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q))
    (hnp : ¬ (2^(2^padicValNat 2 a)+1).Prime) :
    let t := padicValNat 2 a
    let F := 2^(2^t)+1
    ∃ p ∈ S, ∃ r ∈ S, ∃ q ∈ S, ∃ s ∈ S, p ≠ r ∧ q ≠ s ∧ p ∣ F ∧ r ∣ F ∧
      D < q ∧ q ∣ p+1 ∧ D < s ∧ s ∣ r+1 ∧
      padicValNat 2 (p-1) = padicValNat 2 (r-1) ∧
      t+2 ≤ padicValNat 2 (p-1) ∧ 2 * padicValNat 2 (p-1) < 2^t ∧
      (∀ x ∈ F.primeFactors, padicValNat 2 (p-1) ≤ padicValNat 2 (x-1)) ∧
      2^(2*padicValNat 2 (p-1)) ∣ ∑ x ∈ F.primeFactors, (x-1) := by
  have hpos : 0 < ∏ q ∈ Finset.Icc 1 D, q :=
    Finset.prod_pos fun q hq => (Finset.mem_Icc.mp hq).1
  have hcsize : c < 2^(padicValNat 2 a+1)+1 := by
    have hh := Nat.le_mul_of_pos_right c hpos
    omega
  obtain ⟨p,hp,r,hr,hpr,hpF,hrF,heq,hlo,hhi,hsq,hmin⟩ :=
    balanced_pair ha hc ht hcsize (fun q hq => (hS q hq).1) bal hnp
  have large {x : ℕ} (hx : x ∈ S) (hxf : x ∣ 2^(2^padicValNat 2 a)+1) :
      2*(c*(∏ q ∈ Finset.Icc 1 D, q)) < x :=
    hsize.trans_le (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.seed_factor_large
      ha (hS x hx).1 (hxf.trans (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.base_seed_dvd ha)))
  obtain ⟨q,hq,hqD,hqp⟩ := large_shift_child hc hp (fun q hq => (hS q hq).1) ht hpF (large hp hpF) bal
  obtain ⟨s,hs,hsD,hsr⟩ := large_shift_child hc hr (fun q hq => (hS q hq).1) ht hrF (large hr hrF) bal
  have hqs : q ≠ s := by
    rintro rfl
    exact hpr (unique_parent hp hr hq (by omega) hS bal hqp hsr)
  exact ⟨p,hp,r,hr,q,hq,s,hs,hpr,hqs,hpF,hrF,hqD,hqp,hsD,hsr,heq,hlo,hhi,hmin,
    sum_gaps hsq hhi.le hmin⟩

private lemma sigma_two_pow_mul_odd {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

-- This helper is reused from @adammcarter, proofs/Erdos1052.erdos_1052.R1.H1.lean.
private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

/-- At large depth the seed has a member of S whose shift is divisible by three. -/
theorem ternary_child {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (he : Even a) (hsize : c < 2^(padicValNat 2 a+1)+1)
    (hS : ∀ q ∈ S, q.Prime)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q)) :
    ∃ p ∈ S, p ∣ 2^a+1 ∧ 3 ∣ 1+p := by
  obtain ⟨j,hj⟩ := he
  have h4 : 4 ≡ 1 [MOD 3] := by decide
  have hpow : 2^a ≡ 1 [MOD 3] := by
    rw [hj, ← two_mul, pow_mul]
    simpa using h4.pow j
  have hmod : (2^a+1)%3 = 2 := hpow.add_right 1
  obtain ⟨p,hp,hpf,hp3⟩ := exists_prime_mod3 (2^a+1) hmod
  have hl := hsize.trans_le (seed_factor_large ha hp hpf)
  have hpc : ¬ p ∣ c := fun h => hl.not_ge (Nat.le_of_dvd hc.pos h)
  exact ⟨p,seed_prime_mem ha hc hS bal hp hpc hpf,hpf,by omega⟩

/-- Saturation of the fixed core's ternary capacity rules out all high
even-exponent balances for that core. -/
theorem ternary_capacity {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (he : Even a) (hsize : c < 2^(padicValNat 2 a+1)+1)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q)) :
    ¬ 3^(max 1 (padicValNat 3 c)) ∣ ∏ q ∈ c.primeFactors, (1+q^c.factorization q) := by
  intro hsat
  obtain ⟨p,hp,_,hshift⟩ := ternary_child ha hc he hsize (fun q hq => (hS q hq).1) bal
  let k := max 1 (padicValNat 3 c)
  have hcore : 3^k ∣ ∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q) := by
    rw [sigma_two_pow_mul_odd ha hc]
    exact dvd_mul_of_dvd_right hsat _
  have hs : 3 ∣ ∏ q ∈ S, (1+q) := hshift.trans (Finset.dvd_prod_of_mem _ hp)
  have hbig : 3^(k+1) ∣ (2*(2^a*c)) * (∏ q ∈ S, q) := by
    rw [← bal,pow_succ]
    exact Nat.mul_dvd_mul hcore hs
  have h3 : Nat.Prime 3 := by decide
  have h32 : Nat.Coprime 3 2 := by decide
  by_cases h3c : 3 ∣ c
  · have hsupport : Nat.Coprime 3 (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes h3 (hS q hq).1).mpr
      rintro rfl
      exact (hS 3 hq).2 (dvd_mul_of_dvd_right h3c _)
    have hc_only : 3^(k+1) ∣ c :=
      ((h32.pow_left _).pow_right a).dvd_of_dvd_mul_left
        ((h32.pow_left _).dvd_of_dvd_mul_left
          ((hsupport.pow_left _).dvd_of_dvd_mul_right hbig))
    exact (pow_succ_padicValNat_not_dvd (p := 3) hc.pos.ne')
      ((pow_dvd_pow 3 (Nat.succ_le_succ (Nat.le_max_right 1 _))).trans hc_only)
  · have hk : 2 ≤ k+1 := by have := Nat.le_max_left 1 (padicValNat 3 c); dsimp [k]; omega
    have h9 : 3*3 ∣ (2*(2^a*c)) * (∏ q ∈ S, q) := (pow_dvd_pow 3 hk).trans hbig
    have hd := (squarefree_support (fun q hq => (hS q hq).1)).dvd_of_squarefree_of_mul_dvd_mul_left h9
    exact h3c ((h32.pow_right a).dvd_of_dvd_mul_left (h32.dvd_of_dvd_mul_left hd))

/-- When 3 does not divide the core, no prime equal to 2 modulo 3 can occur
to an odd power in that core at sufficiently high even depth. -/
theorem no_odd_negative_component {a c p : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (he : Even a) (hsize : c < 2^(padicValNat 2 a+1)+1)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q))
    (h3c : ¬ 3 ∣ c) (hp : p ∈ c.primeFactors) (hp3 : p % 3 = 2) :
    ¬ Odd (c.factorization p) := by
  rintro ⟨j,hj⟩
  have hpm : p ≡ 2 [MOD 3] := hp3
  have hsq : p^2 ≡ 1 [MOD 3] := (hpm.pow 2).trans (by decide)
  have hpap : p^(c.factorization p) ≡ 2 [MOD 3] := by
    rw [hj,pow_succ,pow_mul]
    simpa using (hsq.pow j).mul hpm
  have hd : 3 ∣ 1 + p^(c.factorization p) := by
    change p^(c.factorization p) % 3 = 2 at hpap
    omega
  have hh := ternary_capacity ha hc he hsize hS bal
  rw [padicValNat.eq_zero_of_not_dvd h3c] at hh
  exact hh (by simpa using hd.trans (Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^c.factorization q) hp))

/-- For three-free cores whose primes two modulo three have even exponents,
bound one of the two shift children on paired minimal Fermat factors. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → ¬ 3 ∣ c →
    (∀ p ∈ c.primeFactors, p % 3 = 2 → Even (c.factorization p)) →
    ∃ K T D : ℕ, 2 ≤ D ∧ ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ x ∈ b.primeFactors, (1+x^b.factorization x)
    let t := padicValNat 2 a
    let F := 2^(2^t)+1
    5 ≤ a → 4 ≤ S.card → K < S.card → T < t → S ⊆ Finset.Icc 3 u →
    (∀ x ∈ S, x.Prime ∧ ¬ x ∣ b) → u*(∏ x ∈ S, (1+x)) = (2*b)*(∏ x ∈ S, x) →
    ∀ p ∈ S, ∀ r ∈ S, ∀ q ∈ S, ∀ s ∈ S,
    p ≠ r → q ≠ s → p ∣ F → r ∣ F → q ∣ p+1 → s ∣ r+1 →
    let k := padicValNat 2 (p-1)
    k = padicValNat 2 (r-1) → t+2 ≤ k → 2*k < 2^t →
    (∀ x ∈ F.primeFactors, k ≤ padicValNat 2 (x-1)) →
    (2^(2*k) ∣ ∑ x ∈ F.primeFactors, (x-1)) → min q s ≤ D

/-- For cores divisible by three whose fixed unitary sum has strictly lower
ternary valuation, bound one of the two children in the same configuration. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → 3 ∣ c →
    (¬ 3^(padicValNat 3 c) ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p)) →
    ∃ K T D : ℕ, 2 ≤ D ∧ ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ x ∈ b.primeFactors, (1+x^b.factorization x)
    let t := padicValNat 2 a
    let F := 2^(2^t)+1
    5 ≤ a → 4 ≤ S.card → K < S.card → T < t → S ⊆ Finset.Icc 3 u →
    (∀ x ∈ S, x.Prime ∧ ¬ x ∣ b) → u*(∏ x ∈ S, (1+x)) = (2*b)*(∏ x ∈ S, x) →
    ∀ p ∈ S, ∀ r ∈ S, ∀ q ∈ S, ∀ s ∈ S,
    p ≠ r → q ≠ s → p ∣ F → r ∣ F → q ∣ p+1 → s ∣ r+1 →
    let k := padicValNat 2 (p-1)
    k = padicValNat 2 (r-1) → t+2 ≤ k → 2*k < 2^t →
    (∀ x ∈ F.primeFactors, k ≤ padicValNat 2 (x-1)) →
    (2^(2*k) ∣ ∑ x ∈ F.primeFactors, (x-1)) → min q s ≤ D

/-- Both child bounds are also necessary. A prime Fermat number cannot even
supply two different parent primes in either proposed configuration. -/
theorem reverse (parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.H1) : H1 ∧ H2 := by
  have bound (c : ℕ) (hc : Odd c) (hpower : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) :
      ∃ K T D : ℕ, 2 ≤ D ∧ ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ x ∈ b.primeFactors, (1+x^b.factorization x)
    let t := padicValNat 2 a
    let F := 2^(2^t)+1
    5 ≤ a → 4 ≤ S.card → K < S.card → T < t → S ⊆ Finset.Icc 3 u →
    (∀ x ∈ S, x.Prime ∧ ¬ x ∣ b) → u*(∏ x ∈ S, (1+x)) = (2*b)*(∏ x ∈ S, x) →
    ∀ p ∈ S, ∀ r ∈ S, ∀ q ∈ S, ∀ s ∈ S,
    p ≠ r → q ≠ s → p ∣ F → r ∣ F → q ∣ p+1 → s ∣ r+1 →
    let k := padicValNat 2 (p-1)
    k = padicValNat 2 (r-1) → t+2 ≤ k → 2*k < 2^t →
    (∀ x ∈ F.primeFactors, k ≤ padicValNat 2 (x-1)) →
    (2^(2*k) ∣ ∑ x ∈ F.primeFactors, (x-1)) → min q s ≤ D := by
    obtain ⟨K,T,h⟩ := parent c hc hpower
    refine ⟨K,T,2,by decide,?_⟩
    intro a S b u t F ha hcard hK hT hint hS bal p hp r hr q _ s _ hpr _ hpF hrF _ _ k _ _ _ _ _
    have hpF' : F.Prime := h a S ha hcard hK hT hint hS bal
    have hpf := (Nat.prime_dvd_prime_iff_eq (hS p hp).1 hpF').mp hpF
    have hrf := (Nat.prime_dvd_prime_iff_eq (hS r hr).1 hpF').mp hrF
    exact (hpr (hpf.trans hrf.symm)).elim
  exact ⟨fun c hc hpow _ _ => bound c hc hpow,fun c hc hpow _ _ => bound c hc hpow⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro first second c hc hcPower
  let free := ∀ p ∈ c.primeFactors, p % 3 = 2 → Even (c.factorization p)
  let room := ¬ 3^(padicValNat 3 c) ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let admissible := (¬ 3 ∣ c → free) ∧ (3 ∣ c → room)
  have necessary (a : ℕ) (S : Finset ℕ) (ha : 0 < a) (ht : c+1 < padicValNat 2 a)
      (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
      (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
        (∏ q ∈ S, (1+q)) = (2*(2^a*c))*(∏ q ∈ S,q)) : admissible := by
    have he : Even a := even_iff_two_dvd.mpr
      ((show 2 ∣ 2^(padicValNat 2 a) from dvd_pow_self _ (by omega)).trans pow_padicValNat_dvd)
    have hsize : c < 2^(padicValNat 2 a+1)+1 := by
      have := Nat.lt_two_pow_self (n := padicValNat 2 a+1)
      omega
    constructor
    · intro h3c p hp hp3
      exact Nat.not_odd_iff_even.mp (no_odd_negative_component ha hc he hsize hS bal h3c hp hp3)
    · intro h3c
      have hh := ternary_capacity ha hc he hsize hS bal
      have hv : 1 ≤ padicValNat 3 c := (padicValNat_dvd_iff_le (p := 3) hc.pos.ne').mp (by simpa using h3c)
      simpa [room, max_eq_right hv] using hh
  by_cases had : admissible
  · have bounds : ∃ K T D : ℕ, 2 ≤ D ∧ ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ x ∈ b.primeFactors, (1+x^b.factorization x)
    let t := padicValNat 2 a
    let F := 2^(2^t)+1
    5 ≤ a → 4 ≤ S.card → K < S.card → T < t → S ⊆ Finset.Icc 3 u →
    (∀ x ∈ S, x.Prime ∧ ¬ x ∣ b) → u*(∏ x ∈ S, (1+x)) = (2*b)*(∏ x ∈ S, x) →
    ∀ p ∈ S, ∀ r ∈ S, ∀ q ∈ S, ∀ s ∈ S,
    p ≠ r → q ≠ s → p ∣ F → r ∣ F → q ∣ p+1 → s ∣ r+1 →
    let k := padicValNat 2 (p-1)
    k = padicValNat 2 (r-1) → t+2 ≤ k → 2*k < 2^t →
    (∀ x ∈ F.primeFactors, k ≤ padicValNat 2 (x-1)) →
    (2^(2*k) ∣ ∑ x ∈ F.primeFactors, (x-1)) → min q s ≤ D := by
      by_cases h3c : 3 ∣ c
      · exact second c hc hcPower h3c (had.2 h3c)
      · exact first c hc hcPower h3c (had.1 h3c)
    obtain ⟨K,T,D,hD,hbound⟩ := bounds
    refine ⟨K, max (max T (c+1)) (2*(c*∏ q ∈ Finset.Icc 1 D, q)), ?_⟩
    intro a S b u F ha hcard hK ht hint hS bal
    obtain ⟨hTc,hDsize⟩ := max_lt_iff.mp ht
    obtain ⟨hT,hcsize⟩ := max_lt_iff.mp hTc
    have hlarge : 2*(c*∏ q ∈ Finset.Icc 1 D, q) < 2^(padicValNat 2 a+1)+1 := by
      have := Nat.lt_two_pow_self (n := padicValNat 2 a+1)
      omega
    by_contra hnp
    obtain ⟨p,hp,r,hr,q,hq,s,hs,hpr,hqs,hpF,hrF,hqD,hqp,hsD,hsr,heq,hlo,hhi,hmin,hgap⟩ :=
      paired_large_children (by omega : 0 < a) hc (by omega : 1 < padicValNat 2 a) hD hlarge hS bal hnp
    have hh := hbound a S ha hcard hK hT hint hS bal p hp r hr q hq s hs hpr hqs
      hpF hrF hqp hsr heq hlo hhi hmin hgap
    exact (lt_min hqD hsD).not_ge hh
  · refine ⟨0,c+1,?_⟩
    intro a S b u F ha _ _ ht _ hS bal
    exact (had (necessary a S (by omega) ht hS bal)).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
