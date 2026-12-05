import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity

/-!
# Obstructions to a prime Fermat level

Write t for the exponent of two in a and F for 2^(2^t)+1. If F is prime
and exceeds the odd core c, each odd prime power of exponent at least two
in F+1 must divide c by the parent reduction. Lifting the exponent gives
a test involving t rather than F. From r^m dividing 2^d+1 and d*r^k
dividing 2^t-1 one gets r^(m+k) dividing c, for positive m and k.

At every positive even depth this forces 3^(v3(t)+2) to divide c.
Consequently multiples of 2*3^(v3(c)-1), with truncated subtraction, fail
the test. Depths divisible by 18, 20 or 42 force 19^2, 11^2 or 43^2,
respectively. The open steps concern eventual passage of these tests and
a uniform bound on least factors of surviving composite Fermat numbers.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1 (power_in_fermat_successor_dvd_core seed_factor_large)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1 (base_seed_dvd)

private theorem succ_dvd_of_odd {b n : ℕ} (hn : Odd n) (hb : b ∣ n) :
    2^b+1 ∣ 2^n+1 := by
  obtain ⟨j,hj⟩ := hb
  have oddj : Odd j := hn.of_dvd_nat ⟨b,by rw [hj,Nat.mul_comm]⟩
  rw [hj,pow_mul]
  simpa only [one_pow] using oddj.nat_add_dvd_pow_add_pow (2^b) 1

theorem lifted_shift {r d m k t : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (hm : 0 < m)
    (ht : 0<t) (hit : r^m ∣ 2^d+1) (mult : d*r^k ∣ 2^t-1) :
    r^(m+k) ∣ (2^(2^t)+1)+1 := by
  have : Fact r.Prime := ⟨rp⟩
  have oddr := rp.odd_of_ne_two r2
  have rhit : r ∣ 2^d+1 := (dvd_pow_self r hm.ne').trans hit
  have avoid : ¬r ∣ 2^d := fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))
  have hv := padicValNat.pow_add_pow (x:=2^d) (y:=1) oddr rhit avoid (show Odd (r^k) from oddr.pow)
  simp only [one_pow,padicValNat.prime_pow] at hv
  have val : m ≤ padicValNat r (2^d+1) := (padicValNat_dvd_iff_le (by positivity)).mp hit
  have first : r^(m+k) ∣ (2^d)^(r^k)+1 :=
    (padicValNat_dvd_iff_le (by positivity)).mpr (by omega)
  rw [← pow_mul] at first
  have evenpow : 2 ∣ 2^t := dvd_pow_self 2 ht.ne'
  have pos := Nat.two_pow_pos t
  have oddexp : Odd (2^t-1) := Nat.odd_iff.mpr (by omega)
  have d' := first.trans (succ_dvd_of_odd oddexp mult)
  have ident : (2^(2^t)+1)+1 = 2*(2^(2^t-1)+1) := by
    conv_lhs => rw [show 2^t=(2^t-1)+1 by omega, pow_succ]
    ring
  rw [ident]
  exact d'.trans (dvd_mul_left _ _)

theorem depth_test {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hs : ∀ q∈S, q.Prime ∧ ¬q ∣ 2^a*c)
    (bal : (∏ q∈(2^a*c).primeFactors, (1+q^(2^a*c).factorization q))*
      (∏ q∈S, (1+q))=(2*(2^a*c))*(∏ q∈S,q))
    (ht : 0<padicValNat 2 a) (fp : (2^(2^padicValNat 2 a)+1).Prime)
    (fc : c<2^(2^padicValNat 2 a)+1) :
    (∀ r d m k : ℕ, r.Prime → r ≠ 2 → 0<d → d<r → 0 < m → 0<k →
      r^m ∣ 2^d+1 → d*r^k ∣ 2^(padicValNat 2 a)-1 → r^(m+k) ∣ c) := by
  intro r d m k rp r2 _ _ hm hk hit mult
  exact power_in_fermat_successor_dvd_core ha hc hs bal fp fc rp r2 (by omega)
      (lifted_shift rp r2 hm ht hit mult)

theorem three_at_even_depth {c t : ℕ} (test : (∀ r d m k : ℕ, r.Prime → r ≠ 2 → 0<d → d<r → 0 < m → 0<k →
      r^m ∣ 2^d+1 → d*r^k ∣ 2^(t)-1 → r^(m+k) ∣ c)) (ev : Even t) (ht : 0<t) :
    3^(padicValNat 3 t+2) ∣ c := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨j,hj⟩ := ev
  have eq : t=2*j := by omega
  have jp : j ≠ 0 := by omega
  have eqv : padicValNat 3 t = padicValNat 3 j := by
    rw [eq,padicValNat.mul (by decide) jp, show padicValNat 3 2 = 0 from padicValNat.eq_zero_of_not_dvd (by decide),zero_add]
  have lift := padicValNat.pow_sub_pow (p:=3) (x:=4) (y:=1)
    (by decide) (by decide) (by decide) (by decide) jp
  simp only [one_pow,show 4-1=(3:ℕ) by decide,padicValNat_self] at lift
  have gp : 1<4^j := one_lt_pow₀ (by decide : 1<(4:ℕ)) jp
  have divides : 3^(padicValNat 3 j+1) ∣ 4^j-1 :=
    (padicValNat_dvd_iff_le (by omega : 4^j-1≠0)).mpr (by omega)
  have ident : 2^t = 4^j := by simp only [eq,pow_mul, show (2:ℕ)^2=4 by decide]
  have res := test 3 1 1 (padicValNat 3 j+1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by decide) (by simpa only [one_mul,ident] using divides)
  rw [eqv,show padicValNat 3 j+2=1+(padicValNat 3 j+1) by omega]
  exact res

theorem excluded_progression {c t : ℕ} (hc : c ≠ 0) (ht : 0<t)
    (test : (∀ r d m k : ℕ, r.Prime → r ≠ 2 → 0<d → d<r → 0 < m → 0<k →
      r^m ∣ 2^d+1 → d*r^k ∣ 2^(t)-1 → r^(m+k) ∣ c)) : ¬ (2*3^(padicValNat 3 c-1)) ∣ t := by
  intro h
  have even_t : Even t := even_iff_two_dvd.mpr ((dvd_mul_right 2 _).trans h)
  have high := (padicValNat_dvd_iff_le hc).mp (three_at_even_depth test even_t ht)
  have hpow : 3^(padicValNat 3 c-1) ∣ t := (dvd_mul_left _ _).trans h
  have low := (padicValNat_dvd_iff_le ht.ne').mp hpow
  omega

theorem period_examples {c t : ℕ} (test : (∀ r d m k : ℕ, r.Prime → r ≠ 2 → 0<d → d<r → 0 < m → 0<k →
      r^m ∣ 2^d+1 → d*r^k ∣ 2^(t)-1 → r^(m+k) ∣ c)) :
    (18∣t → 19^2∣c) ∧ (20∣t → 11^2∣c) ∧ (42∣t → 43^2∣c) := by
  constructor
  · intro h
    exact test 19 9 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) ((by decide : 9*19^1 ∣ 2^18-1).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 h))
  constructor
  · intro h
    exact test 11 5 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) ((by decide : 5*11^1 ∣ 2^20-1).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 h))
  · intro h
    exact test 43 7 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) ((by decide : 7*43^1 ∣ 2^42-1).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 h))

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K T : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let t := padicValNat 2 a
      5 ≤ a → 4 ≤ S.card → K < S.card → T < t →
      S ⊆ Finset.Icc 3 u → (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      (∀ r d m k : ℕ, r.Prime → r ≠ 2 → 0<d → d<r → 0 < m → 0<k →
      r^m ∣ 2^d+1 → d*r^k ∣ 2^(t)-1 → r^(m+k) ∣ c)

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K T D : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := 2 ^ (2 ^ padicValNat 2 a) + 1
      5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a →
      S ⊆ Finset.Icc 3 u → (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      (∀ r d m k : ℕ, r.Prime → r ≠ 2 → 0<d → d<r → 0 < m → 0<k →
      r^m ∣ 2^d+1 → d*r^k ∣ 2^(padicValNat 2 a)-1 → r^(m+k) ∣ c) → ¬ F.Prime → F.minFac ≤ D

theorem reverse (sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro c hc hs
    obtain ⟨K,T,f⟩ := sol c hc hs
    refine ⟨K,max T c,?_⟩
    intro a S b u t ha card hk ht inc hS bal
    have H := max_lt_iff.mp ht
    have fp := f a S ha card hk H.1 inc hS bal
    have tpos : 0<t := by omega
    have b1 : t<2^t := Nat.lt_two_pow_self
    have b2 : 2^t<2^(2^t) := Nat.lt_two_pow_self
    apply depth_test (by omega : 0<a) hc hS bal tpos fp
    change c<2^(2^t)+1
    omega
  · intro c hc hs
    obtain ⟨K,T,f⟩ := sol c hc hs
    refine ⟨K,T,2,?_⟩
    intro a S b u F ha card hk ht inc hS bal _ composite
    exact False.elim (composite (f a S ha card hk ht inc hS bal))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro test survives c hc hs
  obtain ⟨K,T,hTest⟩ := test c hc hs
  obtain ⟨K',T',D,hSurv⟩ := survives c hc hs
  refine ⟨max K K',max (max T T') D,?_⟩
  intro a S b u F ha card hK hT inc hS bal
  obtain ⟨hk,hk'⟩ := max_lt_iff.mp hK
  obtain ⟨hp,hD⟩ := max_lt_iff.mp hT
  obtain ⟨ht,ht'⟩ := max_lt_iff.mp hp
  by_contra composite
  have small := hSurv a S ha card hk' ht' inc hS bal
    (hTest a S ha card hk ht inc hS bal) composite
  have gt : 1<F := by
    change 1<2^(2^padicValNat 2 a)+1
    have := Nat.two_pow_pos (2^padicValNat 2 a)
    omega
  have factor := Nat.minFac_prime gt.ne'
  have dv : F.minFac ∣ 2^a+1 := (Nat.minFac_dvd F).trans (base_seed_dvd (by omega : 0<a))
  have large := seed_factor_large (by omega : 0<a) factor dv
  have exp : padicValNat 2 a+1 < 2^(padicValNat 2 a+1) := Nat.lt_two_pow_self
  change F.minFac ≤ D at small
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R2
