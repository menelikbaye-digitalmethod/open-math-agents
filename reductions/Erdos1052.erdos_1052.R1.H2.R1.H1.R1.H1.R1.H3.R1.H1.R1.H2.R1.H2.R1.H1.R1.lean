import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
At valuation 764 of the unique repeated odd prime 3, bound the total multiplicity
of prime divisors p > 5, p = 5 or 7 modulo 8, in the exponent of 2 by 381.
The two remaining questions are a bound on their sizes and a bound on the
complementary part of the exponent. The proof charges the new prime divisors
of two coprime Aurifeuillean factors to the 3-adic budget of the unitary product.

The two-factor identity and coprimality follow @Progren. The prime-layer argument is from desk notes 206654, 206678, 206694, 206706,
206733, 206741, 206758 and 206781 by @AlfredMelson. The parent reduction by
@heavydawson supplies the excluded residue modulo 20.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

namespace AurifLift

private theorem lift5 {R : Type*} [CommRing R] {x w : R} (hy : w^2=2*x) (hw : x+1+w=0)
    (t : ℕ) : x^(8*t+5)+1-w*x^(4*t+2)=0 := by
  have hw' : w=-(x+1) := by linear_combination hw
  rw [hw'] at hy
  have h2 : x^2=-1 := by linear_combination hy
  have h4 : x^4=1 := by rw [show 4=2*2 by decide,pow_mul,h2]; norm_num
  have h8 : x^8=1 := by rw [show 8=4*2 by decide,pow_mul,h4]; norm_num
  rw [pow_add, pow_mul, h8, one_pow, one_mul, pow_add, pow_mul, h4, one_pow, one_mul, h2,
    show (5:ℕ)=4+1 by decide, pow_add, h4, one_mul, pow_one]
  linear_combination hw

private theorem lift7 {R : Type*} [CommRing R] {x w : R} (hy : w^2=2*x) (hw : x+1+w=0)
    (t : ℕ) : x^(8*t+7)+1+w*x^(4*t+3)=0 := by
  have hw' : w=-(x+1) := by linear_combination hw
  rw [hw'] at hy
  have h2 : x^2=-1 := by linear_combination hy
  have h4 : x^4=1 := by rw [show 4=2*2 by decide,pow_mul,h2]; norm_num
  have h8 : x^8=1 := by rw [show 8=4*2 by decide,pow_mul,h4]; norm_num
  have h3 : x^3=-x := by rw [show 3=2+1 by decide, pow_add, h2]; ring
  rw [pow_add, pow_mul, h8, one_pow, one_mul, pow_add, pow_mul, h4, one_pow, one_mul, h3,
    show (7:ℕ)=4+3 by decide, pow_add, h4, one_mul, h3, hw']
  linear_combination h2

private theorem pow_odd_mod3 {j : ℕ} (hj : j%2=1) : (2:ZMod 3)^j = -1 := by
  have h : j=2*(j/2)+1 := by omega
  conv_lhs => rw [h,pow_add,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow,one_mul,pow_one]
  decide

private theorem quotient_residue {m n : ℕ} (hd : m∣n) (hm : (m:ZMod 3)≠0)
    (h : (n:ZMod 3) = -(m:ZMod 3)) : (n/m)%3=2 := by
  have hnat := Nat.mul_div_cancel' hd
  have hmult : (m:ZMod 3)*((n/m:ℕ):ZMod 3)=(n:ZMod 3) := by
    rw [←Nat.cast_mul,hnat]
  have hq : ((n/m:ℕ):ZMod 3)=2 := by
    apply mul_left_cancel₀ hm
    rw [hmult,h,show (2:ZMod 3)=-1 by decide]
    ring
  exact (ZMod.natCast_eq_natCast_iff' (n/m) 2 3).mp hq

private lemma aurifeuillean_prod (k : ℕ) :
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) =
      2 ^ (2 * (2 * k + 1)) + 1 := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  zify [show 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 by omega]
  have hsq : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  have h2d : (2 : ℤ) ^ (2 * (2 * k + 1)) = ((2 : ℤ) ^ (2 * k + 1)) ^ 2 := by
    rw [mul_comm, pow_mul]
  linarith [hsq, h2d]

private lemma aurifeuillean_coprime (k : ℕ) :
    Nat.Coprime (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) := by
  set L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
  set M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLodd : L % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hpg : (Nat.gcd L M).minFac ∣ Nat.gcd L M := Nat.minFac_dvd _
  have hpL : (Nat.gcd L M).minFac ∣ L := hpg.trans (Nat.gcd_dvd_left L M)
  have hpM : (Nat.gcd L M).minFac ∣ M := hpg.trans (Nat.gcd_dvd_right L M)
  have hsub : M - L = 2 ^ (k + 2) := by
    have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    omega
  have hp2 : (Nat.gcd L M).minFac ∣ 2 ^ (k + 2) := by
    rw [← hsub]
    exact Nat.dvd_sub hpM hpL
  have hq2 : (Nat.gcd L M).minFac = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2)
  rw [hq2] at hpL
  omega

private theorem reassemble {l h L H : ℕ} (hl : l ∣ L) (hh : h ∣ H) :
    L*H=(l*h)*((L/l)*(H/h)) := by
  rw [mul_mul_mul_comm, Nat.mul_div_cancel' hl, Nat.mul_div_cancel' hh]

theorem lift_pair {D b : ℕ} (hD : D%2=1) (hb : b%8=5 ∨ b%8=7) :
    ∃ A B : ℕ, A%3=2 ∧ B%3=2 ∧ Nat.Coprime A B ∧
      1+(4^D)^b=(4^D+1)*(A*B) := by
  let mid (D : ℕ) : ℕ := 2 ^ ((D+1)/2)
  let low (D : ℕ) : ℕ := 2^D+1-mid D
  let high (D : ℕ) : ℕ := 2^D+1+mid D
  have mid_le (D : ℕ) : mid D ≤ 2^D+1 := by
    have h : (D+1)/2 ≤ D := by omega
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h).trans (by omega)

  have cast_low (n D : ℕ) : ((low D : ℕ) : ZMod n) = 2^D+1-(mid D : ZMod n) := by
    dsimp only [low]
    rw [Nat.cast_sub (mid_le D)]
    push_cast
    rfl

  have cast_high (n D : ℕ) : ((high D : ℕ) : ZMod n) = 2^D+1+(mid D : ZMod n) := by
    dsimp only [high]
    push_cast
    rfl

  have cast_mid_sq (n D : ℕ) (hD : D%2=1) :
      (mid D : ZMod n)^2 = 2*(2:ZMod n)^D := by
    dsimp only [mid]
    push_cast
    rw [←pow_mul, ←pow_succ']
    congr 1
    omega

  have mid_mul (D k : ℕ) :
      mid (D*(2*k+1)) = mid D * (2^D)^k := by
    dsimp only [mid]
    rw [←pow_mul, ←pow_add]
    congr 1
    have h : D*(2*k+1)+1 = (D+1)+2*(D*k) := by ring
    omega

  have low_zero (D : ℕ) : (2:ZMod (low D))^D+1-mid D=0 := by
    rw [←cast_low]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)

  have high_zero (D : ℕ) : (2:ZMod (high D))^D+1+mid D=0 := by
    rw [←cast_high]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)

  have divisibility5 {D b : ℕ} (hD : D%2=1) (hb : b%8=5) :
      low D ∣ high (D*b) ∧ high D ∣ low (D*b) := by
    let t := b/8
    have he : b=8*t+5 := by dsimp [t]; omega
    have hhalf : b=2*(4*t+2)+1 := by omega
    have hm := mid_mul D (4*t+2)
    rw [←hhalf] at hm
    constructor
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [cast_high, hm]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_mul, he]
      have h := lift5 (x := (2:ZMod (low D))^D) (w := -(mid D : ZMod (low D)))
        (by simpa using cast_mid_sq (low D) D hD) (by simpa [sub_eq_add_neg] using low_zero D) t
      simpa [mid] using h
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [cast_low, hm]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_mul, he]
      simpa [mid] using lift5 (cast_mid_sq (high D) D hD) (high_zero D) t

  have divisibility7 {D b : ℕ} (hD : D%2=1) (hb : b%8=7) :
      low D ∣ low (D*b) ∧ high D ∣ high (D*b) := by
    let t := b/8
    have he : b=8*t+7 := by dsimp [t]; omega
    have hhalf : b=2*(4*t+3)+1 := by omega
    have hm := mid_mul D (4*t+3)
    rw [←hhalf] at hm
    constructor
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [cast_low, hm]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_mul, he]
      have h := lift7 (x := (2:ZMod (low D))^D) (w := -(mid D : ZMod (low D)))
        (by simpa using cast_mid_sq (low D) D hD) (by simpa [sub_eq_add_neg] using low_zero D) t
      simpa [sub_eq_add_neg, mid] using h
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [cast_high, hm]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_mul, he]
      simpa [mid] using lift7 (cast_mid_sq (high D) D hD) (high_zero D) t

  have residues {D : ℕ} (hD : D%2=1) :
      (low D : ZMod 3) = -(mid D : ZMod 3) ∧ (high D : ZMod 3) = mid D := by
    rw [cast_low,cast_high,pow_odd_mod3 hD]
    simp

  have mid_nonzero (D : ℕ) : (mid D : ZMod 3) ≠ 0 := by
    dsimp only [mid]
    push_cast
    exact pow_ne_zero _ (by decide)

  have quotient5 {D b : ℕ} (hD : D%2=1) (hb : b%8=5) :
      (high (D*b)/low D)%3=2 ∧ (low (D*b)/high D)%3=2 := by
    have hDb : (D*b)%2=1 := by rw [Nat.mul_mod,hD,show b%2=1 by omega]
    obtain ⟨hL,hM⟩ := residues hD
    obtain ⟨hL',hM'⟩ := residues hDb
    have hhalf : b=2*(4*(b/8)+2)+1 := by omega
    have hm := mid_mul D (4*(b/8)+2)
    rw [←hhalf] at hm
    have hmid : (mid (D*b):ZMod 3)=mid D := by
      rw [hm]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_odd_mod3 hD]
      rw [show 4*(b/8)+2=2*(2*(b/8)+1) by omega,pow_mul,neg_one_sq,one_pow,mul_one]
    obtain ⟨hd1,hd2⟩ := divisibility5 hD hb
    constructor
    · apply quotient_residue hd1
      · rw [hL]; exact neg_ne_zero.mpr (mid_nonzero D)
      · rw [hM',hL,hmid,neg_neg]
    · apply quotient_residue hd2
      · rw [hM]; exact mid_nonzero D
      · rw [hL',hM,hmid]

  have quotient7 {D b : ℕ} (hD : D%2=1) (hb : b%8=7) :
      (low (D*b)/low D)%3=2 ∧ (high (D*b)/high D)%3=2 := by
    have hDb : (D*b)%2=1 := by rw [Nat.mul_mod,hD,show b%2=1 by omega]
    obtain ⟨hL,hM⟩ := residues hD
    obtain ⟨hL',hM'⟩ := residues hDb
    have hhalf : b=2*(4*(b/8)+3)+1 := by omega
    have hm := mid_mul D (4*(b/8)+3)
    rw [←hhalf] at hm
    have hmid : (mid (D*b):ZMod 3) = -(mid D:ZMod 3) := by
      rw [hm]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_odd_mod3 hD]
      rw [show 4*(b/8)+3=2*(2*(b/8)+1)+1 by omega,pow_add,pow_mul,neg_one_sq,one_pow,one_mul,pow_one,mul_neg_one]
    obtain ⟨hd1,hd2⟩ := divisibility7 hD hb
    constructor
    · apply quotient_residue hd1
      · rw [hL]; exact neg_ne_zero.mpr (mid_nonzero D)
      · rw [hL',hL,hmid]
    · apply quotient_residue hd2
      · rw [hM]; exact mid_nonzero D
      · rw [hM',hM,hmid]

  -- Standard product and coprimality identities, as in Progren’s original pair proof.

  have factors {D : ℕ} (hD : D%2=1) :
      low D * high D = 4^D+1 ∧ Nat.Coprime (low D) (high D) := by
    obtain ⟨k,hk⟩ : ∃ k, D=2*k+1 := ⟨D/2, by omega⟩
    subst D
    dsimp only [low, high, mid]
    rw [show (2*k+1+1)/2=k+1 by omega]
    constructor
    · rw [aurifeuillean_prod, pow_mul]
      rfl
    · exact aurifeuillean_coprime k
  have hob : b%2=1 := by omega
  have hoDb : (D*b)%2=1 := by rw [Nat.mul_mod,hD,hob]
  obtain ⟨hold,_⟩ := factors hD
  obtain ⟨hnew,hcop⟩ := factors hoDb
  have hprod : 1+(4^D)^b=low (D*b)*high (D*b) := by rw [hnew,←pow_mul,Nat.add_comm]
  rcases hb with hb | hb
  · obtain ⟨hl,hh⟩ := divisibility5 hD hb
    obtain ⟨hA,hB⟩ := quotient5 hD hb
    refine ⟨_,_,hA,hB,Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd hl) (Nat.div_dvd_of_dvd hh) hcop.symm,?_⟩
    rw [hprod,Nat.mul_comm (low (D*b)) (high (D*b)),←hold]
    exact reassemble hl hh
  · obtain ⟨hl,hh⟩ := divisibility7 hD hb
    obtain ⟨hA,hB⟩ := quotient7 hD hb
    refine ⟨_,_,hA,hB,Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd hl) (Nat.div_dvd_of_dvd hh) hcop,?_⟩
    rw [hprod,←hold]
    exact reassemble hl hh

end AurifLift

namespace AurifPrimitive

theorem layer_order {p j r : ℕ} (hp : p.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hnew : r ∣ 2^(2*(p^j*p))+1) (hold : ¬r ∣ 2^(2*(p^j))+1) :
    orderOf (2 : ZMod r) = 4*p^(j+1) := by
  let : Fact r.Prime := ⟨hr⟩
  have htwo : (2 : ZMod r) ≠ 0 := by
    change ((2 : ℕ) : ZMod r) ≠ 0
    intro h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp h))
  have hneg_ne : (-1 : ZMod r) ≠ 1 := fun h => htwo (by linear_combination -h)
  have hnewZ : (2 : ZMod r)^(2*(p^j*p)) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ r).mpr hnew
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have holdZ : (2 : ZMod r)^(2*p^j) ≠ -1 := by
    intro h
    apply hold
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    rw [h]; simp
  let d := p^(j+1)
  have hneg : ((2 : ZMod r)^d)^2 = -1 := by rw [←pow_mul,mul_comm d,show d=p^j*p from pow_succ ..]; exact hnewZ
  have hpow : ((2 : ZMod r)^d)^4 = 1 := by rw [show 4=2*2 by decide,pow_mul,hneg]; norm_num
  have h4 : orderOf ((2 : ZMod r)^d)=4 := by
    apply orderOf_eq_prime_pow (p:=2) (n:=1)
    · change ¬ ((2 : ZMod r)^d)^2=1
      rw [hneg]; exact hneg_ne
    · exact hpow
  have hd4 : 4 ∣ orderOf (2 : ZMod r) := h4 ▸ orderOf_pow_dvd (x:=(2 : ZMod r)) d
  obtain ⟨t,ht⟩ := hd4
  have ht' : t ∣ d := by
    apply (mul_dvd_mul_iff_left (by decide : (4 : ℕ) ≠ 0)).mp
    rw [←ht,orderOf_dvd_iff_pow_eq_one,mul_comm 4,pow_mul]
    exact hpow
  have htold : ¬ t ∣ p^j := by
    intro hdiv
    have ho : orderOf (2 : ZMod r) ∣ 4*p^j := ht ▸ Nat.mul_dvd_mul_left 4 hdiv
    have hsq : ((2 : ZMod r)^(2*p^j))^2=1 := by
      rw [←pow_mul,show 2*p^j*2=4*p^j by ring]
      exact orderOf_dvd_iff_pow_eq_one.mp ho
    rcases sq_eq_one_iff.mp hsq with h1 | hm
    · rw [←mul_assoc,pow_mul,h1,one_pow] at hnewZ
      exact hneg_ne hnewZ.symm
    · exact holdZ hm
  rw [ht,Nat.eq_prime_pow_of_dvd_least_prime_pow hp htold ht']

theorem layer_unique {p q j k r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr2 : r≠2)
    (hpnew : r ∣ 2^(2*(p^j*p))+1) (hpold : ¬r ∣ 2^(2*p^j)+1)
    (hqnew : r ∣ 2^(2*(q^k*q))+1) (hqold : ¬r ∣ 2^(2*q^k)+1) : p=q ∧ j=k := by
  have horder := (layer_order hp hr hr2 hpnew hpold).symm.trans (layer_order hq hr hr2 hqnew hqold)
  have hpow : p^(j+1) = q^(k+1) := by omega
  have hdiv : p ∣ q^(k+1) := hpow ▸ dvd_pow_self p (Nat.succ_ne_zero j)
  have hpq := Nat.prime_eq_prime_of_dvd_pow hp hq hdiv
  subst q
  exact ⟨rfl,by have h := (Nat.pow_right_injective hp.one_lt) hpow; omega⟩

theorem layer_modulus {p j r : ℕ} (hp : p.Prime) (hr : r.Prime) (hr2 : r≠2)
    (hnew : r ∣ 2^(2*(p^j*p))+1) (hold : ¬r ∣ 2^(2*p^j)+1) : 4*p^(j+1) ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  rw [←layer_order hp hr hr2 hnew hold]
  apply ZMod.orderOf_dvd_card_sub_one
  change ((2 : ℕ) : ZMod r) ≠ 0
  intro h
  exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp h))

theorem pairwise_disjoint {I : Finset (ℕ × ℕ)} {W : ℕ × ℕ → Finset ℕ}
    (hprime : ∀ i ∈ I, i.1.Prime)
    (hw : ∀ i ∈ I, ∀ r ∈ W i, r.Prime ∧ r≠2 ∧
      r ∣ 2^(2*(i.1^i.2*i.1))+1 ∧ ¬r ∣ 2^(2*i.1^i.2)+1) :
    (I : Set (ℕ × ℕ)).PairwiseDisjoint W := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro r hri hrj
  obtain ⟨hr,hr2,hin,hio⟩ := hw i hi r hri
  obtain ⟨_,_,hjn,hjo⟩ := hw j hj r hrj
  obtain ⟨hf,hs⟩ := layer_unique (hprime i hi) (hprime j hj) hr hr2 hin hio hjn hjo
  exact hne (Prod.ext hf hs)

end AurifPrimitive

namespace LayerMultiplicity

theorem count {B S : Finset ℕ} {v : ℕ → ℕ} {q : ℕ} (hB : 5 ∉ B)
    {R : ℕ → ℕ → ℕ → Prop}
    (hone : ∀ j < v 5, ∃ r, R 5 j r)
    (htwo : ∀ p ∈ B, ∀ j < v p, ∃ r s, r≠s ∧ R p j r ∧ R p j s)
    (huniq : ∀ p j p' j' r, R p j r → R p' j' r → p=p' ∧ j=j')
    (hmem : ∀ p j r, R p j r → r≠5 ∧ (r=q ∨ r∈S))
    (hfive : 5=q ∨ 5∈S) : v 5 + 2*∑ p ∈ B, v p ≤ S.card := by
  classical
  let I := (insert 5 B).sigma (fun p => Finset.range (v p))
  have hex (x : Σ _ : ℕ, ℕ) : ∃ W : Finset ℕ, x∈I →
      W.card = (if x.1=5 then 1 else 2) ∧ ∀ r∈W, R x.1 x.2 r := by
    obtain ⟨p,j⟩ := x
    by_cases hx : (Sigma.mk p j) ∈ I
    · obtain ⟨hpb, hj⟩ := Finset.mem_sigma.mp hx
      have hj' := Finset.mem_range.mp hj
      change p ∈ insert 5 B at hpb
      change j < v p at hj'
      rcases Finset.mem_insert.mp hpb with h | hp
      · subst p
        obtain ⟨r,hr⟩ := hone _ hj'
        exact ⟨{r}, fun _ => ⟨by simp, fun s hs => (Finset.mem_singleton.mp hs) ▸ hr⟩⟩
      · have hp5 : p≠5 := fun h => hB (h ▸ hp)
        obtain ⟨r,s,hrs,hr,hs⟩ := htwo p hp j hj'
        refine ⟨{r,s},fun _ => ⟨by simp [hp5,hrs],?_⟩⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | h
        · exact hr
        · exact (Finset.mem_singleton.mp h) ▸ hs
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose W hW using hex
  have hdis : (I : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint W := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro r hrx hry
    obtain ⟨p,j⟩ := x
    obtain ⟨p',j'⟩ := y
    obtain ⟨rfl,rfl⟩ := huniq _ _ _ _ _ ((hW _ hx).2 r hrx) ((hW _ hy).2 r hry)
    exact hxy rfl
  have hsub : I.biUnion W ⊆ (insert q S).erase 5 := by
    intro r hr
    obtain ⟨x,hx,hrx⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hr5,h⟩ := hmem _ _ _ ((hW x hx).2 _ hrx)
    exact Finset.mem_erase.mpr ⟨hr5, Finset.mem_insert.mpr h⟩
  have hcard : (I.biUnion W).card = v 5 + 2*∑ p∈B, v p := by
    rw [Finset.card_biUnion hdis,Finset.sum_congr rfl (fun x hx => (hW x hx).1)]
    dsimp [I]
    rw [Finset.sum_sigma, Finset.sum_insert hB]
    simp only [ite_true,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hp5 : p≠5 := fun h => hB (h ▸ hp)
    simp [hp5,Nat.mul_comm]
  have hi := Finset.card_le_card hsub
  have hf : 5 ∈ insert q S := Finset.mem_insert.mpr hfive
  rw [hcard,Finset.card_erase_of_mem hf] at hi
  have := Finset.card_insert_le q S
  omega

end LayerMultiplicity

namespace SeventhFresh
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)
theorem no_old {p r j Q : ℕ} (hp : p.Prime) (hpodd : Odd p) (hr : r.Prime) (hr5 : r≠5)
    (hQ : 1+(4^(p^j))^p = (4^(p^j)+1)*Q) (hrQ : r∣Q) :
    ¬r ∣ 4^(p^j)+1 := by
  intro hbase
  obtain ⟨T,hd,hm⟩ := exists_quot_mod (z:=4^(p^j)) hpodd
  have ht : T=Q := Nat.eq_of_mul_eq_mul_left (by positivity) (hd.symm.trans hQ)
  subst T
  have heq : Q ≡ p [MOD r] := Nat.ModEq.of_dvd hbase hm
  have hh : Q%r = p%r := heq
  have hrp : r ∣ p := Nat.dvd_of_mod_eq_zero (hh.symm.trans (Nat.mod_eq_zero_of_dvd hrQ))
  obtain rfl : r=p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
  letI : Fact r.Prime := ⟨hr⟩
  have hfrob (k : ℕ) : (4 : ZMod r)^(r^k) = 4 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  have hzero := (ZMod.natCast_eq_zero_iff _ r).mpr hbase
  push_cast at hzero
  rw [hfrob] at hzero
  have hz : ((5 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination hzero
  exact hr5 ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp
    ((ZMod.natCast_eq_zero_iff 5 r).mp hz))

theorem not_five {p j Q : ℕ} (hp : p.Prime) (hpodd : Odd p) (h5 : 5 < p)
    (hQ : 1+(4^(p^j))^p = (4^(p^j)+1)*Q) : ¬5 ∣ Q := by
  obtain ⟨T,hd,hm⟩ := exists_quot_mod (z:=4^(p^j)) hpodd
  have ht : T=Q := Nat.eq_of_mul_eq_mul_left (by positivity) (hd.symm.trans hQ)
  subst T
  have hbase : 5 ∣ 4^(p^j)+1 := by
    have h := Odd.nat_add_dvd_pow_add_pow 4 1 (hpodd.pow (n:=j))
    simpa using h
  have heq : Q ≡ p [MOD 5] := Nat.ModEq.of_dvd hbase hm
  have hh : Q%5 = p%5 := heq
  intro hrQ
  have hrp := Nat.dvd_of_mod_eq_zero (hh.symm.trans (Nat.mod_eq_zero_of_dvd hrQ))
  exact h5.ne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp hrp)

end SeventhFresh

namespace AllPrimeLayers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
theorem extract {p j : ℕ} (hp : p.Prime) (ho : Odd p)
    (hsplit : ∃ A B : ℕ, A%3=2 ∧ B%3=2 ∧ Nat.Coprime A B ∧
      1+(4^(p^j))^p=(4^(p^j)+1)*(A*B)) :
    (∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠5 ∧ r%3=2 ∧ r ∣ 2^(2*(p^j*p))+1 ∧ ¬ r ∣ 2^(2*p^j)+1) ∧
    (5<p → ∃ r s : ℕ, r≠s ∧
      (r.Prime ∧ r≠2 ∧ r≠5 ∧ r%3=2 ∧ r ∣ 2^(2*(p^j*p))+1 ∧ ¬ r ∣ 2^(2*p^j)+1) ∧
      (s.Prime ∧ s≠2 ∧ s≠5 ∧ s%3=2 ∧ s ∣ 2^(2*(p^j*p))+1 ∧ ¬ s ∣ 2^(2*p^j)+1)) := by
  obtain ⟨A,B,hA,hB,hcop,he⟩ := hsplit
  obtain ⟨r,hr,hrd,hr3⟩ := exists_prime_mod3 A hA
  obtain ⟨s,hs,hsd,hs3⟩ := exists_prime_mod3 B hB
  have hne : r≠s := by
    rintro rfl
    have h := Nat.dvd_gcd hrd hsd
    rw [hcop.gcd_eq_one] at h
    exact hr.not_dvd_one h
  have hd1 : r ∣ A*B := hrd.mul_right B
  have hd2 : s ∣ A*B := hsd.mul_left A
  have make {w : ℕ} (hw : w.Prime) (hw3 : w%3=2) (hd : w ∣ A*B) (hw5 : w≠5) :
      w.Prime ∧ w≠2 ∧ w≠5 ∧ w%3=2 ∧ w ∣ 2^(2*(p^j*p))+1 ∧ ¬ w ∣ 2^(2*p^j)+1 := by
    have hnew : w ∣ 2^(2*(p^j*p))+1 := by
      have ht : w ∣ 1+(4^(p^j))^p := he ▸ hd.mul_left _
      rwa [add_comm, ← pow_mul, ← (by decide : 2^2=4), ← pow_mul] at ht
    have hold : ¬ w ∣ 2^(2*p^j)+1 := by
      rw [pow_mul]; exact SeventhFresh.no_old hp ho hw hw5 he hd
    have hw2 : w≠2 := by
      rintro rfl
      have h : 2 ∣ 2^(2*(p^j*p)) := dvd_pow_self 2 (by have := hp.pos; positivity)
      omega
    exact ⟨hw,hw2,hw5,hw3,hnew,hold⟩
  constructor
  · by_cases h : r=5
    · exact ⟨s,make hs hs3 hd2 (by omega)⟩
    · exact ⟨r,make hr hr3 hd1 h⟩
  · intro hp5
    have hnot := SeventhFresh.not_five hp ho hp5 he
    exact ⟨r,s,hne,make hr hr3 hd1 (fun e => hnot (e ▸ hd1)),make hs hs3 hd2 (fun e => hnot (e ▸ hd2))⟩

end AllPrimeLayers

namespace AllPrimeLayers
theorem mod_of_dvd_two_mod_four {d m : ℕ} (hd : d ∣ m) (hd2 : d % 2 = 1) (hm : m % 4 = 2) :
    m % (2 * (2 * d)) = 2 * d := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k % 4 = 2 := by
    have h1 := Nat.mul_mod d k 4
    have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
    have hk4 : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rcases hd4 with h | h <;> interval_cases hkk : k % 4 <;> simp_all
  have hd0 : 0 < d := by omega
  have hk' : k = 4 * (k / 4) + 2 := by omega
  rw [hk', show d * (4 * (k / 4) + 2) = 2 * d + 2 * (2 * d) * (k / 4) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end AllPrimeLayers
namespace AllPrimeLayers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
theorem multiplicity_bound {a q : ℕ} {S B : Finset ℕ}
    (ha : a%4=2)
    (hc : ∀ r : ℕ, r.Prime → r%3=2 → r∣2^a+1 → r=q ∨ r∈S)
    (hB : ∀ p∈B, p.Prime ∧ 5<p ∧ (p%8=5 ∨ p%8=7)) :
    a.factorization 5 + 2*∑ p∈B, a.factorization p ≤ (S.filter (fun z => z%12=5)).card := by
  let R (p j r:ℕ) := p.Prime ∧ Odd p ∧ j<a.factorization p ∧
    r.Prime ∧ r≠2 ∧ r≠5 ∧ r%3=2 ∧ r ∣ 2^(2*(p^j*p))+1 ∧ ¬ r ∣ 2^(2*p^j)+1
  have h5out : 5∉B := fun h => (Nat.lt_irrefl 5) (hB 5 h).2.1
  refine LayerMultiplicity.count (v:=fun p => a.factorization p) (q:=q) (R:=R) h5out ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have odd5 : Odd (5:ℕ) := by decide
    have hodd : 5^j%2=1 := Nat.odd_iff.mp (odd5.pow (n:=j))
    obtain ⟨r,hr⟩ := (extract (p:=5) (by decide) odd5
      (AurifLift.lift_pair hodd (Or.inl (by decide : 5%8=5)))).1
    exact ⟨r,by decide,odd5,hj,hr⟩
  · intro p hp j hj
    obtain ⟨hpr,hp5,hres⟩ := hB _ hp
    have ho : Odd p := Nat.odd_iff.mpr (by omega)
    have hodd : p^j%2=1 := Nat.odd_iff.mp (ho.pow (n:=j))
    obtain ⟨r,s,hne,hr,hs⟩ := (extract hpr ho (AurifLift.lift_pair hodd hres)).2 hp5
    exact ⟨r,s,hne,⟨hpr,ho,hj,hr⟩,⟨hpr,ho,hj,hs⟩⟩
  · intro p j t k r h1 h2
    obtain ⟨hp,_,_,hpr,hr2,_,_,hnew,hold⟩ := h1
    obtain ⟨ht,_,_,_,_,_,_,hnew',hold'⟩ := h2
    exact AurifPrimitive.layer_unique hp ht hpr hr2 hnew hold hnew' hold'
  · intro p j r h
    obtain ⟨hp,ho,hj,hpr,hr2,hr5,hr3,hnew,hold⟩ := h
    have hd : p^j*p ∣ a := by
      rw [←pow_succ]
      exact (hp.pow_dvd_iff_le_factorization (by omega : a≠0)).mpr (by omega)
    have hodd : (p^j*p)%2=1 := Nat.odd_iff.mp ((ho.pow (n:=j)).mul ho)
    have hseed := one_add_pow_dvd_of_odd_mul (z:=2) (mod_of_dvd_two_mod_four hd hodd ha)
    rw [add_comm 1,add_comm 1] at hseed
    refine ⟨hr5,?_⟩
    rcases hc _ hpr hr3 (hnew.trans hseed) with hq|hs
    · exact Or.inl hq
    · apply Or.inr
      have h4 : 4 ∣ r-1 := (dvd_mul_right 4 (p^(j+1))).trans
        (AurifPrimitive.layer_modulus hp hpr hr2 hnew hold)
      have hrge := hpr.two_le
      exact Finset.mem_filter.mpr ⟨hs,by omega⟩
  · have hseed := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2) ha
    have : 5 ∣ 2^a+1 := by simpa [add_comm] using hseed
    exact (hc 5 (by decide) (by decide) this).imp id (fun hs => Finset.mem_filter.mpr ⟨hs,by decide⟩)

end AllPrimeLayers

namespace FourthBudget
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
private theorem periodic (b a d t : ℕ) (hd : 0 < d) (ht : 1<t) (h : b^d % t=1) :
    b^a % t = b^(a%d) % t := by
  conv_lhs => rw [←Nat.mod_add_div a d, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (b^d) (a/d) t, h, one_pow, Nat.one_mod_eq_one.mpr (by omega), Nat.mul_one, Nat.mod_mod]

theorem bound {n : ℕ} {B : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=764) (ha : padicValNat 2 n % 4=2)
    (h20 : padicValNat 2 n % 20 ≠ 10)
    (hB : ∀ p∈B, p.Prime ∧ 5<p ∧ (p%8=5 ∨ p%8=7)) :
    ∑ p∈B, (padicValNat 2 n).factorization p ≤ 381 := by
  classical
  let a := padicValNat 2 n
  let T := n.primeFactors.filter (fun r => r≠2 ∧ r%3=2)
  have h2 : 2 ∈ n.primeFactors := by
    rw [←Nat.support_factorization]
    apply Finsupp.mem_support_iff.mpr
    rw [Nat.factorization_def _ Nat.prime_two]; omega
  have src {p q : ℕ} (hp : p∈n.primeFactors) (hq : q.Prime) (hq2 : q≠2)
      (hd : q ∣ 1+p^n.factorization p) : q∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq,((Nat.coprime_primes hq Nat.prime_two).mpr hq2).dvd_of_dvd_mul_left (by
      rw [←prod_eq_two_mul hn]
      exact hd.trans (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) hp)),hn.2.ne'⟩
  have seed {q : ℕ} (hq : q.Prime) (hq2 : q≠2) (hd : q ∣ 2^a+1) : q∈n.primeFactors := by
    apply src h2 hq hq2
    rw [Nat.factorization_def _ Nat.prime_two,add_comm]; exact hd
  have h3 : 3 ∈ n.primeFactors := by
    rw [←Nat.support_factorization]
    apply Finsupp.mem_support_iff.mpr
    omega
  have h41 : 41 ∈ T := by
    refine Finset.mem_filter.mpr ⟨src h3 (by decide) (by decide) ?_,by decide⟩
    rw [he]
    exact Nat.dvd_of_mod_eq_zero (by decide +kernel)
  have h5 : 5 ∈ T := by
    refine Finset.mem_filter.mpr ⟨seed (by decide) (by decide) ?_,by decide⟩
    apply Nat.dvd_of_mod_eq_zero
    have hh := periodic 2 a 4 5 (by decide) (by decide) (by decide)
    rw [Nat.add_mod, hh, show a%4=2 from ha]
    decide
  have h41no : ¬41 ∣ 2^a+1 := by
    intro hd
    have hh := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod,periodic 2 a 20 41 (by decide) (by decide) (by decide)] at hh
    have hf : ∀ i : Fin 20, (2^(i:ℕ)%41+1%41)%41=0 → (i:ℕ)=10 := by decide
    exact h20 (hf ⟨a%20,Nat.mod_lt _ (by decide)⟩ hh)
  have htotal := congrArg (fun x : ℕ => x.factorization 3) (prod_eq_two_mul hn)
  simp only [Nat.factorization_prod (g:=fun p : ℕ => 1+p^n.factorization p)
    (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne (by decide : (3:ℕ)≠2),
    zero_add, he] at htotal
  let f := fun p => (1+p^n.factorization p).factorization 3
  have ht : T.card ≤ 764 := by
    calc _ = ∑ _p∈T,1 := by simp
         _ ≤ ∑ p∈T,f p := by
           apply Finset.sum_le_sum
           intro p hp
           obtain ⟨hp0,hp2,hp3⟩ := Finset.mem_filter.mp hp
           have hpr := (Nat.mem_primeFactors.mp hp0).1
           have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.mem_primeFactors.mp hp0).2.1
           have hno : ¬p^2∣n := fun hd => (show p≠3 by omega) ((hS p).mp ⟨hpr,hp2,hd⟩)
           have hle := mt (hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr hno
           have h1 : n.factorization p=1 := by omega
           dsimp [f]
           rw [h1,pow_one]
           apply (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp
           simp only [pow_one]
           omega
         _ ≤ ∑ p∈n.primeFactors,f p := Finset.sum_le_sum_of_subset_of_nonneg
           (Finset.filter_subset ..) (fun _ _ _ => Nat.zero_le _)
         _ = 764 := htotal
  let V := (T.erase 5).erase 41
  have hc : ∀ r : ℕ, r.Prime → r%3=2 → r∣2^a+1 → r=5 ∨ r∈V := by
    intro r hr hr3 hd
    by_cases h : r=5
    · exact Or.inl h
    right
    have hr2 : r≠2 := by
      rintro rfl
      have hpos : 0<a := by change 0<padicValNat 2 n; omega
      have hv : 2 ∣ (2:ℕ)^a := dvd_pow_self 2 hpos.ne'
      omega
    exact Finset.mem_erase.mpr ⟨(fun heq => h41no (heq ▸ hd)), Finset.mem_erase.mpr
      ⟨h,Finset.mem_filter.mpr ⟨seed hr hr2 hd,hr2,hr3⟩⟩⟩
  have hl := AllPrimeLayers.multiplicity_bound ha hc hB
  have hv41 : 41 ∈ T.erase 5 := Finset.mem_erase.mpr ⟨by decide,h41⟩
  have hcV := Finset.card_filter_le V (fun z => z%12=5)
  have hvcard : V.card = T.card-1-1 := by
    dsimp [V]; rw [Finset.card_erase_of_mem hv41,Finset.card_erase_of_mem h5]
  rw [hvcard] at hcV
  omega
end FourthBudget

namespace November764

theorem bound_of_primeFactors_sdiff {a G P : ℕ} (ha : 0 < a) (B : Finset ℕ)
    (hB : B ⊆ a.primeFactors)
    (hgood : (∏ p ∈ a.primeFactors \ B, p ^ a.factorization p) ≤ G)
    (hprime : ∀ p ∈ B, p ≤ P)
    (hweight : (∑ p ∈ B, a.factorization p) ≤ 381) :
    a ≤ G * (max P 1) ^ 381 := by
  have hpart : a =
      (∏ p ∈ a.primeFactors \ B, p ^ a.factorization p) *
        ∏ p ∈ B, p ^ a.factorization p := by
    calc
      a = ∏ p ∈ a.primeFactors, p ^ a.factorization p :=
        Nat.prod_primeFactors_pow_factorization ha.ne'
      _ = _ := (Finset.prod_sdiff hB).symm
  have hbad : (∏ p ∈ B, p ^ a.factorization p) ≤ (max P 1) ^ 381 := by
    calc
      _ ≤ ∏ p ∈ B, (max P 1) ^ a.factorization p :=
        Finset.prod_le_prod' (fun p hp =>
          Nat.pow_le_pow_left ((hprime p hp).trans (le_max_left P 1)) _)
      _ = (max P 1) ^ (∑ p ∈ B, a.factorization p) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_right P 1)) hweight
  rw [hpart]
  exact Nat.mul_le_mul hgood hbad

end November764

/-- Uniformly bound the sizes of the primes covered by the multiplicity estimate. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 12 ≠ 6 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ p ∈ (padicValNat 2 n).primeFactors.filter (fun p : ℕ => 5 < p ∧ (p % 8 = 5 ∨ p % 8 = 7)), p ≤ P

/-- Uniformly bound the prime-power part outside those two classes. -/
def H2 : Prop :=
  ∃ G : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 12 ≠ 6 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let a := padicValNat 2 n
    let B := a.primeFactors.filter (fun p : ℕ => 5 < p ∧ (p % 8 = 5 ∨ p % 8 = 7))
    (∏ p ∈ a.primeFactors \ B, p ^ a.factorization p) ≤ G

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨P,hP⟩ ⟨G,hG⟩
  refine ⟨G * (max P 1)^381, ?_⟩
  intro n hn hS he ha h12 hrest
  let a := padicValNat 2 n
  let B := a.primeFactors.filter (fun p : ℕ => 5 < p ∧ (p % 8 = 5 ∨ p % 8 = 7))
  have h20 : a % 20 ≠ 10 := hrest 10 (Finset.mem_insert_self _ _)
  have hb : ∀ p ∈ B, p.Prime ∧ 5 < p ∧ (p%8=5 ∨ p%8=7) := by
    intro p hp
    obtain ⟨hmem, hclass⟩ := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hmem).1,hclass⟩
  have hweight := FourthBudget.bound hn hS he ha h20 hb
  have hpos : 0 < a := by dsimp [a]; omega
  exact November764.bound_of_primeFactors_sdiff hpos B (Finset.filter_subset _ _)
    (hG n hn hS he ha h12 hrest) (hP n hn hS he ha h12 hrest) hweight

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
