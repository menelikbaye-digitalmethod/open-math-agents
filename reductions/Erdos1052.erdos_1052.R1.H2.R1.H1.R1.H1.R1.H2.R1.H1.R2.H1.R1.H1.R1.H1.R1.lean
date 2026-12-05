import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1

/-! If the normalized odd binary source is prime, removing that prime and two
powers of two preserves unitary perfection and the exponent-eleven profile.
Three successive normalized sources cannot all be prime: their exponent
indices, separated by two, would include a composite multiple of three.
Thus the original bound follows from bounds on composite sources reached
after zero, one, or two removals. Both terminal alternatives constrain the
actual source primes, and the second also forces an immediate ordinary child.
The original exponent exceeds 1000^6 and is prime, so it automatically
satisfies the inherited finite index sieves and prime-factor restrictions.
The unitary divisor identities are from the ancestor reductions. The
ordinary-prime order argument is due to @VestigeClub. -/

namespace WagstaffSource

namespace E11WagstaffContraction

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (prod_eq_two_mul sum_udiv_eq_prod sum_udiv_eq_sum_proper_add)

/-- A simple prime from the normalized binary source can be removed along
with two powers of two. The ordinary prime exponents remain unchanged. -/
theorem contract {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 3 ≤ padicValNat 2 n) (hp : p.Prime)
    (hseed : 3*p = 2 ^ padicValNat 2 n + 1) (hp1 : n.factorization p = 1) :
    let m := n / (4 * p)
    Erdos1052.IsUnitaryPerfect m ∧
      padicValNat 2 m = padicValNat 2 n - 2 ∧
      m.factorization p = 0 ∧
      (∀ r, r ≠ 2 → r ≠ p → m.factorization r = n.factorization r) := by
  let a := padicValNat 2 n
  let m := n / (4 * p)
  change Erdos1052.IsUnitaryPerfect m ∧ padicValNat 2 m = a - 2 ∧
    m.factorization p = 0 ∧
    (∀ r, r ≠ 2 → r ≠ p → m.factorization r = n.factorization r)
  change 3*p = 2 ^ a + 1 at hseed
  have ha2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h8 : 8 ≤ 2 ^ a := Nat.pow_le_pow_right (n := 2) (by decide) (show 3 ≤ a from ha)
  have hp2 : p ≠ 2 := by omega
  have hn0 := h.2.ne'
  have h4n : 4 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr (by omega : 2 ≤ n.factorization 2)
  have hpn : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have cop : Nat.Coprime 4 p := ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_left 2
  have hd : 4 * p ∣ n := cop.mul_dvd_of_dvd_of_dvd h4n hpn
  have hmul : 4 * p * m = n := Nat.mul_div_cancel' hd
  have hm0 : m ≠ 0 := by
    intro hz
    apply hn0
    simpa [hz] using hmul.symm
  have hd0 : 4 * p ≠ 0 := Nat.mul_ne_zero (by decide) hp.ne_zero
  have hfac (r : ℕ) :
      n.factorization r =
        (if 2 = r then 2 else 0) + (if p = r then 1 else 0) + m.factorization r := by
    have four : (4:ℕ).factorization r = if 2 = r then 2 else 0 := by
      rw [show (4:ℕ)=2*2 by decide,Nat.factorization_mul (by decide) (by decide),Nat.prime_two.factorization]
      simp only [Finsupp.add_apply,Finsupp.single_apply]
      split <;> decide
    rw [← hmul, Nat.factorization_mul hd0 hm0,
      Nat.factorization_mul (by decide : (4 : ℕ) ≠ 0) hp.ne_zero]
    simp only [Finsupp.add_apply,four,hp.factorization,Finsupp.single_apply]
  have hm2 : m.factorization 2 = a - 2 := by
    have hf := hfac 2
    simp [hp2] at hf
    omega
  have hmp : m.factorization p = 0 := by
    have hf := hfac p
    simp [hp2.symm] at hf
    omega
  have hsame (r : ℕ) (hr2 : r ≠ 2) (hrp : r ≠ p) :
      m.factorization r = n.factorization r := by
    simpa [hr2.symm, hrp.symm] using (hfac r).symm
  have h2mem : 2 ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hm0⟩
  have hpmem : p ∉ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hmp]
    simp
  have hprimes : n.primeFactors = insert p m.primeFactors := by
    rw [← hmul, Nat.primeFactors_mul hd0 hm0,
      Nat.primeFactors_mul (by decide : (4 : ℕ) ≠ 0) hp.ne_zero,
      show (4 : ℕ).primeFactors = {2} by decide +kernel, hp.primeFactors, Finset.union_assoc]
    simp only [Finset.singleton_union]
    rw [Finset.insert_comm 2 p, Finset.insert_eq_of_mem h2mem]
  have herase :
      (∏ r ∈ m.primeFactors.erase 2, (1 + r ^ n.factorization r)) =
        ∏ r ∈ m.primeFactors.erase 2, (1 + r ^ m.factorization r) := by
    apply Finset.prod_congr rfl
    intro r hr
    rw [hsame r (Finset.mem_erase.mp hr).1
      (fun he => hpmem (he ▸ Finset.mem_of_mem_erase hr))]
  let R := ∏ r ∈ m.primeFactors.erase 2, (1 + r ^ m.factorization r)
  have hbalance := prod_eq_two_mul h
  rw [hprimes, Finset.prod_insert hpmem, hp1, pow_one,
    ← Finset.mul_prod_erase m.primeFactors _ h2mem, ha2, herase] at hbalance
  change (1 + p) * ((1 + 2 ^ a) * R) = 2 * n at hbalance
  have hstep : a - 2 + 2 = a := by omega
  have hpow : 2 ^ a = 4 * 2 ^ (a - 2) := by
    calc 2^a = 2^(a-2+2) := by rw [hstep]
         _ = _ := by rw [pow_add]; ring
  have eq : 3*p=4*2^(a-2)+1 := hseed.trans (by rw [hpow])
  have hid : (1 + p) * ((1 + 2 ^ a) * R) =
      (4 * p) * ((1 + 2 ^ (a - 2)) * R) := by
    rw [show 1+2^a=3*p by omega]
    calc (1+p)*((3*p)*R) = p*((3+3*p)*R) := by ring
         _ = (4*p)*((1+2^(a-2))*R) := by rw [eq]; ring
  rw [hid, ← hmul] at hbalance
  have hcancel : (4 * p) * ((1 + 2 ^ (a - 2)) * R) = (4 * p) * (2 * m) := by
    exact hbalance.trans (mul_left_comm 2 (4 * p) m)
  have hprod : (∏ r ∈ m.primeFactors, (1 + r ^ m.factorization r)) = 2 * m := by
    rw [← Finset.mul_prod_erase m.primeFactors _ h2mem, hm2]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) hcancel
  have hs : (∑ r ∈ Erdos1052.properUnitaryDivisors m, r) + m = 2 * m := by
    rw [← sum_udiv_eq_sum_proper_add hm0, sum_udiv_eq_prod hm0]
    exact hprod
  refine ⟨⟨by omega, Nat.pos_of_ne_zero hm0⟩, ?_, hmp, hsame⟩
  rw [← Nat.factorization_def m Nat.prime_two, hm2]


theorem contract_three_eleven {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hunique : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 3)
    (hthree : n.factorization 3 = 11) (ha : 4 ≤ padicValNat 2 n)
    (hp : p.Prime) (seed : 3*p=2^padicValNat 2 n+1) :
    let m := n / (4*p)
    Erdos1052.IsUnitaryPerfect m ∧
      (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ m ↔ q = 3) ∧
      m.factorization 3 = 11 ∧ padicValNat 2 m = padicValNat 2 n - 2 ∧ m.factorization p = 0 := by
  let a := padicValNat 2 n
  let m := n / (4*p)
  change Erdos1052.IsUnitaryPerfect m ∧
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ m ↔ q = 3) ∧
    m.factorization 3 = 11 ∧ padicValNat 2 m = a - 2 ∧ m.factorization p = 0
  have hp' : p.Prime := hp
  have h4 : 16 ≤ 2 ^ a := Nat.pow_le_pow_right (n := 2) (by decide) (show 4 ≤ a from ha)
  have hp2 : p ≠ 2 := by change 3*p=2^a+1 at seed; omega
  have hp3 : p ≠ 3 := by change 3*p=2^a+1 at seed; omega
  have hn0 := h.2.ne'
  have h2n : 2 ∣ n :=
    Nat.dvd_of_factorization_pos (by rw [Nat.factorization_def n Nat.prime_two]; omega)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hpd : p ∣ 2 * n := by
    rw [← prod_eq_two_mul h]
    exact dvd_trans (show p ∣ 1 + 2 ^ n.factorization 2 by
      rw [Nat.factorization_def n Nat.prime_two, add_comm,←seed]; exact dvd_mul_left _ _)
      (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) h2mem)
  have hpn : p ∣ n := ((hp'.dvd_mul.mp hpd).resolve_left fun hd => hp2
    ((Nat.prime_two.dvd_iff_eq hp'.ne_one).mp hd).symm)
  have hpos := hp'.factorization_pos_of_dvd hn0 hpn
  have hp1 : n.factorization p = 1 := by
    by_contra hne
    have hd := (hp'.pow_dvd_iff_le_factorization hn0).2 (show 2 ≤ n.factorization p by omega)
    exact hp3 ((hunique p).mp ⟨hp', hp2, hd⟩)
  obtain ⟨hm, hv, hpGone, hsame⟩ := contract h (by omega) hp' seed hp1
  have hm3 : m.factorization 3 = 11 :=
    (hsame 3 (by decide) hp3.symm).trans hthree
  have cop : Nat.Coprime 4 p := ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_left 2
  have h4n : 4 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr (show 2 ≤ n.factorization 2 by
    rw [Nat.factorization_def n Nat.prime_two]; omega)
  have hdm : m∣n := Nat.div_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd h4n hpn)
  refine ⟨hm, ?_, hm3, hv, hpGone⟩
  intro q
  constructor
  · rintro ⟨hq, hq2, hd⟩
    exact (hunique q).mp ⟨hq, hq2, hd.trans hdm⟩
  · rintro rfl
    exact ⟨Nat.prime_three, by decide,
      (Nat.prime_three.pow_dvd_iff_le_factorization hm.2.ne').mpr (show 2 ≤ m.factorization 3 by rw [hm3]; decide)⟩


end E11WagstaffContraction




namespace E11WagstaffContraction

theorem prime_source_index {a p : ℕ} (large : 2 ≤ a) (odd : Odd a)
    (prime : p.Prime) (source : 3*p=2^a+1) : a.Prime := by
  by_contra composite
  let d := a.minFac
  have pd : d.Prime := Nat.minFac_prime (by omega)
  have div : d∣a := Nat.minFac_dvd a
  have lt : d<a := lt_of_le_of_ne (Nat.le_of_dvd (by omega) div) (fun eq => composite (eq ▸ pd))
  obtain ⟨u,prod⟩ := div
  have ou := Nat.odd_mul.mp (prod ▸ odd)
  obtain ⟨e,es⟩ : 3∣2^d+1 := by simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow 2 1 ou.1
  have nested : 2^d+1∣2^a+1 := by
    rw [prod,pow_mul]
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (2^d) 1 ou.2
  rw [es,←source] at nested
  have ep : e∣p := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) nested
  have lower := Nat.pow_le_pow_right (n:=2) (by decide) pd.two_le
  have upper := Nat.pow_lt_pow_right (by decide : 1<2) lt
  norm_num at lower
  rcases prime.eq_one_or_self_of_dvd e ep with eq|eq <;> omega


end E11WagstaffContraction


namespace E11WagstaffContraction

theorem composite_within_two {n a : ℕ} (exp : a=padicValNat 2 n)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (el : n.factorization 3=11)
    (large : 9≤a) (odd : a%2=1) :
    ∃m b S : ℕ, Erdos1052.IsUnitaryPerfect m ∧
      (∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣m ↔ q=3) ∧ m.factorization 3=11 ∧
      b=padicValNat 2 m ∧ b%2=1 ∧ 3*S=2^b+1 ∧ ¬S.Prime ∧
      ((m=n ∧ b=a) ∨
        (∃p : ℕ,p.Prime ∧ 3*p=2^a+1 ∧ m=n/(4*p) ∧ b+2=a) ∨
        (∃p t : ℕ,p.Prime ∧ 3*p=2^a+1 ∧ t.Prime ∧ 3*t=2^(a-2)+1 ∧
          m=n/(4*p)/(4*t) ∧ b+4=a)) := by
  have ao := Nat.odd_iff.mpr odd
  obtain ⟨p,ps⟩ : 3∣2^a+1 := by simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow 2 1 ao
  by_cases pp : p.Prime
  · let u:=n/(4*p)
    have ps' : 3*p=2^padicValNat 2 n+1 := by rw [←exp]; exact ps.symm
    obtain ⟨hu,ru,eu,bu,_⟩:=contract_three_eleven hn unique el (by omega) pp ps'
    change Erdos1052.IsUnitaryPerfect u at hu
    change (∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣u ↔ q=3) at ru
    change u.factorization 3=11 at eu
    change padicValNat 2 u=padicValNat 2 n-2 at bu
    have uodd : Odd (a-2) := Nat.odd_iff.mpr (by omega)
    obtain ⟨t,ts⟩ : 3∣2^(a-2)+1 := by simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow 2 1 uodd
    by_cases tp : t.Prime
    · let v:=u/(4*t)
      have ts' : 3*t=2^padicValNat 2 u+1 := by rw [bu,←exp]; exact ts.symm
      obtain ⟨hv,rv,ev,bv,_⟩:=contract_three_eleven hu ru eu (by omega) tp ts'
      change Erdos1052.IsUnitaryPerfect v at hv
      change (∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣v ↔ q=3) at rv
      change v.factorization 3=11 at ev
      change padicValNat 2 v=padicValNat 2 u-2 at bv
      have vo : Odd (a-4) := Nat.odd_iff.mpr (by omega)
      obtain ⟨S,ss⟩ : 3∣2^(a-4)+1 := by simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow 2 1 vo
      have ap:=prime_source_index (by omega : 2≤a) ao pp ps.symm
      have up:=prime_source_index (by omega : 2≤a-2) uodd tp ts.symm
      have no (x : ℕ) (xp : x.Prime) (xl : 3<x) : ¬3∣x := by
        intro d
        rcases (Nat.dvd_prime xp).mp d with h|h <;> omega
      have na:=no a ap (by omega)
      have nu:=no (a-2) up (by omega)
      have nc : ¬S.Prime := by
        intro sp
        have cp:=prime_source_index (by omega : 2≤a-4) vo sp ss.symm
        have nv:=no (a-4) cp (by omega)
        have decomp:=Nat.div_add_mod a 3
        by_cases z : a%3=0
        · exact na (Nat.dvd_of_mod_eq_zero z)
        by_cases o : a%3=1
        · exact nv ⟨a/3-1,by omega⟩
        · exact nu ⟨a/3,by omega⟩
      exact ⟨v,a-4,S,hv,rv,ev,by omega,Nat.odd_iff.mp vo,ss.symm,nc,
        Or.inr (Or.inr ⟨p,t,pp,ps.symm,tp,ts.symm,rfl,by omega⟩)⟩
    · exact ⟨u,a-2,t,hu,ru,eu,by omega,Nat.odd_iff.mp uodd,ts.symm,tp,
        Or.inr (Or.inl ⟨p,pp,ps.symm,rfl,by omega⟩)⟩
  · exact ⟨n,a,p,hn,unique,el,exp,odd,ps.symm,pp,Or.inl ⟨rfl,rfl⟩⟩

end E11WagstaffContraction


namespace E11PrimePowerSource

/-- Every ordinary binary source prime for a nontrivial odd prime-power
exponent is one modulo twice the underlying prime. -/
theorem source_order {p k r : ℕ} (pp : p.Prime) (op : Odd p) (rp : r.Prime)
    (r2 : r≠2) (r3 : r≠3) (div : r∣2^(p^k)+1) : 2*p∣r-1 := by
  let : Fact r.Prime := ⟨rp⟩
  have hz := (ZMod.natCast_eq_zero_iff (2^(p^k)+1) r).mpr div
  push_cast at hz
  have powone : (-(2 : ZMod r))^(p^k)=1 := by
    rw [(op.pow : Odd (p^k)).neg_pow]
    linear_combination -hz
  have unit : -(2 : ZMod r)≠0 := by
    intro z
    simp [z,zero_pow (pow_ne_zero k pp.ne_zero)] at powone
  have nt : orderOf (-(2 : ZMod r))≠1 := by
    intro h
    have z := orderOf_eq_one_iff.mp h
    have qr : r∣3 := by
      apply (ZMod.natCast_eq_zero_iff 3 r).mp
      norm_num
      linear_combination -z
    exact r3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp qr)
  obtain ⟨s,sp,dvd⟩ := Nat.exists_prime_and_dvd nt
  have spow := sp.dvd_of_dvd_pow (dvd.trans (orderOf_dvd_of_pow_eq_one powone))
  have eq := (Nat.prime_dvd_prime_iff_eq sp pp).mp spow
  subst s
  have minus := dvd.trans (ZMod.orderOf_dvd_card_sub_one unit)
  have oddr := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  have two : 2∣r-1 := by omega
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr op.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd two minus

end E11PrimePowerSource


namespace E11WagstaffContraction
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem composite_normalized_source {n a S : ℕ} (exp : a=padicValNat 2 n)
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3)
    (large : 5≤a) (odd : Odd a) (ap : a.Prime) (source : 3*S=2^a+1)
    (comp : ¬S.Prime) :
    (∀r : ℕ,r.Prime → r∣S → r∣n ∧ ¬r*r∣S ∧ 2*a∣r-1) ∧
      ∃r s : ℕ,r.Prime ∧ s.Prime ∧ r≠s ∧ r*s∣S := by
  have nz:=perfect.2.ne'
  have mem2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    Nat.dvd_of_factorization_pos (by rw [Nat.factorization_def n Nat.prime_two]; omega),nz⟩
  have all : 2^a+1∣2*n := by
    rw [←prod_eq_two_mul perfect]
    have div:=Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) mem2
    simpa only [Nat.factorization_def n Nat.prime_two,←exp,add_comm 1] using div
  have ds : S∣2*n := (show S∣2^a+1 by rw [←source]; exact dvd_mul_left _ _).trans all
  have two : ¬2∣S := by
    intro d
    have even := d.trans (show S∣2^a+1 by rw [←source]; exact dvd_mul_left _ _)
    have norm:=dvd_pow_self 2 odd.pos.ne'
    omega
  have three : ¬3∣S := by
    have nd : ¬3∣a := fun d => by rcases (Nat.dvd_prime ap).mp d with h|h <;> omega
    have ao:=Nat.odd_iff.mp odd
    have v : a%6=1 ∨ a%6=5 := by omega
    have rem : (2:ZMod 9)^a=(2:ZMod 9)^(a%6) := by
      conv_lhs => rw [←Nat.div_add_mod a 6,pow_add,pow_mul,show (2:ZMod 9)^6=1 by decide,one_pow,one_mul]
    rintro ⟨u,ue⟩
    have dv : 9∣2^a+1 := ⟨u,by omega⟩
    have eq:=(ZMod.natCast_eq_zero_iff (2^a+1) 9).mpr dv
    push_cast at eq
    rcases v with v|v <;> rw [rem,v] at eq
    · exact (by decide : (2:ZMod 9)^1+1≠0) eq
    · exact (by decide : (2:ZMod 9)^5+1≠0) eq
  have props (r : ℕ) (rp : r.Prime) (rs : r∣S) : r∣n ∧ ¬r*r∣S ∧ 2*a∣r-1 := by
    have r2 : r≠2 := fun e => two (e ▸ rs)
    have r3 : r≠3 := fun e => three (e ▸ rs)
    have cop : r.Coprime 2 := (Nat.coprime_primes rp Nat.prime_two).mpr r2
    have dn := cop.dvd_of_dvd_mul_left (rs.trans ds)
    have sq : ¬r*r∣S := by
      intro d
      have d2 : r^2∣n := (cop.pow_left 2).dvd_of_dvd_mul_left (by simpa only [pow_two] using d.trans ds)
      exact r3 ((repeated r).mp ⟨rp,r2,d2⟩)
    have whole : r∣2^(a^1)+1 := by rw [pow_one,←source]; exact rs.mul_left 3
    exact ⟨dn,sq,E11PrimePowerSource.source_order ap odd rp r2 r3 whole⟩
  refine ⟨props,?_⟩
  have lower:=Nat.pow_le_pow_right (n:=2) (by decide) large
  norm_num at lower
  obtain ⟨r,rp,rd⟩:=Nat.exists_prime_and_dvd (show S≠1 by omega)
  obtain ⟨v,pair⟩:=rd
  have vn : v≠1 := by rintro rfl; simp only [mul_one] at pair; exact comp (pair ▸ rp)
  obtain ⟨s,sp,sv⟩:=Nat.exists_prime_and_dvd vn
  have pairDiv : r*s∣S := by rw [pair]; exact Nat.mul_dvd_mul_left r sv
  refine ⟨r,s,rp,sp,?_,pairDiv⟩
  rintro rfl
  exact (props r rp (pair ▸ dvd_mul_right r v)).2.1 pairDiv

end E11WagstaffContraction


namespace UnitaryOddSource

/-- For odd a, multiplying 2^a = -1 by 2 exhibits -2 as a square
at every prime divisor of 2^a+1. -/
theorem source_mod_eight {a p : ℕ} (ha : a % 2 = 1) (hp : p.Prime)
    (hd : p ∣ 2^a+1) : p % 8 = 1 ∨ p % 8 = 3 := by
  obtain ⟨k,hk⟩ : ∃ k, a=2*k+1 := ⟨a/2,by omega⟩
  have hne : p ≠ 2 := by
    rintro rfl
    rw [hk,pow_succ] at hd
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : (2:ZMod p)^a+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2^a+1) p).2 hd
  apply (ZMod.exists_sq_eq_neg_two_iff hne).mp
  refine ⟨(2:ZMod p)^(k+1),?_⟩
  rw [← pow_add,show k+1+(k+1)=a+1 by omega,pow_succ]
  linear_combination -2*hz

end UnitaryOddSource


namespace E11FermatPredecessor
private theorem prime_at_residue {h : ℕ} (hm : h%3=2) : ∃ r,r.Prime ∧ r∣h ∧ r%3=2 := by
  classical
  by_contra! bad
  have nz : h≠0 := by omega
  have all (r : ℕ) (hr : r∈h.primeFactorsList) : r%3=1 := by
    have pr:=Nat.prime_of_mem_primeFactorsList hr
    have d:=Nat.dvd_of_mem_primeFactorsList hr
    have no2:=bad r pr d
    have no0 : r%3≠0 := by
      intro z
      have hh := (Nat.dvd_of_mod_eq_zero z).trans d
      omega
    omega
  have neutral (L : List ℕ) (good : ∀x∈L,x%3=1) : L.prod%3=1 := by
    induction L with
    | nil => decide
    | cons b L ih =>
      rw [List.prod_cons,Nat.mul_mod,good b (by simp),ih (fun q hq => good q (by simp [hq]))]
  have hh:=neutral h.primeFactorsList all
  rw [Nat.prod_primeFactorsList nz] at hh
  omega

theorem positive_child {a S B : ℕ}
    (large : ∀r : ℕ,r.Prime → r≠2 → r≠3 → r∣2^a+1 → B<r)
    (power : 2^a+1=3*S) (res : S%8=3) (all : ∀r,r.Prime → r∣S → r%3=1)
    (mod8 : ∀r,r.Prime → r∣2^a+1 → r%8=1 ∨ r%8=3) :
    ∃r w,r.Prime ∧ r∣S ∧ r%24=19 ∧ B<r ∧ w.Prime ∧ w∣(r+1)/4 ∧ w%3=2 := by
  have exists_mark : ∃r : ℕ,r.Prime ∧ r∣S ∧ r%8=3 := by
    by_contra! bad
    have hp (r : ℕ) (hr : r∈S.primeFactorsList) : r%8=1 := by
      have rp := Nat.prime_of_mem_primeFactorsList hr
      have d := Nat.dvd_of_mem_primeFactorsList hr
      exact (mod8 r rp (power ▸ d.mul_left 3)).resolve_right (bad r rp d)
    have neutral (L : List ℕ) (ok : ∀r∈L,r%8=1) : L.prod%8=1 := by
      induction L with
      | nil => decide
      | cons x L ih => rw [List.prod_cons,Nat.mul_mod,ok x (by simp),ih (fun p h => ok p (by simp [h]))]
    have total := neutral S.primeFactorsList hp
    rw [Nat.prod_primeFactorsList (by omega : S≠0)] at total
    omega
  obtain ⟨r,rp,d,r8⟩ := exists_mark
  have r3 := all r rp d
  have size := large r rp (by omega) (by omega) (power ▸ d.mul_left 3)
  have s : (r+1)/4%3=2 := by omega
  obtain ⟨w,wp,wd,w2⟩ := prime_at_residue s
  exact ⟨r,w,rp,d,by omega,size,wp,wd,w2⟩

end E11FermatPredecessor


namespace E11WagstaffContraction
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem positive_terminal {m b S : ℕ} (exp : b=padicValNat 2 m)
    (pf : Erdos1052.IsUnitaryPerfect m) (unique : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣m ↔ q=3)
    (big : 3≤b) (bo : b%2=1) (source : 3*S=2^b+1)
    (all : ∀r : ℕ,r.Prime → r∣S → r%3=1) :
    ∃ r w : ℕ,r.Prime ∧ r∣S ∧ r%24=19 ∧ w.Prime ∧ w∣(r+1)/4 ∧ w%3=2 ∧ r∣m ∧ w∣m := by
  have e := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 big : 8∣2^b)
  have s8 : S%8=3 := by omega
  obtain ⟨r,w,rp,rd,r24,_,wp,wd,w3⟩ := E11FermatPredecessor.positive_child (B:=0)
    (fun _ pr _ _ _ => pr.pos) source.symm s8 all (fun _ pr d => UnitaryOddSource.source_mod_eight bo pr d)
  have nz:=pf.2.ne'
  have p2 : 2∈m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    Nat.dvd_of_factorization_pos (by rw [Nat.factorization_def m Nat.prime_two]; omega),nz⟩
  have src : 2^b+1∣2*m := by
    rw [←prod_eq_two_mul pf]
    have d:=Finset.dvd_prod_of_mem (fun p => 1+p^m.factorization p) p2
    simpa only [Nat.factorization_def m Nat.prime_two,←exp,add_comm 1] using d
  have cop : r.Coprime 2 := (Nat.coprime_primes rp Nat.prime_two).mpr (by omega)
  have rs : r∣2^b+1 := by rw [←source]; exact rd.mul_left 3
  have rm : r∣m := cop.dvd_of_dvd_mul_left (rs.trans src)
  have pos:=rp.factorization_pos_of_dvd nz rm
  have one : m.factorization r=1 := by
    by_contra ne
    have d:= (rp.pow_dvd_iff_le_factorization nz).mpr (show 2 ≤ Nat.factorization m r by omega)
    have := (unique r).mp ⟨rp,by omega,d⟩
    omega
  have nxt : r+1∣2*m := by
    rw [←prod_eq_two_mul pf]
    have d:=Finset.dvd_prod_of_mem (fun p => 1+p^m.factorization p) (Nat.mem_primeFactors.mpr ⟨rp,rm,nz⟩)
    simpa only [one,pow_one,add_comm 1] using d
  have div : w∣r+1 := by
    calc w ∣ (r+1)/4 := wd
         _ ∣ 4*((r+1)/4) := dvd_mul_left _ _
         _ = r+1 := by omega
  have w2 : w≠2 := by rintro rfl; omega
  have wc : w.Coprime 2 := (Nat.coprime_primes wp Nat.prime_two).mpr w2
  exact ⟨r,w,rp,rd,r24,wp,wd,w3,rm,wc.dvd_of_dvd_mul_left (div.trans nxt)⟩

end E11WagstaffContraction


end WagstaffSource

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1

/-- A composite terminal source has a prime outside residue one modulo three.
At a prime terminal exponent it must be an ordinary residue-two source. -/
def H1 : Prop := ∃ B : ℕ, ∀ n a m b S r : ℕ, a=padicValNat 2 n → a.Prime → 1000^6<a → Erdos1052.IsUnitaryPerfect n →
  (∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) → n.factorization 3=11 → 5∣n →
  Erdos1052.IsUnitaryPerfect m → (∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣m ↔ q=3) →
  m.factorization 3=11 → b=padicValNat 2 m → b%2=1 → 3*S=2^b+1 → ¬S.Prime →
  ((m=n ∧ b=a) ∨ (∃p : ℕ,p.Prime ∧ 3*p=2^a+1 ∧ m=n/(4*p) ∧ b+2=a) ∨
    (∃p t : ℕ,p.Prime ∧ 3*p=2^a+1 ∧ t.Prime ∧ 3*t=2^(a-2)+1 ∧ m=n/(4*p)/(4*t) ∧ b+4=a)) →
  (b.Prime → (∀r : ℕ,r.Prime → r∣S → r∣m ∧ ¬r*r∣S ∧ 2*b∣r-1) ∧
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ r≠s ∧ r*s∣S) →
  r.Prime → r∣S → r%3≠1 → (b.Prime → r%3=2) → b≤B

/-- A composite terminal source entirely in residue one modulo three has a
nineteen-modulo-twenty-four root whose successor supplies an ordinary prime
in residue two dividing the same unitary-perfect number. -/
def H2 : Prop := ∃ B : ℕ, ∀ n a m b S r w : ℕ, a=padicValNat 2 n → a.Prime → 1000^6<a → Erdos1052.IsUnitaryPerfect n →
  (∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) → n.factorization 3=11 → 5∣n →
  Erdos1052.IsUnitaryPerfect m → (∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣m ↔ q=3) →
  m.factorization 3=11 → b=padicValNat 2 m → b%2=1 → 3*S=2^b+1 → ¬S.Prime →
  ((m=n ∧ b=a) ∨ (∃p : ℕ,p.Prime ∧ 3*p=2^a+1 ∧ m=n/(4*p) ∧ b+2=a) ∨
    (∃p t : ℕ,p.Prime ∧ 3*p=2^a+1 ∧ t.Prime ∧ 3*t=2^(a-2)+1 ∧ m=n/(4*p)/(4*t) ∧ b+4=a)) →
  (b.Prime → (∀r : ℕ,r.Prime → r∣S → r∣m ∧ ¬r*r∣S ∧ 2*b∣r-1) ∧
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ r≠s ∧ r*s∣S) →
  (∀q : ℕ,q.Prime → q∣S → q%3=1) → r.Prime → r∣S → r%24=19 →
  w.Prime → w∣(r+1)/4 → w%3=2 → r∣m → w∣m → b≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨B,impure⟩ ⟨C,pure⟩
  refine ⟨max B C+4,?_⟩
  intro n hn unique el _ _ _ five huge _ odd _ _ ap
  let a := padicValNat 2 n
  change 1000^6<a at huge
  have big : 9≤a := by norm_num at huge; omega
  obtain ⟨m,b,S,hm,um,em,exp,bo,source,comp,chain⟩ :=
    WagstaffSource.E11WagstaffContraction.composite_within_two rfl hn unique el big odd
  have close : a≤b+4 := by
    rcases chain with ⟨_,h⟩|⟨p,_,_,_,h⟩|⟨p,t,_,_,_,_,_,h⟩ <;> omega
  have bound : 5≤b := by omega
  have c (bp : b.Prime) := WagstaffSource.E11WagstaffContraction.composite_normalized_source
    exp hm um bound (Nat.odd_iff.mpr bo) bp source comp
  by_cases all : ∀r : ℕ,r.Prime → r∣S → r%3=1
  · obtain ⟨r,w,rp,rd,r24,wp,wd,w3,rm,wm⟩ := WagstaffSource.E11WagstaffContraction.positive_terminal
      exp hm um (by omega) bo source all
    have limit:=pure n a m b S r w rfl ap huge hn unique el five hm um em exp bo source comp chain
      c all rp rd r24 wp wd w3 rm wm
    exact close.trans (Nat.add_le_add_right (limit.trans (le_max_right _ _)) 4)
  · push_neg at all
    obtain ⟨r,rp,rs,rr⟩:=all
    have neg (bp : b.Prime) : r%3=2 := by
      obtain ⟨_,_,order⟩ := (c bp).1 r rp rs
      have r3 : r≠3 := by
        rintro rfl
        have := Nat.le_of_dvd (by decide : 0<3-1) order
        omega
      have nz : r%3≠0 := fun z => r3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp
        (Nat.dvd_of_mod_eq_zero z)).symm)
      omega
    have limit:=impure n a m b S r rfl ap huge hn unique el five hm um em exp bo source comp chain
      c rp rs rr neg
    exact close.trans (Nat.add_le_add_right (limit.trans (le_max_left _ _)) 4)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1

