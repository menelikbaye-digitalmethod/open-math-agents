import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity

/-! Decompose the multiplicity of a supported seed prime into its Fermat valuation, its index valuation, and its contribution from odd sources. The last term is exactly the least lifting exponent necessary to recover the full prime power in the seed. The order modulo the full component is the first signed period times the exact additional prime power. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos branch_odd cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

/-- An odd supplier contributes to the repeated prime. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) →
    let a := padicValNat 2 n
    let m := p^(j+1)
    let e := n.factorization r
    let c := (2^(r-1)-1).factorization r
    let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
    m∣a → m∣r-1 → r∣2^m+1 → e=c+a.factorization r+T →
    (∀ k : ℕ, r^e∣2^(a*r^k)+1 ↔ T≤k) →
    orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) →
    (r∈S ∧ 0<T ∧ (∃ s∈n.primeFactors.erase 2, s≠r ∧ r∣1+s^n.factorization s) ∧ ¬r^e∣2^a+1) → m≤A

/-- The first seed period already has a square factor. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) →
    let a := padicValNat 2 n
    let m := p^(j+1)
    let e := n.factorization r
    let c := (2^(r-1)-1).factorization r
    let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
    m∣a → m∣r-1 → r∣2^m+1 → e=c+a.factorization r+T →
    (∀ k : ℕ, r^e∣2^(a*r^k)+1 ↔ T≤k) →
    orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) →
    (r∈S ∧ T=0 ∧ 2≤c ∧ 65536≤r ∧ r^2∣2^m+1 ∧ m*r^(e-c)∣a) → m≤A

/-- Repetition comes exclusively from an index divisible by the seed prime. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) →
    let a := padicValNat 2 n
    let m := p^(j+1)
    let e := n.factorization r
    let c := (2^(r-1)-1).factorization r
    let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
    m∣a → m∣r-1 → r∣2^m+1 → e=c+a.factorization r+T →
    (∀ k : ℕ, r^e∣2^(a*r^k)+1 ↔ T≤k) →
    orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) →
    (r∈S ∧ T=0 ∧ c=1 ∧ e=1+a.factorization r ∧ 2≤e ∧ m*r^(e-1)∣a) → m≤A

/-- A simple seed prime supplies a repeated prime of even exponent. -/
def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) →
    let a := padicValNat 2 n
    let m := p^(j+1)
    let e := n.factorization r
    let c := (2^(r-1)-1).factorization r
    let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
    m∣a → m∣r-1 → r∣2^m+1 → e=c+a.factorization r+T →
    (∀ k : ℕ, r^e∣2^(a*r^k)+1 ↔ T≤k) →
    orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) →
    (r∉S ∧ e=1 ∧ T=0 ∧ c=1 ∧ ¬r∣a ∧ r%24=19 ∧
      ∃ z∈S, z%3=2 ∧ n.factorization z%2=0 ∧ ∃ w k : ℕ, w%6=1 ∧ Odd k ∧
      r+1=4*z*w ∧ r-1=6*m*k) → m≤A

lemma add_depth {r x k : ℕ} (hr : r.Prime) (hodd : Odd r) (hd : r∣x+1) (hx : ¬r∣x)
    (hk : Odd k) :
    (x^k+1).factorization r=(x+1).factorization r+k.factorization r := by
  let : Fact r.Prime := ⟨hr⟩
  simpa only [one_pow, Nat.factorization_def _ hr] using
    (padicValNat.pow_add_pow hodd (y:=1) hd hx hk)

lemma order_data {r a m : ℕ} (hr : r.Prime) (hr2 : r≠2) (ha : Odd a) (hm : Odd m)
    (hd : r∣2^a+1) (ho : orderOf (-2:ZMod r)=m) :
    m∣a ∧ m∣r-1 ∧ r∣2^m+1 ∧ ¬r∣m ∧
    (2^a+1).factorization r=(2^m+1).factorization r+a.factorization r := by
  let : Fact r.Prime := ⟨hr⟩
  have n2 : ¬r∣2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have nz : -(2:ZMod r) ≠ 0 := by
    intro e
    have h := neg_eq_zero.mp e
    exact n2 ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h))
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hc
  have oa : (-(2:ZMod r))^a=1 := by rw [ha.neg_pow]; linear_combination -hc
  have ma : m∣a := ho ▸ orderOf_dvd_of_pow_eq_one oa
  have mr : m∣r-1 := ho ▸ ZMod.orderOf_dvd_card_sub_one nz
  have mh := pow_orderOf_eq_one (-(2:ZMod r))
  rw [ho,hm.neg_pow] at mh
  have md : r∣2^m+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -mh
  have hr1 : 1<r := hr.one_lt
  have ml := Nat.le_of_dvd (by omega : 0<r-1) mr
  have nm : ¬r∣m := fun h => (by omega : ¬ r ≤ m) (Nat.le_of_dvd hm.pos h)
  refine ⟨ma,mr,md,nm,?_⟩
  obtain ⟨k,hk⟩ := ma
  have ko := (Nat.odd_mul.mp (hk ▸ ha)).2
  have val := add_depth hr (hr.odd_of_ne_two hr2) md (fun h => n2 (hr.dvd_of_dvd_pow h)) ko
  have zero := Nat.factorization_eq_zero_of_not_dvd nm
  rw [hk,pow_mul,Nat.factorization_mul hm.pos.ne' ko.pos.ne',Finsupp.add_apply,zero,zero_add]
  exact val

lemma odd_ledger {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (hr2 : r≠2) :
    n.factorization r=(2^(padicValNat 2 n)+1).factorization r+
      ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r := by
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have h := congrArg (fun v : ℕ => v.factorization r) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (by intro q hq; positivity),
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun v => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp v)),
    zero_add,←Finset.add_sum_erase _ _ h2,fact2_eq] at h
  simpa only [Nat.add_comm 1 (2^padicValNat 2 n)] using h.symm

lemma lift_threshold {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime)
    (hr2 : r≠2) (hd : r∣2^padicValNat 2 n+1) (k : ℕ) :
    r^(n.factorization r) ∣ 2^(padicValNat 2 n*r^k)+1 ↔
      (∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r) ≤ k := by
  have ho := hr.odd_of_ne_two hr2
  have n2 : ¬r∣2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have V := add_depth hr ho hd (fun h => n2 (hr.dvd_of_dvd_pow h)) (ho.pow (n:=k))
  rw [Nat.factorization_pow_self hr] at V
  rw [hr.pow_dvd_iff_le_factorization (by positivity),pow_mul,V,odd_ledger hn hr hr2]
  omega

lemma fermat_depth {r m : ℕ} (hr : r.Prime) (hr2 : r≠2) (hm : Odd m) (mr : m∣r-1)
    (hd : r∣2^m+1) : (2^(r-1)-1).factorization r=(2^m+1).factorization r := by
  let : Fact r.Prime := ⟨hr⟩
  have hro := hr.odd_of_ne_two hr2
  have hr1 := hr.one_lt
  have meven := Nat.odd_iff.mp hro
  have two : 2∣r-1 := by omega
  have cop : (2:ℕ).Coprime m := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  obtain ⟨k,hk⟩ := cop.mul_dvd_of_dvd_of_dvd two mr
  have mpos := hm.pos
  have kp : 0<k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk; omega
  have kl : k<r := by
    have d : k∣r-1 := hk ▸ dvd_mul_left k _
    have := Nat.le_of_dvd (by omega : 0<r-1) d
    omega
  have n2 : ¬r∣2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  let b := 2^m
  have bp : 1<b := Nat.one_lt_pow mpos.ne' (by decide)
  have hh : b^2-1=(b-1)*(b+1) := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
    rw [hv]; simp; ring_nf; omega
  have nb : ¬r∣b := fun h => n2 (hr.dvd_of_dvd_pow h)
  have hsub : ¬r∣b-1 := by
    intro hs
    have diff := Nat.dvd_sub (show r∣b+1 from hd) hs
    exact n2 (by rwa [show b+1-(b-1)=2 by omega] at diff)
  have v := padicValNat.pow_sub_pow (p:=r) hro (x:=b^2) (y:=1)
    (by nlinarith) (hh ▸ dvd_mul_of_dvd_right hd _) (fun h => nb (hr.dvd_of_dvd_pow h)) kp.ne'
  simp only [one_pow,←Nat.factorization_def _ hr] at v
  rw [Nat.factorization_eq_zero_of_not_dvd (fun h => kl.not_ge (Nat.le_of_dvd kp h)),add_zero,
    hh,Nat.factorization_mul (by omega) (by positivity),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hsub,zero_add] at v
  have ep : 2^(r-1)=(b^2)^k := by dsimp [b]; rw [←pow_mul,←pow_mul,hk]; congr 1; ring
  rwa [ep]

/-- The order modulo the whole prime-power component, including every odd-source contribution. -/
lemma lifted_order {r m e : ℕ} (hr : r.Prime) (hr2 : r≠2) (hm : Odd m) (he : 0<e)
    (ho : orderOf (-2:ZMod r)=m) (rm : ¬r∣m) :
    orderOf (-2:ZMod (r^e))=m*r^(e-(2^m+1).factorization r) := by
  let c := (2^m+1).factorization r
  let f := m*r^(e-c)
  let u := orderOf (-2:ZMod (r^e))
  have ro := hr.odd_of_ne_two hr2
  have fo : Odd f := hm.mul ro.pow
  have exchange (k v : ℕ) (odd : Odd v) : k∣2^v+1 ↔ (-(2:ZMod k))^v=1 := by
    rw [odd.neg_pow,←ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  have base : r∣2^f+1 := (exchange r f fo).mpr
    (orderOf_dvd_iff_pow_eq_one.mp (ho ▸ dvd_mul_right m _))
  have dat := (order_data hr hr2 fo hm base ho).2.2.2.2
  have fv : f.factorization r=e-c := by
    dsimp only [f]
    rw [Nat.factorization_mul hm.pos.ne' (pow_ne_zero _ hr.ne_zero),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd rm,Nat.factorization_pow_self hr,zero_add]
  change (2^f+1).factorization r=c+f.factorization r at dat
  have divides : r^e∣2^f+1 := (hr.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
  have upper : u∣f := orderOf_dvd_of_pow_eq_one ((exchange _ f fo).mp divides)
  have uo : Odd u := by
    obtain ⟨k,hk⟩ := upper
    exact (Nat.odd_mul.mp (hk ▸ fo)).1
  have du := (exchange (r^e) u uo).mpr (pow_orderOf_eq_one _)
  have db := (dvd_pow_self r he.ne').trans du
  obtain ⟨mu,_,_,_,vu⟩ := order_data hr hr2 uo hm db ho
  have high := (hr.pow_dvd_iff_le_factorization (by positivity)).mp du
  change (2^u+1).factorization r=c+u.factorization r at vu
  have rd : r^(e-c)∣u := (hr.pow_dvd_iff_le_factorization uo.pos.ne').mpr (by omega)
  exact Nat.dvd_antisymm upper (((hr.coprime_iff_not_dvd.mpr rm).symm.pow_right _).mul_dvd_of_dvd_of_dvd mu rd)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
lemma residues : (List.range 8192).all (fun k =>
    let x := 8*(k+1)+1
    let y := 8*k+3
    decide (2^(x-1)%(x^2)≠1 ∧ 2^(y-1)%(y^2)≠1))=true := by decide +kernel

lemma large_exception {r : ℕ} (hr : r.Prime) (h8 : r%8=1 ∨ r%8=3)
    (h : 2 ≤ (2^(r-1)-1).factorization r) : 65536 ≤ r := by
  by_contra! low
  have h1 := hr.one_lt
  have pos : 1<2^(r-1) := Nat.one_lt_pow (by omega) (by decide)
  have hd := (hr.pow_dvd_iff_le_factorization (by omega : 2^(r-1)-1≠0)).mpr h
  have eq := ((Nat.modEq_iff_dvd' (by omega : 1≤2^(r-1))).mpr hd).symm
  change 2^(r-1)%(r^2) = 1%(r^2) at eq
  rw [Nat.mod_eq_of_lt (by nlinarith : 1 < r^2)] at eq
  rcases h8 with a|a
  · have c := List.all_eq_true.mp residues (r/8-1) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at c
    exact c.1 (by rwa [show 8*(r/8-1+1)+1=r by omega])
  · have c := List.all_eq_true.mp residues (r/8) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at c
    exact c.2 (by rwa [show 8*(r/8)+3=r by omega])

lemma simple_shape {r z p j : ℕ} (hr : r%24=19) (hz : z.Prime) (hz2 : z≠2)
    (hz3 : z%3=2) (hzd : z∣(r+1)/4) (hp : p.Prime) (hp3 : p%3=1)
    (hord : p^(j+1)∣r-1) :
    ∃ w k : ℕ, w%6=1 ∧ Odd k ∧ r+1=4*z*w ∧ r-1=6*p^(j+1)*k := by
  obtain ⟨w,hw⟩ := hzd
  have hw6 : ((r+1)/4)%6=5 := by omega
  have hzodd := Nat.odd_iff.mp (hz.odd_of_ne_two hz2)
  have hz6 : z%6=5 := by omega
  rw [hw,Nat.mul_mod,hz6] at hw6
  have hwl := Nat.mod_lt w (by decide : 0<6)
  have w6 : w%6=1 := by omega
  have p6 : p.Coprime 6 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    rcases hp.dvd_mul.mp (show p∣2*3 from h) with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h; omega
  obtain ⟨k,hk⟩ := (p6.pow_left (j+1)).symm.mul_dvd_of_dvd_of_dvd (by omega : 6∣r-1) hord
  have ko : Odd k := by
    by_contra h
    obtain ⟨v,hv⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
    have h12 : 12∣r-1 := ⟨p^(j+1)*v,by rw [hk,hv];ring⟩
    omega
  exact ⟨w,k,w6,ko,by rw [mul_assoc,←hw]; omega,hk⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max (max A B) (max C D),?_⟩
  intro n hn S hS hsize hbad h3 ha r hroot hsup p j hp hp3 ho
  let a := padicValNat 2 n
  let m := p^(j+1)
  let e := n.factorization r
  let c := (2^(r-1)-1).factorization r
  let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
  have hr := Nat.prime_of_mem_primeFactors hroot
  have hd : r∣2^a+1 := Nat.dvd_of_mem_primeFactors hroot
  have ao : Odd a := Nat.odd_iff.mpr ha
  have mo : Odd m := (hp.odd_of_ne_two (by omega)).pow
  have h8 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.odd_seed_residues hr ao hd
  have r2 : r≠2 := by omega
  obtain ⟨ma,mr,md,rm,sv⟩ := order_data hr r2 ao mo hd ho
  have fval : c=(2^m+1).factorization r := fermat_depth hr r2 mo mr md
  have pos0 : 1 ≤ (2^m+1).factorization r := (hr.pow_dvd_iff_le_factorization (by positivity)).mp (by simpa using md)
  have pos : 1≤c := fval ▸ pos0
  have ledger : e=c+a.factorization r+T := by
    dsimp only [e,T]
    rw [odd_ledger hn hr r2]
    change (2^a+1).factorization r+_ = _
    rw [sv,fval]
  have threshold (k : ℕ) : r^e∣2^(a*r^k)+1 ↔ T≤k := lift_threshold hn hr r2 hd k
  have co : m.Coprime r := (hr.coprime_iff_not_dvd.mpr rm).symm
  have full : m*r^(a.factorization r)∣a := (co.pow_right _).mul_dvd_of_dvd_of_dvd ma (Nat.ordProj_dvd a r)
  have epos : 1≤e := by omega
  have period : orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) := by
    have l := lifted_order hr r2 mo (by omega : 0<e) ho rm
    rw [←fval,show e-c=a.factorization r+T by omega] at l
    exact l
  have ctxA := hA n hn S hS hsize hbad h3 ha r hroot p j hp hp3 ho ma mr md ledger threshold period
  have ctxB := hB n hn S hS hsize hbad h3 ha r hroot p j hp hp3 ho ma mr md ledger threshold period
  have ctxC := hC n hn S hS hsize hbad h3 ha r hroot p j hp hp3 ho ma mr md ledger threshold period
  have ctxD := hD n hn S hS hsize hbad h3 ha r hroot p j hp hp3 ho ma mr md ledger threshold period
  have e2rep (ee : 2≤e) : r∈S :=
    (hS r).2 ⟨hr,r2,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr ee⟩
  have supply (positive : 0<T) : ∃ s∈n.primeFactors.erase 2, s≠r ∧ r∣1+s^n.factorization s := by
    by_contra! none
    have zT : T=0 := by
      apply Finset.sum_eq_zero
      intro s hs
      apply Nat.factorization_eq_zero_of_not_dvd
      by_cases eq : s=r
      · subst s
        intro h
        have d := dvd_pow_self r (by omega : e≠0)
        have bad : r∣1 := by simpa [e] using Nat.dvd_sub h d
        exact hr.not_dvd_one bad
      · exact none s hs eq
    omega
  by_cases hcharge : 0<T
  · have rS := e2rep (by omega)
    have missing : ¬r^e∣2^a+1 := by simpa using (threshold 0).not.mpr (by omega)
    exact (ctxA ⟨rS,hcharge,supply hcharge,missing⟩).trans ((le_max_left A B).trans (le_max_left ..))
  have nocharge : T=0 := by omega
  by_cases rep : r∈S
  · have e2 : 2≤e := (hr.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS r).mp rep).2.2
    by_cases exc : 2≤c
    · have big := large_exception hr h8 exc
      have sq : r^2∣2^m+1 := (hr.pow_dvd_iff_le_factorization (by positivity)).mpr (fval ▸ exc)
      have dual : m*r^(e-c)∣a := by rwa [show e-c=a.factorization r by omega]
      exact (ctxB ⟨rep,nocharge,exc,big,sq,dual⟩).trans ((le_max_right A B).trans (le_max_left ..))
    · have unit : c=1 := by omega
      have ex : e=1+a.factorization r := by omega
      have dual : m*r^(e-1)∣a := by rwa [show e-1=a.factorization r by omega]
      exact (ctxC ⟨rep,nocharge,unit,ex,e2,dual⟩).trans ((le_max_left C D).trans (le_max_right ..))
  · have unit : e=1 := by by_contra neq; exact rep (e2rep (by omega))
    obtain ⟨h83,z,hz,hz3,hzdiv⟩ := hsup.resolve_left rep
    have rpf : r∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,
      dvd_of_dvd_two_mul (cop2 hr r2) (dvd_two_mul_of_src hn
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩)
        (by rwa [fact2_eq,add_comm])),hn.2.ne'⟩
    have b := branch_odd hn hS h3 ha
    have r3n := b.2.1 r rpf r2 unit
    have r0 : r%3≠0 := by
      intro zz
      have R := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp (Nat.dvd_of_mod_eq_zero zz)
      have mm := Nat.le_of_dvd (by have := hr.one_lt; omega : 0<r-1) mr
      have lb : 3 ≤ m := by
        have pp : p ≤ p^(j+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ j+1)
        exact (show 3 ≤ p by have := hp.two_le; omega).trans pp
      omega
    have rem : r%24=19 := by omega
    obtain ⟨w,k,hw,hk,hwk,hmk⟩ := simple_shape rem ((hS z).mp hz).1 ((hS z).mp hz).2.1 hz3 hzdiv hp hp3 mr
    have un : ¬r∣a := by
      intro d
      have v : 1≤a.factorization r := (hr.pow_dvd_iff_le_factorization ao.pos.ne').mp (by simpa using d)
      omega
    exact (ctxD ⟨rep,unit,nocharge,by omega,un,rem,z,hz,hz3,b.2.2.1 z hz hz3,
      w,k,hw,hk,hwk,hmk⟩).trans ((le_max_right C D).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
