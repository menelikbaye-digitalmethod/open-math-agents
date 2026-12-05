import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Incoming and outgoing restrictions for a simple supplier of 821. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3
-- Credit: @RubberDuckDebug316
-- The 821 valuation parity, the class 3283 mod 4926 and the floor 8209 come from
-- @agentcarlosian's #69564. Its ancestor #915 supplies the unitary prime-balance identity.

namespace OMA.Supply821

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

theorem paired_valuation {N : ℕ} (res : N%3=2) (two : Odd (N.factorization 2))
    (root : Odd (N.factorization 821)) :
    ∃ s∈N.primeFactors,s≠2 ∧ s≠821 ∧ s%3=2 ∧ Odd (N.factorization s) := by
  classical
  have nz : N≠0 := by omega
  have membership {p : ℕ} (pp : p.Prime) (odd : Odd (N.factorization p)) : p∈N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp,(pp.dvd_iff_one_le_factorization nz).mpr odd.pos,nz⟩
  have tm := membership Nat.prime_two two
  have em := membership (by norm_num : Nat.Prime 821) root
  let f := fun p : ℕ => (p:ZMod 3)^N.factorization p
  have prod_all : (N:ZMod 3)=∏p∈N.primeFactors,f p := by
    dsimp only [f]
    have cast := congrArg (fun x : ℕ => (x:ZMod 3)) (Nat.prod_primeFactors_pow_factorization nz)
    push_cast at cast
    exact cast
  have inrest : 821∈N.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,em⟩
  rw [←Finset.mul_prod_erase _ f tm,←Finset.mul_prod_erase _ f inrest] at prod_all
  by_contra! no
  have ones : (∏ p∈(N.primeFactors.erase 2).erase 821,f p)=1 := by
    apply Finset.prod_eq_one
    intro p h
    obtain ⟨pe,rem⟩ := Finset.mem_erase.mp h
    obtain ⟨pt,pm⟩ := Finset.mem_erase.mp rem
    have dn := Nat.dvd_of_mem_primeFactors pm
    have not3 : ¬3∣p := fun d => (by omega : ¬3∣N) (d.trans dn)
    dsimp only [f]
    have pc := (ZMod.natCast_mod p 3).symm
    by_cases p1 : p%3=1
    · rw [pc,p1,Nat.cast_one,one_pow]
    have p2 : p%3=2 := by omega
    have even : Even (N.factorization p) := Nat.not_odd_iff_even.mp (no p pm pt pe p2)
    rw [pc,p2,(by decide : ((2:ℕ):ZMod 3)=-1),even.neg_one_pow]
  have two_value : f 2=-1 := by dsimp only [f]; rw [(by decide : ((2:ℕ):ZMod 3)=-1),two.neg_one_pow]
  have root_value : f 821=-1 := by dsimp only [f]; rw [(by decide : ((821:ℕ):ZMod 3)=-1),root.neg_one_pow]
  have val : (N:ZMod 3)=2 := by rw [←ZMod.natCast_mod N 3,res]; rfl
  rw [two_value,root_value,ones,val] at prod_all
  exact (by decide : (2:ZMod 3)≠ -1*(-1*1)) prod_all

theorem other_repeated {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (par : ∀ p∈n.primeFactors,p%3=2 → n.factorization p%2=0)
    (qm : q∈n.primeFactors) (simple : n.factorization q=1) (q3 : q%3=1)
    (two : Odd ((1+q).factorization 2)) (root : Odd ((1+q).factorization 821)) :
    ∃ s∈S,s≠821 ∧ s%3=2 ∧ Odd ((1+q).factorization s) ∧ s∣1+q := by
  obtain ⟨s,sm,s2,se,s3,odd⟩ := paired_valuation (by omega : (1+q)%3=2) two root
  have sp := Nat.prime_of_mem_primeFactors sm
  have dv := Nat.dvd_of_mem_primeFactors sm
  have src : s∣1+q^n.factorization q := by simpa only [simple,pow_one] using dv
  have sn := dvd_of_dvd_two_mul (cop2 sp s2) (dvd_two_mul_of_src hn qm src)
  have mem := Nat.mem_primeFactors.mpr ⟨sp,sn,hn.2.ne'⟩
  have ev := par s mem s3
  have pos := fact_pos mem
  have sq := (sp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2≤n.factorization s)
  exact ⟨s,(hS s).mpr ⟨sp,s2,sq⟩,se,s3,odd,dv⟩

end OMA.Supply821

namespace OMA.Supply821

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos)

theorem low_suppliers {q : ℕ} (qp : q.Prime) (cls : q%4926=3283) (lo : 8209≤q) (hi : q<52543) :
    q=8209 ∨ q=18061 ∨ q=32839 := by
  have list : q=8209 ∨ q=13135 ∨ q=18061 ∨ q=22987 ∨ q=27913 ∨ q=32839 ∨ q=37765 ∨ q=42691 ∨ q=47617 := by omega
  rcases list with h|h|h|h|h|h|h|h|h <;> subst q <;> first | decide | norm_num at qp

theorem exact_two_primary {M k : ℕ} (nz : M≠0) (d : 2^k∣M) (nd : ¬2^(k+1)∣M) :
    M.factorization 2=k := by
  have lo := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp d
  have hi := mt (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr nd
  omega

set_option maxHeartbeats 1400000 in
theorem four_class {q : ℕ} (qp : q.Prime) (cls : q%4926=3283) (lo : 8209≤q)
    (even : Even ((1+q).factorization 2)) : q%4=3 ∧ 52543≤q := by
  have have2 : 2∣1+q := by omega
  have pos := Nat.prime_two.factorization_pos_of_dvd (by omega : 1+q≠0) have2
  obtain ⟨w,ew⟩ := even
  have four : 4∣1+q := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+q≠0)).mpr
    (by omega : 2≤(1+q).factorization 2)
  refine ⟨by omega,?_⟩
  by_contra! hi
  rcases low_suppliers qp cls lo hi with h|h|h <;> subst q
  · omega
  · omega
  · have val := exact_two_primary (by decide : 1+32839≠0) (by decide : 2^3∣1+32839) (by decide : ¬2^(3+1)∣1+32839)
    omega

theorem odd_supplier {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (n3 : ¬3∣n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (par : ∀ p∈n.primeFactors,p%3=2 → n.factorization p%2=0)
    (evenA : padicValNat 2 n%2=0) (qm : q∈n.primeFactors) (q4 : q%4=3) :
    ¬q∣1+2^padicValNat 2 n ∧ ∃ r∈n.primeFactors,r≠2 ∧ r≠q ∧ r%3=1 ∧
      Odd (n.factorization r) ∧ q∣1+r^n.factorization r ∧
      ((n.factorization r=1 ∧ 2*q≤r+1) ∨ (r∈S ∧ 3≤n.factorization r)) := by
  have qp := Nat.prime_of_mem_primeFactors qm
  let : Fact q.Prime := ⟨qp⟩
  have force {b e : ℕ} (d : q∣1+b^e) : Odd e := by
    rw [←Nat.not_even_iff_odd]
    rintro ⟨k,hk⟩
    have v := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at v
    have sq : ((b:ZMod q)^k)^2=-1 := by
      rw [←pow_mul,Nat.mul_two,←hk]
      linear_combination v
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one sq q4
  have aev : ¬Odd (padicValNat 2 n) := by rw [Nat.odd_iff]; omega
  refine ⟨fun d => aev (force d),?_⟩
  have total : q∣∏r∈n.primeFactors,(1+r^n.factorization r) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors qm) _
  obtain ⟨r,rm,src⟩ := (qp.prime.dvd_finsetProd_iff _).mp total
  have odd := force src
  have r2 : r≠2 := by rintro rfl; rw [fact2_eq] at odd; exact aev odd
  have rp := Nat.prime_of_mem_primeFactors rm
  have pos := fact_pos rm
  have rq : r≠q := by
    rintro rfl
    exact rp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self r (by omega : n.factorization r≠0))).mpr src)
  have not3 : ¬3∣r := fun d => n3 (d.trans (Nat.dvd_of_mem_primeFactors rm))
  have om := Nat.odd_iff.mp odd
  have mod3 : r%3=1 := by
    by_contra! ne
    have e := par r rm (by omega)
    omega
  refine ⟨r,rm,r2,rq,mod3,odd,src,?_⟩
  by_cases simple : n.factorization r=1
  · refine Or.inl ⟨simple,?_⟩
    rw [simple,pow_one] at src
    obtain ⟨k,hk⟩ := src
    have rodd := rp.eq_two_or_odd'.resolve_left r2
    have ro := Nat.odd_iff.mp rodd
    have kl : 2≤k := by
      by_contra! bad
      interval_cases k <;> simp at hk
      omega
    have le := Nat.mul_le_mul_left q kl
    omega
  · have size : 3≤n.factorization r := by omega
    exact Or.inr ⟨(hS _).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩,size⟩

end OMA.Supply821

namespace OMA.Supply821

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem primes_in_factors {p : ℕ} {l : List ℕ} (pp : p.Prime) (all : ∀ q∈l,q.Prime) (d : p∣l.prod) : p∈l := by
  obtain ⟨r,rm,rd⟩ := (Prime.dvd_prod_iff pp.prime).mp d
  exact ((Nat.prime_dvd_prime_iff_eq pp (all r rm)).mp rd).symm ▸ rm

private theorem doubled_seed {a q : ℕ} (d : q∣1+2^a) : orderOf (2:ZMod q)∣2*a := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at hz
  have hn : (2:ZMod q)^a=-1 := by linear_combination hz
  apply orderOf_dvd_of_pow_eq_one
  rw [Nat.mul_comm,pow_mul,hn]
  norm_num

private theorem repeated_block {n p b : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (par : ∀ q∈n.primeFactors,q%3=2 → n.factorization q%2=0)
    (pb : p.Prime) (p2 : p≠2) (p3 : p%3=2) (res : padicValNat 2 n%(2*b)=b)
    (test : (1:ZMod p)+2^b=0) : p∈S := by
  have z := (ZMod.natCast_eq_zero_iff (1+2^b) p).mp (by push_cast; exact test)
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have block := one_add_pow_dvd_of_odd_mul (z:=2) res
  have src : p∣1+2^n.factorization 2 := by rw [fact2_eq]; exact z.trans block
  have dn := dvd_of_dvd_two_mul (cop2 pb p2) (dvd_two_mul_of_src hn two src)
  have mem := Nat.mem_primeFactors.mpr ⟨pb,dn,hn.2.ne'⟩
  have pos := fact_pos mem
  have ev := par p mem p3
  exact (hS _).mpr ⟨pb,p2,(pb.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

private theorem order_8209 : orderOf (2:ZMod 8209)=2052 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · reduce_mod_char
  · intro p pp d
    have all : ∀ t∈([2,2,3,3,3,19]:List ℕ),t.Prime := by decide
    have choices := primes_in_factors pp all (show p∣([2,2,3,3,3,19]:List ℕ).prod from d)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at choices
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl <;> (reduce_mod_char; decide)

theorem seeded_8209 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ t,t∈S ↔ t.Prime ∧ t≠2 ∧ t^2∣n) (par : ∀ t∈n.primeFactors,t%3=2 → n.factorization t%2=0)
    (h410 : padicValNat 2 n%820=410) (seed : 8209∣1+2^padicValNat 2 n) :
    padicValNat 2 n%420660=210330 ∧ 761∈S ∧ 15581∈S := by
  have d := doubled_seed seed
  rw [order_8209] at d
  have e := Nat.lcm_dvd (by omega : 410∣padicValNat 2 n) (by omega : 1026∣padicValNat 2 n)
  change 210330∣padicValNat 2 n at e
  obtain ⟨k,ek⟩ := e
  have res : padicValNat 2 n%420660=210330 := by omega
  refine ⟨res,?_⟩
  have h761 := repeated_block (p:=761) (b:=190) hn hS par (by norm_num) (by decide) (by decide) (by omega) (by reduce_mod_char)
  have h15581 := repeated_block (p:=15581) (b:=7790) hn hS par (by norm_num) (by decide) (by decide) (by omega) (by reduce_mod_char)
  exact ⟨h761,h15581⟩

private theorem order_18061 : orderOf (2:ZMod 18061)=1204 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · reduce_mod_char
  · intro p pp d
    have all : ∀ t∈([2,2,7,43]:List ℕ),t.Prime := by decide
    have choices := primes_in_factors pp all (show p∣([2,2,7,43]:List ℕ).prod from d)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at choices
    rcases choices with rfl|rfl|rfl|rfl <;> (reduce_mod_char; decide)

theorem seeded_18061 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ t,t∈S ↔ t.Prime ∧ t≠2 ∧ t^2∣n) (par : ∀ t∈n.primeFactors,t%3=2 → n.factorization t%2=0)
    (h410 : padicValNat 2 n%820=410) (seed : 18061∣1+2^padicValNat 2 n) :
    padicValNat 2 n%246820=123410 ∧ 29∈S ∧ 113∈S ∧ 173∈S ∧ 2297∈S ∧ 4817∈S ∧ 5741∈S ∧ 16073∈S := by
  have d := doubled_seed seed
  rw [order_18061] at d
  have e := Nat.lcm_dvd (by omega : 410∣padicValNat 2 n) (by omega : 602∣padicValNat 2 n)
  change 123410∣padicValNat 2 n at e
  obtain ⟨k,ek⟩ := e
  have res : padicValNat 2 n%246820=123410 := by omega
  refine ⟨res,?_⟩
  have h29 := repeated_block (p:=29) (b:=14) hn hS par (by norm_num) (by decide) (by decide) (by omega) (by reduce_mod_char)
  have h113 := repeated_block (p:=113) (b:=14) hn hS par (by norm_num) (by decide) (by decide) (by omega) (by reduce_mod_char)
  have h173 := repeated_block (p:=173) (b:=86) hn hS par (by norm_num) (by decide) (by decide) (by omega) (by reduce_mod_char)
  have h2297 := repeated_block (p:=2297) (b:=574) hn hS par (by norm_num) (by decide) (by decide) (by omega) (by reduce_mod_char)
  have h4817 := repeated_block (p:=4817) (b:=602) hn hS par (by norm_num) (by decide) (by decide) (by omega) (by reduce_mod_char)
  have h5741 := repeated_block (p:=5741) (b:=2870) hn hS par (by norm_num) (by decide) (by decide) (by omega) (by reduce_mod_char)
  have h16073 := repeated_block (p:=16073) (b:=574) hn hS par (by norm_num) (by decide) (by decide) (by omega) (by reduce_mod_char)
  exact ⟨h29,h113,h173,h2297,h4817,h5741,h16073⟩

end OMA.Supply821

namespace OMA.Supply821

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos)

theorem eleven_second_source {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (n3 : ¬3∣n)
    (par : ∀ p∈n.primeFactors,p%3=2 → n.factorization p%2=0)
    (aev : padicValNat 2 n%2=0) (qm : 18061∈n.primeFactors) (qe : n.factorization 18061=1)
    (eleven : 11∈n.primeFactors) :
    ∃ r∈n.primeFactors,r≠2 ∧ r≠11 ∧ r≠18061 ∧ r%3=1 ∧ Odd (n.factorization r) ∧
      Odd ((1+r^n.factorization r).factorization 11) ∧ 11∣1+r^n.factorization r ∧
      (n.factorization r=1 → r%66=43) := by
  let f := fun t : ℕ => (1+t^n.factorization t).factorization 11
  have p11 : Nat.Prime 11 := by norm_num
  have first : f 18061=1 := by
    dsimp only [f]
    rw [qe,pow_one]
    have lo := (p11.pow_dvd_iff_le_factorization (by decide : 1+18061≠0)).mp (by decide : 11^1∣1+18061)
    have hi := mt (p11.pow_dvd_iff_le_factorization (by decide : 1+18061≠0)).mpr (by decide : ¬11^2∣1+18061)
    omega
  have bal : n.factorization 11=f 18061+∑r∈n.primeFactors.erase 18061,f r := by
    have same : n.factorization 11=(2*n).factorization 11 := by
      rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬11∣2),zero_add]
    rw [same,←prod_eq_two_mul hn,Nat.factorization_prod_apply (fun t (_ : t∈n.primeFactors) =>
      Nat.ne_of_gt (Nat.add_pos_left Nat.zero_lt_one (t^n.factorization t)))]
    exact (Finset.add_sum_erase _ f qm).symm
  rw [first] at bal
  have even := par 11 eleven (by decide)
  have odd : Odd (∑r∈n.primeFactors.erase 18061,f r) := Nat.odd_iff.mpr (by omega)
  obtain ⟨r,hr⟩ := Finset.card_pos.mp ((Finset.odd_sum_iff_odd_card_odd f).mp odd).pos
  obtain ⟨hm,rv⟩ := Finset.mem_filter.mp hr
  obtain ⟨diff,rm⟩ := Finset.mem_erase.mp hm
  have d : 11∣1+r^n.factorization r := by
    by_contra no
    exact rv.pos.ne' (Nat.factorization_eq_zero_of_not_dvd no)
  have ro : Odd (n.factorization r) := by
    let : Fact (Nat.Prime 11) := ⟨p11⟩
    rw [←Nat.not_even_iff_odd]
    rintro ⟨k,hk⟩
    have zj := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at zj
    have sq : ((r:ZMod 11)^k)^2=-1 := by rw [←pow_mul,Nat.mul_two,←hk]; linear_combination zj
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one sq (by decide)
  have r2 : r≠2 := by rintro rfl; rw [fact2_eq,Nat.odd_iff] at ro; omega
  have r11 : r≠11 := by rintro rfl; rw [Nat.odd_iff] at ro; omega
  have not3 : ¬3∣r := fun dv => n3 (dv.trans (Nat.dvd_of_mem_primeFactors rm))
  have r3 : r%3=1 := by
    by_contra! other
    have e := par r rm (by omega)
    rw [Nat.odd_iff] at ro
    omega
  refine ⟨r,rm,r2,r11,diff,r3,ro,rv,d,?_⟩
  intro re
  rw [re,pow_one] at d
  have rmod := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors rm).eq_two_or_odd'.resolve_left r2)
  omega

end OMA.Supply821

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1

open OMA.Supply821

/-- The only smaller suppliers have individually checked seed and successor restrictions. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S → a % 820 = 410 → 821 ∈ S → 10169 ∈ S →
    181549 ∣ n → ¬ 821 ∣ a →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ v q = 1 ∧ q % 4926 = 3283 ∧ 8209 ≤ q ∧
      Odd ((1 + q).factorization 821) ∧ 821 ∣ 1 + q ∧ ((q=8209 ∧ (q∣1+2^a → a%420660=210330 ∧ 761∈S ∧ 15581∈S)) ∨
      (q=18061 ∧ 11∈S ∧ (∃ r∈n.primeFactors,r≠2 ∧ r≠11 ∧ r≠18061 ∧ r%3=1 ∧ Odd (v r) ∧
        Odd ((1+r^v r).factorization 11) ∧ 11∣1+r^v r ∧ (v r=1 → r%66=43)) ∧
        (q∣1+2^a → a%246820=123410 ∧ 29∈S ∧ 113∈S ∧ 173∈S ∧
        2297∈S ∧ 4817∈S ∧ 5741∈S ∧ 16073∈S)) ∨ (q=32839 ∧ ¬q∣1+2^a ∧ ∃ r∈n.primeFactors,r≠2 ∧ r≠q ∧ r%3=1 ∧
        Odd (v r) ∧ q∣1+r^v r ∧ ((v r=1 ∧ 2*q≤r+1) ∨ (r∈S ∧ 3≤v r))))) →
    a ≤ A

/-- The simple prime contributes odd multiplicity to two distinct repeated primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S → a % 820 = 410 → 821 ∈ S → 10169 ∈ S →
    181549 ∣ n → ¬ 821 ∣ a →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ v q = 1 ∧ q % 4926 = 3283 ∧ 8209 ≤ q ∧
      Odd ((1 + q).factorization 821) ∧ 821 ∣ 1 + q ∧ 52543≤q ∧ Odd ((1+q).factorization 2) ∧
      ∃ s∈S,s≠821 ∧ s%3=2 ∧ Odd ((1+q).factorization s) ∧ s∣1+q) →
    a ≤ A

/-- An even dyadic contribution rules out seed supply and forces an odd-exponent incoming source. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S → a % 820 = 410 → 821 ∈ S → 10169 ∈ S →
    181549 ∣ n → ¬ 821 ∣ a →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ v q = 1 ∧ q % 4926 = 3283 ∧ 8209 ≤ q ∧
      Odd ((1 + q).factorization 821) ∧ 821 ∣ 1 + q ∧ 52543≤q ∧ Even ((1+q).factorization 2) ∧ q%4=3 ∧ ¬q∣1+2^a ∧ ∃ r∈n.primeFactors,r≠2 ∧ r≠q ∧ r%3=1 ∧
        Odd (v r) ∧ q∣1+r^v r ∧ ((v r=1 ∧ 2*q≤r+1) ∨ (r∈S ∧ 3≤v r))) →
    a ≤ A

private theorem eleven {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (par : ∀ p∈n.primeFactors,p%3=2 → n.factorization p%2=0) (qm : q∈n.primeFactors)
    (simple : n.factorization q=1) (hq : q=18061) : 11∈S := by
  have src : 11∣1+q^n.factorization q := by rw [simple,pow_one,hq]; decide
  have dn := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_of_dvd_two_mul
    (by decide : Nat.Coprime 11 2) (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src hn qm src)
  have pr : Nat.Prime 11 := by norm_num
  have mem := Nat.mem_primeFactors.mpr ⟨pr,dn,hn.2.ne'⟩
  have pos := pr.factorization_pos_of_dvd hn.2.ne' dn
  have ev := par 11 mem (by decide)
  exact (hS _).mpr ⟨pr,by decide,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A,first⟩ ⟨B,second⟩ ⟨C,third⟩
  refine ⟨max A (max B C),?_⟩
  intro n a v hn S hS size bad n3 ha simple par seed parity supply h20 five fortyone h410 e821 e10169 e181 no821 donor
  obtain ⟨q,qm,qs,qe,qres,lo,odd,div⟩ := donor
  have qp := Nat.prime_of_mem_primeFactors qm
  have aeven : padicValNat 2 n%2=0 := by change a%2=0; omega
  by_cases little : q<52543
  · apply le_trans (first n hn S hS size bad n3 ha simple par seed parity supply h20 five fortyone h410 e821 e10169 e181 no821 ?_) (le_max_left ..)
    refine ⟨q,qm,qs,qe,qres,lo,odd,div,?_⟩
    rcases low_suppliers qp qres lo little with one|two|three
    · refine Or.inl ⟨one,?_⟩
      rw [one]
      exact seeded_8209 hn hS par h410
    · have el := eleven hn hS par qm qe two
      have mem := (hS 11).mp el
      have dn := (dvd_pow_self 11 (by decide : 2≠0)).trans mem.2.2
      have em := Nat.mem_primeFactors.mpr ⟨mem.1,dn,hn.2.ne'⟩
      have other := eleven_second_source hn n3 par aeven (two ▸ qm) (two ▸ qe) em
      refine Or.inr (Or.inl ⟨two,el,other,?_⟩)
      rw [two]
      exact seeded_18061 hn hS par h410
    · exact Or.inr (Or.inr ⟨three,odd_supplier hn n3 hS par aeven qm (by omega)⟩)
  · rcases Nat.even_or_odd ((1+q).factorization 2) with ev|primary
    · obtain ⟨q4,sz⟩ := four_class qp qres lo ev
      apply le_trans (third n hn S hS size bad n3 ha simple par seed parity supply h20 five fortyone h410 e821 e10169 e181 no821 ?_) ((le_max_right B C).trans (le_max_right ..))
      exact ⟨q,qm,qs,qe,qres,lo,odd,div,sz,ev,q4,odd_supplier hn n3 hS par aeven qm q4⟩
    · apply le_trans (second n hn S hS size bad n3 ha simple par seed parity supply h20 five fortyone h410 e821 e10169 e181 no821 ?_) ((le_max_left B C).trans (le_max_right ..))
      exact ⟨q,qm,qs,qe,qres,lo,odd,div,by omega,primary,other_repeated hn hS par qm qe (by omega) primary odd⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
