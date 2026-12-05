import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1
import Mathlib

/-!
# Descendants of the repeated 17 component

Let e = 2^k u with u odd. Every odd prime q of 17^(2^k)+1 has order
2^(k+1) for the base 17. If q = 2^s (17^h-1)+1, lifting the exponent
eliminates k and bounds q by a difference depending only on s. For k at
least five, the first eight depths never have this form. At depth twelve
65537 is an arithmetic example. The latter assertion concerns seed
divisors alone.

The half of this seed is 9 modulo 17. Its prime factors include a q
whose fourth power is nontrivial modulo 17. The unitary balance forces
either a chain with two ordinary descendants of q or two different
ordinary prime divisors of (q+1)/2. Each seed prime contributes a distinct child outside the two original
components. Each seed prime q with 17 not dividing q+1 contributes a
further distinct child or grandchild.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H1_R2

theorem seed_order {q k : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hd : q ∣ 17^(2^k)+1) :
    orderOf (17 : ZMod q) = 2^(k+1) ∧ 2^(k+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  have neg : (17 : ZMod q)^(2^k) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    linear_combination hz
  have unit : (17 : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow (by positivity)] at neg
    exact (by simp : (0 : ZMod q) ≠ -1) neg
  have full : (17 : ZMod q)^(2^(k+1)) = 1 := by rw [pow_succ,pow_mul,neg,neg_one_sq]
  have ord := orderOf_eq_prime_pow (p:=2) (by rw [neg]; exact ZMod.neg_one_ne_one) full
  exact ⟨ord,ord ▸ ZMod.orderOf_dvd_card_sub_one unit⟩

theorem seventeen_lte {h : ℕ} (hp : 0 < h) : padicValNat 2 (17^h-1) = 4+padicValNat 2 h := by
  have odd := (by decide : Odd (17:ℕ)).pow (n := h)
  have large : 1 < 17^h := Nat.one_lt_pow hp.ne' (by decide)
  have hm : 17^h+1 ≡ 1^h+1 [MOD 4] := ((by decide : 17 ≡ 1 [MOD 4]).pow h).add_right 1
  have nd : ¬ 4 ∣ 17^h+1 := fun hv => (by decide : ¬4 ∣ 2) (by simpa using hm.dvd_iff dvd_rfl |>.mp hv)
  have v1 : padicValNat 2 (17^h+1)=1 := by
    have v (i : ℕ) := (padicValNat_dvd_iff_le (show 17^h+1 ≠ 0 by positivity) (p := 2) (n := i))
    have l : 1 ≤ padicValNat 2 (17^h+1) := (v 1).mp (by simpa using (odd.add_odd odd_one).two_dvd)
    have u : ¬ 2 ≤ padicValNat 2 (17^h+1) := fun hh => nd ((v 2).mpr hh)
    omega
  have e := padicValNat.pow_two_sub_one (x:=17) (by decide) (by decide)
    (show 2*h ≠ 0 by positivity) (even_two_mul h)
  have n1 : 17^(2*h)-1 = (17^h-1)*(17^h+1) := by
    rw [mul_comm 2 h,pow_mul]
    simpa [mul_comm] using Nat.pow_two_sub_pow_two (17^h) 1
  rw [n1,padicValNat.mul (by omega) (by positivity),v1,
    padicValNat.mul (by decide : 2 ≠ 0) hp.ne'] at e
  have e18 : padicValNat 2 18 = 1 := by
    rw [show 18=2*9 by decide,padicValNat.mul (by decide) (by decide),padicValNat_self,padicValNat.eq_zero_of_not_dvd (by decide : ¬2∣9)]
  have e16 : padicValNat 2 16 = 4 := padicValNat.prime_pow (p:=2) 4
  have e2 : padicValNat 2 2 = 1 := padicValNat_self
  change padicValNat 2 (17^h-1)+1+1 = padicValNat 2 18 + padicValNat 2 16 + (padicValNat 2 2 + padicValNat 2 h) at e
  omega

theorem terminal_obstruction {q k s h : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hd : q ∣ 17^(2^k)+1)
    (hp : 0 < h) (he : q = 2^s*(17^h-1)+1) :
    q ∣ (2^s)^(2^(s+4))-(2^s-1)^(2^(s+4)) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨ho,hstride⟩ := seed_order hq h2 hd
  have hv := (padicValNat_dvd_iff_le (p:=2) (by have := hq.one_lt; omega : q-1≠0)).mp hstride
  have large : 1 < 17^h := Nat.one_lt_pow hp.ne' (by decide)
  have eqminus : q-1=2^s*(17^h-1) := by omega
  rw [eqminus,padicValNat.mul (by positivity) (by omega),padicValNat.prime_pow,seventeen_lte hp] at hv
  have dd : 2^(k+1) ∣ h * 2^(s+4) := by
    have first := pow_dvd_pow 2 (show k+1 ≤ padicValNat 2 h + (s+4) by omega)
    rw [pow_add 2 (padicValNat 2 h) (s+4)] at first
    exact first.trans (mul_dvd_mul_right pow_padicValNat_dvd _)
  have unit : ((17 : ZMod q)^h)^(2^(s+4)) = 1 := by
    rw [← pow_mul,← orderOf_dvd_iff_pow_eq_one,ho]
    exact dd
  have pos : 1 ≤ (2:ℕ)^s := Nat.one_le_pow _ _ (by decide)
  have heq : (2:ZMod q)^s * 17^h = (2:ZMod q)^s-1 := by
    have hz := (congrArg (fun v : ℕ => (v : ZMod q)) he.symm).trans (ZMod.natCast_self q)
    push_cast [Nat.cast_sub large.le] at hz
    linear_combination hz
  have hpows := congrArg (fun v : ZMod q => v^(2^(s+4))) heq
  rw [mul_pow,unit,mul_one] at hpows
  have bound : (2^s-1)^(2^(s+4)) ≤ (2^s)^(2^(s+4)) := Nat.pow_le_pow_left (by omega) _
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast [Nat.cast_sub bound,Nat.cast_sub pos]
  exact sub_eq_zero.mpr hpows

set_option maxRecDepth 36000 in
set_option maxHeartbeats 8000000 in
theorem short_table : ∀ s : Fin 9, 0 < s.val →
    ∀ h : Fin (s.val*2^(s.val+4)/4+1), 0 < h.val →
      (2^s.val*(17^h.val-1)+1) ∣ (2^s.val)^(2^(s.val+4))-(2^s.val-1)^(2^(s.val+4)) →
        s.val = 4 ∧ h.val = 1 := by decide +kernel

theorem short_depth_exclusion {q k s h : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (hd : q ∣ 17^(2^k)+1) (hk : 5 ≤ k) (hs : 1 ≤ s) (hs' : s ≤ 8) (hh : 0 < h) :
    q ≠ 2^s*(17^h-1)+1 := by
  intro he
  have dv := terminal_obstruction hq h2 hd hh he
  let A := (2:ℕ)^s
  let E := (2:ℕ)^(s+4)
  change q ∣ A^E-(A-1)^E at dv
  have hA : 1 < A := Nat.one_lt_pow (by omega) (by decide)
  have hE : E ≠ 0 := by dsimp [E]; positivity
  have pp : (A-1)^E < A^E := Nat.pow_lt_pow_left (by omega) hE
  have nn : 0 < (A-1)^E := pow_pos (by omega) _
  have ltq : q < A^E := lt_of_le_of_lt (Nat.le_of_dvd (by omega) dv) (by omega)
  have h17 : 1 ≤ (17:ℕ)^h := Nat.one_le_pow _ _ (by decide)
  have hl : 17^h ≤ q := by
    have hh' := Nat.mul_le_mul_right (17^h-1) hA.le
    change q = A*(17^h-1)+1 at he
    omega
  have powers : (2:ℕ)^(4*h) < 2^(s*E) := calc
    _ = 16^h := by rw [pow_mul]; rfl
    _ ≤ 17^h := Nat.pow_le_pow_left (by decide) h
    _ ≤ q := hl
    _ < _ := by simpa [A,pow_mul] using ltq
  have small : 4*h < s*E := by
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) h)) powers
  have hsF : s < 9 := by omega
  have hhF : h < s*2^(s+4)/4+1 := by dsimp [E] at small; omega
  obtain ⟨es,eh⟩ := short_table ⟨s,hsF⟩ hs ⟨h,hhF⟩ hh (he ▸ dv)
  change s=4 at es
  change h=1 at eh
  subst s h
  have eq : q=257 := he
  subst q
  have z := (seed_order (q:=257) hq h2 hd).1
  have d : orderOf (17 : ZMod 257) ∣ 32 := orderOf_dvd_of_pow_eq_one (by decide)
  rw [z] at d
  have big : (2:ℕ)^6 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have tiny := Nat.le_of_dvd (by decide : 0<32) d
  omega

/-- The longer depth 12 really occurs for a general seed divisor. -/
theorem depth_twelve_example : Nat.Prime 65537 ∧ 65537 ∣ 17^(2^13)+1 ∧
    65537=2^12*(17^1-1)+1 := by
  refine ⟨by norm_num,by decide +kernel,by decide⟩

theorem ordinary_at_depth {q k s t : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (hd : q ∣ 17^(2^k)+1) (hk : 5 ≤ k) (hs : 1 ≤ s) (hs' : s ≤ 8)
    (ht : Odd t) (he : q = 2^s*(t-1)+1) : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ t := by
  have big : 1 < t := by
    by_contra! hl
    have zero : t-1=0 := by omega
    simp [zero] at he
    exact hq.ne_one he
  by_contra! no
  have pure := Nat.eq_prime_pow_of_unique_prime_dvd (n:=t) (p:=17) (by omega) (by
    intro r rp rd
    by_contra ne
    exact no r rp (fun e => ht.not_two_dvd_nat (e ▸ rd)) ne rd)
  have jp : 0 < t.primeFactorsList.length := by
    by_contra! hn
    rw [show t.primeFactorsList.length=0 by omega,pow_zero] at pure
    omega
  apply short_depth_exclusion hq h2 hd hk hs hs' jp
  conv_rhs => rw [←pure]
  exact he

theorem root_witness {e k u : ℕ} (hu : Odd u) (he : e=2^k*u) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ q ∣ 17^(2^k)+1 ∧ q ∣ 17^e+1 ∧
      (q : ZMod 17)^4 ≠ 1 ∧ ¬17 ∣ q+1 := by
  have ox := (by decide : Odd (17:ℕ)).pow (n := 2^k)
  obtain ⟨B,hB⟩ := (ox.add_odd odd_one).two_dvd
  have pos : 0 < B := by
    have big : 0 < (17:ℕ)^(2^k) := by positivity
    omega
  have eq4 := ((by decide : 17 ≡ 1 [MOD 4]).pow (2^k)).add_right 1
  have oddB : Odd B := Nat.not_even_iff_odd.mp (by
    intro ev
    have hdiv : 4 ∣ 17^(2^k)+1 := by obtain ⟨v,hv⟩ := ev; exact ⟨v,by omega⟩
    exact (by decide : ¬4∣2) (by simpa using (eq4.dvd_iff dvd_rfl).mp hdiv))
  have hb17 : (B : ZMod 17)=9 := by
    have eq := congrArg (fun v : ℕ => (v : ZMod 17)) hB
    push_cast at eq
    rw [show (17:ZMod 17)=0 by decide,zero_pow (by positivity),zero_add] at eq
    have mult := congrArg (fun b : ZMod 17 => 9*b) eq
    change (9:ZMod 17)*1=9*(2*(B:ZMod 17)) at mult
    rw [mul_one,←mul_assoc,show (9:ZMod 17)*2=1 by decide,one_mul] at mult
    exact mult.symm
  have prod_one (l : List ℕ) (h : ∀ q ∈ l, (q : ZMod 17)^4 = 1) : ((l.prod : ℕ) : ZMod 17)^4 = 1 := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.prod_cons,Nat.cast_mul,mul_pow,h p (by simp),ih (fun q hq => h q (by simp [hq])),one_mul]
  have existsq : ∃ q ∈ B.primeFactorsList, (q : ZMod 17)^4 ≠ 1 := by
    by_contra! hh
    have eq := prod_one B.primeFactorsList hh
    rw [Nat.prod_primeFactorsList pos.ne',hb17] at eq
    exact (by decide : (9 : ZMod 17)^4 ≠ 1) eq
  obtain ⟨q,hq,hchar⟩ := existsq
  have qp := Nat.prime_of_mem_primeFactorsList hq
  have qB := Nat.dvd_of_mem_primeFactorsList hq
  have qseed : q ∣ 17^(2^k)+1 := hB ▸ (qB.trans (dvd_mul_left B 2))
  have step := hu.nat_add_dvd_pow_add_pow (17^(2^k)) 1
  have full : 17^(2^k)+1 ∣ 17^e+1 := by simpa only [he,pow_mul,one_pow] using step
  have q17 : q ≠ 17 := by
    rintro rfl
    exact (by decide : ¬17 ∣ 1)
      ((Nat.dvd_add_right (dvd_pow_self 17 (by positivity : 2^k ≠ 0))).mp qseed)
  refine ⟨q,qp,fun eq => oddB.not_two_dvd_nat (eq ▸ qB),q17,qseed,qseed.trans full,hchar,?_⟩
  intro dv
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at eq
  have n : (q : ZMod 17) = -1 := by linear_combination eq
  exact hchar (by rw [n]; decide)

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul card_odd_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem component_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors) :
    1+p^n.factorization p ∣ 2*n := by
  rw [←prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ hp

theorem odd_member {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime) (r2 : r ≠ 2)
    (rd : r ∣ 2*n) : r ∈ n.primeFactors := by
  exact Nat.mem_primeFactors.mpr ⟨rp,(rp.dvd_mul.mp rd).resolve_left (fun h =>
    r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)),hn.2.ne'⟩

theorem source_unique {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core : ∀ t, t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n ↔ t=17)
    (pm : p ∈ n.primeFactors) (qm : q ∈ n.primeFactors) (rp : r.Prime) (r2 : r ≠ 2) (r17 : r ≠ 17)
    (hrp : r ∣ 1+p^n.factorization p) (hrq : r ∣ 1+q^n.factorization q) : p = q := by
  classical
  by_contra ne
  let f (t : ℕ) := 1+t^n.factorization t
  have sub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact pm
    · simpa [Finset.mem_singleton.mp ht] using qm
  have dv := Finset.prod_dvd_prod_of_subset _ _ f sub
  rw [Finset.prod_insert (by simpa using ne),Finset.prod_singleton] at dv
  have mul : r^2 ∣ 2*n := by
    rw [←prod_eq_two_mul hn,pow_two]
    exact (mul_dvd_mul hrp hrq).trans dv
  have cp := (Nat.coprime_primes rp Nat.prime_two).mpr r2
  exact r17 ((core r).mp ⟨rp,r2,(cp.pow_left 2).dvd_of_dvd_mul_left mul⟩)

theorem root_branches {n k q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core : ∀ t, t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n ↔ t=17) (hk : 5 ≤ k)
    (qp : q.Prime) (q2 : q ≠ 2) (q17 : q ≠ 17) (qm : q ∈ n.primeFactors)
    (qd : q ∣ 17^(2^k)+1) (clean : ¬17 ∣ q+1) :
    (∃ r t : ℕ, r ∈ n.primeFactors ∧ t ∈ n.primeFactors ∧ r ≠ 2 ∧ r ≠ 17 ∧ t ≠ 2 ∧ t ≠ 17 ∧
      q+1=2*r ∧ t ∣ r+1 ∧ t<r ∧ r<q) ∨
    (∃ r t : ℕ, r ∈ n.primeFactors ∧ t ∈ n.primeFactors ∧ r ≠ 2 ∧ r ≠ 17 ∧ t ≠ 2 ∧ t ≠ 17 ∧
      r<t ∧ t<q ∧ r*t ∣ (q+1)/2) := by
  obtain ⟨_,simp'⟩ := simple_of_unique_repeated hn.2.ne' core
  have stride := (pow_dvd_pow 2 (by omega : 3 ≤ k+1)).trans (seed_order qp q2 qd).2
  obtain ⟨v,he⟩ := stride
  change q-1=8*v at he
  have qgt := qp.one_lt
  have hv : 0<v := by omega
  let B := 4*v+1
  let C := 2*v+1
  have hB : q+1=2*B := by dsimp [B]; omega
  have hC : B+1=2*C := by dsimp [B,C]; omega
  have ob : Odd B := ⟨2*v,by dsimp [B]; omega⟩
  have oc : Odd C := ⟨v,rfl⟩
  have bn : B ∣ n := by
    have comp := component_dvd hn qm
    rw [simp' q qm q2 q17,pow_one,Nat.add_comm 1,hB] at comp
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) comp
  have b17 : ¬17 ∣ B := fun dv => clean (hB ▸ dv.trans (dvd_mul_left B 2))
  have bsmall : B < q := by dsimp [B]; omega
  by_cases bp : B.Prime
  · left
    have bm := Nat.mem_primeFactors.mpr ⟨bp,bn,hn.2.ne'⟩
    have bne : B ≠ 17 := fun eq => b17 (by rw [eq])
    have b2 : B ≠ 2 := fun eq => ob.not_two_dvd_nat (by rw [eq])
    obtain ⟨t,tp,t2,t17,td⟩ := ordinary_at_depth qp q2 qd hk (s:=2) (by decide) (by decide) oc
      (by dsimp [C]; omega)
    have tb : t ∣ B+1 := hC ▸ td.trans (dvd_mul_left C 2)
    have comp := component_dvd hn bm
    rw [simp' B bm b2 bne,pow_one,Nat.add_comm 1] at comp
    have tm := odd_member hn tp t2 (tb.trans comp)
    have le := Nat.le_of_dvd (by dsimp [C]; omega : 0<C) td
    exact ⟨B,t,bm,tm,b2,bne,t2,t17,hB,tb,by dsimp [C,B] at *; omega,bsmall⟩
  · right
    obtain ⟨r,rp,r2,r17,rd⟩ := ordinary_at_depth qp q2 qd hk (s:=1) (by decide) (by decide) ob
      (by dsimp [B]; omega)
    obtain ⟨z,hz⟩ := rd
    have zn : z ≠ 1 := by rintro rfl; simp at hz; exact bp (hz ▸ rp)
    obtain ⟨t,tp,td⟩ := Nat.exists_prime_and_dvd zn
    have rd' : r ∣ B := ⟨z,hz⟩
    have rt : r*t ∣ B := hz ▸ mul_dvd_mul_left r td
    have tb := (dvd_mul_left t r).trans rt
    have t2 : t ≠ 2 := fun eq => ob.not_two_dvd_nat (eq ▸ tb)
    have t17 : t ≠ 17 := fun eq => b17 (eq ▸ tb)
    have ne : r ≠ t := by
      rintro rfl
      have sq : r^2 ∣ n := by rw [pow_two]; exact rt.trans bn
      exact r17 ((core r).mp ⟨rp,r2,sq⟩)
    have rm := Nat.mem_primeFactors.mpr ⟨rp,rd'.trans bn,hn.2.ne'⟩
    have tm := Nat.mem_primeFactors.mpr ⟨tp,tb.trans bn,hn.2.ne'⟩
    have bpos : 0 < B := by dsimp [B]; omega
    have le1 := (Nat.le_of_dvd bpos rd').trans_lt bsmall
    have le2 := (Nat.le_of_dvd bpos tb).trans_lt bsmall
    have bh : (q+1)/2 = B := by omega
    rw [←bh] at rt
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨r,t,rm,tm,r2,r17,t2,t17,h,le2,rt⟩
    · exact ⟨t,r,tm,rm,t2,t17,r2,r17,h,le1,mul_comm r t ▸ rt⟩

theorem root_context {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core : ∀ t, t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n ↔ t=17) (he32 : n.factorization 17 % 32 = 0) :
    ∃ k u q : ℕ, 5 ≤ k ∧ Odd u ∧ n.factorization 17=2^k*u ∧ q ∈ n.primeFactors ∧
      q≠2 ∧ q≠17 ∧ q∣17^(2^k)+1 ∧ (q:ZMod 17)^4 ≠ 1 ∧ ¬17∣q+1 := by
  obtain ⟨m17,_⟩ := simple_of_unique_repeated hn.2.ne' core
  have p17 : Nat.Prime 17 := by decide
  have mf := Nat.mem_primeFactors.mpr ⟨p17,m17,hn.2.ne'⟩
  have ep := p17.factorization_pos_of_dvd hn.2.ne' m17
  obtain ⟨k,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd ep.ne'
  have hk := (padicValNat_dvd_iff_le (p:=2) (n:=5) ep.ne').mp (Nat.dvd_of_mod_eq_zero he32)
  rw [he,padicValNat.mul (by positivity) (by have := hu.pos; omega),padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hu.not_two_dvd_nat,add_zero] at hk
  obtain ⟨q,qp,q2,q17,qd,qfull,qchar,qclean⟩ := root_witness hu he
  have dm := component_dvd hn mf
  rw [Nat.add_comm 1] at dm
  exact ⟨k,u,q,hk,hu,he,odd_member hn qp q2 (qfull.trans dm),q2,q17,qd,qchar,qclean⟩

theorem root_child {q k : ℕ} (hk : 5 ≤ k) (qp : q.Prime) (q2 : q ≠ 2) (qd : q ∣ 17^(2^k)+1) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠17 ∧ r ∣ q+1 := by
  obtain ⟨v,hv⟩ := (pow_dvd_pow 2 (by omega : 2 ≤ k+1)).trans (seed_order qp q2 qd).2
  change q-1=4*v at hv
  have qgt := qp.one_lt
  obtain ⟨r,rp,r2,r17,rd⟩ := ordinary_at_depth qp q2 qd hk (s:=1) (by decide) (by decide)
    (show Odd (2*v+1) from ⟨v,rfl⟩) (by omega)
  exact ⟨r,rp,r2,r17,rd.trans (show 2*v+1 ∣ q+1 from ⟨2,by omega⟩)⟩

/-- Count separate children for all roots and an extra descendant for each designated root. -/
theorem count_children (T I R C₀ : Finset ℕ) (source : ℕ → ℕ → Prop) (hi : I ⊆ T) (hr : R ⊆ I) (hc : C₀ ⊆ R)
    (sep : ∀ p ∈ T, ∀ r ∈ T, source p r → r ∉ I)
    (unique : ∀ p ∈ T, ∀ q ∈ T, ∀ r ∈ T, source p r → source q r → p=q)
    (child : ∀ q ∈ R, ∃ r ∈ T, source q r)
    (extra : ∀ q ∈ C₀, (∃ r ∈ T, ∃ t ∈ T, source q r ∧ source r t) ∨
      (∃ r ∈ T, ∃ t ∈ T, source q r ∧ source q t ∧ r ≠ t)) :
    I.card+R.card+C₀.card ≤ T.card := by
  classical
  let f (q : ℕ) := if h : q ∈ R then (child q h).choose else 0
  have hf (q) (hq : q ∈ R) : f q ∈ T ∧ source q (f q) := by
    simpa [f,hq] using (child q hq).choose_spec
  let C := R.image f
  have fr {p q r} (hp : p ∈ T) (rt : r ∈ T) (ps : source p r) (hq : q ∈ R) (e : f q=r) : p=q := by
    exact unique _ hp _ (hi (hr hq)) _ rt ps (e ▸ (hf q hq).2)
  have fromC {p r} (pt : p ∈ T) (rt : r ∈ T) (ps : source p r) (rc : r ∈ C) : p ∈ R ∧ f p=r := by
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp rc
    obtain rfl := fr pt rt ps hx e
    exact ⟨hx,e⟩
  have inj : Set.InjOn f (R : Set ℕ) := by
    intro p hp q hq h
    exact fr (hi (hr hp)) (hf p hp).1 (hf p hp).2 hq h.symm
  have ds : Disjoint I C := by
    apply Finset.disjoint_left.mpr
    intro r ri rc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp rc
    exact sep _ (hi (hr hq)) _ (hf q hq).1 (hf q hq).2 ri
  have sub : I ∪ C ⊆ T := by
    intro r hr'
    rcases Finset.mem_union.mp hr' with h | h
    · exact hi h
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact (hf q hq).1
  let owns (q x : ℕ) := source q x ∨ ∃ y ∈ T, y ∉ I ∧ source q y ∧ source y x
  have select (q) (cq : q ∈ C₀) : ∃ x ∈ T, x ∉ I ∪ C ∧ owns q x := by
    have qr := hc cq
    have qt := hi (hr qr)
    rcases extra q cq with path | fork
    · obtain ⟨r,rt,t,tt,a,b⟩ := path
      have ri := sep _ qt _ rt a
      have ti := sep _ rt _ tt b
      have tc : t ∉ C := fun h => ri (hr (fromC rt tt b h).1)
      exact ⟨t,tt,by simp [ti,tc],Or.inr ⟨r,rt,ri,a,b⟩⟩
    · obtain ⟨r,rt,t,tt,a,b,ne⟩ := fork
      by_cases rc : r ∈ C
      · have tc : t ∉ C := fun H => ne ((fromC qt rt a rc).2.symm.trans (fromC qt tt b H).2)
        exact ⟨t,tt,by simp [sep _ qt _ tt b,tc],Or.inl b⟩
      · exact ⟨r,rt,by simp [sep _ qt _ rt a,rc],Or.inl a⟩
  let g (q : ℕ) := if h : q ∈ C₀ then (select q h).choose else 0
  have hg (q) (hq : q ∈ C₀) : g q ∈ T ∧ g q ∉ I ∪ C ∧ owns q (g q) := by
    simpa [g,hq] using (select q hq).choose_spec
  have one {q p x} (qr : q∈R) (pr : p∈R) (xt : x∈T) (a : owns q x) (b : owns p x) : q=p := by
    have qt := hi (hr qr)
    have pt := hi (hr pr)
    rcases a with a | ⟨y,yt,yi,qy,yx⟩ <;> rcases b with b | ⟨z,zt,zi,pz,zx⟩
    · exact unique _ qt _ pt _ xt a b
    · have eq := unique _ qt _ zt _ xt a zx
      exact (zi (eq ▸ hr qr)).elim
    · have eq := unique _ pt _ yt _ xt b yx
      exact (yi (eq ▸ hr pr)).elim
    · obtain rfl := unique _ yt _ zt _ xt yx zx
      exact unique _ qt _ pt _ yt qy pz
  have gj : Set.InjOn g (C₀ : Set ℕ) := by
    intro q hq p hp e
    exact one (hc hq) (hc hp) (hg p hp).1 (e ▸ (hg q hq).2.2) (hg p hp).2.2
  have ds' : Disjoint (I ∪ C) (C₀.image g) := by
    apply Finset.disjoint_left.mpr
    intro x hx hg'
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hg'
    exact (hg q hq).2.1 hx
  have allsub : (I ∪ C) ∪ C₀.image g ⊆ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact sub h
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact (hg q hq).1
  have le := Finset.card_le_card allsub
  rwa [Finset.card_union_of_disjoint ds',Finset.card_union_of_disjoint ds,
    Finset.card_image_of_injOn inj,Finset.card_image_of_injOn gj] at le

theorem seed_budget {n k u q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core : ∀ t, t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n ↔ t=17)
    (a4 : padicValNat 2 n % 8=4) (hk : 5 ≤ k) (hu : Odd u) (he : n.factorization 17 = 2^k*u)
    (qm : q ∈ n.primeFactors) (q2 : q≠2) (qd : q ∣ 17^(2^k)+1) (qc : ¬17∣q+1) :
    let T := (n.primeFactors.filter (fun t => t≠2)).erase 17
    let I := T.filter (fun t => t∣2^(padicValNat 2 n)+1 ∨ t∣17^(n.factorization 17)+1)
    let R := (17^(2^k)+1).primeFactors.erase 2
    let C := R.filter (fun x => ¬17 ∣ x+1)
    0 < C.card ∧ I.card + R.card + C.card ≤ padicValNat 2 n := by
  classical
  let P := n.primeFactors.filter (fun t => t≠2)
  let T := P.erase 17
  let I := T.filter (fun t => t∣2^(padicValNat 2 n)+1 ∨ t∣17^(n.factorization 17)+1)
  let R := (17^(2^k)+1).primeFactors.erase 2
  let C := R.filter (fun x => ¬17 ∣ x+1)
  obtain ⟨n17,simple⟩ := simple_of_unique_repeated hn.2.ne' core
  have m17 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 17 by decide,n17,hn.2.ne'⟩
  have p17 : 17 ∈ P := Finset.mem_filter.mpr ⟨m17,by decide⟩
  have a2 : 0 < n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; omega
  have m2 : 2 ∈ n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have tmem {p} : p ∈ T ↔ p ∈ n.primeFactors ∧ p≠2 ∧ p≠17 := by
    simp [T,P,and_comm,and_left_comm,and_assoc]
  have norm {p r} (hp : p ∈ T) : r ∣ 1+p^n.factorization p ↔ r ∣ p+1 := by
    obtain ⟨pm,p2,p17'⟩ := tmem.mp hp
    rw [simple p pm p2 p17',pow_one,Nat.add_comm 1]
  have im : I ⊆ T := Finset.filter_subset _ _
  have full : 17^(2^k)+1 ∣ 17^(n.factorization 17)+1 := by
    simpa only [he,pow_mul,one_pow] using hu.nat_add_dvd_pow_add_pow (17^(2^k)) 1
  have ri : R ⊆ I := by
    intro r hr
    obtain ⟨r2,mem⟩ := Finset.mem_erase.mp hr
    have rp := Nat.prime_of_mem_primeFactors mem
    have rd := Nat.dvd_of_mem_primeFactors mem
    have r17 : r≠17 := by
      rintro rfl
      exact (by decide : ¬17∣1) ((Nat.dvd_add_right (dvd_pow_self 17 (by positivity : 2^k ≠ 0))).mp rd)
    have rfull := rd.trans full
    have d17 : 17^n.factorization 17+1 ∣ 2*n := by simpa [Nat.add_comm] using component_dvd hn m17
    exact Finset.mem_filter.mpr ⟨tmem.mpr ⟨odd_member hn rp r2 (rfull.trans d17),r2,r17⟩,Or.inr rfull⟩
  have sep (p) (pt : p ∈ T) (r) (rt : r ∈ T) (src : r ∣ p+1) : r ∉ I := by
    intro ri'
    obtain ⟨pm,p2,p17'⟩ := tmem.mp pt
    obtain ⟨rm,r2,r17⟩ := tmem.mp rt
    have rp := Nat.prime_of_mem_primeFactors rm
    rcases (Finset.mem_filter.mp ri').2 with h | h
    · apply p2
      apply source_unique hn core pm m2 rp r2 r17 ((norm pt).mpr src)
      simpa [Nat.factorization_def n Nat.prime_two,Nat.add_comm] using h
    · exact p17' (source_unique hn core pm m17 rp r2 r17 ((norm pt).mpr src) (by simpa [Nat.add_comm] using h))
  have unique (p) (pt : p∈T) (x) (xt : x∈T) (r) (rt : r∈T) (sp : r∣p+1) (sx : r∣x+1) : p=x := by
    obtain ⟨rm,r2,r17⟩ := tmem.mp rt
    exact source_unique hn core (tmem.mp pt).1 (tmem.mp xt).1
      (Nat.prime_of_mem_primeFactors rm) r2 r17 ((norm pt).mpr sp) ((norm xt).mpr sx)
  have child (x) (xr : x∈R) : ∃ r ∈ T, r ∣ x+1 := by
    have xt := im (ri xr)
    obtain ⟨x2,xd⟩ := Finset.mem_erase.mp xr
    obtain ⟨r,rp,r2,r17,rd⟩ := root_child hk (Nat.prime_of_mem_primeFactors xd) x2 (Nat.dvd_of_mem_primeFactors xd)
    have rm := odd_member hn rp r2 (((norm xt).mpr rd).trans (component_dvd hn (tmem.mp xt).1))
    exact ⟨r,tmem.mpr ⟨rm,r2,r17⟩,rd⟩
  have qr : q ∈ R := Finset.mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors qm,qd,by positivity⟩⟩
  have bounds : I.card+R.card+C.card ≤ T.card := by
    apply count_children T I R C (fun p r => r∣p+1) im ri (Finset.filter_subset _ _) sep unique child
    intro x cx
    obtain ⟨xr,xc⟩ := Finset.mem_filter.mp cx
    obtain ⟨xm,x2,x17⟩ := tmem.mp (im (ri xr))
    have xd := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp xr).2
    rcases root_branches hn core hk (Nat.prime_of_mem_primeFactors xm) x2 x17 xm xd xc with h | h
    · obtain ⟨r,t,rm,tm,r2,r17,t2,t17,eq,td,_,_⟩ := h
      exact Or.inl ⟨r,tmem.mpr ⟨rm,r2,r17⟩,t,tmem.mpr ⟨tm,t2,t17⟩,
        eq ▸ dvd_mul_left r 2,td⟩
    · obtain ⟨r,t,rm,tm,r2,r17,t2,t17,lt,_,div⟩ := h
      have h2d : 2 ∣ x+1 := (Nat.prime_of_mem_primeFactors xm).odd_of_ne_two x2 |>.add_odd odd_one |>.two_dvd
      have half : (x+1)/2 ∣ x+1 := Nat.div_dvd_of_dvd h2d
      exact Or.inr ⟨r,tmem.mpr ⟨rm,r2,r17⟩,t,tmem.mpr ⟨tm,t2,t17⟩,
        (dvd_mul_right r t).trans (div.trans half),(dvd_mul_left t r).trans (div.trans half),lt.ne⟩
  have boundP := card_odd_primeFactors_le hn
  change P.card ≤ padicValNat 2 n+1 at boundP
  have htcard : T.card=P.card-1 := Finset.card_erase_of_mem p17
  refine ⟨Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨qr,qc⟩⟩,?_⟩
  change I.card+R.card+C.card ≤ padicValNat 2 n
  omega

/-- Residual bound with an ordinary prime at each of the first two generations. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) → padicValNat 2 n % 8=4 →
    (∀ m k : ℕ, Odd m → m ∣ padicValNat 2 n → Odd k → k ∣ n.factorization 17 →
      m.divisors.card + k.divisors.card ≤ padicValNat 2 n + 1) →
    ∀ k u q r t : ℕ, 5 ≤ k → Odd u → n.factorization 17=2^k*u →
    q ∈ n.primeFactors → q≠2 → q≠17 → q∣17^(2^k)+1 → (q:ZMod 17)^4 ≠ 1 → ¬17∣q+1 →
    (∀ s v : ℕ, 1 ≤ s → s ≤ 8 → Odd v → q=2^s*(v-1)+1 →
      ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣v) →
    (let T := (n.primeFactors.filter (fun x => x≠2)).erase 17
     let I := T.filter (fun x => x∣2^(padicValNat 2 n)+1 ∨ x∣17^(n.factorization 17)+1)
     let R := (17^(2^k)+1).primeFactors.erase 2
     let C := R.filter (fun x => ¬17 ∣ x+1)
     0 < C.card ∧ I.card + R.card + C.card ≤ padicValNat 2 n) →
    r ∈ n.primeFactors → t ∈ n.primeFactors → r≠2 → r≠17 → t≠2 → t≠17 →
    q+1=2*r → t∣r+1 → t<r → r<q → padicValNat 2 n ≤ A

/-- Residual bound with two distinct ordinary prime factors of the first odd cofactor. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) → padicValNat 2 n % 8=4 →
    (∀ m k : ℕ, Odd m → m ∣ padicValNat 2 n → Odd k → k ∣ n.factorization 17 →
      m.divisors.card + k.divisors.card ≤ padicValNat 2 n + 1) →
    ∀ k u q r t : ℕ, 5 ≤ k → Odd u → n.factorization 17=2^k*u →
    q ∈ n.primeFactors → q≠2 → q≠17 → q∣17^(2^k)+1 → (q:ZMod 17)^4 ≠ 1 → ¬17∣q+1 →
    (∀ s v : ℕ, 1 ≤ s → s ≤ 8 → Odd v → q=2^s*(v-1)+1 →
      ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣v) →
    (let T := (n.primeFactors.filter (fun x => x≠2)).erase 17
     let I := T.filter (fun x => x∣2^(padicValNat 2 n)+1 ∨ x∣17^(n.factorization 17)+1)
     let R := (17^(2^k)+1).primeFactors.erase 2
     let C := R.filter (fun x => ¬17 ∣ x+1)
     0 < C.card ∧ I.card + R.card + C.card ≤ padicValNat 2 n) →
    r ∈ n.primeFactors → t ∈ n.primeFactors → r≠2 → r≠17 → t≠2 → t≠17 →
    r<t → t<q → r*t∣(q+1)/2 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1.H1 := by
  rintro ⟨A,a⟩ ⟨B,b⟩
  refine ⟨max A B,?_⟩
  intro n hn core e32 a4 joint
  obtain ⟨k,u,q,hk,hu,he,qm,q2,q17,qd,qchar,qc⟩ := root_context hn core e32
  have qp := Nat.prime_of_mem_primeFactors qm
  have depth (s v : ℕ) (hs : 1 ≤ s) (hs' : s ≤ 8) (hv : Odd v) (eq : q=2^s*(v-1)+1) :=
    ordinary_at_depth qp q2 qd hk hs hs' hv eq
  have budget := seed_budget hn core a4 hk hu he qm q2 qd qc
  rcases root_branches hn core hk qp q2 q17 qm qd qc with h | h
  · obtain ⟨r,t,rm,tm,r2,r17,t2,t17,eq,td,tr,rq⟩ := h
    exact (a n hn core a4 joint k u q r t hk hu he qm q2 q17 qd qchar qc depth budget
      rm tm r2 r17 t2 t17 eq td tr rq).trans (le_max_left _ _)
  · obtain ⟨r,t,rm,tm,r2,r17,t2,t17,rt,tq,div⟩ := h
    exact (b n hn core a4 joint k u q r t hk hu he qm q2 q17 qd qchar qc depth budget
      rm tm r2 r17 t2 t17 rt tq div).trans (le_max_right _ _)

/-- Each residual bound also follows from a bound on the original family. -/
theorem necessary (full : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1.H1) : H1 ∧ H2 := by
  obtain ⟨A,h⟩ := full
  have bound {n k u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (core : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (a4 : padicValNat 2 n % 8=4)
      (joint : ∀ m j : ℕ, Odd m → m∣padicValNat 2 n → Odd j → j∣n.factorization 17 →
        m.divisors.card+j.divisors.card ≤ padicValNat 2 n+1)
      (hk : 5 ≤ k) (he : n.factorization 17=2^k*u) : padicValNat 2 n ≤ A := by
    have dv : 32 ∣ n.factorization 17 := he ▸ (pow_dvd_pow 2 hk).trans (dvd_mul_right (2^k) u)
    exact h n hn core (Nat.mod_eq_zero_of_dvd dv) a4 joint
  constructor <;> refine ⟨A,?_⟩ <;> intro n hn core a4 joint k u q r t hk hu he <;>
    repeat' intro
  all_goals exact bound hn core a4 joint hk he

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H1_R2
