import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

/-!
Eliminate the exponent and reconstruct the largest prime. The two-adic budget
gives m=20+v2(U), U the successor product. Thus C·P=2^20·U+oddPart(U).
The largest prime is a source divisor, so it is 1 modulo 16 and its successor
has exactly one factor of two. Removing it makes the last equation linear
in that prime. The two remaining arithmetic searches distinguish whether
the recovered prime supplies 19 or whether a smaller prime already does.
-/
namespace OMA.E1052.LastVertex19
open Finset

theorem source_quotient (j : ℕ) : ∃ D : ℕ, 256^(2*j+1)+1=257*D ∧ D%257=(2*j+1)%257 := by
  induction j with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ j ih =>
    obtain ⟨D,hD,hres⟩ := ih
    have hpos : 1≤D := by omega
    refine ⟨65536*D-255, ?_, ?_⟩
    · rw [show 2*(j+1)+1=2*j+1+2 by omega, pow_add]
      norm_num
      omega
    · omega

theorem seed_budget_mod (m : ℕ) (Q : Finset ℕ) (hm : m%16=8)
    (h : (2^m+1)*2097152*(∏ q∈Q,(q+1))=2^(m+1)*1186569*(∏q∈Q,q)) :
    (16*(m/8)*(∏ q∈Q,(q+1)))%257 = (9*(∏q∈Q,q))%257 := by
  let j := m/16
  have hmul : m=8*(2*j+1) := by dsimp [j]; omega
  obtain ⟨D,hD,hres⟩ := source_quotient j
  have src : 2^m+1=257*D := by rw [hmul,pow_mul]; exact hD
  have cancel : D*1048576*(∏ q∈Q,(q+1)) = 2^m*4617*(∏q∈Q,q) := by
    rw [src,pow_succ] at h
    nlinarith only [h]
  have hquot : ((D:ℕ):ZMod 257)=((m/8:ℕ):ZMod 257) := by
    apply (ZMod.natCast_eq_natCast_iff ..).mpr
    change D%257=(m/8)%257
    rwa [hmul,Nat.mul_div_cancel_left _ (by decide)]
  have hseed : ((2:ZMod 257)^m) = -1 := by
    have z := congrArg (fun a : ℕ => (a : ZMod 257)) src
    push_cast at z
    have : (257:ZMod 257)=0 := by decide
    rw [this,zero_mul] at z
    linear_combination z
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  have z := congrArg (fun a : ℕ => (a : ZMod 257)) cancel
  push_cast at z ⊢
  rw [hquot,hseed] at z
  have t : (1048576:ZMod 257)=16 := by decide
  have u : (4617:ZMod 257) = -9 := by decide
  rw [t,u] at z
  linear_combination z

theorem successor_budget (m : ℕ) (Q : Finset ℕ) (hm : m%16=8)
    (hq : ∀ q∈Q, q.Prime ∧ q≠2)
    (h : (2^m+1)*2097152*(∏ q∈Q,(q+1))=2^(m+1)*1186569*(∏q∈Q,q)) :
    m = 20 + ∑ q∈Q, (q+1).factorization 2 := by
  have hnq : ∀ q∈Q,q≠0 := fun q hh => (hq q hh).1.ne_zero
  have hs : ∀ q∈Q,q+1≠0 := fun q _ => Nat.succ_ne_zero q
  have z1 : (2^m+1).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have mm : 0 < m := by omega
    have h2 : 2∣(2:ℕ)^m := dvd_pow_self _ mm.ne'
    omega
  have z2 : ∑ q∈Q, q.factorization 2 = 0 := Finset.sum_eq_zero fun q hh =>
    Nat.factorization_eq_zero_of_not_dvd (fun dv => (hq q hh).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hq q hh).1).mp dv).symm)
  have v := congrArg (fun x : ℕ => x.factorization 2) h
  change ((2^m+1)*2097152*(∏ q∈Q,(q+1))).factorization 2 = (2^(m+1)*1186569*(∏q∈Q,q)).factorization 2 at v
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hs),
      Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_prod_apply hs, Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hnq),
      Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, z1,z2,
      show (2097152:ℕ).factorization 2=21 by decide +kernel,
      show (1186569:ℕ).factorization 2=0 by decide +kernel,
      Nat.factorization_pow_self Nat.prime_two] at v
  omega

theorem strip_exponent {m U P V s : ℕ} (exp : m=20+s) (part : U=2^s*V)
    (balance : (2^m+1)*2097152*U=2^(m+1)*1186569*P) :
    1186569*P=1048576*U+V := by
  subst m
  rw [part, pow_succ, pow_add] at balance
  have positive : 0 < (2:ℕ)^s := by positivity
  rw [part]
  apply Nat.eq_of_mul_eq_mul_left positive
  nlinarith only [balance]

theorem largest_unique {r P U V : ℕ}
    (reduced : 1186569*(P*r)=1048576*(U*(r+1))+V*((r+1)/2))
    (ho : Odd r) :
    (r+1)*(2*1186569*P - (2*1048576*U+V))=2*1186569*P := by
  have double : 2*((r+1)/2)=r+1 := by obtain ⟨k,h⟩ := ho; omega
  have eq : (r+1)*(2*1186569*P) = 2*1186569*P + (r+1)*(2*1048576*U+V) := by
    nlinarith only [reduced, congrArg (fun a=>V*a) double]
  rw [Nat.mul_sub]
  omega
theorem max_is_source {Q : Finset ℕ} {r m : ℕ} (hr : r∈Q) (hmax : ∀ q∈Q, q≤r)
    (hq : ∀ q∈Q, q.Prime ∧ q≠2)
    (h : (2^m+1)*2097152*(∏ q∈Q,(q+1))=2^(m+1)*1186569*(∏q∈Q,q)) :
    r ∣ 2^m+1 := by
  obtain ⟨pr,ne⟩ := hq r hr
  have odd := pr.odd_of_ne_two ne
  have dr : r ∣ ∏q∈Q,q := dvd_prod_of_mem (fun q : ℕ => q) hr
  have left := dr.trans (dvd_mul_left (∏q∈Q,q) (2^(m+1)*1186569))
  rw [←h] at left
  rcases pr.dvd_mul.mp left with first | bad
  · rcases pr.dvd_mul.mp first with hit | bad
    · exact hit
    · have v : r ∣ (2:ℕ)^21 := bad
      exact False.elim (ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow v)))
  · obtain ⟨q,mem,dv⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp bad
    have leq := hmax q mem
    have oddq := (hq q mem).1.odd_of_ne_two (hq q mem).2
    have rbig := pr.two_le
    have eql : q+1=r := Nat.eq_of_dvd_of_lt_two_mul (by omega) dv (by omega)
    obtain ⟨i,hi⟩ := odd
    obtain ⟨j,hj⟩ := oddq
    omega

theorem source_mod {r m : ℕ} (pr : r.Prime) (ne : r≠2) (hm : m%16=8)
    (dv : r∣2^m+1) : r%16=1 := by
  let : Fact r.Prime := ⟨pr⟩
  let x : ZMod r := 2^(m/8)
  have pos := pr.two_le
  have minus_ne : (-1 : ZMod r) ≠ 1 := by
    intro he
    have z : (2:ZMod r)=0 := by linear_combination -he
    have d := (ZMod.natCast_eq_zero_iff 2 r).mp z
    exact ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d)
  have xp : x^8= -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ r).mpr dv
    push_cast at h
    dsimp [x]
    rw [←pow_mul, show m/8*8=m by omega]
    linear_combination h
  have ord : orderOf x ∣ 16 := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [show 16=8*2 by decide, pow_mul,xp]; norm_num)
  have n8 : ¬ orderOf x ∣ 8 := fun h => minus_ne (xp.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have eq : orderOf x=16 := by
    have small := Nat.le_of_dvd (by decide : 0<16) ord
    have solve (z : ℕ) (sz : z ≤ 16) (dv : z ∣ 16) (ndv : ¬ z ∣ 8) : z = 16 := by
      interval_cases z <;> norm_num at *
    exact solve _ small ord n8
  have nz : x≠0 := by rintro zero; rw [zero,zero_pow (by decide)] at xp; simpa using xp
  have dp := ZMod.orderOf_dvd_card_sub_one nz
  rw [eq] at dp
  omega

end OMA.E1052.LastVertex19

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2
open Finset OMA.E1052.LastVertex19

/-- The recovered maximum is the supplier of the exceptional factor 19. -/
def H1 : Prop := ∀ T : Finset ℕ,
    let P := ∏ q∈T, q
    let U := ∏ q∈T, (q+1)
    let V := ordCompl[2] U
    let D := 2*1186569*P - (2*1048576*U+V)
    let r := (2*1186569*P)/D - 1
    let a := 21 + U.factorization 2
    0 < D → D ∣ 2*1186569*P → 128 ≤ a → a%16=8 →
    (∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3 ∧ q∉({5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) ∧ q<r) →
    r.Prime → r∉({2,3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) →
    r%16=1 → r ∣ 2^a+1 →
    (2*a*(U*(r+1)))%257 = (9*(P*r))%257 →
    r%304=113 → False

/-- The remaining vertices already contain a supplier of 19. -/
def H2 : Prop := ∀ T : Finset ℕ,
    let P := ∏ q∈T, q
    let U := ∏ q∈T, (q+1)
    let V := ordCompl[2] U
    let D := 2*1186569*P - (2*1048576*U+V)
    let r := (2*1186569*P)/D - 1
    let a := 21 + U.factorization 2
    0 < D → D ∣ 2*1186569*P → 128 ≤ a → a%16=8 →
    (∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3 ∧ q∉({5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) ∧ q<r) →
    r.Prime → r∉({2,3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) →
    r%16=1 → r ∣ 2^a+1 →
    (2*a*(U*(r+1)))%257 = (9*(P*r))%257 →
    ¬ 19 ∣ r+1 → (∃ q∈T, 19∣q+1) → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  intro first second m Q hm h16 hQ eq
  have qpi : ∀ q∈Q, q.Prime ∧ q≠2 := fun q h => ⟨(hQ q h).1,(hQ q h).2.1⟩
  have budget := successor_budget m Q h16 qpi eq
  have nonempty : Q.Nonempty := by
    by_contra! no
    rw [no] at budget
    simp at budget
    omega
  let r := Q.max' nonempty
  let T := Q.erase r
  let P := ∏ q∈T, q
  let U := ∏ q∈T, (q+1)
  let V := ordCompl[2] U
  let D := 2*1186569*P - (2*1048576*U+V)
  have member : r∈Q := Q.max'_mem nonempty
  have allmax : ∀ q∈Q, q≤r := fun q h => Q.le_max' q h
  have rp := (qpi r member).1
  have rne := (qpi r member).2
  have source := max_is_source member allmax qpi eq
  have residue := source_mod rp rne h16 source
  have rexp : (r+1).factorization 2=1 := by
    have two : 2∣r+1 := by omega
    have four : ¬ 2^2∣r+1 := by norm_num; omega
    have hp := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r+1 ≠ 0) (k:=2)).not.mp four
    have lo := Nat.prime_two.factorization_pos_of_dvd (by omega : r+1≠0) two
    omega
  have rem : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3 ∧ q∉({5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) ∧ q<r := by
    intro q h
    obtain ⟨neq,mem⟩ := Finset.mem_erase.mp h
    obtain ⟨pr,n2,n3,na⟩ := hQ q mem
    exact ⟨pr,n2,n3,na,lt_of_le_of_ne (allmax q mem) neq⟩
  have ban : r∉({2,3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) := by
    obtain ⟨_,n2,n3,na⟩ := hQ r member
    simpa [n2,n3] using na
  have pp : P*r=∏q∈Q,q := prod_erase_mul _ _ member
  have uu : U*(r+1)=∏q∈Q,(q+1) := prod_erase_mul _ _ member
  have un : U≠0 := prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have fullval := Nat.factorization_prod_apply (p:=2) (fun q (_ : q∈Q) => Nat.succ_ne_zero q)
  have mform : m=21+U.factorization 2 := by
    rw [←fullval,←uu,Nat.factorization_mul un (Nat.succ_ne_zero r),Finsupp.add_apply,rexp] at budget
    omega
  have hbase := strip_exponent (U:=∏q∈Q,(q+1)) (P:=∏q∈Q,q) (s:=(∏q∈Q,(q+1)).factorization 2)
    (by rwa [fullval]) (Nat.ordProj_mul_ordCompl_eq_self _ 2).symm eq
  rw [←pp,←uu,Nat.ordCompl_mul] at hbase
  have vre : ordCompl[2] (r+1)=(r+1)/2 := by rw [rexp,pow_one]
  rw [vre] at hbase
  have key : (r+1)*D=2*1186569*P := largest_unique hbase (rp.odd_of_ne_two rne)
  have posP : P≠0 := Finset.prod_ne_zero_iff.mpr (fun q h => (rem q h).1.ne_zero)
  have pos : 0 < D := by
    by_contra! no
    have dz : D=0 := by omega
    rw [dz,mul_zero] at key
    omega
  have gd : D ∣ 2*1186569*P := key ▸ dvd_mul_left _ _
  have recover : (2*1186569*P)/D-1=r := by rw [←key,Nat.mul_div_cancel _ pos]; omega
  have filt := seed_budget_mod m Q h16 eq
  rw [←pp,←uu,show 16*(m/8)=2*m by omega] at filt
  have low := hm
  rw [mform] at low h16 source filt
  dsimp only [D,V,U,P] at recover
  by_cases last19 : 19∣r+1
  · specialize first T
    dsimp only at first
    simp only [recover] at first
    exact first pos gd low h16 rem rp ban residue source filt (by omega)
  · have forced : ∃ q∈T, 19∣q+1 := by
      have h19 : 19∣2^(m+1)*1186569*(∏q∈Q,q) := by
        exact (dvd_mul_of_dvd_right (by decide : 19∣1186569) _).trans (dvd_mul_right _ _)
      rw [←eq] at h19
      have noSeed : ¬19∣2^m+1 := by
        intro h
        have z := (ZMod.natCast_eq_zero_iff _ 19).mpr h
        push_cast at z
        rw [show m=2*(m/2) by omega, Nat.mul_comm 2,pow_mul] at z
        exact (show ∀ x : ZMod 19, x^2+1≠0 by decide +kernel) _ z
      have prime19 : Nat.Prime 19 := by decide
      have divprod := (prime19.dvd_mul.mp h19).resolve_left fun h =>
        (prime19.dvd_mul.mp h).elim noSeed (by decide)
      obtain ⟨q,mem,dv⟩ := (Prime.dvd_finsetProd_iff prime19.prime _).mp divprod
      exact ⟨q,mem_erase.mpr ⟨fun e => last19 (e ▸ dv),mem⟩,dv⟩
    specialize second T
    dsimp only at second
    simp only [recover] at second
    exact second pos gd low h16 rem rp ban residue source filt last19 forced

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2
