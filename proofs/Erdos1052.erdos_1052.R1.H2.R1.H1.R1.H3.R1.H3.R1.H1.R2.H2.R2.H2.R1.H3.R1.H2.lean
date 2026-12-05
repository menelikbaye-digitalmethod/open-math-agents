import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1

/-! Dyadic sources for two repeated odd primes in the unitary-perfect equation. -/
namespace OMA.SeventeenPartners
open Finset
abbrev Kernel (n : ℕ) (S : Finset ℕ) := ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n

structure Data (n : ℕ) (S : Finset ℕ) (q : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  kernel : Kernel n S
  seventeen : 17∈S
  qclass : q%9=5
  uniq : ∀y∈n.primeFactors,y%3=2 → n.factorization y%2=1 → y=q

private theorem component {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime) (dr : r∣n) :
    (1+r^(n.factorization r))∣2*n := by
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
  exact dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨pr,dr,h.2.ne'⟩)

private theorem from_component {n r c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (dr : r∣n) (pc : c.Prime) (c2 : c≠2) (dv : c∣r^(n.factorization r)+1) : c∣n := by
  have prod := dv.trans (Nat.add_comm .. ▸ component h pr dr)
  exact (pc.dvd_mul.mp prod).resolve_left (fun hit => c2 ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp hit))

private theorem dyadic_divisor {b e : ℕ} (pos : 0<e) : b^(2^(padicValNat 2 e))+1∣b^e+1 := by
  let u := e/2^(e.factorization 2)
  have nd : ¬2∣u := Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
  have eq : 2^(padicValNat 2 e)*u=e := by
    simpa only [u,Nat.factorization_def _ Nat.prime_two] using Nat.ordProj_mul_ordCompl_eq_self e 2
  have odd : Odd u := Nat.odd_iff.mpr (by omega)
  have d := odd.nat_add_dvd_pow_add_pow (b^(2^(padicValNat 2 e))) 1
  rwa [one_pow,←pow_mul,eq] at d

private theorem simple {n q z p : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (pp : p.Prime) (p2 : p≠2) (pn : p∣n) (n17 : p≠17) (nz : p≠z) : n.factorization p=1 := by
  have pos := pp.factorization_pos_of_dvd h.perfect.2.ne' pn
  have small : ¬2≤n.factorization p := by
    intro le
    have ins := (h.kernel p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr le⟩
    simp [pair,n17,nz] at ins
  omega

private theorem successor {n r p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime) (rn : r∣n)
    (one : n.factorization r=1) (pp : p.Prime) (p2 : p≠2) (d : p∣r+1) : p∣n :=
  from_component h rp rn pp p2 (by simpa only [one,pow_one] using d)

private theorem exceptional {n q p : ℕ} {S : Finset ℕ} (h : Data n S q) (pp : p.Prime)
    (pn : p∣n) (cl : p%3=2) (one : n.factorization p=1) : p=q :=
  h.uniq p (Nat.mem_primeFactors.mpr ⟨pp,pn,h.perfect.2.ne'⟩) cl (by simp [one])

private theorem square_at_one {n p : ℕ} (hp : Erdos1052.IsUnitaryPerfect n) (pr : p.Prime)
    (one : n.factorization p=1) (dv : p^2∣2*n) (odd : p≠2) : False := by
  have cop : Nat.Coprime (p^2) 2 := ((Nat.coprime_primes pr Nat.prime_two).mpr odd).pow_left 2
  have bad := (pr.pow_dvd_iff_le_factorization hp.2.ne').mp (cop.dvd_of_dvd_mul_left dv)
  omega


private theorem repeated_mem {n q b : ℕ} {S : Finset ℕ} (h : Data n S q) (hr : b∈S) :
    b.Prime ∧ b∣n := by
  have ⟨bp,_,sq⟩ := (h.kernel b).mp hr
  exact ⟨bp,(dvd_pow_self b (by decide : 2≠0)).trans sq⟩

private theorem first_edge {n q b s p : ℕ} {S : Finset ℕ} (h : Data n S q)
    (hr : b∈S) (phase : padicValNat 2 (n.factorization b)=s)
    (edge : p∣b^(2^s)+1) : p∣b^(n.factorization b)+1 := by
  obtain ⟨pr,d⟩ := repeated_mem h hr
  exact edge.trans (phase ▸ dyadic_divisor (pr.factorization_pos_of_dvd h.perfect.2.ne' d))

private theorem pair_supply {n r s y : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (rn : r∣n) (sp : s.Prime) (sn : s∣n) (rs : r≠s)
    (yr : y∣r^(n.factorization r)+1) (ys : y∣s^(n.factorization s)+1) : y^2∣2*n := by
  have sub : ({r,s}:Finset ℕ)⊆n.primeFactors := by
    intro u m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨rp,rn,h.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^(n.factorization x)) sub)
  simpa only [prod_insert (notMem_singleton.mpr rs),prod_singleton,pow_two,Nat.add_comm 1] using Nat.mul_dvd_mul yr ys

private def residue (b m : ℕ) : ℕ → ℕ
  | 0 => b%m
  | s+1 => let r:=residue b m s; (r*r)%m

private theorem residue_eq (b m s : ℕ) : b^(2^s)%m=residue b m s := by
  induction s with
  | zero => simp [residue]
  | succ s ih =>
    rw [pow_succ (2:ℕ) s,pow_mul,pow_two,Nat.mul_mod,ih]
    rfl

private theorem phase_mod (b m s : ℕ) : (b^(2^s)+1)%m=(residue b m s+1)%m := by
  rw [Nat.add_mod, residue_eq, Nat.add_mod_mod]

private theorem divides_phase {p b s : ℕ} (cert : (residue b p s+1)%p=0) :
    p∣b^(2^s)+1 := Nat.dvd_of_mod_eq_zero ((phase_mod ..).trans cert)
private theorem pure_order {r s : ℕ} (pp : r.Prime) (odd : r≠2) (source : r∣1+17^(2^s)) :
    orderOf (17:ZMod r)=2^(s+1) ∧ 2^(s+1)∣r-1 := by
  let : Fact r.Prime := ⟨pp⟩
  have n2 : (2:ZMod r)≠0 := by
    have nd : ¬r∣2 := fun d => odd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)
    simpa using (mt ((ZMod.natCast_eq_zero_iff 2 r).mp) nd)
  have neg : (17:ZMod r)^(2^s) = -1 := by
    have w := (ZMod.natCast_eq_zero_iff _ _).mpr source
    push_cast at w
    exact eq_neg_of_add_eq_zero_right w
  have nz : (17:ZMod r)≠0 := by
    intro z
    rw [z,zero_pow (by positivity : 2^s≠0)] at neg
    exact one_ne_zero (by linear_combination neg)
  let o := orderOf (17:ZMod r)
  have dv : o∣2^(s+1) := orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_succ,pow_mul,neg];norm_num)
  have no : ¬o∣2^s := by
    intro d
    have h := (orderOf_dvd_iff_pow_eq_one.mp d).symm.trans neg
    exact n2 (by linear_combination h)
  obtain ⟨k,low,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
  have eqk : k=s+1 := by
    by_contra! ne
    apply no
    rw [hk]
    exact pow_dvd_pow 2 (show k ≤ s by omega)
  have order : orderOf (17:ZMod r)=2^(s+1) := hk.trans (congrArg (2^·) eqk)
  exact ⟨order,order ▸ ZMod.orderOf_dvd_card_sub_one nz⟩


private theorem locate {n q z s : ℕ} (h : Data n {17,z} q)
    (phase : padicValNat 2 (n.factorization 17)=s) (qone : n.factorization q=1)
    (dz : z∣17^(2^s)+1) (ndz : ¬z^2∣17^(2^s)+1) 
    (prodMod : (17^(2^s)+1)%(6*z)=4*z) (odd : (17^(2^s)+1)%4=2) :
    q∣(17^(2^s)+1)/(2*z) ∧ q∣17^(2^s)+1 ∧
    (∀v∈n.primeFactors,v≠17 → ¬q∣v^(n.factorization v)+1) := by
  let F:=17^(2^s)+1
  obtain ⟨zp,zn⟩ := repeated_mem h (b:=z) (by simp)
  have zpos := zp.pos
  have hzo : z≠2 := ((h.kernel z).mp (by simp)).2.1
  have zd : z∣F := dz
  have evenF : 2∣F := by
    change F%4=2 at odd
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have z2 : Nat.Coprime 2 z := (Nat.coprime_primes Nat.prime_two zp).mpr (Ne.symm hzo)
  have both : 2*z∣F := z2.mul_dvd_of_dvd_of_dvd evenF zd
  let N:=F/(2*z)
  have rep : F=2*z*N := (Nat.mul_div_cancel' both).symm
  have N3 : N%3=2 := by
    change F%(6*z)=4*z at prodMod
    rw [rep,show 6*z=2*z*3 by ring,Nat.mul_mod_mul_left] at prodMod
    have : (2*z)*(N%3)=(2*z)*2 := by simpa only [show (2*z)*2=4*z by ring] using prodMod
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2*z) this
  obtain ⟨p,pp,pN,pm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 N N3
  have pF : p∣F := rep ▸ dvd_mul_of_dvd_right pN _
  have p2 : p≠2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := pN
    have : 4∣F := ⟨z*k,by rw [rep,hk]; ring⟩
    exact (by omega : ¬4∣F) this
  have pn17 : p≠17 := by
    rintro rfl
    have powD : 17∣17^(2^s) := dvd_pow_self 17 (by positivity)
    exact (by decide : ¬17∣1) ((Nat.dvd_add_iff_right powD).mpr pF)
  have pnz : p≠z := by
    rintro rfl
    obtain ⟨k,hk⟩ := pN
    exact ndz ⟨2*k,by change F=_; rw [rep,hk];ring⟩
  have base := first_edge h h.seventeen phase pF
  have ⟨p17,d17⟩ := repeated_mem h h.seventeen
  have pdiv := from_component h.perfect p17 d17 pp p2 base
  have one := simple h rfl pp p2 pdiv pn17 pnz
  have eq := exceptional h pp pdiv pm one
  subst q
  refine ⟨pN,pF,?_⟩
  intro v hv ne hit
  have ⟨vp,vn,_⟩ := Nat.mem_primeFactors.mp hv
  exact square_at_one h.perfect pp qone (pair_supply h.perfect p17 d17 vp vn ne.symm base hit) p2

private theorem high12 {n q : ℕ} (h : Data n {17,4169729} q)
    (phase : padicValNat 2 (n.factorization 17)=12) (qone : n.factorization q=1) :
    q∣(17^(2^12)+1)/(2*4169729) ∧ q∣17^(2^12)+1 ∧
    (∀v∈n.primeFactors,v≠17 → ¬q∣v^(n.factorization v)+1) := by
  apply locate h phase qone (divides_phase (by decide +kernel)) _ _ _
  · intro d
    have hd := Nat.mod_eq_zero_of_dvd d
    rw [phase_mod] at hd
    exact (by decide +kernel : (residue 17 (4169729^2) 12+1)%(4169729^2)≠0) hd
  · rw [phase_mod]
    decide +kernel
  · rw [phase_mod]
    decide +kernel

private theorem high24 {n q : ℕ} (h : Data n {17,167772161} q)
    (phase : padicValNat 2 (n.factorization 17)=24) (qone : n.factorization q=1) :
    q∣(17^(2^24)+1)/(2*167772161) ∧ q∣17^(2^24)+1 ∧
    (∀v∈n.primeFactors,v≠17 → ¬q∣v^(n.factorization v)+1) := by
  apply locate h phase qone (divides_phase (by decide +kernel)) _ _ _
  · intro d
    have hd := Nat.mod_eq_zero_of_dvd d
    rw [phase_mod] at hd
    exact (by decide +kernel : (residue 17 (167772161^2) 24+1)%(167772161^2)≠0) hd
  · rw [phase_mod]
    decide +kernel
  · rw [phase_mod]
    decide +kernel

private def clear (s k : ℕ) : Bool :=
  let p:=2^(s+1)*k+1
  decide (p%9≠5) || decide ((residue 17 p s+1)%p≠0)

private theorem large_q {s q : ℕ} (table : ∀k∈List.range 2048,clear s k=true)
    (q9 : q%9=5) (div : q∣17^(2^s)+1) (ord : 2^(s+1)∣q-1) : 2^(s+12)<q := by
  obtain ⟨k,hk⟩ := ord
  have hq : q=2^(s+1)*k+1 := by omega
  by_contra! low
  have sz : (2:ℕ)^(s+12)=2^(s+1)*2048 := by
    rw [show s+12=s+1+11 by omega,pow_add]
    rfl
  rw [sz,hq] at low
  have small : k<2048 := by
    by_contra! big
    have ge := Nat.mul_le_mul_left (2^(s+1)) big
    omega
  have cert := table k (List.mem_range.mpr small)
  have mzero := (phase_mod 17 q s).symm.trans (Nat.mod_eq_zero_of_dvd div)
  simp only [clear,←hq,q9,mzero] at cert
  contradiction

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem sieve12 : ∀k∈List.range 2048, clear 12 k=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem sieve24 : ∀k∈List.range 2048, clear 24 k=true := by decide +kernel


theorem high_phase {n z q : ℕ} (h : Data n {17,z} q) (one : n.factorization q=1)
    (mq : q∈n.primeFactors) (s : ℕ) (hs : padicValNat 2 (n.factorization 17)=s)
    (phase : (s=12 ∧ z=4169729) ∨ (s=24 ∧ z=167772161)) :
    q∣(17^(2^s)+1)/(2*z) ∧ orderOf (17:ZMod q)=2^(s+1) ∧ 2^(s+1)∣q-1 ∧ 2^(s+12)<q ∧
      (∀v∈n.primeFactors,v≠17 → ¬q∣v^(n.factorization v)+1) := by
  have qp := (Nat.mem_primeFactors.mp mq).1
  have q2 : q≠2 := by have := h.qclass; omega
  rcases phase with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨d,src,ex⟩ := high12 h hs one
    have ⟨o,c⟩ := pure_order qp q2 (Nat.add_comm .. ▸ src)
    exact ⟨d,o,c,large_q sieve12 h.qclass src c,ex⟩
  · obtain ⟨d,src,ex⟩ := high24 h hs one
    have ⟨o,c⟩ := pure_order qp q2 (Nat.add_comm .. ▸ src)
    exact ⟨d,o,c,large_q sieve24 h.qclass src c,ex⟩

end OMA.SeventeenPartners

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1.H2 := by
  intro n z q s hn ker q9 one unq mq cases
  exact OMA.SeventeenPartners.high_phase ⟨hn,ker,by simp,q9,unq⟩ one mq _ rfl cases
