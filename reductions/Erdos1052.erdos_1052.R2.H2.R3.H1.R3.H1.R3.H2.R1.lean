import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3

/-! Dyadic packing of imprimitive seed primes. The group charge generalizes
    `cubic_block_count` from #49716 and reuses its descending partition; the
    order and seed lemmas are from #54688. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R1
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ((ordCompl[2] a).divisors.erase 1).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ k K : ℕ, 2 ≤ k ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ o < 2*a, ((2^a+1).primeFactors.filter (fun p =>
        orderOf (2 : ZMod p) = o ∧ (2^Nat.clog 2 p)^k < 2*p^k)).card ≤ K

/-- Complementation in the divisors of 2a enumerates all possible proper
orders, including the empty case when the odd part equals one. -/
theorem proper_order_card {a : ℕ} (ha : 0 < a) :
    ((2*a).divisors.filter (fun o => (¬ o ∣ a) ∧ o < 2*a)).card =
      ((ordCompl[2] a).divisors.erase 1).card := by
  have ne : 2*a ≠ 0 := by omega
  have mo := Nat.ordCompl_pos 2 ha.ne'
  have parity {o : ℕ} (ho : o ∣ 2*a) : 2 ∣ (2*a)/o ↔ o ∣ a := by
    rw [Nat.dvd_div_iff_mul_dvd ho,mul_comm o 2,Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
  apply card_nbij' (fun o => (2*a)/o) (fun d => (2*a)/d)
  · intro o ho
    obtain ⟨mem,nd,lt⟩ := mem_filter.mp ho
    have div := (Nat.mem_divisors.mp mem).1
    have odd := mt (parity div).mp nd
    have da := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm.dvd_of_dvd_mul_left
        (Nat.div_dvd_of_dvd div)
    refine mem_erase.mpr ⟨?_,Nat.mem_divisors.mpr ⟨Nat.dvd_ordCompl_of_dvd_not_dvd da odd,mo.ne'⟩⟩
    intro one
    change (2*a)/o = 1 at one
    have e := Nat.div_mul_cancel div
    rw [one,one_mul] at e
    omega
  · intro d hd
    obtain ⟨dn,dm⟩ := mem_erase.mp hd
    have div := (Nat.mem_divisors.mp dm).1
    have dt := (div.trans (Nat.ordCompl_dvd a 2)).trans (dvd_mul_left a 2)
    have cd := Nat.div_dvd_of_dvd dt
    have dpos := Nat.pos_of_dvd_of_pos div mo
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨cd,ne⟩,?_,Nat.div_lt_self (by omega) (by omega)⟩
    intro bad
    have even := (parity cd).mpr bad
    rw [Nat.div_div_self dt ne] at even
    exact (Nat.not_dvd_ordCompl Nat.prime_two ha.ne') (even.trans div)
  · intro o ho
    exact Nat.div_div_self (Nat.mem_divisors.mp (mem_filter.mp ho).1).1 ne
  · intro d hd
    have div := (Nat.mem_divisors.mp (mem_erase.mp hd).2).1
    exact Nat.div_div_self ((div.trans (Nat.ordCompl_dvd a 2)).trans (dvd_mul_left a 2)) ne

/- `partition_source`, `weight_mul` and `weight_pow` are copied from #49716. The venue allows only the parent reduction import. -/
private theorem partition_source (P : Finset ℕ) (F G M : ℕ)
    (pr : ∀p∈P,p.Prime ∧ 2<p)
    (eq : F*G*(∏p∈P,(p+1))=M*(∏p∈P,p)) :
    ∃ L R : Finset ℕ, Disjoint L R ∧ L∪R=P ∧ ∃ C D : ℕ, C*D=M ∧
      F*(∏p∈L,(p+1))=C*(∏p∈L,p) ∧ G*(∏p∈R,(p+1))=D*(∏p∈R,p) := by
  classical
  induction P using Finset.strongInduction generalizing F G with
  | H P ih =>
    by_cases ne : P.Nonempty
    · let p := P.max' ne
      have pm : p∈P := P.max'_mem _
      have prime := (pr p pm).1
      have positive := prime.pos
      have last (q) (hq:q∈P) := P.le_max' q hq
      have ndiv (q) (hq:q∈P) : ¬p∣q+1 := by
        intro d
        have le := Nat.le_of_dvd (Nat.succ_pos q) d
        have lq := last q hq
        by_cases same : p=q
        · subst q
          have un := (Nat.dvd_add_right (dvd_refl p)).mp d
          exact prime.not_dvd_one un
        · have qp : q+1=p := by omega
          have po := prime.odd_of_ne_two (by have := (pr p pm).2; omega)
          have qo := (pr q hq).1.odd_of_ne_two (by have := (pr q hq).2; omega)
          obtain ⟨_,py⟩ := po
          obtain ⟨_,qy⟩ := qo
          omega
      have rhs : p∣M*(∏q∈P,q) := (dvd_prod_of_mem (fun q : ℕ=>q) pm).trans (dvd_mul_left _ _)
      rw [←eq] at rhs
      have fg : p∣F ∨ p∣G := by
        rcases prime.dvd_mul.mp rhs with h|h
        · exact prime.dvd_mul.mp h
        · obtain ⟨q,hq,d⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
          exact (ndiv q hq d).elim
      let T := P.erase p
      have smaller : T ⊂ P := erase_ssubset pm
      have sub (q) (hq:q∈T) := pr q (mem_of_mem_erase hq)
      rw [←mul_prod_erase P (fun q:ℕ=>q+1) pm,←mul_prod_erase P (fun q:ℕ=>q) pm] at eq
      rcases fg with ⟨f,hf⟩|⟨g,hg⟩
      · have next : (f*(p+1))*G*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hf] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller (f*(p+1)) G sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨insert p L,R,Finset.disjoint_insert_left.mpr ⟨r,dis⟩,?_,C,D,cd,?_,right⟩
        · rw [insert_union,un,insert_erase pm]
        · rw [prod_insert l,prod_insert l,hf]
          linear_combination p*left
      · have next : F*(g*(p+1))*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hg] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller F (g*(p+1)) sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨L,insert p R,Finset.disjoint_insert_right.mpr ⟨l,dis⟩,?_,C,D,cd,left,?_⟩
        · rw [union_insert,un,insert_erase pm]
        · rw [prod_insert r,prod_insert r,hg]
          linear_combination p*right
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      exact ⟨∅,∅,by simp,by simp,F,G,by simpa using eq,by simp,by simp⟩

private theorem weight_mul (w : ℕ → Bool) {x y : ℕ} (hx:x≠0) (hy:y≠0) :
    (x*y).primeFactorsList.countP w=x.primeFactorsList.countP w+y.primeFactorsList.countP w := by
  have p := Nat.perm_primeFactorsList_mul hx hy
  simpa [List.countP_eq_length_filter] using (p.filter w).length_eq

private theorem weight_pow (w:ℕ→Bool) {x : ℕ} (hx:x≠0) (e : ℕ) :
    (x^e).primeFactorsList.countP w=e*x.primeFactorsList.countP w := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ,weight_mul w (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]

/-- In one group of the descending partition, a factor outside the window
either uses an odd prime of the output or forces a dyadic abundancy cost. -/
private theorem group_cost {p C P Q k : ℕ} (hC : C ≠ 0) (hP : 0 < P)
    (inc : P ≤ Q) (bal : p*Q=C*P) :
    2^(if 2*p^k ≤ (2^Nat.clog 2 p)^k then 1 else 0) * P^k ≤
      2^(C.primeFactorsList.countP (fun q => decide (q ≠ 2))) * Q^k := by
  let w := fun q : ℕ => decide (q ≠ 2)
  change _ ≤ 2^(C.primeFactorsList.countP w) * Q^k
  have monotone := Nat.pow_le_pow_left inc k
  split_ifs with far
  · by_cases dirty : 0 < C.primeFactorsList.countP w
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) dirty) monotone
    · have zero : C.primeFactorsList.countP w = 0 := by omega
      have pure := Nat.eq_prime_pow_of_unique_prime_dvd (p:=2) hC (by
        intro q prime dvd
        have mem := (Nat.mem_primeFactorsList_iff_dvd hC prime).mpr dvd
        have notw := List.countP_eq_zero.mp zero q mem
        simpa [w] using notw)
      have le : p ≤ C := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left p inc).trans bal.le) hP
      have next : 2^Nat.clog 2 p ≤ C := by
        rw [pure] at le ⊢
        exact Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow le)
      have ratio := far.trans (Nat.pow_le_pow_left next k)
      rw [zero,pow_zero,one_mul,pow_one]
      have lifted := Nat.mul_le_mul_right (P^k) ratio
      rw [←mul_pow,←bal,mul_pow] at lifted
      have ppos : 0<p := by
        by_contra! z
        have zz : p=0 := by omega
        rw [zz,zero_mul] at bal
        exact (Nat.mul_ne_zero hC hP.ne') bal.symm
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos ppos : 0 < p^k)
      calc p^k*(2*P^k) = (2*p^k)*P^k := by ring
           _ ≤ _ := lifted
  · simpa using Nat.mul_le_mul (Nat.one_le_two_pow (n:=C.primeFactorsList.countP w)) monotone

/-- Split a whole list of source factors, allowing arbitrary multiplicities. -/
private theorem packed_factors (l : List ℕ) (k : ℕ) {G M : ℕ} {S : Finset ℕ}
    (hM : M ≠ 0) (pr : ∀ p ∈ S, p.Prime ∧ 2<p)
    (balance : l.prod*G*(∏ p ∈ S, (p+1))=M*(∏ p ∈ S,p)) :
    2^(l.countP (fun p => decide (2*p^k ≤ (2^Nat.clog 2 p)^k))) * (∏ p ∈ S,p)^k ≤
      2^(M.primeFactorsList.countP (fun p => decide (p ≠ 2))) * (∏ p ∈ S,(p+1))^k := by
  let w := fun p : ℕ => decide (p ≠ 2)
  let far := fun p : ℕ => decide (2*p^k ≤ (2^Nat.clog 2 p)^k)
  change 2^(l.countP far) * _ ≤ 2^(M.primeFactorsList.countP w) * _
  induction l generalizing M S with
  | nil =>
    have inc : (∏ p ∈ S,p) ≤ ∏ p ∈ S,(p+1) := prod_le_prod' fun _ _ => Nat.le_succ _
    simpa using Nat.mul_le_mul (Nat.one_le_two_pow (n:=M.primeFactorsList.countP w))
        (Nat.pow_le_pow_left inc k)
  | cons p l ih =>
    have split : p*(l.prod*G)*(∏ q ∈ S, (q+1))=M*(∏ q ∈ S,q) := by
      simpa only [List.prod_cons,mul_assoc] using balance
    obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := partition_source _ _ _ _ pr split
    have nz : C*D ≠ 0 := cd ▸ hM
    have ls : L ⊆ S := un ▸ subset_union_left
    have rs : R ⊆ S := un ▸ subset_union_right
    have leftCost := group_cost (k:=k) (left_ne_zero_of_mul nz) (prod_pos fun q hq => (pr q (ls hq)).1.pos)
       (prod_le_prod' (s:=L) (f:=fun q : ℕ => q) (g:=fun q => q+1) fun _ _ => Nat.le_succ _) left
    have rightCost := ih (right_ne_zero_of_mul nz) (fun q hq => pr q (rs hq)) right
    rw [←un,prod_union dis,prod_union dis,mul_pow,mul_pow,←cd,
        weight_mul w (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),pow_add,List.countP_cons]
    simp only [far,decide_eq_true_eq] at *
    split_ifs at * with h
    · simpa only [pow_one,pow_succ,pow_zero,one_mul,mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul leftCost rightCost
    · simpa only [pow_zero,one_mul,mul_assoc,mul_comm,mul_left_comm,add_zero] using Nat.mul_le_mul leftCost rightCost

/-- Assume 0 < a, c odd, 0 < k, every p in S prime with p ∤ 2^a·c, and the
balance σ*(2^a·c)·∏(1+p) = 2^(a+1)·c·∏p over S. Then for any list of factors
whose product divides 2^a+1, fewer than k + Ω(c) lie outside the dyadic window. -/
theorem factor_group_dyadic_exceptions {a c k : ℕ} {S : Finset ℕ}
    (l : List ℕ) (divides : l.prod ∣ 2^a+1) (ha:0<a) (hc:Odd c) (hk:0<k)
    (pr:∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (balance:(∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏p∈S,(1+p))
      = (2*(2^a*c))*(∏p∈S,p)) :
    (l.filter (fun p => decide (2*p^k ≤ (2^Nat.clog 2 p)^k))).length <
        k+c.primeFactorsList.length := by
  let K:=∏p∈c.primeFactors,(1+p^c.factorization p)
  have lower:c≤K := by
    have e:(∏p∈c.primeFactors,p^c.factorization p)=c:=Nat.prod_factorization_pow_eq_self hc.pos.ne'
    exact e ▸ prod_le_prod' (fun p (_:p∈c.primeFactors)=>by omega : ∀p∈c.primeFactors,p^c.factorization p≤1+p^c.factorization p)
  have ps (p) (hp:p∈S) : p.Prime ∧ 2<p := by
    have two: p≠2 := by rintro rfl; exact (pr 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
    exact ⟨(pr p hp).1,lt_of_le_of_ne (pr p hp).1.two_le two.symm⟩
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha hc] at balance
  have sh:(∏p∈S,(1+p))=∏p∈S,(p+1) := prod_congr rfl (fun p _=>add_comm 1 p)
  rw [sh] at balance
  change (2^a+1)*K*(∏p∈S,(p+1))=2*(2^a*c)*(∏p∈S,p) at balance
  have cap:(∏p∈S,(p+1))<2*(∏p∈S,p) := by
    have less:2^a*c<(2^a+1)*K := lt_of_lt_of_le (by nlinarith only [hc.pos] : 2^a*c<(2^a+1)*c) (Nat.mul_le_mul_left _ lower)
    have pos:0<∏p∈S,p:=prod_pos (fun p h=>(ps p h).1.pos)
    by_contra! bad
    have one:=Nat.mul_le_mul_left ((2^a+1)*K) bad
    have two:=Nat.mul_lt_mul_of_pos_right less (show 0<2*(∏p∈S,p) by positivity)
    nlinarith only [balance,one,two]
  obtain ⟨z,hz⟩ := divides
  have bal : l.prod*(z*K)*(∏p∈S,(p+1))=2*(2^a*c)*(∏p∈S,p) := by
    rwa [←mul_assoc,←hz]
  have := hc.pos
  have bound := packed_factors _ k (by positivity) ps bal
  let w := fun p : ℕ => decide (p≠2)
  let d := l.countP (fun p => decide (2*p^k ≤ (2^Nat.clog 2 p)^k))
  change 2^d * _ ≤ 2^((2*(2^a*c)).primeFactorsList.countP w) * _ at bound
  have two : (2:ℕ).primeFactorsList.countP w=0 := by simp [w,Nat.primeFactorsList_prime Nat.prime_two]
  rw [weight_mul w (by decide) (by positivity),weight_mul w (by positivity) hc.pos.ne',
      weight_pow w (by decide),two,mul_zero,zero_add,zero_add] at bound
  have strict := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left cap hk.ne')
      (by positivity : 0 < 2^(c.primeFactorsList.countP w))
  rw [mul_pow,←mul_assoc,←pow_add] at strict
  have lt := Nat.lt_of_mul_lt_mul_right (bound.trans_lt strict)
  have count := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt
  have le : c.primeFactorsList.countP w ≤ c.primeFactorsList.length := List.countP_le_length
  rw [← List.countP_eq_length_filter]
  change d < _
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3.H2 := by
  intro orders fibers c hc powerful
  obtain ⟨J, hJ⟩ := orders c hc powerful
  obtain ⟨k,K,hk,hK⟩ := fibers c hc powerful
  refine ⟨(k+c.primeFactorsList.length-1)+J*K, ?_⟩
  intro a S b u ha hcard hb pr balance reaches
  classical
  let F : ℕ := 2^a+1
  let O := (2*a).divisors.filter (fun o => (¬ o ∣ a) ∧ o < 2*a)
  let order := fun r : ℕ => orderOf (2 : ZMod r)
  let far := fun p : ℕ => 2*p^k ≤ (2^Nat.clog 2 p)^k
  let D := F.primeFactors.filter far
  let N := F.primeFactors.filter (fun p => order p ∈ O ∧ ¬ far p)
  have hD : D.card ≤ k+c.primeFactorsList.length-1 := by
    have dvd : (2^a+1).primeFactorsList.prod ∣ 2^a+1 := by
      rw [Nat.prod_primeFactorsList (by positivity)]
    have ex := factor_group_dyadic_exceptions _ dvd (by omega : 0<a) hc (by omega : 0<k) pr balance
    change (F.primeFactorsList.filter (fun p => decide (far p))).length < k+c.primeFactorsList.length at ex
    have ds : D = (F.primeFactorsList.filter (fun p => decide (far p))).toFinset := by
      ext p
      simp [D]
    rw [ds]
    exact (List.toFinset_card_le _).trans (by omega)
  have hN : N.card ≤ J*K := by
    have maps : (N : Set ℕ).MapsTo order O := fun p hp => (mem_filter.mp hp).2.1
    rw [card_eq_sum_card_fiberwise maps]
    calc (∑ o ∈ O, (N.filter (fun p => order p = o)).card) ≤ ∑ _o ∈ O, K := by
           apply sum_le_sum
           intro o ho
           have prop := (mem_filter.mp ho).2.2
           apply le_trans _ (hK a S ha hcard hb pr balance o prop)
           apply card_le_card
           intro p hp
           obtain ⟨hpn,ord⟩ := mem_filter.mp hp
           obtain ⟨hpf,_,near⟩ := mem_filter.mp hpn
           exact mem_filter.mpr ⟨hpf,ord,lt_of_not_ge near⟩
         _ = O.card*K := by simp
         _ ≤ J*K := Nat.mul_le_mul_right K ((proper_order_card (by omega : 0<a)).le.trans (hJ a S ha hcard hb pr balance))
  apply le_trans _ ((card_union_le D N).trans (Nat.add_le_add hD hN))
  apply card_le_card
  intro r hr
  obtain ⟨hs,seed,_,_,lt,_,_,_⟩ := mem_filter.mp hr
  have rp := (pr r hs).1
  have two : r ≠ 2 := by have := (mem_Icc.mp (hb hs)).1; omega
  have memF : r ∈ F.primeFactors := Nat.mem_primeFactors.mpr ⟨rp,seed,by dsimp [F]; positivity⟩
  by_cases bad : far r
  · exact mem_union_left _ (mem_filter.mpr ⟨memF,bad⟩)
  · obtain ⟨dvd,ndvd,_⟩ :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3.orderOf_two_mod_seed rp two (by omega) seed
    have ho : order r ∈ O := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd,by omega⟩,ndvd,lt⟩
    exact mem_union_right _ (mem_filter.mpr ⟨memF,ho,bad⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R1
