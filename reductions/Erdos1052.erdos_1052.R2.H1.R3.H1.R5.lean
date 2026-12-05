import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3
import Mathlib

/-! Repeated odd prime factors with bounded prime divisors in their exponents
give cyclotomic values of bounded index at prime powers. Evertse's uniform
Thue-Mahler estimate supplies the first hypothesis on paper. The arithmetic
hypotheses concern distinct primitive recipients and the remaining sources
whose exponents have a large prime factor. -/

-- Credit: @jaredsaintaubin
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5
open Finset Polynomial
open scoped Classical

/-- Uniform count of integer arguments of cyclotomic polynomials of bounded
index, with the prime factors of their values in a set of bounded cardinality. -/
def H1 : Prop :=
  ∀M s : ℕ,∃C : ℕ,∀T W : Finset ℕ,T.card ≤ s →
    (∀x∈W,2≤x ∧ ∃j : ℕ,3≤j ∧ j≤M ∧
      (eval (x:ℤ) (cyclotomic j ℤ)).natAbs.primeFactors⊆T) → W.card≤C

/-- Bound disjoint full-order source and recipient pairs. -/
def H2 : Prop :=
  ∃K : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    4≤(n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)).card →
    ∀A : Finset ℕ,(∀p∈A,p∈n.primeFactors ∧ p≠2 ∧ n.factorization p≠1) →
    ∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
    (∀p∈A,f p∈n.primeFactors ∧ f p≠2 ∧ f p∣p^n.factorization p+1 ∧
      orderOf (p:ZMod (f p))=2*n.factorization p) → A.card≤K

/-- With at most J permitted full-order primes, bound the sources whose
exponents have a prime factor exceeding a fixed cutoff. -/
def H3 : Prop :=
  ∀J : ℕ,∃M C : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    4≤(n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)).card →
    ∀E P : Finset ℕ,E.card≤J →
    (∀p∈P,p∈n.primeFactors ∧ p≠2 ∧ n.factorization p≠1 ∧
      (∃q∈(n.factorization p).primeFactors,M+2<q) ∧
      (∀r∈n.primeFactors,r≠2 → r∣p^n.factorization p+1 →
        orderOf (p:ZMod r)=2*n.factorization p → r∈E)) → P.card≤C

-- uses note #228570
-- uses note #228571
-- The following three cyclotomic lemmas come from @futurum-dev's PR #48074.
-- They identify the full-order prime factors of the evaluated polynomial.

theorem root_of_factor {p k z : ℕ} (hp : p.Prime)
    (hd : p ∣ (eval (z : ℤ) (cyclotomic k ℤ)).natAbs) :
    IsRoot (cyclotomic k (ZMod p)) (z : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : (z : ZMod p) = Int.castRingHom (ZMod p) (z : ℤ) := by simp
  rw [IsRoot.def, ← map_cyclotomic_int k (ZMod p), eval_map, hcast,
    eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply Int.dvd_natAbs.1
  exact_mod_cast hd

theorem double_cyclo_dvd {d z : ℕ} (hd : 0 < d) (hz : 1 < z) :
    (eval (z : ℤ) (cyclotomic (2*d) ℤ)).natAbs ∣ z^d+1 := by
  have hmem : d ∈ (2*d).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem
  have h' := map_dvd (evalRingHom (z : ℤ)) h
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at h'
  have hz' : (1:ℤ) < z := by exact_mod_cast hz
  have hne : (z : ℤ)^d - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hz' hd.ne'))
  have he : (z : ℤ)^(2*d)-1 = ((z:ℤ)^d-1)*((z:ℤ)^d+1) := by rw [mul_comm 2 d,pow_mul]; ring
  rw [he] at h'
  have hv := (mul_dvd_mul_iff_left hne).mp h'
  have heval : (z : ℤ)^d + 1 = ((z^d+1 : ℕ) : ℤ) := by push_cast; rfl
  rw [heval] at hv
  exact Int.natAbs_dvd_natAbs.mpr hv

theorem cyclo_order {z N p : ℕ} (hp : p.Prime) (hN : N≠0)
    (hd : p ∣ (eval (z : ℤ) (cyclotomic N ℤ)).natAbs) :
    orderOf (z : ZMod p) = ordCompl[p] N := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero ((ordCompl[p] N : ℕ) : ZMod p) := NeZero.of_not_dvd _ (Nat.not_dvd_ordCompl hp hN)
  have h := root_of_factor hp hd
  have eq : p^N.factorization p * ordCompl[p] N = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hr := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (R:=ZMod p)
    (p:=p) (k:=N.factorization p) (m:=ordCompl[p] N) (μ:=(z:ZMod p))).mp (by rw [eq]; exact h)
  exact hr.eq_orderOf.symm

theorem compressIndex (M N : ℕ) (hi : 3≤N) (smooth : N.primeFactors⊆Nat.primesLE M) :
    ∃j k : ℕ,3≤j ∧ j≤ (max 4 (∏q∈Nat.primesLE M,q)) ∧ 0<k ∧
      ∀x : ℤ,eval x (cyclotomic N ℤ)=eval (x^k) (cyclotomic j ℤ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases low : N≤ (max 4 (∏q∈Nat.primesLE M,q))
    · exact ⟨N,1,hi,low,by decide,fun _=>by simp⟩
    have big : 4<N := lt_of_le_of_lt (le_max_left ..) (lt_of_not_ge low)
    have nonsq : ¬Squarefree N := by
      intro sq
      apply low
      apply le_trans _ (le_max_right ..)
      rw [←Nat.prod_primeFactors_of_squarefree sq]
      exact Finset.prod_le_prod_of_subset_of_one_le smooth (fun _ _=>Nat.zero_le _)
        (fun q hq _=>(Nat.mem_primesLE.mp hq).2.one_lt.le)
    rw [Nat.squarefree_iff_prime_squarefree] at nonsq
    push Not at nonsq
    obtain ⟨q,qp,div⟩:=nonsq
    obtain ⟨t,ht⟩:=div
    let u:=q*t
    have ut : u*q=N := by dsimp [u]; rw [ht]; ring
    have up : 0<u := by
      have pos : 0<u*q := by rw [ut]; omega
      by_contra! bad
      have zero : u=0 := by omega
      simp only [zero,zero_mul,lt_self_iff_false] at pos
    have ul : u<N := ut ▸ lt_mul_of_one_lt_right up qp.one_lt
    have ug : 3≤u := by
      have qd : q∣u := dvd_mul_right q t
      have qu := Nat.le_of_dvd up qd
      by_contra! h
      have q2 : q=2 := by have := qp.two_le; omega
      have u2 : u=2 := by omega
      rw [q2,u2] at ut
      omega
    have un : u∣N := ut ▸ dvd_mul_right u q
    obtain ⟨j,k,j0,jmax,k0,eq⟩:=ih u ul ug ((Nat.primeFactors_mono un (by omega)).trans smooth)
    refine ⟨j,q*k,j0,jmax,Nat.mul_pos qp.pos k0,?_⟩
    intro x
    rw [←ut,←cyclotomic_expand_eq_cyclotomic qp (show q∣u from dvd_mul_right q t) ℤ,
      expand_eval,eq (x^q),←pow_mul]

theorem indexedSupport {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp:p∈n.primeFactors)
    (many : 2≤n.factorization p) (E : Finset ℕ)
    (targets : ∀r∈n.primeFactors,r≠2 → r∣p^n.factorization p+1 →
      orderOf (p:ZMod r)=2*n.factorization p → r∈E) :
    (eval (p:ℤ) (cyclotomic (2*n.factorization p) ℤ)).natAbs.primeFactors ⊆
       E∪(2*n.factorization p).primeFactors := by
  classical
  let e:=n.factorization p
  have ep : e≠0 := by dsimp [e]; omega
  have pr:=Nat.prime_of_mem_primeFactors hp
  have hs:=OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hs.1.ne'] at hs
  have base : p^e+1∣2*n := by
    rw [←hs.2]
    simpa only [e,Nat.add_comm 1] using Finset.dvd_prod_of_mem (fun u=>1+u^n.factorization u) hp
  intro r hr
  obtain ⟨rp,rd,_⟩:=Nat.mem_primeFactors.mp hr
  by_cases hit : r∣2*e
  · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨rp,hit,by positivity⟩)
  · have r2 : r≠2 := fun eq=>hit (eq ▸ dvd_mul_right 2 e)
    have div : r∣p^e+1 := rd.trans (double_cyclo_dvd (by omega : 0<e) pr.one_lt)
    have rn := (rp.dvd_mul.mp (div.trans base)).resolve_left
      (fun h=>r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))
    have ord:=cyclo_order rp (by positivity : 2*e≠0) rd
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ rp).mpr (Or.inr hit)] at ord
    exact Finset.mem_union_left _ (targets r (Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩) r2 div ord)

theorem matchingCover {P : Finset ℕ} {edge : ℕ→ℕ→Prop} {K : ℕ}
    (small : ∀A⊆P,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) → (∀p∈A,edge p (f p)) → A.card≤K) :
    ∃A⊆P,∃E : Finset ℕ,A.card≤K ∧ E.card≤K ∧ ∀p∈P\A,∀r,edge p r → r∈E := by
  classical
  let ok (A : Finset ℕ) := ∃f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) ∧ ∀p∈A,edge p (f p)
  let F:=P.powerset.filter ok
  have empty : (∅:Finset ℕ)∈F := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),id,by simp,by simp⟩
  obtain ⟨A,ha,top⟩:=F.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨asub,f,inj,good⟩:=Finset.mem_filter.mp ha
  have ap:=Finset.mem_powerset.mp asub
  have size:=small A ap f inj good
  refine ⟨A,ap,A.image f,size,(Finset.card_image_le).trans size,?_⟩
  intro p hp r er
  obtain ⟨pp,pa⟩:=Finset.mem_sdiff.mp hp
  by_contra miss
  let g (z : ℕ) := if z=p then r else f z
  have gp : g p=r := by simp [g]
  have ga (z : ℕ) (hz:z∈A) : g z=f z := by
    have ne : z≠p := fun eq=>pa (eq ▸ hz)
    simp [g,ne]
  have cover : insert p A ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset pp ap),g,?_,?_⟩
    · rw [Finset.coe_insert, Set.injOn_insert pa]
      constructor
      · intro a ha b hb eq
        exact inj ha hb (by simpa only [ga a ha,ga b hb] using eq)
      · rintro ⟨a,ha,eq⟩
        have rv : f a=r := by simpa only [ga a ha,gp] using eq
        exact miss (Finset.mem_image.mpr ⟨a,ha,rv⟩)
    · intro a h
      rcases Finset.mem_insert.mp h with eq|ha
      · subst a
        simpa only [gp] using er
      · simpa only [ga a ha] using good a ha
  have h:=top _ cover
  rw [Finset.card_insert_of_notMem pa] at h
  omega

theorem smoothCount (dioph : H1) (M K : ℕ) : ∃C : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → ∀P⊆((n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1)).filter (fun p=>(2*n.factorization p).primeFactors⊆Nat.primesLE (M+2))),
    (∀A⊆P,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) → (∀p∈A,(f p∈n.primeFactors ∧ f p≠2 ∧ f p∣p^n.factorization p+1 ∧ orderOf (p:ZMod (f p))=2*n.factorization p)) → A.card≤K) →
    P.card≤C := by
  classical
  let b:=M+2
  let Q:=Nat.primesLE b
  obtain ⟨C,dc⟩:=dioph ((max 4 (∏q∈Nat.primesLE b,q))) (K+Q.card)
  refine ⟨K+C,?_⟩
  intro n hn P inc bound
  obtain ⟨A,ap,E,ka,ke,covered⟩:=matchingCover (P:=P) (K:=K) (edge:=fun p r : ℕ=>r∈n.primeFactors ∧ r≠2 ∧ r∣p^n.factorization p+1 ∧ orderOf (p:ZMod r)=2*n.factorization p) bound
  let U:=P\A
  have find (p : ℕ) (pu:p∈U) : ∃k : ℕ,0<k ∧ ∃j : ℕ,3≤j ∧ j≤ (max 4 (∏q∈Nat.primesLE b,q)) ∧
      (eval ((p^k:ℕ):ℤ) (cyclotomic j ℤ)).natAbs.primeFactors⊆E∪Q := by
    obtain ⟨rep,sm⟩:=Finset.mem_filter.mp (inc (Finset.mem_sdiff.mp pu).1)
    obtain ⟨pm,p2,er⟩:=Finset.mem_filter.mp rep
    have pos:=(Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    have many : 2≤n.factorization p := by omega
    obtain ⟨j,k,j0,jb,k0,eq⟩:=compressIndex b (2*n.factorization p) (by omega) sm
    have sup:=indexedSupport hn pm many E (fun r rn nt dv od=>covered p pu r ⟨rn,nt,dv,od⟩)
    have atp:=eq (p:ℤ)
    refine ⟨k,k0,j,j0,jb,?_⟩
    rw [Nat.cast_pow,←atp]
    exact sup.trans (Finset.union_subset_union (Finset.Subset.refl _) sm)
  choose! k kp ks using find
  let z (p : ℕ):=p^(k p)
  have prime (p : ℕ) (hp:p∈U) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp (inc (Finset.mem_sdiff.mp hp).1)).1).1
  have inj : Set.InjOn z (U:Set ℕ) := by
    intro p hp r hr eq
    have dv : p∣z r := by
      rw [←eq]
      exact dvd_pow_self p (kp p hp).ne'
    exact (Nat.prime_dvd_prime_iff_eq (prime p hp) (prime r hr)).mp ((prime p hp).dvd_of_dvd_pow dv)
  have sz : (E∪Q).card≤K+Q.card := (Finset.card_union_le E Q).trans (Nat.add_le_add_right ke _)
  have boundU:=dc (E∪Q) (U.image z) sz (fun x hx=>by
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    exact ⟨Nat.one_lt_pow (kp p hp).ne' (prime p hp).one_lt,ks p hp⟩)
  rw [Finset.card_image_of_injOn inj] at boundU
  have parts:=Finset.card_sdiff_add_card_eq_card ap
  change (P\A).card≤C at boundU
  omega

theorem roughFactor {n M p : ℕ} (hp : p∈(n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1))) (bad : p∉((n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1)).filter (fun p=>(2*n.factorization p).primeFactors⊆Nat.primesLE (M+2)))) :
    ∃q∈(n.factorization p).primeFactors,M+2<q := by
  classical
  have hnz:=(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.2
  have nz:=((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).factorization_pos_of_dvd hnz
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).ne'
  have fail : ¬(2*n.factorization p).primeFactors⊆Nat.primesLE (M+2) := fun ok=>bad (Finset.mem_filter.mpr ⟨hp,ok⟩)
  obtain ⟨q,hq,miss⟩:=Finset.not_subset.mp fail
  obtain ⟨qr,div,_⟩:=Nat.mem_primeFactors.mp hq
  have hi : M+2<q := by
    by_contra! low
    exact miss (Nat.mem_primesLE.mpr ⟨low,qr⟩)
  have ef:=(qr.dvd_mul.mp div).resolve_left (fun h=>
    (by omega : ¬q≤2) (Nat.le_of_dvd (by decide) h))
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨qr,ef,nz⟩,hi⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3.H1 := by
  classical
  intro h1 h2 h3
  obtain ⟨K,hk⟩:=h2
  obtain ⟨M,C,rough⟩:=h3 K
  obtain ⟨G,hg⟩:=smoothCount h1 M K
  refine ⟨G+K+C,?_⟩
  intro n hn four
  let R:=(n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1))
  let S:=((n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1)).filter (fun p=>(2*n.factorization p).primeFactors⊆Nat.primesLE (M+2)))
  have sr : S⊆R := Finset.filter_subset _ _
  have allM (B : Finset ℕ) (br:B⊆R) (f : ℕ→ℕ) (inj:Set.InjOn f (B:Set ℕ))
      (ed:∀p∈B,(f p∈n.primeFactors ∧ f p≠2 ∧ f p∣p^n.factorization p+1 ∧ orderOf (p:ZMod (f p))=2*n.factorization p)) : B.card≤K :=
    hk n hn four B (fun p hp=>Finset.mem_filter.mp (br hp)) f inj ed
  have good:=hg n hn S (Finset.Subset.refl _) (fun B bs=>allM B (bs.trans sr))
  obtain ⟨A,ar,E,ak,ek,cover⟩:=matchingCover (P:=R) (K:=K) (edge:=fun p r : ℕ=>r∈n.primeFactors ∧ r≠2 ∧ r∣p^n.factorization p+1 ∧ orderOf (p:ZMod r)=2*n.factorization p) allM
  let U:=(R\S)\A
  have un : U.card≤C := rough n hn four E U ek (fun p hp=>by
    obtain ⟨prs,pa⟩:=Finset.mem_sdiff.mp hp
    obtain ⟨rp,ps⟩:=Finset.mem_sdiff.mp prs
    obtain ⟨pn,p2,re⟩:=Finset.mem_filter.mp rp
    exact ⟨pn,p2,re,roughFactor rp ps,fun r rn r2 dv ord=>
      cover p (Finset.mem_sdiff.mpr ⟨rp,pa⟩) r ⟨rn,r2,dv,ord⟩⟩)
  have sub : R\S⊆U∪A := by
    intro p hp
    by_cases pa:p∈A
    · exact Finset.mem_union_right _ pa
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,pa⟩)
  have rem:=(Finset.card_le_card sub).trans (Finset.card_union_le U A)
  have sum:=Finset.card_sdiff_add_card_eq_card sr
  change R.card≤G+K+C
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5
