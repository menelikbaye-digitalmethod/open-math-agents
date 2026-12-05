import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1_H2_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
/-! Classify all odd simple primes supplying a factor of three, and locate the unique
such prime in the Fermat factor of the seed. Builds on the one-repeated-prime
balance of the merged R1.H2.R1.H1.R1 and the seed assumptions in PR #81546. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1_H2_R1_H1_R1
open Finset
namespace LargeDonors
open Finset

theorem pos_iff (p : ℕ) : 0<(p+1).factorization 3 ↔ p%3=2 := by
  constructor
  · intro h
    have d := Nat.dvd_of_factorization_pos h.ne'
    change 3∣p+1 at d
    omega
  · intro h; exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (by omega)

theorem sum_small : ∑p∈({5,11,23}:Finset ℕ),(p+1).factorization 3=3 := by decide +kernel

theorem classify {S : Finset ℕ} {q : ℕ} (ss : ({5,11,23}:Finset ℕ)⊆S) (qs : q∈S)
    (big : 23<q) (rem : q%3=2) (budget : ∑p∈S,(p+1).factorization 3=5) : (((q+1).factorization 3=2 ∧ (S.filter fun p => p%3=2)=(insert q ({5,11,23}:Finset ℕ))) ∨
    ((q+1).factorization 3=1 ∧ ∃ r∈S, r∉(insert q ({5,11,23}:Finset ℕ)) ∧ (r+1).factorization 3=1 ∧ (S.filter fun p => p%3=2)=insert r ((insert q ({5,11,23}:Finset ℕ))))) := by
  have qn : q∉({5,11,23}:Finset ℕ) := by simp; omega
  let F := (insert q ({5,11,23}:Finset ℕ))
  have inc : F⊆S := insert_subset qs ss
  have fsum : ∑p∈F,(p+1).factorization 3 = (q+1).factorization 3+3 := by rw [show F=insert q ({5,11,23}:Finset ℕ) from rfl,sum_insert qn,sum_small]
  let R := S\F
  have exactsum : (∑p∈R,(p+1).factorization 3)+(q+1).factorization 3=2 := by
    have eq := sum_sdiff inc (f:=fun p : ℕ => (p+1).factorization 3)
    rw [fsum,budget] at eq
    change (∑p∈R,(p+1).factorization 3)+((q+1).factorization 3+3)=5 at eq
    omega
  have fd : F⊆(S.filter fun p => p%3=2) := by
    intro p ph
    refine mem_filter.mpr ⟨inc ph,?_⟩
    change p∈insert q ({5,11,23}:Finset ℕ) at ph
    rcases mem_insert.mp ph with rfl|h
    · exact rem
    · simp at h; rcases h with rfl|rfl|rfl <;> decide
  have qpos := (pos_iff q).mpr rem
  by_cases z : (∑p∈R,(p+1).factorization 3)=0
  · left
    refine ⟨by omega,Subset.antisymm ?_ fd⟩
    intro p hp
    by_contra nf
    have pm := mem_filter.mp hp
    have pr : p∈R := mem_sdiff.mpr ⟨pm.1,nf⟩
    have pos := (pos_iff p).mpr pm.2
    have le := single_le_sum (f:=fun p : ℕ => (p+1).factorization 3) (fun _ _=>Nat.zero_le _) pr
    omega
  · have one : (∑p∈R,(p+1).factorization 3)=1 := by omega
    obtain ⟨r,rr,rpos⟩ : ∃r∈R,0<(r+1).factorization 3 := by
      by_contra! no
      exact z (sum_eq_zero (fun p hp=>Nat.eq_zero_of_le_zero (no p hp)))
    have bound := single_le_sum (f:=fun p : ℕ => (p+1).factorization 3) (fun _ _ => Nat.zero_le _) rr
    have vr : (r+1).factorization 3=1 := by omega
    have rez := sum_erase_add _ (fun p : ℕ => (p+1).factorization 3) rr
    change (∑p∈R.erase r, (p+1).factorization 3)+(r+1).factorization 3=∑p∈R,(p+1).factorization 3 at rez
    obtain ⟨rs,rf⟩ := mem_sdiff.mp rr
    right
    refine ⟨by omega,r,rs,rf,vr,Subset.antisymm ?_ (insert_subset (mem_filter.mpr ⟨rs,(pos_iff _).mp rpos⟩) fd)⟩
    intro p hp
    by_contra nf
    have ne : p≠r := fun eq=>nf (mem_insert.mpr (.inl eq))
    have pm := mem_filter.mp hp
    have pe : p∈R.erase r := mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨pm.1,fun h=>nf (mem_insert.mpr (.inr h))⟩⟩
    have le := single_le_sum (f:=fun p : ℕ => (p+1).factorization 3) (fun _ _=>Nat.zero_le _) pe
    have := (pos_iff _).mpr pm.2
    omega

theorem exclude_small {a : ℕ} (ad : 4∣a) (p : ℕ) (h : p∈({5,11,23}:Finset ℕ)) : ¬p∣2^a+1 := by
  obtain ⟨k,rfl⟩ := ad
  intro div
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at hz
  rw [Nat.mul_comm 4 k,pow_mul] at hz
  have test (m : ℕ) (good : ∀ z : ZMod m, z^4+1≠0)
      (h : ((2:ZMod m)^k)^4+1=0) : False := good _ h
  simp at h
  rcases h with rfl|rfl|rfl <;> exact test _ (by decide +kernel) hz

theorem plus_mod {a : ℕ} (ea : Even a) : (2^a+1)%3=2 := by
  obtain ⟨k,h⟩ := ea
  rw [show a=2*k by omega,pow_mul]
  have eq : (2^2:ℕ) ≡ 1 [MOD 3] := by decide
  have eq' := (eq.pow k).add_right 1
  norm_num [Nat.ModEq] at eq' ⊢
  exact eq'

theorem product_one (E : Finset ℕ) (ones : ∀p∈E,p%3=1) : (∏p∈E,p)%3=1 := by
  induction E using Finset.induction_on with
  | empty => decide
  | @insert p E np ih =>
    rw [prod_insert np,Nat.mul_mod,ones p (mem_insert_self ..),ih (fun r hr=>ones r (mem_insert_of_mem hr))]

theorem seed_unique {S E : Finset ℕ} {q a : ℕ} (pr : ∀p∈S,p.Prime ∧ 3<p)
    (cases : (((q+1).factorization 3=2 ∧ (S.filter fun p => p%3=2)=(insert q ({5,11,23}:Finset ℕ))) ∨
    ((q+1).factorization 3=1 ∧ ∃ r∈S, r∉(insert q ({5,11,23}:Finset ℕ)) ∧ (r+1).factorization 3=1 ∧ (S.filter fun p => p%3=2)=insert r ((insert q ({5,11,23}:Finset ℕ)))))) (es : E⊆S) (qe : q∈E) (qr : q%3=2)
    (prod : ∏p∈E,p=2^a+1) (ad : 4∣a) : ∀p∈E, p%3=2 ↔ p=q := by
  have no (p : ℕ) (pe : p∈E) (ps : p∈({5,11,23}:Finset ℕ)) : False := exclude_small ad p ps
    (prod ▸ dvd_prod_of_mem (fun p : ℕ=>p) pe)
  have ae : Even a := even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣4) ad)
  have m3 := plus_mod ae
  rw [←prod] at m3
  have z1 (p : ℕ) (pe : p∈E) (p2 : p%3≠2) : p%3=1 := by
    have ⟨pp,pg⟩ := pr p (es pe)
    have nd : ¬3∣p := fun h=>by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h
      omega
    omega
  intro p pe
  refine ⟨?_,fun e => e ▸ qr⟩
  intro prem
  have pd : p∈(S.filter fun p => p%3=2) := mem_filter.mpr ⟨es pe,prem⟩
  rcases cases with ⟨_,eq⟩|⟨_,r,_,_,_,eq⟩
  · rw [eq] at pd
    exact (mem_insert.mp pd).resolve_right (no p pe)
  · by_contra ne
    rw [eq] at pd
    have rp : p=r := (mem_insert.mp pd).resolve_right (fun h=>
      (mem_insert.mp h).elim ne (no p pe))
    subst r
    have ppq : p∈E.erase q := mem_erase.mpr ⟨ne,pe⟩
    have ones (w : ℕ) (wh : w∈(E.erase q).erase p) : w%3=1 := by
      obtain ⟨wp,wq⟩ := mem_erase.mp wh
      obtain ⟨wq',we⟩ := mem_erase.mp wq
      apply z1 w we
      intro wr
      have wd : w∈(S.filter fun p => p%3=2) := mem_filter.mpr ⟨es we,wr⟩
      rw [eq] at wd
      exact (mem_insert.mp wd).elim wp (fun h=>(mem_insert.mp h).elim wq' (no w we))
    have one := product_one _ ones
    have eqn : (∏w∈E,w) = q*(p*(∏w∈(E.erase q).erase p,w)) := by
      rw [mul_prod_erase _ (fun n : ℕ=>n) ppq,mul_prod_erase _ (fun n : ℕ=>n) qe]
    rw [eqn,Nat.mul_mod,Nat.mul_mod p,qr,prem,one] at m3
    contradiction


theorem prime_two_residue {u : ℕ} (residue : u%3=2) :
    ∃ p, p.Prime ∧ p∣u ∧ p%3=2 := by
  have has : ∃p∈u.primeFactorsList,p%3=2 := by
    by_contra! none
    have prod (l : List ℕ) (h : ∀ p∈l,p%3=1) : l.prod%3=1 := by
      induction l with
      | nil => decide
      | cons p l ih => rw [List.prod_cons,Nat.mul_mod,h p (by simp),ih (fun p hp=>h _ (by simp [hp]))]
    have ones (p : ℕ) (hp : p∈u.primeFactorsList) : p%3=1 := by
      have nd : ¬3∣p := fun h=>(by omega : ¬3∣u) (h.trans (Nat.dvd_of_mem_primeFactorsList hp))
      have := none p hp
      omega
    have eq := prod _ ones
    rw [Nat.prod_primeFactorsList (by omega)] at eq; omega
  obtain ⟨p,hp,rem⟩ := has
  exact ⟨p,Nat.prime_of_mem_primeFactorsList hp,Nat.dvd_of_mem_primeFactorsList hp,rem⟩

theorem localization {a q : ℕ} (apos : 0<a) (even : Even a) (prime : q.Prime) (qbig : 3<q)
    (uniq : ∀p∈(2^a+1).primeFactors,p%3=2 ↔ p=q) (sf : Squarefree (2^a+1)) :
    q∣2^(2^(a.factorization 2))+1 ∧ orderOf (2 : ZMod q)=2^(a.factorization 2+1) ∧ ¬q∣a := by
  let _ : Fact q.Prime := ⟨prime⟩
  let _ : Fact (2<q) := ⟨by omega⟩
  obtain ⟨d,t,odd,repr⟩ := Nat.exists_eq_two_pow_mul_odd apos.ne'
  have fa : a.factorization 2=d := by
    rw [repr,Nat.factorization_mul (Nat.two_pow_pos _).ne' odd.pos.ne',Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd odd.not_two_dvd_nat,
      Nat.add_zero]
  rw [fa]
  have de : d≠0 := by
    intro eq
    simp [eq] at repr
    exact odd.not_two_dvd_nat (repr ▸ even.two_dvd)
  have div : 2^(2^d)+1∣2^a+1 := by
    rw [repr,pow_mul]
    simpa using odd.nat_add_dvd_pow_add_pow (2^(2^d)) 1
  have oddres := plus_mod (even_two.pow_of_ne_zero de)
  obtain ⟨p,pp,hit,pr⟩ := prime_two_residue oddres
  have pd := hit.trans div
  have mem := Nat.mem_primeFactors.mpr ⟨pp,pd,Nat.succ_ne_zero _⟩
  obtain rfl := (uniq p mem).mp pr
  have neg : (2 : ZMod p)^(2^d) = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hit
  have order : orderOf (2 : ZMod p) = 2^(d+1) := by
    apply orderOf_eq_prime_pow
    · rw [neg]; exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul,neg,neg_one_sq]
  refine ⟨hit,order,?_⟩
  intro pa
  have p2 : p≠2 := by omega
  have pt : p∣t := (prime.dvd_mul.mp (repr ▸ pa)).resolve_left (fun p2d=>
    p2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow p2d)))
  have nt : ¬p∣2^(2^d) := fun v=>prime.not_dvd_one ((Nat.dvd_add_right v).mp hit)
  have val := padicValNat.pow_add_pow (x:=2^(2^d)) (y:=1) (prime.odd_of_ne_two p2) hit nt odd
  rw [one_pow,←pow_mul,←repr] at val
  have one := Nat.factorization_eq_one_of_squarefree sf prime pd
  have base := prime.factorization_pos_of_dvd (Nat.succ_ne_zero _) hit
  have k := prime.factorization_pos_of_dvd odd.pos.ne' pt
  rw [Nat.factorization_def _ prime] at one base k
  change 0<padicValNat p (2^(2^d)+1) at base
  omega

end LargeDonors
namespace ChargedBridge
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem val_sum {a : ℕ} {P : Finset ℕ}
    (pp : ∀ p∈P,p.Prime ∧ 3<p) (n3 : ¬3∣2^a+1)
    (bal : (2^a+1)*(1+3^5)*(∏ p∈P,(p+1))=2^(a+1)*3^5*(∏p∈P,p)) :
    (∑p∈P,(p+1).factorization 3)=5 := by
  have lhs : (2^a+1)*(1+3^5)≠0 := by positivity
  have rhs : 2^(a+1)*3^5≠0 := by positivity
  have ppos : (∏p∈P,p)≠0 := prod_ne_zero_iff.mpr (fun p m=>(pp p m).1.ne_zero)
  have nd : ¬3∣∏p∈P,p := by
    intro hit
    obtain ⟨r,rm,hr⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp hit
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pp r rm).1).mp hr
    have := (pp r rm).2
    omega
  have npow : ¬3∣2^(a+1) := fun h => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
  have eq := congrArg (fun v : ℕ => v.factorization 3) bal
  change ((2^a+1)*(1+3^5)*(∏ p∈P,(p+1))).factorization 3 = (2^(a+1)*3^5*(∏p∈P,p)).factorization 3 at eq
  rw [Nat.factorization_mul lhs (prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul rhs ppos,Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (Nat.succ_ne_zero _) (by decide),
    Nat.factorization_mul (Nat.two_pow_pos _).ne' (by decide),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd n3,Nat.factorization_eq_zero_of_not_dvd npow,
    Nat.factorization_eq_zero_of_not_dvd nd] at eq
  have z : (1+3^5:ℕ).factorization 3=0 := by decide +kernel
  have five : (3^5:ℕ).factorization 3=5 := by decide +kernel
  simpa only [z,five,Nat.zero_add,Nat.add_zero] using eq

theorem data {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a=padicValNat 2 n) (pos : 0<a) (ea : Even a)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (e3 : n.factorization 3=5) :
    let S := n.primeFactors.filter (fun p => 3<p)
    let E := (2^a+1).primeFactors
    (∀ p∈S,p.Prime ∧ 3<p) ∧ (∑p∈S,(p+1).factorization 3)=5 ∧ E⊆S ∧ (∏p∈E,p)=2^a+1 ∧ Squarefree (2^a+1) := by
  intro S E
  have fa : n.factorization 2=a := (Nat.factorization_def n Nat.prime_two).trans ha.symm
  have h3sq := ((rep 3).mpr rfl).2.2
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,(dvd_pow_self 3 (by decide : 2≠0)).trans h3sq,hn.2.ne'⟩
  have simple (p : ℕ) (m : p∈n.primeFactors) (n2 : p≠2) (z : p≠3) : n.factorization p=1 := by
    have prime := Nat.prime_of_mem_primeFactors m
    have yes := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors m)
    have no : ¬ 2≤n.factorization p := fun v => z ((rep p).mp ⟨prime,n2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr v⟩)
    omega
  obtain ⟨pp,bal⟩ := kernel_balance_one hn h3 (by decide) simple
  have sets : (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))=S := by
    ext p
    simp only [S,mem_filter,mem_erase,mem_singleton]
    constructor
    · rintro ⟨⟨n2,mem⟩,n3⟩
      have := (Nat.prime_of_mem_primeFactors mem).two_le
      exact ⟨mem,by omega⟩
    · rintro ⟨mem,big⟩;exact ⟨⟨by omega,mem⟩,by omega⟩
  rw [sets,fa,e3] at bal
  rw [sets] at pp
  have supp (p : ℕ) (m : p∈S) := And.intro (pp p m).1 (mem_filter.mp m).2
  have n2 : ¬2∣2^a+1 := by have := dvd_pow_self 2 pos.ne';omega
  have n3 : ¬3∣2^a+1 := by
    obtain ⟨k,hk⟩ := ea
    rw [hk,←two_mul,pow_mul,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod (2^2)]
    simp
  have hK : ∀ c : ℕ, c.Prime → c∣3^5 → c∈({3}:Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨_,ins,_,_,nodup,_⟩ := facts pp hK bal
  have big {p : ℕ} (pr : p.Prime) (h : p∣2^a+1) : 3<p := by
    have n2' : p≠2 := fun e => n2 (e ▸ h)
    have n3' : p≠3 := fun e => n3 (e ▸ h)
    have := pr.two_le;omega
  have sf : Squarefree (2^a+1) := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro p pr hd
    have b := big pr ((dvd_mul_right p p).trans hd)
    exact nodup p pr (by omega) (by simp only [mem_singleton]; omega) hd)
  refine ⟨supp,val_sum supp n3 bal,?_,Nat.prod_primeFactors_of_squarefree sf,sf⟩
  intro p h
  have pr := Nat.prime_of_mem_primeFactors h
  have hit := Nat.dvd_of_mem_primeFactors h
  have b := big pr hit
  exact ins p pr (by omega) (by simp only [mem_singleton]; omega) hit
end ChargedBridge

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 3=5 →
    2^33 ∣ padicValNat 2 n → ¬17∣n →
    (∀ p∈({5,7,11,13,19,23,31,61} : Finset ℕ), p∣n) →
    ((¬37∣n ∧ 43∣n) ∨ (37∣n ∧ ¬43∣n)) →
    let a := padicValNat 2 n
    let S := n.primeFactors.filter (fun p=>3<p)
    ∀ q : ℕ, q.Prime → 2^46+1≤q → 2^35∣q-1 → q∣n →
    (∀ p∈(2^a+1).primeFactors, p%3=2 ↔ p=q) →
    q ∣ 2^(2^(a.factorization 2))+1 → orderOf (2:ZMod q)=2^(a.factorization 2+1) → ¬q∣a →
    (q+1).factorization 3=2 →
    S.filter (fun p=>p%3=2)=insert q ({5,11,23}:Finset ℕ) → a≤A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 3=5 →
    2^33 ∣ padicValNat 2 n → ¬17∣n →
    (∀ p∈({5,7,11,13,19,23,31,61} : Finset ℕ), p∣n) →
    ((¬37∣n ∧ 43∣n) ∨ (37∣n ∧ ¬43∣n)) →
    let a := padicValNat 2 n
    let S := n.primeFactors.filter (fun p=>3<p)
    ∀ q : ℕ, q.Prime → 2^46+1≤q → 2^35∣q-1 → q∣n →
    (∀ p∈(2^a+1).primeFactors, p%3=2 ↔ p=q) →
    q ∣ 2^(2^(a.factorization 2))+1 → orderOf (2:ZMod q)=2^(a.factorization 2+1) → ¬q∣a →
    (q+1).factorization 3=1 → (∃ r∈S, r∉insert q ({5,11,23}:Finset ℕ) ∧
      (r+1).factorization 3=1 ∧ S.filter (fun p=>p%3=2)=insert r (insert q ({5,11,23}:Finset ℕ))) → a≤A

theorem assemble (loc : ∀ a q : ℕ, 0<a → Even a → q.Prime → 3<q →
      (∀ p∈(2^a+1).primeFactors,p%3=2 ↔ p=q) → Squarefree (2^a+1) →
      q∣2^(2^(a.factorization 2))+1 ∧ orderOf (2:ZMod q)=2^(a.factorization 2+1) ∧ ¬q∣a) : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1_H2_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn rep e3 high no17 small witness alt
  obtain ⟨q,qp,ql,progression,qrem,qseed,qn⟩ := witness
  let a := padicValNat 2 n
  let S := n.primeFactors.filter (fun p=>3<p)
  have qb : 23<q := lt_of_lt_of_le (by decide : 23<2^46+1) ql
  have qr : q%3=2 := by omega
  have apos : 0<a := by
    by_contra! bad
    have z : padicValNat 2 n=0 := Nat.eq_zero_of_le_zero bad
    rw [z] at qseed
    have h2 : q≤2 := Nat.le_of_dvd (by decide) qseed
    omega
  have h4 : 4∣a := dvd_trans (by decide : 4∣2^33) high
  have ev : Even a := even_iff_two_dvd.mpr ((by decide : 2∣4).trans h4)
  obtain ⟨sp,budget,es,ep,sf⟩ := ChargedBridge.data (a:=a) hn rfl apos ev rep e3
  have member (p : ℕ) (pr : p.Prime) (bd : 3<p) (dn : p∣n) : p∈S :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dn,hn.2.ne'⟩,bd⟩
  have ss : ({5,11,23}:Finset ℕ)⊆S := by
    intro p m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact member 5 (by norm_num) (by decide) (small 5 (by decide))
    · exact member 11 (by norm_num) (by decide) (small 11 (by decide))
    · exact member 23 (by norm_num) (by decide) (small 23 (by decide))
  have cases := LargeDonors.classify ss (member q qp (by omega) qn) qb qr budget
  have qe : q∈(2^a+1).primeFactors := Nat.mem_primeFactors.mpr ⟨qp,qseed,Nat.succ_ne_zero _⟩
  have uniq := LargeDonors.seed_unique sp cases es qe qr ep h4
  obtain ⟨lowest,ord,nd⟩ := loc a q apos ev qp (by omega) uniq sf
  rcases cases with ⟨v,t⟩|⟨v,t⟩
  · exact (hA n hn rep e3 high no17 small alt q qp ql progression qn uniq lowest ord nd v t).trans (le_max_left _ _)
  · exact (hB n hn rep e3 high no17 small alt q qp ql progression qn uniq lowest ord nd v t).trans (le_max_right _ _)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1_H2_R1.H1 := assemble (fun _ _ => LargeDonors.localization)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1_H2_R1_H1_R1
