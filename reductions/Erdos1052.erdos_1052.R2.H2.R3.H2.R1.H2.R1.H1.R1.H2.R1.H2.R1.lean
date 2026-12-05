import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1_H2_R1

/-!
# Direct Cunningham roots in one multiplicative order

Let c be the fixed squareful odd core. For a direct root t=2q−1>5 dividing
4^m+1, the multiplicative order of 2 at t is 4n for a nontrivial divisor
n of m. At most min(2^(Ω(c)+1)−1, Ω(c)+4) such orders occur in each balanced
configuration, uniformly in m. For n≤c the prime roots in its order class divide 4^n+1
and thus give an elementary c-dependent count.

For every n>c a divisor of Φ_{4n}(2) lies strictly between a power of two
and its 7/4 multiple, with the upper endpoint included. For squarefree
odd-support indices the power is the one preceding the usual cyclotomic
normalization. For repeated indices, one conjugate Gaussian primitive
norm has the stated gap. This yields an ordinary prime of exact order
4n outside the direct roots in every large order class.

Choosing one such divisor for every n dividing m also yields τ(m) ≤ Ω(c)+5.
At most Ω(c) components can receive a nontrivial core divisor. Each remaining
pure component has abundance at least 8/7, and (8/7)^6 exceeds 2.

The multiplicity inequality below uses the local allocation from @itsrainingmani
(PR 80713) and the Mersenne exponent threshold of @CBaquero. For large excess
y, the packet pays at least y² log(y)/6 binary digits. Each omitted prime of
the same exact order consumes at least floor(log₂(4n+1)) more. The combined
budget is at most φ(4n)+1, regardless of the ambient exponent.

An odd prime r in the fixed source must divide the core, or every odd prime h
with h² dividing r+1 must divide the core. Disjoint such pairs can force
arbitrarily many additional repeated odd prime factors. The proof below gives
a reduced prime progression for each requested count, and the three explicit
pairs for bases congruent to 701 modulo 245701.

The two remaining hypotheses ask for counts in a single fixed order,
uniformly in n, according to the parity of the number of its distinct
prime factors. They retain the free cutoff on the Cunningham cofactor,
the all-depth phase estimates, and the composite-index quotient restriction.

The single-order counting argument uses joint work from the previous
Cunningham and Gaussian-layer reductions. The decomposition of an ordinary
forest into components is due to futurum-dev (PR 65946), with earlier
contributions by VestigeClub and adammcarter. The Gaussian factor_step
estimate and the two primitive halves come from the merged parent PR 73163.
-/

namespace OMA.LayerBudget
open Finset
/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

end OMA.LayerBudget
namespace OMA.GeneralComponent
open Finset OMA.LayerBudget
/-- The part of the exceptional core contained in any component divides c. -/
theorem component_divisor {C D k c : ℕ} {P : Finset ℕ}
    (hc : 0<c) (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (balance : C*D*(∏q∈P,(q+1))=2^k*c*(∏q∈P,q)) :
    ∃ T ⊆ P, ∃ t d : ℕ, d ∣ c ∧
      C*(∏q∈T,(q+1))=2^t*d*(∏q∈T,q) ∧
      C≤2^t*d ∧ 2^t*d*(∏q∈P,q)≤C*(∏q∈P,(q+1)) := by
  classical
  have pair q (h : q∈P) := And.intro (ordinary q h).1 (ordinary q h).2.1
  have kernel (q : ℕ) (pr : q.Prime) (dvd : q∣c) : q∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,dvd,hc.ne'⟩
  obtain ⟨_,_,uni,sep,_,_,_,_⟩ := Generic.facts pair kernel balance
  have off (q : ℕ) (h : q∈P) : q∉c.primeFactors := fun pm => (ordinary q h).2.2 (Nat.dvd_of_mem_primeFactors pm)
  obtain ⟨T,sub,roots,edge,_,inc⟩ := component_set (P:=P) (C:=C) (S:=C) (D:=1) dvd_rfl
    (fun q h => uni q (pair q h).1 (pair q h).2 (off q h))
    (fun q h => sep q (pair q h).1 (pair q h).2 (off q h))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
  let X := C*(∏q∈T,(q+1))
  have occurs (q : ℕ) (hq : q∈P) : q∣X ↔ q∈T := by
    constructor
    · intro hd
      rcases (pair q hq).1.dvd_mul.mp hd with root|above
      · exact (roots q hq root).mpr root
      · obtain ⟨r,hr,d⟩ := ((pair q hq).1.prime.dvd_finsetProd_iff _).mp above
        exact (edge q hq r (sub hr) d).mpr hr
    · intro hq
      rcases inc q hq with root|⟨r,hr,d⟩
      · exact root.mul_right _
      · exact (d.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _
  obtain ⟨H,output⟩ := Finset.prod_primes_dvd X (fun q h => (pair q (sub h)).1.prime)
    (fun q h => (occurs q (sub h)).mpr h)
  have posT : 0<∏q∈T,q := Finset.prod_pos (fun q h => (pair q (sub h)).1.pos)
  have right : (∏q∈T,q)*(H*(D*(∏q∈P\T,(q+1)))) =
      (∏q∈T,q)*(2^k*c*(∏q∈P\T,q)) := by
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at balance
    change C*D*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))=
      2^k*c*((∏q∈P\T,q)*(∏q∈T,q)) at balance
    change C*(∏q∈T,(q+1))=(∏q∈T,q)*H at output
    calc _ = (C*(∏q∈T,(q+1)))*(D*(∏q∈P\T,(q+1))) := by rw [output]; ring
         _ = _ := by linear_combination balance
  have hdiv : H∣2^k*c*(∏q∈P\T,q) := ⟨_,(Nat.eq_of_mul_eq_mul_left posT right).symm⟩
  have cop : H.Coprime (∏q∈P\T,q) := Nat.Coprime.prod_right (fun q h => by
    obtain ⟨hp,nt⟩ := Finset.mem_sdiff.mp h
    exact ((pair q hp).1.coprime_iff_not_dvd.mpr fun d =>
      nt ((occurs q hp).mp (output ▸ d.mul_left _))).symm)
  obtain ⟨u,d,du,dd,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (cop.dvd_of_dvd_mul_right hdiv)
  obtain ⟨t,_,rt⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
  rw [rt] at eq
  subst H
  have lower (A : Finset ℕ) : (∏q∈A,q) ≤ ∏q∈A,(q+1) :=
    Finset.prod_le_prod' (fun _ _ => Nat.le_succ _)
  have coeq : C*(∏q∈T,(q+1))=2^t*d*(∏q∈T,q) := by simpa only [Nat.mul_comm (∏q∈T,q)] using output
  refine ⟨T,sub,t,d,dd,coeq,?_,?_⟩
  · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left C (lower T)).trans coeq.le) posT
  · rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)]
    change 2^t*d*((∏q∈P\T,q)*(∏q∈T,q))≤C*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))
    calc _ = (∏q∈P\T,q)*(C*(∏q∈T,(q+1))) := by rw [coeq]; ring
         _ ≤ (∏q∈P\T,(q+1))*(C*(∏q∈T,(q+1))) := Nat.mul_le_mul_right _ (lower _)
         _ = _ := by ring

end OMA.GeneralComponent
namespace OMA.ResidualGaussian
open Finset

theorem split {F G k d : ℕ} (od : Odd d) {P : Finset ℕ}
    (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (bal : F*G*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q)) :
    ∃ T⊆P, ∃ i≤k, ∃ e, e∣d ∧ F*(∏q∈T,(q+1))=2^i*e*(∏q∈T,q) ∧
      G*(∏q∈P\T,(q+1))=2^(k-i)*(d/e)*(∏q∈P\T,q) := by
  classical
  obtain ⟨T,sub,i,e,ed,eq,_,_⟩:=OMA.GeneralComponent.component_divisor od.pos ord bal
  let R:=P\T
  have ep:=Nat.pos_of_dvd_of_pos ed od.pos
  have tp : 0<∏q∈T,q := prod_pos (fun q h=>(ord q (sub h)).1.pos)
  have rem : 2^i*e*(G*(∏q∈R,(q+1)))=2^k*d*(∏q∈R,q) := by
    apply Nat.eq_of_mul_eq_mul_right tp
    rw [←prod_sdiff sub (f:=fun q : ℕ=>q+1),←prod_sdiff sub (f:=fun q : ℕ=>q)] at bal
    calc _ = (2^i*e*(∏q∈T,q))*(G*(∏q∈R,(q+1))) := by ring
         _ = _ := by rw [←eq]; dsimp [R]; linear_combination bal
  have oddR : Odd (∏q∈R,q) := prod_induction _ Odd (fun _ _=>Odd.mul) odd_one
    (fun q h=>(ord q (sdiff_subset h)).1.odd_of_ne_two (ord q (sdiff_subset h)).2.1)
  have oddTotal := od.mul oddR
  have dvd : 2^i∣2^k*(d*(∏q∈R,q)) := by
    rw [←mul_assoc,←rem,mul_assoc]
    exact dvd_mul_right ..
  have cp : (2^i).Coprime (d*(∏q∈R,q)) := (Nat.coprime_two_left.mpr oddTotal).pow_left i
  have le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp (cp.dvd_of_dvd_mul_right dvd)
  refine ⟨T,sub,i,le,e,ed,eq,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0<2^i*e from Nat.mul_pos (by positivity) ep)
  calc _ = 2^k*d*(∏q∈R,q) := rem
       _ = (2^i*2^(k-i))*(e*(d/e))*(∏q∈R,q) := by
         rw [←pow_add,show i+(k-i)=k by omega,Nat.mul_div_cancel' ed]
       _ = _ := by dsimp only [R]; ring

end OMA.ResidualGaussian
namespace OMA.ResidualGaussian
open Finset
open scoped Classical

theorem abundance_of_eq {F k d : ℕ} {P : Finset ℕ} (pr : ∀q∈P,q.Prime)
    (eq : F*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q)) :
    (F:ℚ)*(∏q∈P,(1+1/(q:ℚ)))=2^k*d := by
  rw [OMA.LayerBudget.abundance pr, ←mul_div_assoc]
  apply (div_eq_iff (by exact_mod_cast (Finset.prod_pos (fun q h=>(pr q h).pos)).ne' : ((∏q∈P,q : ℕ):ℚ)≠0)).mpr
  exact_mod_cast eq

/-- The statement keeps the whole abundance penalty, so it also applies
after arbitrary earlier component extractions. -/
theorem component_list_cost (L : List ℕ) {d k X : ℕ} {P : Finset ℕ}
    (od : Odd d) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (gap : ∀C∈L,∃t : ℕ,2^t < C ∧ 3*C < 4*2^t)
    (bal : (L.prod*X)*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q)) :
    (3/2:ℚ)^(L.length-d.primeFactorsList.length) ≤ ∏q∈P,(1+1/(q:ℚ)) := by
  induction L generalizing d k P with
  | nil =>
    simp only [List.length_nil,Nat.zero_sub,pow_zero]
    exact one_le_prod (fun q h=>le_add_of_nonneg_right (by positivity))
  | cons C L ih =>
    obtain ⟨t,lo,hi⟩ := gap C List.mem_cons_self
    have eq : C*(L.prod*X)*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q) := by simpa only [List.prod_cons,mul_assoc] using bal
    obtain ⟨T,sub,i,_,e,ed,first,rest⟩ := split od pr eq
    let R:=P\T
    let d':=d/e
    have dd : d'∣d := Nat.div_dvd_of_dvd ed
    have ro := od.of_dvd_nat dd
    have rp (q : ℕ) (h : q∈R) : q.Prime ∧ q≠2 ∧ ¬q∣d' :=
      ⟨(pr q (sdiff_subset h)).1,(pr q (sdiff_subset h)).2.1,fun hq=>(pr q (sdiff_subset h)).2.2 (hq.trans dd)⟩
    have lower := ih ro rp (fun v h=>gap v (List.mem_cons_of_mem _ h)) rest
    let A:=fun Q : Finset ℕ=>∏q∈Q,(1+1/(q:ℚ))
    change (3/2:ℚ)^(L.length-d'.primeFactorsList.length) ≤ A R at lower
    have fix : A R * A T=A P := Finset.prod_sdiff sub
    have one : 1 ≤ A T := one_le_prod (fun q h=>le_add_of_nonneg_right (by positivity))
    change (3/2:ℚ)^((C::L).length-d.primeFactorsList.length) ≤ A P
    rw [←fix,List.length_cons]
    by_cases pure : e=1
    · have de : d'=d := by simp [d',pure]
      rw [de] at lower
      rw [pure,mul_one] at first
      have acc := abundance_of_eq (d:=1) (fun q h=>(pr q (sub h)).1) (by simpa using first)
      change (C:ℚ)*A T=2^i*1 at acc
      rw [mul_one] at acc
      have ci : C ≤ 2^i := by
        exact_mod_cast (show (C:ℚ) ≤ 2^i from by rw [←acc]; exact le_mul_of_one_le_right (by positivity) one)
      have it : t < i := by
        by_contra! no
        have := Nat.pow_le_pow_right (by decide : 0 < 2) no
        omega
      have lim := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+1 ≤ i by omega)
      rw [pow_succ] at lim
      have pureCost : (3/2:ℚ) ≤ A T := by
        have prev : 3*(C:ℚ) < 4*(2:ℚ)^t := by exact_mod_cast hi
        have gr : (2:ℚ)^t*2 ≤ 2^i := by exact_mod_cast lim
        have cp : (0:ℚ) < C := by exact_mod_cast (show 0 < C by omega)
        apply le_of_not_gt
        intro small
        nlinarith only [mul_lt_mul_of_pos_left small cp,acc,prev,gr]
      have er : L.length+1-d.primeFactorsList.length ≤ (L.length-d.primeFactorsList.length)+1 := by omega
      exact (pow_le_pow_right₀ (by norm_num : 1 ≤ (3/2:ℚ)) er).trans (by
        rw [pow_succ]; exact mul_le_mul lower pureCost (by norm_num) (by exact le_trans (by positivity) lower))
    · have ep := Nat.pos_of_dvd_of_pos ed od.pos
      have em : 1 ≤ e.primeFactorsList.length := by
        obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd pure
        exact List.length_pos_of_mem ((Nat.mem_primeFactorsList ep.ne').mpr ⟨pp,pd⟩)
      have prod : e*d'=d := Nat.mul_div_cancel' ed
      have size := (Nat.perm_primeFactorsList_mul ep.ne' ro.pos.ne').length_eq
      rw [prod,List.length_append] at size
      have diff : L.length+1-d.primeFactorsList.length ≤ L.length-d'.primeFactorsList.length := by omega
      exact ((pow_le_pow_right₀ (by norm_num : 1 ≤ (3/2:ℚ)) diff).trans lower).trans
        (le_mul_of_one_le_right (le_trans (by positivity) lower) one)

theorem component_list_count (L : List ℕ) {d k X : ℕ} {P : Finset ℕ}
    (od : Odd d) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (gap : ∀C∈L,∃t : ℕ,2^t < C ∧ 3*C < 4*2^t)
    (bal : (L.prod*X)*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q))
    (ab : (∏q∈P,(1+1/(q:ℚ))) ≤ 2) :
    L.length ≤ d.primeFactorsList.length+1 := by
  have lim := (component_list_cost L od pr gap bal).trans ab
  by_contra! no
  have exp : 2 ≤ L.length-d.primeFactorsList.length := by omega
  have gr := pow_le_pow_right₀ (by norm_num : 1 ≤ (3/2:ℚ)) exp
  norm_num at gr
  linarith

end OMA.ResidualGaussian
namespace OMA.ResidualGaussian
open Finset

private theorem initial_gap {p : ℕ} (p0 : 0 < p) :
    ∃t : ℕ,2^t < 4^p+1 ∧ 3*(4^p+1) < 4*2^t := by
  refine ⟨2*p,?_⟩
  rw [pow_mul,show (2:ℕ)^2=4 by decide]
  have : 4 ≤ 4^p := by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) p0
  omega

private theorem two_initial_gaps {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (po : Odd p) (qo : Odd q) :
    ∃A B : ℕ, A*B∣4^(p*q)+1 ∧ (∃t : ℕ,2^t < A ∧ 3*A < 4*2^t) ∧ (∃t : ℕ,2^t < B ∧ 3*B < 4*2^t) := by
  have p3 : 3 ≤ p := by have := pp.two_le;have := Nat.odd_iff.mp po;omega
  have q3 : 3 ≤ q := by have := qp.two_le;have := Nat.odd_iff.mp qo;omega
  by_cases p7 : 7 ≤ p
  · obtain ⟨D,t,lo,hi,dv⟩ := Erdos1052.AurifeuilleTower.factor_step p q po p7 qo q3
    exact ⟨4^p+1,D,dv,initial_gap pp.pos,t,lo,hi⟩
  by_cases q7 : 7 ≤ q
  · obtain ⟨D,t,lo,hi,dv⟩ := Erdos1052.AurifeuilleTower.factor_step q p qo q7 po p3
    exact ⟨4^q+1,D,by simpa [Nat.mul_comm p q] using dv,initial_gap qp.pos,t,lo,hi⟩
  have small (r : ℕ) (r3 : 3 ≤ r) (r7 : ¬7 ≤ r) (odd : Odd r) : r=3 ∨ r=5 := by
    have := Nat.odd_iff.mp odd
    omega
  rcases small p p3 p7 po with rfl|rfl <;> rcases small q q3 q7 qo with rfl|rfl
  · exact ⟨65,37,by decide,⟨6,by decide,by decide⟩,5,by decide,by decide⟩
  · exact ⟨65,5,by decide,⟨6,by decide,by decide⟩,2,by decide,by decide⟩
  · exact ⟨1025,1321,by decide,⟨10,by decide,by decide⟩,10,by decide,by decide⟩
  · exact ⟨1025,5,by decide,⟨10,by decide,by decide⟩,2,by decide,by decide⟩

private theorem extend (m : ℕ) (mo : Odd m) (m7 : 7 ≤ m) (L : List ℕ)
    (good : ∀p∈L,Odd p ∧ 3 ≤ p) :
    Odd L.prod ∧ ∃F : List ℕ,F.length=L.length ∧ (4^m+1)*F.prod∣4^(m*L.prod)+1 ∧
      ∀C∈F,∃t : ℕ,2^t < C ∧ 3*C < 4*2^t := by
  induction L with
  | nil => exact ⟨odd_one,[],by simp,by simp,by simp⟩
  | cons p L ih =>
    obtain ⟨po,p3⟩ := good p List.mem_cons_self
    obtain ⟨lo,F,len,dv,all⟩ := ih (fun q h=>good q (List.mem_cons_of_mem _ h))
    have v7 := m7.trans (Nat.le_mul_of_pos_right m lo.pos)
    obtain ⟨D,t,low,hi,part⟩ := Erdos1052.AurifeuilleTower.factor_step (m*L.prod) p (mo.mul lo) v7 po p3
    refine ⟨by simpa using po.mul lo,D::F,by simpa using len,?_,?_⟩
    · simpa only [List.prod_cons,Nat.mul_assoc,Nat.mul_comm p L.prod,Nat.mul_comm F.prod D] using
        (Nat.mul_dvd_mul_right dv D).trans part
    · intro C h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨t,low,hi⟩
      · exact all C h

theorem all_index_layers {m : ℕ} (mo : Odd m) :
    ∃F : List ℕ,F.length=m.primeFactorsList.length ∧ F.prod∣4^m+1 ∧
      ∀C∈F,∃t : ℕ,2^t < C ∧ 3*C < 4*2^t := by
  have prod := Nat.prod_primeFactorsList mo.pos.ne'
  have pair (p : ℕ) (h : p∈m.primeFactorsList) : p.Prime ∧ Odd p := ⟨Nat.prime_of_mem_primeFactorsList h,mo.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList h)⟩
  cases eq : m.primeFactorsList with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons p L =>
    rw [eq] at pair prod
    obtain ⟨pp,po⟩ := pair p List.mem_cons_self
    cases L with
    | nil =>
      simp only [List.prod_cons,List.prod_nil,mul_one] at prod
      subst m
      exact ⟨[4^p+1],by simp,by simp,by simpa using initial_gap pp.pos⟩
    | cons q L =>
      obtain ⟨qp,qo⟩ := pair q (by simp)
      obtain ⟨A,B,part,first,second⟩ := two_initial_gaps pp qp po qo
      have start : 7 ≤ p*q := by
        have oddP := Nat.odd_iff.mp po;have oddQ := Nat.odd_iff.mp qo
        have p3 : 3 ≤ p := by have := pp.two_le;omega
        have q3 : 3 ≤ q := by have := qp.two_le;omega
        exact (by decide : 7 ≤ 3*3).trans (Nat.mul_le_mul p3 q3)
      obtain ⟨_,K,lk,dk,gaps⟩ := extend (p*q) (po.mul qo) start L (by
        intro u h
        obtain ⟨up,uo⟩ := pair u (by simp [h])
        exact ⟨uo,by have := up.two_le;have := Nat.odd_iff.mp uo;omega⟩)
      have idx : p*q*L.prod=m := by simpa [List.prod_cons,Nat.mul_assoc] using prod
      refine ⟨A::B::K,by simp [lk],?_,?_⟩
      · simpa [idx,List.prod_cons,Nat.mul_assoc] using (Nat.mul_dvd_mul_right part K.prod).trans dk
      · intro C h
        rcases List.mem_cons.mp h with rfl|h
        · exact first
        · rcases List.mem_cons.mp h with rfl|h
          · exact second
          · exact gaps C h

end OMA.ResidualGaussian
namespace OMA.ResidualGaussian
open Finset
theorem index_component_bound {m d k X : ℕ} {P : Finset ℕ}
    (mo : Odd m) (od : Odd d) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (bal : (4^m+1)*X*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q))
    (ab : (∏q∈P,(1+1/(q:ℚ))) ≤ 2) :
    m.primeFactorsList.length ≤ d.primeFactorsList.length+1 := by
  obtain ⟨L,len,dv,gap⟩ := all_index_layers mo
  obtain ⟨b,hb⟩ := dv
  rw [hb] at bal
  rw [←len]
  exact component_list_count L od pr gap (X:=b*X) (by simpa [mul_assoc] using bal) ab

/-- This uniform bound takes the original, unnormalized balance. -/
theorem fixed_odd_index_bound {m c U : ℕ} {S : Finset ℕ} (mo : Odd m) (hc : Odd c) (cu : c ≤ U)
    (pr : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (bal : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) :
    m.primeFactorsList.length ≤ c.primeFactorsList.length+1 := by
  apply index_component_bound mo hc pr bal
  have bound := abundance_of_eq (F:=(4^m+1)*U) (fun q h=>(pr q h).1) bal
  push_cast at bound
  rw [pow_succ,pow_mul,show (2:ℚ)^2=4 by norm_num] at bound
  have cpos : (0:ℚ) < c := by exact_mod_cast hc.pos
  have cu' : (c:ℚ) ≤ U := by exact_mod_cast cu
  have up : (0:ℚ) < U := cpos.trans_le cu'
  have scale : (0:ℚ) < (4^m+1)*U := by positivity
  apply le_of_not_gt
  intro large
  have grow := mul_lt_mul_of_pos_left large scale
  have pay := mul_le_mul_of_nonneg_left cu' (by positivity : (0:ℚ) ≤ 4^m*2)
  nlinarith only [bound,grow,pay,up]

end OMA.ResidualGaussian
namespace Erdos1052.FurtherTree
open Finset
open scoped Classical
private theorem indexDivisor {n t : ℕ} (ht : t.Prime) (hlarge : 2 < t)
    (hd : t ∣ 4 ^ n + 1) :
    ∃ d : ℕ, d ∣ n ∧ orderOf (2 : ZMod t) = 4 * d := by
  have : Fact t.Prime := ⟨ht⟩
  let o := orderOf (2 : ZMod t)
  have htwo : (2 : ZMod t) ≠ 0 := by
    intro z
    have dv := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using z)
    exact (not_le.mpr hlarge) (Nat.le_of_dvd (by decide) dv)
  have hneg : (2 : ZMod t) ^ (2 * n) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hz := (ZMod.natCast_eq_zero_iff _ t).mpr hd
    push_cast at hz
    simpa [pow_mul, Nat.cast_ofNat, show (2 : ZMod t)^2 = 4 by ring] using hz
  have hfour : o ∣ 4 * n := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4*n = 2*n*2 by omega, pow_mul, hneg]; simp
  obtain ⟨k, hk⟩ := hfour
  have hodd : Odd k := by
    by_contra hk'
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hk'
    have he : 2*n = o*j := by nlinarith [hk]
    have hz : (2 : ZMod t) ^ (2*n) = 1 := orderOf_dvd_iff_pow_eq_one.mp ⟨j, he⟩
    rw [hneg] at hz
    apply htwo
    linear_combination -hz
  have h4o : 4 ∣ o := by
    have cp : Nat.Coprime 4 k := (Nat.coprime_two_left.mpr hodd).pow_left 2
    exact cp.dvd_of_dvd_mul_right (hk ▸ dvd_mul_right 4 n)
  obtain ⟨d, hd⟩ := h4o
  exact ⟨d, ⟨k, by nlinarith [hd, hk]⟩, hd⟩

theorem indexBlock {d t : ℕ} (hd : 0 < d) (ht : t.Prime)
    (ho : orderOf (2 : ZMod t) = 4*d) : t ∣ 4^d+1 := by
  have : Fact t.Prime := ⟨ht⟩
  have hp : ((2 : ZMod t) ^ (2*d)) ^ 2 = 1 := by
    rw [← pow_mul, show 2*d*2 = 4*d by omega, ← ho, pow_orderOf_eq_one]
  rcases sq_eq_one_iff.mp hp with he | he
  · have dv := orderOf_dvd_iff_pow_eq_one.mpr he
    rw [ho] at dv
    have := Nat.le_of_dvd (by omega) dv
    omega
  · apply (ZMod.natCast_eq_zero_iff _ t).mp
    push_cast
    rw [pow_mul, show (2 : ZMod t)^2 = 4 by ring] at he
    rw [he, neg_add_cancel]

theorem divisors_card_le_two_pow (n : ℕ) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [Nat.card_divisors hn, ← ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, n.support_factorization, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun p _ => (n.factorization p).lt_two_pow_self)

/-- A prime seed root exceeding 5 supplies a nontrivial divisor of m,
and the multiplier 4 determines that divisor uniquely. -/
theorem order_class_of_root {m t : ℕ} (hm : 0 < m) (tp : t.Prime) (t5 : 5 < t) (dv : t∣4^m+1) :
    ∃d∈m.divisors.erase 1,orderOf (2:ZMod t)=4*d := by
  obtain ⟨d,dm,ord⟩ := indexDivisor tp (by omega) dv
  refine ⟨d,mem_erase.mpr ⟨?_,Nat.mem_divisors.mpr ⟨dm,hm.ne'⟩⟩,ord⟩
  rintro rfl
  have small := indexBlock (by decide : 0 < 1) tp ord
  have bound := Nat.le_of_dvd (by decide : 0 < 4^1+1) small
  omega

/-- For arbitrary finite collections, the number of represented nontrivial
orders and the loss in reducing to a single order are controlled together. -/
theorem one_class_reduction {m K : ℕ} (hm : 0 < m) (Q : Finset ℕ)
    (roots : ∀q∈Q,(2*q-1).Prime ∧ 5 < 2*q-1 ∧ 2*q-1∣4^m+1)
    (each : ∀d∈m.divisors.erase 1,(Q.filter (fun q=>orderOf (2:ZMod (2*q-1))=4*d)).card ≤ K) :
    (Q.image (fun q=>orderOf (2:ZMod (2*q-1)))).card ≤ 2^m.primeFactorsList.length-1 ∧
      Q.card ≤ (2^m.primeFactorsList.length-1)*K := by
  let I:=m.divisors.erase 1
  let R:=fun d : ℕ=>Q.filter (fun q=>orderOf (2:ZMod (2*q-1))=4*d)
  have cls (q : ℕ) (h : q∈Q) := order_class_of_root hm (roots q h).1 (roots q h).2.1 (roots q h).2.2
  have cnt : I.card ≤ 2^m.primeFactorsList.length-1 := by
    dsimp [I]
    rw [card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩)]
    exact Nat.sub_le_sub_right (divisors_card_le_two_pow _) 1
  constructor
  · have sub : Q.image (fun q=>orderOf (2:ZMod (2*q-1)))⊆I.image (fun d=>4*d) := by
      intro w mem
      obtain ⟨q,h,rfl⟩ := mem_image.mp mem
      obtain ⟨d,di,ord⟩ := cls q h
      exact mem_image.mpr ⟨d,di,ord.symm⟩
    exact (card_le_card sub).trans ((card_image_le).trans cnt)
  · have sub : Q⊆I.biUnion R := by
      intro q h
      obtain ⟨d,di,ord⟩ := cls q h
      exact mem_biUnion.mpr ⟨d,di,mem_filter.mpr ⟨h,ord⟩⟩
    have sum : (∑d∈I,(R d).card) ≤ I.card*K := by simpa using (sum_le_sum each)
    exact (card_le_card sub).trans ((card_biUnion_le.trans sum).trans (Nat.mul_le_mul_right K cnt))

/-- With a fixed balanced odd core the loss depends only on its prime
multiplicity, independently of the binary exponent. -/
theorem fixed_one_class_reduction {m c U K : ℕ} {S Q : Finset ℕ}
    (mo : Odd m) (hc : Odd c) (cu : c ≤ U) (pr : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (bal : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q))
    (roots : ∀q∈Q,(2*q-1).Prime ∧ 5 < 2*q-1 ∧ 2*q-1∣4^m+1)
    (each : ∀d∈m.divisors.erase 1,(Q.filter (fun q=>orderOf (2:ZMod (2*q-1))=4*d)).card ≤ K) :
    (Q.image (fun q=>orderOf (2:ZMod (2*q-1)))).card ≤ 2^(c.primeFactorsList.length+1)-1 ∧
      Q.card ≤ (2^(c.primeFactorsList.length+1)-1)*K := by
  obtain ⟨classes,total⟩ := one_class_reduction mo.pos Q roots each
  have ub := OMA.ResidualGaussian.fixed_odd_index_bound mo hc cu pr bal
  have cmp := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) ub) 1
  exact ⟨classes.trans cmp,total.trans (Nat.mul_le_mul_right _ cmp)⟩

end Erdos1052.FurtherTree

namespace Erdos1052.FurtherTree
open Finset Polynomial ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
private theorem product_lower {T : Finset ℕ} (z : ℕ→ℚ) (low : ∀i∈T,0 ≤ z i) (high : ∀i∈T,z i ≤ 1) :
    1-∑i∈T,z i≤∏i∈T,(1-z i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T no ih =>
    have L (x) (hx : x∈T) := low x (mem_insert_of_mem hx)
    have H (x) (hx : x∈T) := high x (mem_insert_of_mem hx)
    have li := low i (mem_insert_self ..)
    have hi := high i (mem_insert_self ..)
    have non := Finset.sum_nonneg L
    rw [Finset.sum_insert no,Finset.prod_insert no]
    have h := mul_le_mul_of_nonneg_left (ih L H) (sub_nonneg.mpr hi)
    nlinarith only [h,mul_nonneg li non]

private theorem half_tail (T : Finset ℕ) (b : ℕ) (lower : ∀i∈T,b ≤ i) :
    (∑i∈T,(1/2:ℚ)^i) ≤ 2*(1/2:ℚ)^b := by
  let M:=T.sup id+1
  have sub : T⊆Ico b M := fun i hi=>mem_Ico.mpr ⟨lower i hi,Nat.lt_succ_of_le (Finset.le_sup hi : id i ≤ T.sup id)⟩
  have sum := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>by positivity : ∀i∈Ico b M,i∉T → 0 ≤ (1/2:ℚ)^i)
  by_cases bm : b ≤ M
  · have exactSum := geom_sum_Ico (x:=(1/2:ℚ)) (by norm_num) bm
    rw [exactSum] at sum
    have : 0 ≤ (1/2:ℚ)^M := by positivity
    norm_num only [show (1/2:ℚ)-1= -(1/2) by norm_num,div_neg,div_div_eq_mul_div,div_one] at sum
    linarith
  · have empty : T=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi=>by have := mem_Ico.mp (sub hi);omega)
    simp [empty]

/-- A negative leading exponent at b≥2 dominates all further Möbius
terms provided their indices start at 2b. -/
theorem signed_gap (T : Finset ℕ) (weight : ℕ→ℤ) {b : ℕ} (b2 : 2 ≤ b) (inside : b∈T)
    (first : weight b = -1) (weights : ∀i∈T,weight i=0 ∨ weight i=1 ∨ weight i= -1)
    (sparse : ∀i∈T,weight i≠0 → i≠b → 2*b ≤ i) :
    1 < (∏i∈T,(1-(1/2:ℚ)^i)^weight i) ∧ 4*(∏i∈T,(1-(1/2:ℚ)^i)^weight i) ≤ 7 := by
  let P:=T.filter (fun i=>weight i=1)
  let M:=(T.erase b).filter (fun i=>weight i= -1)
  let v:= (1/2:ℚ)^b
  have vpos : 0 < v := by positivity
  have vsmall : v ≤ 1/4 := (pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤1/2)
    (by norm_num : (1/2:ℚ)≤1) b2).trans (by norm_num)
  let F := fun i : ℕ=>1-(1/2:ℚ)^i
  have fh (i : ℕ) : 0 ≤ F i ∧ F i ≤ 1 := by
    have z : 0 ≤ (1/2:ℚ)^i := by positivity
    exact ⟨sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num) : (1/2:ℚ)^i ≤ 1),by dsimp [F];linarith⟩
  have bounds (A : Finset ℕ) (sep : ∀i∈A,2*b ≤ i) : 1-2*v^2≤∏i∈A,F i ∧ (∏i∈A,F i) ≤ 1 := by
    have low := product_lower (T:=A) (fun i=>(1/2:ℚ)^i) (fun _ _=>by positivity)
      (fun i _=>pow_le_one₀ (by norm_num) (by norm_num))
    have sz := half_tail A (2*b) sep
    rw [Nat.mul_comm 2 b,pow_mul] at sz
    exact ⟨by dsimp [v,F] at *; linarith,Finset.prod_le_one (fun i _=>(fh i).1) (fun i _=>(fh i).2)⟩
  obtain ⟨pl,pu⟩ := bounds P (by intro i hi;obtain ⟨mem,val⟩ := mem_filter.mp hi;exact sparse i mem (by omega) (fun e=>by rw [e,first] at val;omega))
  obtain ⟨ml,mu⟩ := bounds M (by intro i hi;obtain ⟨mem,val⟩ := mem_filter.mp hi;exact sparse i (mem_erase.mp mem).2 (by omega) (mem_erase.mp mem).1)
  have disj : Disjoint P M := Finset.disjoint_left.mpr (fun i hi hj=>by have := (mem_filter.mp hi).2;have := (mem_filter.mp hj).2;omega)
  have noP : b∉P := fun h=>by have := (mem_filter.mp h).2;omega
  have noM : b∉M := fun h=>(mem_erase.mp (mem_filter.mp h).1).1 rfl
  let A:=insert b (P∪M)
  have sub : A⊆T := insert_subset inside (union_subset (filter_subset ..) ((filter_subset ..).trans (erase_subset ..)))
  have idn : (∏i∈T,F i^weight i)=(∏i∈P,F i)/((1-v)*(∏i∈M,F i)) := by
    rw [←Finset.prod_subset sub]
    · rw [show A=insert b (P∪M) from rfl,prod_insert (fun h=> (mem_union.mp h).elim noP noM),first,zpow_neg_one,prod_union disj]
      have pos : (∏i∈P,F i^weight i)=∏i∈P,F i := Finset.prod_congr rfl (fun i h=>by rw [(mem_filter.mp h).2,zpow_one])
      have neg : (∏i∈M,F i^weight i)=∏i∈M,(F i)⁻¹ := Finset.prod_congr rfl (fun i h=>by rw [(mem_filter.mp h).2,zpow_neg_one])
      rw [pos,neg,Finset.prod_inv_distrib]
      change (1-v)⁻¹*((∏i∈P,F i)*(∏i∈M,F i)⁻¹)=_
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    · intro i hi nA
      have nb : i≠b := fun e=>nA (e ▸ mem_insert_self ..)
      rcases weights i hi with h|h|h
      · rw [h,zpow_zero]
      · exact (nA (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)))).elim
      · exact (nA (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨nb,hi⟩,h⟩)))).elim
  change 1 < (∏i∈T,F i^weight i) ∧ 4*(∏i∈T,F i^weight i) ≤ 7
  rw [idn]
  have v2 : v^2 ≤ v/4 := by nlinarith only [mul_le_mul_of_nonneg_left vsmall vpos.le]
  have pp : 0 < 1-v := by linarith
  have mp : 0<∏i∈M,F i := by linarith
  constructor
  · apply (lt_div_iff₀ (mul_pos pp mp)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left mu pp.le,pl,v2,vpos]
  · calc
      4*((∏i∈P,F i)/((1-v)*(∏i∈M,F i)))=4*(∏i∈P,F i)/((1-v)*(∏i∈M,F i)) := by ring
      _ ≤ 7 := (div_le_iff₀ (mul_pos pp mp)).mpr (by
        have gap := mul_le_mul (show (3:ℚ)/4 ≤ 1-v by linarith) (show (7:ℚ)/8≤∏i∈M,F i by linarith) (by norm_num) pp.le
        linarith)

end Erdos1052.FurtherTree
namespace Erdos1052.FurtherTree
open Finset Polynomial ArithmeticFunction UniqueFactorizationMonoid
open scoped Classical ArithmeticFunction.Moebius

theorem cyclotomic_ratio (n : ℕ) (hn : 0 < n) :
    (cyclotomic n ℚ).eval 2 / 2^n.totient =
      ∏i∈n.divisors,(1-(1/2:ℚ)^i)^μ (n/i) := by
  let f := fun n : ℕ=>(cyclotomic n ℚ).eval 2/2^n.totient
  let g := fun n : ℕ=>1-(1/2:ℚ)^n
  have fn (j : ℕ) (_ : 0 < j) : f j≠0 :=
    div_ne_zero (Polynomial.cyclotomic_pos' j (by norm_num : (1:ℚ)<2)).ne' (by positivity)
  have gn (j : ℕ) (hj : 0 < j) : g j≠0 := (sub_pos.mpr
    (pow_lt_one₀ (by norm_num : (0:ℚ)≤1/2) (by norm_num : (1/2:ℚ)<1) hj.ne')).ne'
  have mul (j : ℕ) (hj : 0 < j) : (∏i∈j.divisors,f i)=g j := by
    have pol := congrArg (fun P : ℚ[X]=>P.eval 2) (prod_cyclotomic_eq_X_pow_sub_one hj ℚ)
    simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at pol
    dsimp [f,g]
    rw [Finset.prod_div_distrib,pol,Finset.prod_pow_eq_pow_sum,Nat.sum_totient]
    rw [div_pow,one_pow]
    field_simp
  have idn := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero fn gn).mp mul n hn
  rw [Nat.prod_divisorsAntidiagonal' (fun x y=>g y ^ μ x)] at idn
  exact idn.symm

/-- A nonzero Möbius exponent in the normalized factor at index M is at a
multiple of M/rad(M). -/
theorem least_moebius_index (M : ℕ) (pos : 0 < M) :
    let b:=M/radical M
    b∈M.divisors ∧ M/b=radical M ∧
      ∀i∈M.divisors,μ (M/i)≠0 → i≠b → 2*b ≤ i := by
  intro b
  have rd : radical M∣M := radical_dvd_self
  have dp : b∣M := Nat.div_dvd_of_dvd rd
  have r0 : 0 < radical M := Nat.pos_of_dvd_of_pos rd pos
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos dp pos
  refine ⟨Nat.mem_divisors.mpr ⟨dp,pos.ne'⟩,Nat.div_div_self rd pos.ne',?_⟩
  intro i hi nz diff
  have id := (Nat.mem_divisors.mp hi).1
  have sq := moebius_ne_zero_iff_squarefree.mp nz
  have radDiv := (dvd_radical_iff sq.isRadical pos.ne').mpr (Nat.div_dvd_of_dvd id)
  have div := Nat.div_dvd_div_left rd radDiv
  rw [Nat.div_div_self id pos.ne'] at div
  obtain ⟨k,hk⟩ := div
  change i=b*k at hk
  have i0 := Nat.pos_of_dvd_of_pos id pos
  have k2 : 2 ≤ k := by
    by_contra! small
    interval_cases k <;> simp_all
  have cap := Nat.mul_le_mul_left b k2
  omega

end Erdos1052.FurtherTree
namespace Erdos1052.FurtherTree
open Finset Polynomial ArithmeticFunction UniqueFactorizationMonoid
open scoped Classical ArithmeticFunction.Moebius

theorem sign_even_support {n : ℕ} (odd : Odd n) (even : Even n.primeFactors.card) :
    let M:=4*n
    2≤M/radical M ∧ μ (radical M)= -1 := by
  intro M
  have m0 : 0 < M := Nat.mul_pos (by decide) odd.pos
  have rd : radical M∣M := radical_dvd_self
  have r0 : 0<radical M := Nat.pos_of_dvd_of_pos rd m0
  have sf : Squarefree (radical M) := squarefree_radical
  have four : 2*2∣M := dvd_mul_right 4 n
  have bpos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd rd) m0
  constructor
  · by_contra! small
    have one : M/radical M=1 := by omega
    have eq := Nat.mul_div_cancel' rd
    rw [one,mul_one] at eq
    exact (Nat.squarefree_iff_prime_squarefree.mp sf) 2 Nat.prime_two (by rw [eq];exact four)
  · rw [moebius_apply_of_squarefree sf,cardFactors_apply,←List.toFinset_card_of_nodup sf.nodup_primeFactorsList,
        Nat.toFinset_factors,Nat.primeFactors_radical]
    have no : 2∉n.primeFactors := fun h=>odd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
    have q : M.primeFactors=insert 2 n.primeFactors := by
      change (4*n).primeFactors=_
      rw [Nat.primeFactors_mul (by decide) odd.pos.ne',show (4:ℕ).primeFactors={2} from Nat.primeFactors_prime_pow (by decide : 2≠0) Nat.prime_two]
      simp
    rw [q,card_insert_of_notMem no,pow_succ,even.neg_one_pow]
    norm_num

theorem cyclo_seed_factor {n : ℕ} (hn : 0<n) :
    ((cyclotomic (4*n) ℤ).eval 2).natAbs∣4^n+1 := by
  have h : 2*n∈(4*n).properDivisors := Nat.mem_properDivisors.mpr ⟨⟨2,by ring⟩,by omega⟩
  obtain ⟨V,hV⟩ := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ h
  have ev := congrArg (fun P : ℤ[X]=>P.eval 2) hV
  simp only [eval_sub,eval_pow,eval_X,eval_one,eval_mul] at ev
  have X : (2:ℤ)^(2*n)=4^n := by rw [pow_mul];norm_num
  have Y : (2:ℤ)^(4*n)=(4^n)^2 := by rw [show 4*n=2*n*2 by omega,pow_mul,X]
  rw [X,Y] at ev
  have pow4 : (4:ℤ)≤4^n := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℤ)≤4) hn)
  have fact : (4:ℤ)^n+1=(cyclotomic (4*n) ℤ).eval 2*V.eval 2 := by
    apply mul_left_cancel₀ (show (4:ℤ)^n-1≠0 by omega)
    linear_combination ev
  have div : (cyclotomic (4*n) ℤ).eval 2∣(4:ℤ)^n+1 := ⟨V.eval 2,fact⟩
  exact Int.natAbs_dvd_natAbs.mpr div

theorem cyclo_seed_root {n w : ℕ} (_wp : w.Prime)
    (div : w∣((cyclotomic (4*n) ℤ).eval 2).natAbs) :
    (cyclotomic (4*n) (ZMod w)).IsRoot 2 := by
  let e:=(cyclotomic (4*n) ℤ).eval 2
  have pos : 0≤e := (cyclotomic_pos' _ (by decide : (1:ℤ)<2)).le
  have rwc : (Int.castRingHom (ZMod w)) e = (e.natAbs : ZMod w) := by
    rw [←Int.cast_natCast,Int.natAbs_of_nonneg pos];rfl
  have eq := cyclotomic.eval_apply (2:ℤ) (4*n) (Int.castRingHom (ZMod w))
  change (cyclotomic (4*n) (ZMod w)).eval 2=0
  convert eq.trans (rwc.trans ((ZMod.natCast_eq_zero_iff _ _).mpr div)) using 1 <;> norm_num

end Erdos1052.FurtherTree
namespace Erdos1052.FurtherTree
open Finset
open scoped Classical
private theorem cycloOrderDivisor {n t : ℕ} (ht : t.Prime) (hlarge : 2 < t)
    (hd : t ∣ 4 ^ n + 1) :
    ∃ d : ℕ, d ∣ n ∧ orderOf (2 : ZMod t) = 4 * d := by
  have : Fact t.Prime := ⟨ht⟩
  let o := orderOf (2 : ZMod t)
  have htwo : (2 : ZMod t) ≠ 0 := by
    intro z
    have dv := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using z)
    exact (not_le.mpr hlarge) (Nat.le_of_dvd (by decide) dv)
  have hneg : (2 : ZMod t) ^ (2 * n) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hz := (ZMod.natCast_eq_zero_iff _ t).mpr hd
    push_cast at hz
    simpa [pow_mul, Nat.cast_ofNat, show (2 : ZMod t)^2 = 4 by ring] using hz
  have hfour : o ∣ 4 * n := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4*n = 2*n*2 by omega, pow_mul, hneg]; simp
  obtain ⟨k, hk⟩ := hfour
  have hodd : Odd k := by
    by_contra hk'
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hk'
    have he : 2*n = o*j := by nlinarith [hk]
    have hz : (2 : ZMod t) ^ (2*n) = 1 := orderOf_dvd_iff_pow_eq_one.mp ⟨j, he⟩
    rw [hneg] at hz
    apply htwo
    linear_combination -hz
  have h4o : 4 ∣ o := by
    have cp : Nat.Coprime 4 k := (Nat.coprime_two_left.mpr hodd).pow_left 2
    exact cp.dvd_of_dvd_mul_right (hk ▸ dvd_mul_right 4 n)
  obtain ⟨d, hd⟩ := h4o
  exact ⟨d, ⟨k, by nlinarith [hd, hk]⟩, hd⟩

private theorem cycloOrderBlock {d t : ℕ} (hd : 0 < d) (ht : t.Prime)
    (ho : orderOf (2 : ZMod t) = 4*d) : t ∣ 4^d+1 := by
  have : Fact t.Prime := ⟨ht⟩
  have hp : ((2 : ZMod t) ^ (2*d)) ^ 2 = 1 := by
    rw [← pow_mul, show 2*d*2 = 4*d by omega, ← ho, pow_orderOf_eq_one]
  rcases sq_eq_one_iff.mp hp with he | he
  · have dv := orderOf_dvd_iff_pow_eq_one.mpr he
    rw [ho] at dv
    have := Nat.le_of_dvd (by omega) dv
    omega
  · apply (ZMod.natCast_eq_zero_iff _ t).mp
    push_cast
    rw [pow_mul, show (2 : ZMod t)^2 = 4 by ring] at he
    rw [he, neg_add_cancel]

/-- Above the fixed core, any cyclotomic prime of the balanced binary seed
has full multiplicative order and exceeds the fixed core. -/
theorem cyclotomic_order {n c w : ℕ} (cn : c<n) (up : w.Prime) (u2 : 2<w) (seed : w∣4^n+1)
    (root : (Polynomial.cyclotomic (4*n) (ZMod w)).IsRoot 2)
    (pay : ∀j : ℕ,2≤j → w^j∣4^n+1 → w^j∣c) (c0 : 0<c) :
    orderOf (2:ZMod w)=4*n ∧ c<w := by
  let : Fact w.Prime := ⟨up⟩
  have n0 : 0<n := by omega
  let o:=ordCompl[w] (4*n)
  let j:=(4*n).factorization w
  have parts : w^j*o=4*n := Nat.ordProj_mul_ordCompl_eq_self _ _
  have clean : ¬w∣o := Nat.not_dvd_ordCompl up (by positivity : 4*n≠0)
  let : NeZero (o:ZMod w) := ⟨fun z=>clean ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
  rw [←parts] at root
  have prim := Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp root
  have ord : orderOf (2:ZMod w)=o := prim.eq_orderOf.symm
  obtain ⟨e,en,eo⟩ := cycloOrderDivisor up u2 seed
  have e0 : 0<e := Nat.pos_of_dvd_of_pos en (by omega)
  have eq : n=e*w^j := by rw [←ord,eo] at parts; nlinarith only [parts]
  have base := cycloOrderBlock e0 up eo
  have two : (2:ZMod w)≠0 := by
    intro zero
    have dv := (ZMod.natCast_eq_zero_iff 2 w).mp (by simpa using zero)
    exact (not_le_of_gt u2) (Nat.le_of_dvd (by decide) dv)
  have ow := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one two)
  have bound := Nat.le_of_dvd (by omega : 0<w-1) ow
  have j0 : j=0 := by
    by_contra nz
    have odd := up.odd_of_ne_two (by omega)
    have non : ¬w∣4^e := fun d=>up.not_dvd_one ((Nat.dvd_add_right d).mp base)
    have val := padicValNat.pow_add_pow odd base non (odd.pow : Odd (w^j))
    rw [one_pow,←pow_mul,←eq,padicValNat.prime_pow] at val
    have haveBase := (up.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp base
    change 1≤(4^e+1).factorization w at haveBase
    have paid : w^(j+1)∣c := pay _ (by omega) ((up.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr (by
      change j+1≤(4^n+1).factorization w
      rw [Nat.factorization_def _ up] at haveBase ⊢
      omega))
    have size := Nat.le_of_dvd c0 paid
    have exp : e≤w := by omega
    have lim := Nat.mul_le_mul_right (w^j) exp
    rw [pow_succ'] at size
    rw [←eq] at lim
    omega
  rw [j0,pow_zero,mul_one] at eq
  exact ⟨by rwa [eq],by omega⟩

/-- Any power of a repeated seed prime divides the fixed core with its
whole multiplicity. -/
theorem repeated_prime_supply {a c U w : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) (wp : w.Prime) (w2 : w≠2)
    (j : ℕ) (j2 : 2≤j) (div : w^j∣2^a+1) : w^j∣c := by
  have pair z (h : z∈S) : z.Prime ∧ z≠2 := ⟨(hp z h).1,by
    rintro rfl;exact (hp 2 h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)⟩
  have form : (2^a+1)*U*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q) := by simpa only [Nat.add_comm 1] using flat
  have ker (z : ℕ) (pz : z.Prime) (d : z∣c) : z∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨pz,d,hc.pos.ne'⟩
  obtain ⟨_,_,_,_,sq,_,_,_⟩ := OMA.LayerBudget.Generic.facts pair ker form
  have ws : w*w∣2^a+1 := (show w*w∣w^j by simpa [pow_two] using (pow_dvd_pow w j2)).trans div
  have wc : w∈c.primeFactors := by by_contra no;exact sq w wp w2 no ws
  have mem : ¬w∈S := fun h=>(hp _ h).2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors wc) _)
  have cop : w.Coprime (∏q∈S,q) := Nat.coprime_prod_right_iff.mpr (fun q h=>
    (Nat.coprime_primes wp (hp q h).1).mpr (fun e=> mem (e ▸ h)))
  have odd : Odd (2^a+1) := Nat.odd_iff.mpr (by have := dvd_pow_self 2 ha.ne';omega)
  have supply : 2^a+1∣c*(∏q∈S,q) := by
    apply ((Nat.coprime_two_right.mpr odd).pow_right (a+1)).dvd_of_dvd_mul_left
    rw [←mul_assoc,←flat]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact (cop.pow_left j).dvd_of_dvd_mul_right (div.trans supply)

end Erdos1052.FurtherTree
namespace Erdos1052.FurtherTree
open Finset
open scoped Classical
theorem dyadic_missing {N D s : ℕ} {Q : Finset ℕ} (Dpos : 0<D) (low : 2^s<D) (high : 4*D≤7*2^s)
    (part : D∣N) (pr : ∀q∈Q,(2*q-1).Prime) (sq : ∀q∈Q,¬(2*q-1)*(2*q-1)∣N)
    (combined : ∀A⊆Q, (∏q∈A,((2:ℚ)^(Nat.clog 2 (2*q-1))/(2*q-1:ℕ)))≤32/29) :
    ∃u : ℕ, u.Prime ∧ u∣D ∧ ∀q∈Q,u≠2*q-1 := by
  by_contra! all
  let A:=Q.filter (fun q=>2*q-1∣D)
  have image : A.image (fun q=>2*q-1)=D.primeFactors := by
    ext u
    constructor
    · rintro h
      obtain ⟨q,qA,rfl⟩ := mem_image.mp h
      obtain ⟨qQ,dv⟩ := mem_filter.mp qA
      exact Nat.mem_primeFactors.mpr ⟨pr q qQ,dv,Dpos.ne'⟩
    · intro h
      obtain ⟨p,dv,_⟩ := Nat.mem_primeFactors.mp h
      obtain ⟨q,qQ,e⟩ := all u p dv
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨qQ,e ▸ dv⟩,e.symm⟩
  have square : Squarefree D := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro u up div
    have ud := (dvd_mul_right u u).trans div
    obtain ⟨q,qQ,rfl⟩ := all u up ud
    exact sq q qQ (div.trans part))
  have prod : (∏q∈A,(2*q-1))=D := by
    have inj : Set.InjOn (fun q : ℕ=>2*q-1) A := by intro p hp q hq e;dsimp at e;omega
    have t := Nat.prod_primeFactors_of_squarefree square
    rwa [←image,Finset.prod_image inj] at t
  let j := ∑q∈A,Nat.clog 2 (2*q-1)
  have roof : D≤2^j := by
    have h := Finset.prod_le_prod' (s:=A) (fun q (_ : q∈A)=>Nat.le_pow_clog (by decide : 1<2) (2*q-1))
    simpa only [prod,j,Finset.prod_pow_eq_pow_sum] using h
  have beyond : 2^(s+1)≤2^j := by
    apply Nat.pow_le_pow_right (by decide)
    by_contra! no
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show j ≤ s by omega)
    omega
  have budget := combined A (filter_subset ..)
  rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,←Nat.cast_prod,prod] at budget
  change (2:ℚ)^j/D≤32/29 at budget
  have bound : 29*2^j≤32*D := by
    have h := (div_le_div_iff₀ (by exact_mod_cast Dpos) (by norm_num)).mp budget
    exact_mod_cast (by simpa only [mul_comm (_^j)] using h : (29:ℚ)*2^j≤32*D)
  rw [pow_succ] at beyond
  have : 0<2^s := Nat.two_pow_pos _
  omega


end Erdos1052.FurtherTree
namespace Erdos1052.FurtherTree
open Finset Polynomial ArithmeticFunction UniqueFactorizationMonoid
open scoped Classical ArithmeticFunction.Moebius

theorem even_cyclotomic_gap {n : ℕ} (no : Odd n) (even : Even n.primeFactors.card) :
    let C:=((cyclotomic (4*n) ℤ).eval 2).natAbs
    2^((4*n).totient) < C ∧ 4*C ≤ 7*2^((4*n).totient) := by
  let M:=4*n
  let b:=M/radical M
  have m0 : 0 < M := Nat.mul_pos (by decide) no.pos
  obtain ⟨b2,first⟩ := sign_even_support no even
  obtain ⟨bin,mb,sparse⟩ := least_moebius_index M m0
  have vals (i : ℕ) (_ : i∈M.divisors) : μ (M/i)=0 ∨ μ (M/i)=1 ∨ μ (M/i)= -1 := by
    have h : |μ (M/i)|≤1 := by rw [abs_moebius];split <;> decide
    have := abs_le.mp h
    omega
  have widths := signed_gap M.divisors (fun i=>μ (M/i)) (b:=b) b2 bin (by rw [mb];exact first) vals sparse
  rw [←cyclotomic_ratio M m0] at widths
  let C:=((cyclotomic M ℤ).eval 2).natAbs
  have idn : (cyclotomic M ℚ).eval 2=(C:ℚ) := by
    have e:=cyclotomic.eval_apply (2:ℤ) M (Int.castRingHom ℚ)
    change (cyclotomic M ℚ).eval 2=_
    have p : 0 ≤ (cyclotomic M ℤ).eval 2 := (cyclotomic_pos' _ (by decide : (1:ℤ) < 2)).le
    dsimp [C]
    rw [←Int.cast_natCast,Int.natAbs_of_nonneg p]
    simpa using e
  rw [idn] at widths
  have den : 0 < (2:ℚ)^M.totient := by positivity
  have first := (lt_div_iff₀ den).mp widths.1
  have last := widths.2
  rw [←mul_div_assoc] at last
  have upper := (div_le_iff₀ den).mp last
  change 2^M.totient < C ∧ 4*C ≤ 7*2^M.totient
  exact ⟨by exact_mod_cast (by simpa using first : (2:ℚ)^M.totient < C),by exact_mod_cast upper⟩

theorem even_order_missing {a c U n : ℕ} {S Q : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q))
    (cn : c < n) (no : Odd n) (even : Even n.primeFactors.card) (block : 4^n+1∣2^a+1)
    (roots : ∀q∈Q,2*q-1∈S)
    (joint : ∀A⊆Q,(∏q∈A,((2:ℚ)^(Nat.clog 2 (2*q-1))/(2*q-1:ℕ))) ≤ 32/29) :
    ∃w∈S, w∣4^n+1 ∧ orderOf (2:ZMod w)=4*n ∧ c < w ∧ ∀q∈Q,w≠2*q-1 := by
  have pair z (h : z∈S) : z.Prime ∧ z≠2 := ⟨(pr z h).1,by
    rintro rfl;exact (pr 2 h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)⟩
  have form : (2^a+1)*U*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q) := by simpa only [Nat.add_comm 1] using flat
  have ker (z : ℕ) (pz : z.Prime) (d : z∣c) : z∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨pz,d,hc.pos.ne'⟩
  obtain ⟨_,supply,_,_,sq,_,_,_⟩ := OMA.LayerBudget.Generic.facts pair ker form
  have simple (q : ℕ) (h : q∈Q) := sq _ (pair _ (roots q h)).1 (pair _ (roots q h)).2
    (fun d=>(pr _ (roots q h)).2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors d) _))
  let D:=((cyclotomic (4*n) ℤ).eval 2).natAbs
  obtain ⟨lo,hi⟩ := even_cyclotomic_gap no even
  have dv : D∣4^n+1 := cyclo_seed_factor no.pos
  obtain ⟨w,wp,wd,abs⟩ := dyadic_missing (show 0 < D by change 2^((4*n).totient) < D at lo;omega) lo hi (dv.trans block)
    (fun q h=>(pair _ (roots q h)).1) simple joint
  have ws := wd.trans dv
  have w2 : 2 < w := by
    have := wp.two_le
    by_contra! neg
    obtain rfl : w=2 := by omega
    have two : 2∣4^n := dvd_pow (by decide) no.pos.ne'
    omega
  obtain ⟨ord,large⟩ := cyclotomic_order cn wp w2 ws (cyclo_seed_root wp wd)
    (fun j hj jd=>repeated_prime_supply ha hc pr flat wp (by omega) j hj (jd.trans block)) hc.pos
  have nc : w∉c.primeFactors := fun h=>large.not_ge (Nat.le_of_dvd hc.pos (Nat.dvd_of_mem_primeFactors h))
  exact ⟨w,supply w wp (by omega) nc (ws.trans block),ws,ord,large,abs⟩

end Erdos1052.FurtherTree

namespace Erdos1052.FurtherTree
/-- Coherent Gaussian signs and products from the parent factor-step proof. -/
theorem primitive_tower_info :
    let z : GaussianInt := ⟨1,1⟩
    let F : ℕ→ℕ := fun d=>(z^d-1).norm.natAbs
    let G : ℕ→ℕ := fun d=>(z^d+1).norm.natAbs

    (∀{n : ℕ}, Odd n → F n*G n=4^n+1) ∧
    (∀{m j : ℕ}, m=2*j+1 →
      (F m + 2^(j+1) = 2^m+1 ∧ G m = 2^m+1+2^(j+1)) ∨
      (G m + 2^(j+1) = 2^m+1 ∧ F m = 2^m+1+2^(j+1))) := by
  intro z F G
  have cast_F (n : ℕ) : (F n : ℤ) = (z ^ n - 1).norm :=
    Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

  have cast_G (n : ℕ) : (G n : ℤ) = (z ^ n + 1).norm :=
    Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)


  have factor_pair {n : ℕ} (hn : Odd n) : F n * G n = 4 ^ n + 1 := by
    obtain ⟨k, hk⟩ := hn
    have hshape : n = 2 * k + 1 := by omega
    have h4 : z ^ 4 = ((-4 : ℤ) : GaussianInt) := by decide
    have h2 : z ^ 2 = (⟨0, 2⟩ : GaussianInt) := by decide
    have hprod : (z ^ n - 1) * (z ^ n + 1) = z ^ (4 * k) * z ^ 2 - 1 := by
      rw [← pow_add, show 4*k+2 = n*2 by omega, pow_mul]
      ring
    apply Int.ofNat_injective
    change ((F n * G n : ℕ) : ℤ) = ((4 ^ n + 1 : ℕ) : ℤ)
    push_cast
    rw [cast_F, cast_G, ← Zsqrtd.norm_mul, hprod, pow_mul, h4, ← Int.cast_pow, h2]
    rw [hshape, pow_add, pow_mul]
    simp [Zsqrtd.norm, Zsqrtd.re_mul, Zsqrtd.im_mul, sq]
    ring_nf
    rw [show (16 : ℤ) ^ k = (-4 : ℤ)^k * (-4 : ℤ)^k by rw [← mul_pow]; norm_num]
    have hreal : ((-4 : GaussianInt) ^ k).re = (-4 : ℤ)^k := by
      change (((-4 : ℤ) : GaussianInt)^k).re = _
      rw [← Int.cast_pow, Zsqrtd.re_intCast]
    have himag : ((-4 : GaussianInt) ^ k).im = 0 := by
      change (((-4 : ℤ) : GaussianInt)^k).im = _
      rw [← Int.cast_pow, Zsqrtd.im_intCast]
    rw [hreal, himag]
    ring

  have coordinates_of_odd_power (j : ℕ) :
      (((z ^ (2*j+1)).re = (2 : ℤ)^j) ∨ (z ^ (2*j+1)).re = -(2 : ℤ)^j) ∧
      (((z ^ (2*j+1)).im = (2 : ℤ)^j) ∨ (z ^ (2*j+1)).im = -(2 : ℤ)^j) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 2*(j+1)+1=(2*j+1)+2 by omega, pow_add,
        show z^2=(⟨0,2⟩ : GaussianInt) by decide, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ (2:ℤ)]
      simp only [mul_zero, neg_one_mul, zero_add, add_zero]
      rcases ih with ⟨hr | hr, hi | hi⟩ <;> rw [hr, hi] <;> simp


  have opposite_deviations {m j : ℕ} (e : m=2*j+1) :
      (F m + 2^(j+1) = 2^m+1 ∧ G m = 2^m+1+2^(j+1)) ∨
      (G m + 2^(j+1) = 2^m+1 ∧ F m = 2^m+1+2^(j+1)) := by
    let x := z^m
    have hn : x.norm = (2:ℤ)^m := by
      change (Zsqrtd.normMonoidHom (z^m)) = _
      rw [map_pow, show Zsqrtd.normMonoidHom z = 2 by decide]
    have hf : (F m : ℤ) = x.norm + 1 - 2*x.re := by
      rw [cast_F]; change (x-1).norm = _
      simp [Zsqrtd.norm]
      ring
    have hg : (G m : ℤ) = x.norm + 1 + 2*x.re := by
      rw [cast_G]; change (x+1).norm = _
      simp [Zsqrtd.norm]
      ring
    have signs : x.re = (2 : ℤ)^j ∨ x.re = -(2 : ℤ)^j := by
      dsimp [x]; rw [e]; exact (coordinates_of_odd_power j).1
    rw [hn] at hf hg
    rcases signs with h | h
    · left; rw [h] at hf hg
      constructor <;> zify <;> rw [pow_succ] <;> linarith
    · right; rw [h] at hf hg
      constructor <;> zify <;> rw [pow_succ] <;> linarith

  exact ⟨factor_pair,opposite_deviations⟩
end Erdos1052.FurtherTree
namespace Erdos1052.FurtherTree
open Finset

private theorem lower_product {T : Finset ℕ} (z : ℕ → ℚ) (nn : ∀i∈T,0 ≤ z i)
    (cap : ∀i∈T,z i ≤ 1) : 1-∑i∈T,z i ≤ ∏i∈T,(1-z i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T h ih =>
    have lo (j) (hj : j∈T) := nn j (mem_insert_of_mem hj)
    have hi (j) (hj : j∈T) := cap j (mem_insert_of_mem hj)
    have b := mul_le_mul_of_nonneg_left (ih lo hi) (sub_nonneg.mpr (cap i (mem_insert_self ..)))
    have d := mul_nonneg (nn i (mem_insert_self ..)) (sum_nonneg lo)
    rw [sum_insert h,prod_insert h]
    linarith

theorem eighth_tail (T : Finset ℕ) (lo : ∀i∈T, 1 ≤ i) :
    (∑i∈T,(1/8:ℚ)^i) ≤ 1/7 := by
  let M:=T.sup id+1
  have sub : T⊆Ico 1 M := fun i hi=>mem_Ico.mpr ⟨lo i hi,Nat.lt_succ_of_le (le_sup hi : id i ≤ T.sup id)⟩
  have s := sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>by positivity : ∀i∈Ico 1 M,i∉T → 0 ≤ (1/8:ℚ)^i)
  have eq := geom_sum_Ico (x:=(1/8:ℚ)) (by norm_num) (show 1≤M by dsimp [M]; omega)
  rw [eq] at s
  have h : 0≤(1/8:ℚ)^M := by positivity
  norm_num at s
  linarith

theorem gaussian_local_bounds {t x : ℚ} (ht : 0≤t) (tc : t≤1/2)
    (shape : x=1+t+t^2/2 ∨ x=1-t+t^2/2) :
    1-t≤x ∧ (1-t)*x≤1 ∧ 0<x := by
  have ts : 0≤t^2 := sq_nonneg _
  have cube : 0≤t^2*t := mul_nonneg ts ht
  have quad : t*t≤t := by nlinarith only [mul_le_mul_of_nonneg_left tc ht,ht]
  rcases shape with rfl|rfl <;> constructor
  all_goals try constructor
  all_goals nlinarith

theorem gaussian_signed_bounds {t x : ℚ} {e : ℤ} (ht : 0≤t) (tc : t≤1/2)
    (shape : x=1+t+t^2/2 ∨ x=1-t+t^2/2) (sign : e=1 ∨ e= -1) :
    (1-t≤x^e ∧ (1-t)*(x^e)≤1) := by
  obtain ⟨lo,hi,pos⟩ := gaussian_local_bounds ht tc shape
  rcases sign with rfl|rfl
  · simpa using And.intro lo hi
  · rw [zpow_neg_one,←one_div,le_div_iff₀ pos,mul_one_div,div_le_iff₀ pos]
    exact ⟨hi,by linarith⟩

theorem gaussian_lead_choice {y F G : ℚ} {e : ℤ} (yp : 0<y) (yc : y≤1/2)
    (sign : e=1 ∨ e= -1)
    (shape : (F=1+y+y^2/2 ∧ G=1-y+y^2/2) ∨ (G=1+y+y^2/2 ∧ F=1-y+y^2/2)) :
    (1+y≤F^e ∧ F^e≤13/8) ∨ (1+y≤G^e ∧ G^e≤13/8) := by
  have square := sq_nonneg y
  have upper := mul_le_mul yc yc yp.le (by norm_num)
  have cube := mul_le_mul_of_nonneg_left (show y≤1 by linarith) square
  have lower : (y-1/2)^2≥0 := sq_nonneg _
  have pos : 0<1-y+y^2/2 := by linarith
  have posCase : 1+y≤1+y+y^2/2 ∧ 1+y+y^2/2≤13/8 := by constructor <;> linarith
  have negCase : 1+y≤(1-y+y^2/2)⁻¹ ∧ (1-y+y^2/2)⁻¹≤13/8 := by
    rw [←one_div,le_div_iff₀ pos,div_le_iff₀ pos]
    constructor <;> nlinarith
  rcases sign with rfl|rfl <;> rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (by simpa using posCase)
  · exact Or.inr (by simpa using posCase)
  · exact Or.inr (by simpa using negCase)
  · exact Or.inl (by simpa using negCase)

theorem gaussian_tail_gap {T : Finset ℕ} {v z : ℕ → ℚ} {lead y : ℚ}
    (yp : 0<y) (yc : y≤1/2) (low : 1+y≤lead) (high : lead≤13/8)
    (nn : ∀i∈T,0≤z i) (cap : ∀i∈T,z i≤1/2)
    (sum : (∑i∈T,z i) ≤ y/7)
    (term : ∀i∈T,1-z i≤v i ∧ (1-z i)*v i≤1) :
    1<lead*(∏i∈T,v i) ∧ 4*(lead*(∏i∈T,v i))≤7 := by
  let A:=∏i∈T,(1-z i)
  let V:=∏i∈T,v i
  have Az : 1-y/7≤A := le_trans (by linarith) (lower_product z nn (fun i hi=>le_trans (cap i hi) (by norm_num)))
  have vpos (i) (hi : i∈T) : 0≤v i := by have := (term i hi).1;have := cap i hi;linarith
  have Av : A≤V := prod_le_prod (fun i hi=>by have := cap i hi;linarith) (fun i hi=>(term i hi).1)
  have both : A*V≤1 := by
    rw [show A*V=∏i∈T,((1-z i)*v i) from (Finset.prod_mul_distrib).symm]
    exact prod_le_one (fun i hi=>mul_nonneg (by have := cap i hi;linarith) (vpos i hi)) (fun i hi=>(term i hi).2)
  have vp : 0≤V := prod_nonneg vpos
  have hiV : (13/14:ℚ)*V≤1 := le_trans (mul_le_mul_of_nonneg_right (by linarith : 13/14≤A) vp) both
  have prodLo := mul_le_mul low (Az.trans Av) (by linarith : 0≤1-y/7) (by linarith : 0≤lead)
  have tiny := mul_le_mul_of_nonneg_left yc yp.le
  have prodHi := mul_le_mul_of_nonneg_right high vp
  change 1 < lead*V ∧ 4*(lead*V)≤7
  constructor <;> nlinarith

end Erdos1052.FurtherTree
namespace Erdos1052.FurtherTree
open Finset ArithmeticFunction UniqueFactorizationMonoid
open scoped Classical ArithmeticFunction.Moebius

theorem odd_moebius_multiple {n : ℕ} (no : Odd n) (i : ℕ) (hi : i∈n.divisors)
    (nz : μ (n/i)≠0) :
    let b:=n/radical n
    i = (2*(i/b/2)+1)*b := by
  intro b
  have id := (Nat.mem_divisors.mp hi).1
  have sq := moebius_ne_zero_iff_squarefree.mp nz
  have radDiv := (dvd_radical_iff sq.isRadical no.pos.ne').mpr (Nat.div_dvd_of_dvd id)
  have bd := Nat.div_dvd_div_left (radical_dvd_self (a:=n)) radDiv
  rw [Nat.div_div_self id no.pos.ne'] at bd
  change b∣i at bd
  have eq := Nat.div_mul_cancel bd
  have io := no.of_dvd_nat id
  have ko := (Nat.odd_mul.mp (eq ▸ io)).1
  have he : 2*(i/b/2)+1=i/b := by have := Nat.odd_iff.mp ko;omega
  rw [he,eq]

theorem sparse_gaussian_tail (T : Finset ℕ) {b : ℕ} (bo : Odd b) (b3 : 3≤b)
    (sparse : ∀i∈T,i=(2*(i/b/2)+1)*b ∧ i≠b) :
    (∑i∈T,(1/2:ℚ)^(i/2)) ≤ (1/2:ℚ)^(b/2)/7 := by
  let k:=fun i : ℕ=>i/b/2
  let y:=(1/2:ℚ)^(b/2)
  have yp : 0<y := by dsimp [y];positivity
  have scale (i : ℕ) (h : i∈T) : (1/2:ℚ)^(i/2) ≤ y*(1/8:ℚ)^k i := by
    obtain ⟨e,_⟩ := sparse i h
    change i=(2*k i+1)*b at e
    have bpar := Nat.odd_iff.mp bo
    have half : i/2=b/2+k i*b := by
      have ex : i=2*(k i*b)+b := e.trans (by ring)
      omega
    rw [half,pow_add,Nat.mul_comm (k i) b,pow_mul]
    apply mul_le_mul_of_nonneg_left _ yp.le
    apply pow_le_pow_left₀ (by positivity)
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤1/2) (by norm_num) b3).trans (by norm_num)
  have inj : Set.InjOn k (↑T) := by
    intro x hx z hz eq
    have ex := (sparse x hx).1
    have ez := (sparse z hz).1
    change k x=k z at eq
    change x=(2*k x+1)*b at ex
    change z=(2*k z+1)*b at ez
    rw [eq] at ex
    exact ex.trans ez.symm
  have lo (j) (h : j∈T.image k) : 1≤j := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨e,neq⟩ := sparse i hi
    change i=(2*k i+1)*b at e
    by_contra! small
    have z : k i=0 := by omega
    simp [z] at e
    exact neq e
  calc
    _ ≤ ∑i∈T,y*(1/8:ℚ)^k i := sum_le_sum scale
    _ = y*(∑j∈T.image k,(1/8:ℚ)^j) := by rw [Finset.mul_sum,Finset.sum_image inj]
    _ ≤ y*(1/7) := mul_le_mul_of_nonneg_left (eighth_tail _ lo) yp.le
    _ = _ := by dsimp [y];ring

end Erdos1052.FurtherTree
namespace Erdos1052.FurtherTree
open Finset Polynomial ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

theorem gaussian_norm_product (u : GaussianInt) {n : ℕ} (hn : 0<n) :
    (∏d∈n.divisors,((cyclotomic d GaussianInt).eval u).norm.natAbs) =
      (u^n-1).norm.natAbs := by
  have eq := congrArg (fun p : GaussianInt[X]=>p.eval u) (prod_cyclotomic_eq_X_pow_sub_one hn GaussianInt)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at eq
  let f := Int.natAbsHom.toMonoidHom.comp (Zsqrtd.normMonoidHom (d:= -1))
  exact (map_prod f _ _).symm.trans (congrArg f eq)

theorem gaussian_primitive_ratio (u : GaussianInt) (un : u.norm=2) {n : ℕ} (npos : 0<n) :
   (((cyclotomic n GaussianInt).eval u).norm.natAbs : ℚ)/2^n.totient =
     ∏d∈n.divisors,(((u^d-1).norm.natAbs:ℚ)/2^d)^μ (n/d) := by
  let f := fun d : ℕ=>(((cyclotomic d GaussianInt).eval u).norm.natAbs:ℚ)/2^d.totient
  let g := fun d : ℕ=>((u^d-1).norm.natAbs:ℚ)/2^d
  have nz (d : ℕ) (dh : 0<d) : (u^d-1).norm.natAbs≠0 := by
    intro h
    have e := (GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp h))
    have e1 := sub_eq_zero.mp e
    have nrm := congrArg (Zsqrtd.normMonoidHom (d:= -1)) e1
    rw [map_pow,map_one,show Zsqrtd.normMonoidHom u=2 from un] at nrm
    have := pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) dh
    norm_num at this
    omega
  have fn (d : ℕ) (dh : 0<d) : f d≠0 := by
    apply div_ne_zero _ (by positivity)
    exact_mod_cast (fun h : ((cyclotomic d GaussianInt).eval u).norm.natAbs=0=>nz d dh (by
      rw [←gaussian_norm_product u dh];exact prod_eq_zero (Nat.mem_divisors_self _ dh.ne') h))
  have gn (d : ℕ) (dh : 0<d) : g d≠0 := div_ne_zero (by exact_mod_cast nz d dh) (by positivity)
  have mul (j : ℕ) (jh : 0<j) : (∏d∈j.divisors,f d)=g j := by
    dsimp [f,g]
    rw [prod_div_distrib,prod_pow_eq_pow_sum,Nat.sum_totient]
    congr 1
    exact_mod_cast gaussian_norm_product u jh
  have inv := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero fn gn).mp mul n npos
  rw [Nat.prod_divisorsAntidiagonal' (fun x y=>g y ^ μ x)] at inv
  exact inv.symm

theorem odd_cyclotomic_product {n : ℕ} (ho : Odd n) :
    (∏d∈n.divisors,((cyclotomic (4*d) ℤ).eval 2).natAbs) = 4^n+1 := by
  have twice (d : ℕ) : (cyclotomic (4*d) ℤ).eval 2=(cyclotomic (2*d) ℤ).eval 4 := by
    have eq := congrArg (fun P : ℤ[X]=>P.eval 2)
      (cyclotomic_expand_eq_cyclotomic Nat.prime_two (dvd_mul_right 2 d) ℤ)
    rw [expand_eval] at eq
    rw [show 4*d=(2*d)*2 by ring]
    exact eq.symm
  have pair (d : ℕ) (hd : d∈n.divisors) :
      (cyclotomic (4*d) ℤ).eval 2*(cyclotomic d ℤ).eval 4=(cyclotomic d ℤ).eval 16 := by
    have eq := congrArg (fun P : ℤ[X]=>P.eval 4) (cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two
      (ho.of_dvd_nat (Nat.mem_divisors.mp hd).1).not_two_dvd_nat ℤ)
    rw [expand_eval,eval_mul] at eq
    rw [twice,Nat.mul_comm 2 d]
    exact eq.symm
  have poly (v : ℤ) : (∏d∈n.divisors,(cyclotomic d ℤ).eval v)=v^n-1 := by
    simpa only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] using
      congrArg (fun P : ℤ[X]=>P.eval v) (prod_cyclotomic_eq_X_pow_sub_one ho.pos ℤ)
  have prod := prod_congr rfl pair
  rw [prod_mul_distrib,poly,poly] at prod
  have p4 : (4:ℤ)≤4^n := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℤ)≤4) ho.pos)
  have eq : (∏d∈n.divisors,(cyclotomic (4*d) ℤ).eval 2)=(4:ℤ)^n+1 := by
    apply mul_right_cancel₀ (by omega : (4:ℤ)^n-1≠0)
    rw [prod,show (16:ℤ)^n=(4^n)^2 by rw [←pow_mul, mul_comm n 2,pow_mul];norm_num]
    ring
  have natEq := congrArg Int.natAbsHom eq
  rw [map_prod] at natEq
  change (∏d∈n.divisors,((cyclotomic (4*d) ℤ).eval 2).natAbs)=((4:ℤ)^n+1).natAbs at natEq
  simpa only [show (4:ℤ)^n+1=((4^n+1:ℕ):ℤ) by push_cast;rfl,Int.natAbs_natCast] using natEq

theorem gaussian_primitive_pair {n : ℕ} (ho : Odd n) :
    let z : GaussianInt := ⟨1,1⟩
    let F : ℕ→ℕ := fun d=>(z^d-1).norm.natAbs
    let G : ℕ→ℕ := fun d=>(z^d+1).norm.natAbs
    ((cyclotomic n GaussianInt).eval z).norm.natAbs *
      ((cyclotomic n GaussianInt).eval (-z)).norm.natAbs =
    ((cyclotomic (4*n) ℤ).eval 2).natAbs := by
  intro z F G
  obtain ⟨factor_pair,_⟩ := primitive_tower_info
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let A:=fun d : ℕ=>((cyclotomic d GaussianInt).eval z).norm.natAbs
    let B:=fun d : ℕ=>((cyclotomic d GaussianInt).eval (-z)).norm.natAbs
    let C:=fun d : ℕ=>((cyclotomic (4*d) ℤ).eval 2).natAbs
    have h1 := gaussian_norm_product z ho.pos
    have h2 := gaussian_norm_product (-z) ho.pos
    change (∏d∈n.divisors, A d)=F n at h1
    change (∏d∈n.divisors, B d)=((-z)^n-1).norm.natAbs at h2
    rw [ho.neg_pow,show -(z^n)-1= -(z^n+1) by ring,Zsqrtd.norm_neg] at h2
    have eq : (∏d∈n.divisors,A d*B d)=∏d∈n.divisors,C d := by
      rw [prod_mul_distrib,h1,h2,odd_cyclotomic_product ho]
      exact factor_pair ho
    have proper : (∏d∈n.properDivisors,A d*B d)=∏d∈n.properDivisors,C d :=
      prod_congr rfl (fun d hd=>ih d (Nat.mem_properDivisors.mp hd).2 (ho.of_dvd_nat (Nat.mem_properDivisors.mp hd).1))
    rw [←Nat.cons_self_properDivisors ho.pos.ne',prod_cons,prod_cons,proper] at eq
    exact Nat.eq_of_mul_eq_mul_right
      (prod_pos (fun d _=>Int.natAbs_pos.mpr (cyclotomic_pos' _ (by norm_num : (1:ℤ)<2)).ne')) eq

end Erdos1052.FurtherTree
namespace Erdos1052.FurtherTree
open Finset Polynomial ArithmeticFunction UniqueFactorizationMonoid
open scoped Classical ArithmeticFunction.Moebius

theorem two_gaussian_shapes {d : ℕ} (od : Odd d) :
    let z : GaussianInt := ⟨1,1⟩
    let F : ℕ→ℕ := fun d=>(z^d-1).norm.natAbs
    let G : ℕ→ℕ := fun d=>(z^d+1).norm.natAbs
    let Y:=(1/2:ℚ)^(d/2)
    let f:=((z^d-1).norm.natAbs:ℚ)/2^d
    let g:=(((-z)^d-1).norm.natAbs:ℚ)/2^d
    (f=1+Y+Y^2/2 ∧ g=1-Y+Y^2/2) ∨ (g=1+Y+Y^2/2 ∧ f=1-Y+Y^2/2) := by
  intro z F G Y f g
  obtain ⟨_,opposite_deviations⟩ := primitive_tower_info
  let j:=d/2
  have e : d=2*j+1 := by have := Nat.odd_iff.mp od; dsimp [j];omega
  have negg : ((-z)^d-1).norm.natAbs=G d := by rw [od.neg_pow,show -(z^d)-1= -(z^d+1) by ring,Zsqrtd.norm_neg]
  have low (x : ℕ) (eq : x+2^(j+1)=2^d+1) : (x:ℚ)/2^d=1-Y+Y^2/2 := by
    have eqr : (x:ℚ)+2^(j+1)=2^d+1 := by exact_mod_cast eq
    rw [pow_succ (2:ℚ) j] at eqr
    rw [show (2:ℚ)^d=(2^j)^2*2 by rw [e,pow_succ,mul_comm 2 j,pow_mul]] at eqr ⊢
    change _=1-(1/2:ℚ)^j+((1/2:ℚ)^j)^2/2
    rw [one_div,inv_pow]
    field_simp
    linarith
  have high (x : ℕ) (eq : x=2^d+1+2^(j+1)) : (x:ℚ)/2^d=1+Y+Y^2/2 := by
    have eqr : (x:ℚ)=2^d+1+2^(j+1) := by exact_mod_cast eq
    rw [pow_succ (2:ℚ) j] at eqr
    rw [show (2:ℚ)^d=(2^j)^2*2 by rw [e,pow_succ,mul_comm 2 j,pow_mul]] at eqr ⊢
    change _=1+(1/2:ℚ)^j+((1/2:ℚ)^j)^2/2
    rw [one_div,inv_pow]
    field_simp
    linarith
  change ( (F d:ℚ)/2^d=_ ∧ _ ) ∨ (_ ∧ (F d:ℚ)/2^d=_)
  dsimp only [g]
  rw [negg]
  rcases opposite_deviations e with ⟨hf,hg⟩ | ⟨hg,hf⟩
  · exact Or.inr ⟨high _ hg,low _ hf⟩
  · exact Or.inl ⟨high _ hf,low _ hg⟩

theorem gaussian_primitive_gap {n : ℕ} (no : Odd n) (large : 3 ≤ n/radical n) :
    ∃ D : ℕ, D∣((cyclotomic (4*n) ℤ).eval 2).natAbs ∧
       2^n.totient < D ∧ 4*D ≤ 7*2^n.totient := by
  let z : GaussianInt:=⟨1,1⟩
  let b:=n/radical n
  let e:=fun i : ℕ=>μ (n/i)
  let zt:=fun i : ℕ=>(1/2:ℚ)^(i/2)
  let normalized := fun u : GaussianInt=>fun i : ℕ=>((u^i-1).norm.natAbs:ℚ)/2^i
  let T:=(n.divisors.erase b).filter (fun i=>e i≠0)
  obtain ⟨mem,idx,_⟩ := least_moebius_index n no.pos
  change b∈n.divisors at mem
  change n/b=radical n at idx
  have bOdd := no.of_dvd_nat (Nat.mem_divisors.mp mem).1
  have yp : 0 < zt b := by dsimp [zt];positivity
  have yc : zt b ≤ 1/2 := by
    have h : 1 ≤ b/2 := by change 3 ≤ b at large;omega
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num) h).trans (by norm_num)
  have nonz : e b≠0 := by change μ (n/b)≠0;rw [idx];exact moebius_ne_zero_iff_squarefree.mpr squarefree_radical
  have sign (i : ℕ) (h : e i≠0) : e i=1 ∨ e i= -1 := by
    rcases moebius_eq_or (n/i) with h0|h0|h0 <;> dsimp [e] at * <;> omega
  have shape (i : ℕ) (hi : i∈n.divisors) := two_gaussian_shapes (no.of_dvd_nat (Nat.mem_divisors.mp hi).1)
  have pr := gaussian_lead_choice yp yc (sign b nonz) (shape b mem)
  have prop (i : ℕ) (hi : i∈T) : i=(2*(i/b/2)+1)*b ∧ i≠b :=
    ⟨odd_moebius_multiple no i (mem_erase.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2,
      (mem_erase.mp (mem_filter.mp hi).1).1⟩
  have limit := sparse_gaussian_tail T bOdd large prop
  have tc (i) (hi : i∈T) : zt i ≤ 1/2 := by
    have ib : b ≤ i := by
      obtain ⟨h,_⟩ := prop i hi
      calc b = 1*b := (one_mul _).symm
           _ ≤ (2*(i/b/2)+1)*b := Nat.mul_le_mul_right _ (by omega)
           _ = i := h.symm
    have half : 1 ≤ i/2 := by change 3 ≤ b at large;omega
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num) half).trans (by norm_num)
  have idn (u : GaussianInt) :
      (∏i∈n.divisors,(normalized u i)^e i)= (normalized u b)^e b*(∏i∈T,(normalized u i)^e i) := by
    have noT : b∉T := fun h=>(mem_erase.mp (mem_filter.mp h).1).1 rfl
    rw [←Finset.prod_insert (f:=fun i=>(normalized u i)^e i) noT]
    symm
    apply Finset.prod_subset (insert_subset mem ((filter_subset ..).trans (erase_subset ..)))
    intro i im notin
    have nb : i≠b := fun e=>notin (e ▸ mem_insert_self ..)
    have zero : e i=0 := by
      by_contra h
      exact notin (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨nb,im⟩,h⟩))
    rw [zero,zpow_zero]
  have zero {i : ℕ} : 0 ≤ zt i := by dsimp [zt];positivity
  have finish (u : GaussianInt) (norm : u.norm=2)
      (lead : 1+zt b ≤ (normalized u b)^e b ∧ (normalized u b)^e b ≤ 13/8)
      (hsh : ∀i∈n.divisors,normalized u i=1+zt i+(zt i)^2/2 ∨ normalized u i=1-zt i+(zt i)^2/2)
      (div : ((cyclotomic n GaussianInt).eval u).norm.natAbs∣((cyclotomic (4*n) ℤ).eval 2).natAbs) :
      ∃D : ℕ,D∣((cyclotomic (4*n) ℤ).eval 2).natAbs ∧ 2^n.totient < D ∧ 4*D ≤ 7*2^n.totient := by
    let v:=fun i : ℕ=>(normalized u i)^e i
    have term (i) (h : i∈T) : 1-zt i ≤ v i ∧ (1-zt i)*v i ≤ 1 :=
      gaussian_signed_bounds zero (tc i h) (hsh i (mem_erase.mp (mem_filter.mp h).1).2) (sign i (mem_filter.mp h).2)
    have lim := gaussian_tail_gap yp yc lead.1 lead.2 (fun _ _=>zero) tc limit term
    change 1 < (normalized u b)^e b*(∏i∈T,(normalized u i)^e i) ∧ 4*((normalized u b)^e b*(∏i∈T,(normalized u i)^e i)) ≤ 7 at lim
    rw [←idn] at lim
    have eq := gaussian_primitive_ratio u norm no.pos
    change _=(∏i∈n.divisors,(normalized u i)^e i) at eq
    rw [←eq] at lim
    refine ⟨_,div,?_,?_⟩
    · exact_mod_cast (show (2:ℚ)^n.totient < (((cyclotomic n GaussianInt).eval u).norm.natAbs:ℚ) from by simpa using (lt_div_iff₀ (by positivity)).mp lim.1)
    · have cap := lim.2
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at cap
      exact_mod_cast cap
  have pair := gaussian_primitive_pair no
  rcases pr with first|second
  · apply finish z (by decide) first _ (pair ▸ dvd_mul_right _ _)
    intro i hi
    rcases shape i hi with ⟨a,_⟩ | ⟨_,a⟩
    · exact Or.inl a
    · exact Or.inr a
  · apply finish (-z) (by decide) second _ (pair ▸ dvd_mul_left _ _)
    intro i hi
    rcases shape i hi with ⟨_,a⟩ | ⟨a,_⟩
    · exact Or.inr a
    · exact Or.inl a

end Erdos1052.FurtherTree
namespace Erdos1052.FurtherTree
open Finset Polynomial ArithmeticFunction UniqueFactorizationMonoid
open scoped Classical ArithmeticFunction.Moebius

private theorem squarefree_lower {T : Finset ℕ} (z : ℕ→ℚ) (low : ∀i∈T,0 ≤ z i) (high : ∀i∈T,z i ≤ 1) :
    1-∑i∈T,z i≤∏i∈T,(1-z i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T no ih =>
    have L (x) (hx : x∈T) := low x (mem_insert_of_mem hx)
    have H (x) (hx : x∈T) := high x (mem_insert_of_mem hx)
    have li := low i (mem_insert_self ..)
    have hi := high i (mem_insert_self ..)
    have non := Finset.sum_nonneg L
    rw [Finset.sum_insert no,Finset.prod_insert no]
    have h := mul_le_mul_of_nonneg_left (ih L H) (sub_nonneg.mpr hi)
    nlinarith only [h,mul_nonneg li non]

private theorem squarefree_tail (T : Finset ℕ) (b : ℕ) (lower : ∀i∈T,b ≤ i) :
    (∑i∈T,(1/2:ℚ)^i) ≤ 2*(1/2:ℚ)^b := by
  let M:=T.sup id+1
  have sub : T⊆Ico b M := fun i hi=>mem_Ico.mpr ⟨lower i hi,Nat.lt_succ_of_le (Finset.le_sup hi : id i ≤ T.sup id)⟩
  have sum := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>by positivity : ∀i∈Ico b M,i∉T → 0 ≤ (1/2:ℚ)^i)
  by_cases bm : b ≤ M
  · have exactSum := geom_sum_Ico (x:=(1/2:ℚ)) (by norm_num) bm
    rw [exactSum] at sum
    have : 0 ≤ (1/2:ℚ)^M := by positivity
    norm_num only [show (1/2:ℚ)-1= -(1/2) by norm_num,div_neg,div_div_eq_mul_div,div_one] at sum
    linarith
  · have empty : T=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi=>by have := mem_Ico.mp (sub hi);omega)
    simp [empty]


theorem squarefree_signed_gap (T : Finset ℕ) (e : ℕ→ℤ) (inside : 2∈T)
    (first : e 2=1) (vals : ∀i∈T,e i=0 ∨ e i=1 ∨ e i= -1)
    (sparse : ∀i∈T,e i≠0 → i≠2 → 4 ≤ i) :
    1 < 2*(∏i∈T,(1-(1/2:ℚ)^i)^e i) ∧ 8*(∏i∈T,(1-(1/2:ℚ)^i)^e i) ≤ 7 := by
  let A:=(T.erase 2).filter (fun i=>e i≠0)
  let z:=fun i : ℕ=>(1/2:ℚ)^i
  let v:=fun i : ℕ=>(1-z i)^e i
  have low (i) (hi : i∈A) : 4 ≤ i := sparse i (mem_erase.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2 (mem_erase.mp (mem_filter.mp hi).1).1
  have sum := squarefree_tail A 4 low
  change (∑i∈A,z i) ≤ 2*(1/2:ℚ)^4 at sum
  norm_num at sum
  have cap (i) (hi : i∈A) : z i ≤ 1/16 := (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num) (low i hi)).trans (by norm_num)
  have terms (i) (hi : i∈A) : 1-z i ≤ v i ∧ (1-z i)*v i ≤ 1 := by
    have bound := cap i hi
    have pos : 0 < z i := by dsimp [z];positivity
    have w : 0 < 1-z i := by linarith
    obtain h|h|h := vals i (mem_erase.mp (mem_filter.mp hi).1).2
    · exact ((mem_filter.mp hi).2 h).elim
    · dsimp [v];rw [h,zpow_one];exact ⟨le_rfl,by nlinarith only [mul_le_mul_of_nonneg_left (show 1-z i ≤ 1 by linarith) w.le,pos.le]⟩
    · dsimp [v];rw [h,zpow_neg_one,←one_div,le_div_iff₀ w,mul_one_div,div_self w.ne']
      exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left (show 1-z i ≤ 1 by linarith) w.le,pos.le],le_rfl⟩
  have p := squarefree_lower z (fun i _=>by dsimp [z];positivity : ∀i∈A, 0 ≤ z i) (fun i hi=>(cap i hi).trans (by norm_num))
  have zo (i) (hi : i∈A) : 0 ≤ 1-z i := by have := cap i hi;linarith
  have vo (i) (hi : i∈A) : 0 ≤ v i := (zo i hi).trans (terms i hi).1
  have av : (∏i∈A,(1-z i)) ≤ ∏i∈A,v i := prod_le_prod zo (fun i h=>(terms i h).1)
  have prod : (∏i∈A,(1-z i))*(∏i∈A,v i) ≤ 1 := by
    rw [←prod_mul_distrib]
    exact prod_le_one (fun i h=>mul_nonneg (zo i h) (vo i h)) (fun i h=>(terms i h).2)
  have hiV := le_trans (mul_le_mul_of_nonneg_right (by linarith : (7/8:ℚ)≤∏i∈A,(1-z i)) (prod_nonneg vo)) prod
  have sub : insert 2 A⊆T := insert_subset inside ((filter_subset ..).trans (erase_subset ..))
  have whole : (∏i∈T,v i)=(3/4)*(∏i∈A,v i) := by
    rw [←Finset.prod_subset sub,prod_insert (fun hi=>(mem_erase.mp (mem_filter.mp hi).1).1 rfl)]
    · change v 2*(∏i∈A,v i)=(3/4)*(∏i∈A,v i)
      congr 1
      norm_num [v,z,first]
    · intro i hi ni
      have zero : e i=0 := by
        by_contra ne;exact ni (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨fun eq=> ni (eq ▸ mem_insert_self ..),hi⟩,ne⟩))
      dsimp [v];rw [zero,zpow_zero]
  change 1 < 2*(∏i∈T,v i) ∧ 8*(∏i∈T,v i) ≤ 7
  rw [whole];constructor <;> linarith

theorem squarefree_odd_gap {n : ℕ} (no : Odd n) (sf : Squarefree n) (odd : Odd n.primeFactors.card) :
    ∃s : ℕ,2^s < ((cyclotomic (4*n) ℤ).eval 2).natAbs ∧
      4*((cyclotomic (4*n) ℤ).eval 2).natAbs ≤ 7*2^s := by
  let M:=4*n
  have mp : 0 < M := Nat.mul_pos (by decide) no.pos
  have cop : IsRelPrime (4:ℕ) n := (Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_two_left.mpr no).pow_left 2))
  have rad : radical M=2*n := by
    change radical (4*n)=_
    rw [radical_mul cop,show radical (4:ℕ)=2 by rw [Nat.radical_eq_prod_primeFactors,show (4:ℕ).primeFactors={2} from Nat.primeFactors_prime_pow (by decide : 2≠0) Nat.prime_two];simp,
      Nat.radical_eq_prod_primeFactors,Nat.prod_primeFactors_of_squarefree sf]
  have two : M/radical M=2 := by rw [rad];apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) no.pos);dsimp [M];ring
  have mobe : μ (radical M)=1 := by
    rw [moebius_apply_of_squarefree squarefree_radical,cardFactors_apply,
        ←List.toFinset_card_of_nodup (squarefree_radical (a:=M)).nodup_primeFactorsList,Nat.toFinset_factors,Nat.primeFactors_radical]
    have q : M.primeFactors=insert 2 n.primeFactors := by
      change (4*n).primeFactors=_
      rw [Nat.primeFactors_mul (by decide) no.pos.ne',show (4:ℕ).primeFactors={2} from Nat.primeFactors_prime_pow (by decide : 2≠0) Nat.prime_two]
      simp
    have skip : 2∉n.primeFactors := fun h=>no.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
    rw [q,card_insert_of_notMem skip,pow_succ,odd.neg_one_pow]
    norm_num
  obtain ⟨mem,eq,rest⟩ := least_moebius_index M mp
  rw [two] at mem eq rest
  have gap := squarefree_signed_gap M.divisors (fun i=>μ (M/i)) mem (eq ▸ mobe) (fun i _=>moebius_eq_or _) rest
  rw [←cyclotomic_ratio M mp] at gap
  let C:=((cyclotomic M ℤ).eval 2).natAbs
  have idn : (cyclotomic M ℚ).eval 2=(C:ℚ) := by
    have eq:=cyclotomic.eval_apply (2:ℤ) M (Int.castRingHom ℚ)
    dsimp [C];rw [←Int.cast_natCast,Int.natAbs_of_nonneg (cyclotomic_pos' _ (by decide : (1:ℤ) < 2)).le]
    simpa using eq
  obtain ⟨s,hs⟩ : ∃s,M.totient=s+1 := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr mp).ne'
  rw [idn,hs,pow_succ] at gap
  have low := gap.1
  have high := gap.2
  rw [←mul_div_assoc,lt_div_iff₀ (by positivity)] at low
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at high
  refine ⟨s,?_,?_⟩
  · exact_mod_cast (show (2:ℚ)^s < C by linarith)
  · exact_mod_cast (show 4*(C:ℚ) ≤ 7*2^s by linarith)

end Erdos1052.FurtherTree
namespace Erdos1052.FurtherTree
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

/-- Every odd index, including 1, contributes a divisor of its primitive
cyclotomic value just above some power of two. -/
theorem cyclotomic_factor_gap {n : ℕ} (no : Odd n) :
    ∃s D : ℕ,D∣((cyclotomic (4*n) ℤ).eval 2).natAbs ∧ 2^s < D ∧ 4*D ≤ 7*2^s := by
  let C:=((cyclotomic (4*n) ℤ).eval 2).natAbs
  by_cases even : Even n.primeFactors.card
  · obtain ⟨lo,hi⟩ := even_cyclotomic_gap no even
    exact ⟨_,C,dvd_refl _,lo,hi⟩
  by_cases square : Squarefree n
  · obtain ⟨s,lo,hi⟩ := squarefree_odd_gap no square (Nat.not_even_iff_odd.mp even)
    exact ⟨s,C,dvd_refl _,lo,hi⟩
  have rd : radical n∣n := radical_dvd_self
  have bpos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd rd) no.pos
  have bo := no.of_dvd_nat (Nat.div_dvd_of_dvd rd)
  have big : 3 ≤ n/radical n := by
    by_contra! small
    have one : n/radical n=1 := by have := Nat.odd_iff.mp bo;omega
    have eq := Nat.div_mul_cancel rd
    rw [one,one_mul] at eq
    exact square (eq ▸ squarefree_radical)
  obtain ⟨D,cd,lo,hi⟩ := gaussian_primitive_gap no big
  exact ⟨_,D,cd,lo,hi⟩

theorem all_order_missing {a c U n : ℕ} {S Q : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q))
    (cn : c < n) (no : Odd n) (block : 4^n+1∣2^a+1)
    (roots : ∀q∈Q,2*q-1∈S)
    (joint : ∀A⊆Q,(∏q∈A,((2:ℚ)^(Nat.clog 2 (2*q-1))/(2*q-1:ℕ))) ≤ 32/29) :
    ∃w∈S, w∣4^n+1 ∧ orderOf (2:ZMod w)=4*n ∧ c < w ∧ ∀q∈Q,w≠2*q-1 := by
  have pair z (h : z∈S) : z.Prime ∧ z≠2 := ⟨(pr z h).1,by
    rintro rfl;exact (pr 2 h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)⟩
  have form : (2^a+1)*U*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q) := by simpa only [Nat.add_comm 1] using flat
  have ker (z : ℕ) (pz : z.Prime) (d : z∣c) : z∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨pz,d,hc.pos.ne'⟩
  obtain ⟨_,supply,_,_,sq,_,_,_⟩ := OMA.LayerBudget.Generic.facts pair ker form
  have simple (q : ℕ) (h : q∈Q) := sq _ (pair _ (roots q h)).1 (pair _ (roots q h)).2
    (fun d=>(pr _ (roots q h)).2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors d) _))
  let C:=((cyclotomic (4*n) ℤ).eval 2).natAbs
  obtain ⟨s,D,cd,lo,hi⟩ := cyclotomic_factor_gap no
  have dv : D∣4^n+1 := cd.trans (cyclo_seed_factor no.pos)
  obtain ⟨w,wp,wd,abs⟩ := dyadic_missing (show 0 < D by omega) lo hi (dv.trans block)
    (fun q h=>(pair _ (roots q h)).1) simple joint
  have ws := wd.trans dv
  have w2 : 2 < w := by
    have := wp.two_le
    by_contra! neg
    obtain rfl : w=2 := by omega
    have two : 2∣4^n := dvd_pow (by decide) no.pos.ne'
    omega
  obtain ⟨ord,large⟩ := cyclotomic_order cn wp w2 ws (cyclo_seed_root wp (wd.trans cd))
    (fun j hj jd=>repeated_prime_supply ha hc pr flat wp (by omega) j hj (jd.trans block)) hc.pos
  have nc : w∉c.primeFactors := fun h=>large.not_ge (Nat.le_of_dvd hc.pos (Nat.dvd_of_mem_primeFactors h))
  exact ⟨w,supply w wp (by omega) nc (ws.trans block),ws,ord,large,abs⟩

end Erdos1052.FurtherTree

namespace OMA.ResidualGaussian
open Finset
open scoped Classical

theorem component_interval_cost (r : ℚ) (r1 : 1≤r) (L : List ℕ) {d k X : ℕ} {P : Finset ℕ}
    (od : Odd d) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (gap : ∀C∈L,∃t : ℕ,2^t < C ∧ r*(C:ℚ) ≤ 2*(2:ℚ)^t)
    (bal : (L.prod*X)*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q)) :
    r^(L.length-d.primeFactorsList.length) ≤ ∏q∈P,(1+1/(q:ℚ)) := by
  induction L generalizing d k P with
  | nil =>
    simp only [List.length_nil,Nat.zero_sub,pow_zero]
    exact one_le_prod (fun q h=>le_add_of_nonneg_right (by positivity))
  | cons C L ih =>
    obtain ⟨t,lo,hi⟩ := gap C List.mem_cons_self
    have eq : C*(L.prod*X)*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q) := by simpa only [List.prod_cons,mul_assoc] using bal
    obtain ⟨T,sub,i,_,e,ed,first,rest⟩ := split od pr eq
    let R:=P\T
    let d':=d/e
    have dd : d'∣d := Nat.div_dvd_of_dvd ed
    have ro := od.of_dvd_nat dd
    have rp (q : ℕ) (h : q∈R) : q.Prime ∧ q≠2 ∧ ¬q∣d' :=
      ⟨(pr q (sdiff_subset h)).1,(pr q (sdiff_subset h)).2.1,fun hq=>(pr q (sdiff_subset h)).2.2 (hq.trans dd)⟩
    have lower := ih ro rp (fun v h=>gap v (List.mem_cons_of_mem _ h)) rest
    let A:=fun Q : Finset ℕ=>∏q∈Q,(1+1/(q:ℚ))
    change r^(L.length-d'.primeFactorsList.length) ≤ A R at lower
    have fix : A R * A T=A P := Finset.prod_sdiff sub
    have one : 1 ≤ A T := one_le_prod (fun q h=>le_add_of_nonneg_right (by positivity))
    change r^((C::L).length-d.primeFactorsList.length) ≤ A P
    rw [←fix,List.length_cons]
    by_cases pure : e=1
    · have de : d'=d := by simp [d',pure]
      rw [de] at lower
      rw [pure,mul_one] at first
      have acc := abundance_of_eq (d:=1) (fun q h=>(pr q (sub h)).1) (by simpa using first)
      change (C:ℚ)*A T=2^i*1 at acc
      rw [mul_one] at acc
      have ci : C ≤ 2^i := by
        exact_mod_cast (show (C:ℚ) ≤ 2^i from by rw [←acc]; exact le_mul_of_one_le_right (by positivity) one)
      have it : t < i := by
        by_contra! no
        have := Nat.pow_le_pow_right (by decide : 0 < 2) no
        omega
      have lim := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+1 ≤ i by omega)
      rw [pow_succ] at lim
      have pureCost : r ≤ A T := by
        have gr : (2:ℚ)^t*2 ≤ 2^i := by exact_mod_cast lim
        have cp : (0:ℚ) < C := by exact_mod_cast (show 0 < C by omega)
        apply le_of_not_gt
        intro small
        nlinarith only [mul_lt_mul_of_pos_left small cp,acc,hi,gr]
      have er : L.length+1-d.primeFactorsList.length ≤ (L.length-d.primeFactorsList.length)+1 := by omega
      exact (pow_le_pow_right₀ r1 er).trans (by
        rw [pow_succ]; exact mul_le_mul lower pureCost (by linarith : 0≤r) (by exact le_trans (pow_nonneg (by linarith : 0≤r) _) lower))
    · have ep := Nat.pos_of_dvd_of_pos ed od.pos
      have em : 1 ≤ e.primeFactorsList.length := by
        obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd pure
        exact List.length_pos_of_mem ((Nat.mem_primeFactorsList ep.ne').mpr ⟨pp,pd⟩)
      have prod : e*d'=d := Nat.mul_div_cancel' ed
      have size := (Nat.perm_primeFactorsList_mul ep.ne' ro.pos.ne').length_eq
      rw [prod,List.length_append] at size
      have diff : L.length+1-d.primeFactorsList.length ≤ L.length-d'.primeFactorsList.length := by omega
      exact ((pow_le_pow_right₀ r1 diff).trans lower).trans
        (le_mul_of_one_le_right (le_trans (pow_nonneg (by linarith : 0≤r) _) lower) one)

end OMA.ResidualGaussian
/-! Count every divisor of the odd binary index using one primitive Gaussian or cyclotomic component per divisor. -/
namespace OMA.ResidualGaussian
open Finset Polynomial Erdos1052.FurtherTree
open scoped Classical

theorem cyclotomic_family_cost {N d k X : ℕ} {I P : Finset ℕ}
    (idx : ∀j∈I,Odd j) (dv : (∏j∈I,((cyclotomic (4*j) ℤ).eval 2).natAbs)∣N)
    (od : Odd d) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (bal : N*X*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q)) :
    (8/7:ℚ)^(I.card-d.primeFactorsList.length) ≤ ∏q∈P,(1+1/(q:ℚ)) := by
  classical
  have choose (j : ℕ) : ∃D s : ℕ, j∈I → D∣((cyclotomic (4*j) ℤ).eval 2).natAbs ∧
      2^s < D ∧ 4*D ≤ 7*2^s := by
    by_cases h : j∈I
    · obtain ⟨s,D,prop⟩ := cyclotomic_factor_gap (idx j h)
      exact ⟨D,s,fun _=>prop⟩
    · exact ⟨1,0,fun hj=>(h hj).elim⟩
  choose D s prop using choose
  let L:=I.toList.map D
  have plen : L.length=I.card := by simp [L]
  have product : L.prod∣N := by
    dsimp [L];rw [Finset.prod_map_toList]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun j h=>(prop j h).1)).trans dv
  obtain ⟨v,hv⟩ := product
  have gaps (C : ℕ) (h : C∈L) : ∃t : ℕ,2^t < C ∧ (8/7:ℚ)*C ≤ 2*(2:ℚ)^t := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,lo,hi⟩ := prop j (Finset.mem_toList.mp hj)
    refine ⟨s j,lo,?_⟩
    have eq : 4*(D j:ℚ) ≤ 7*(2:ℚ)^(s j) := by exact_mod_cast hi
    linarith
  rw [hv] at bal
  rw [←plen]
  exact component_interval_cost (8/7) (by norm_num) L od pr gaps (X:=v*X) (by simpa [mul_assoc] using bal)

theorem divisor_component_count {m d k X : ℕ} {P : Finset ℕ}
    (mo : Odd m) (od : Odd d) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (bal : (4^m+1)*X*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q))
    (lim : (∏q∈P,(1+1/(q:ℚ))) ≤ 2) :
    m.divisors.card ≤ d.primeFactorsList.length+5 := by
  have cost := cyclotomic_family_cost (I:=m.divisors) (fun j h=>mo.of_dvd_nat (Nat.mem_divisors.mp h).1)
    ((odd_cyclotomic_product mo) ▸ dvd_refl _) od pr bal
  by_contra! no
  have six : 6 ≤ m.divisors.card-d.primeFactorsList.length := by omega
  have top := (pow_le_pow_right₀ (by norm_num : 1≤(8/7:ℚ)) six).trans (cost.trans lim)
  norm_num at top

theorem peeled_divisor_component_count {m d k X : ℕ} {P : Finset ℕ}
    (mo : Odd m) (od : Odd d) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (bal : ((4^m+1)/5)*X*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q))
    (lim : (∏q∈P,(1+1/(q:ℚ))) ≤ 5/4) :
    m.divisors.card ≤ d.primeFactorsList.length+2 := by
  let I:=m.divisors.erase 1
  have one : 1∈m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,mo.pos.ne'⟩
  have eq := odd_cyclotomic_product mo
  have split := Finset.mul_prod_erase m.divisors (fun j=>((cyclotomic (4*j) ℤ).eval 2).natAbs) one
  have base : ((cyclotomic (4*1) ℤ).eval 2).natAbs=5 := by
    have k := odd_cyclotomic_product (show Odd 1 by decide)
    simpa using k
  rw [base,eq] at split
  have exactProd : (∏j∈I,((cyclotomic (4*j) ℤ).eval 2).natAbs)=(4^m+1)/5 := by
    rw [←split,Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
  have cost := cyclotomic_family_cost (I:=I) (fun j h=>mo.of_dvd_nat (Nat.mem_divisors.mp ((erase_subset ..) h)).1)
    (exactProd ▸ dvd_refl _) od pr bal
  have size : I.card=m.divisors.card-1 := card_erase_of_mem one
  by_contra! no
  have two : 2 ≤ I.card-d.primeFactorsList.length := by omega
  have top := (pow_le_pow_right₀ (by norm_num : 1≤(8/7:ℚ)) two).trans (cost.trans lim)
  norm_num at top

theorem fixed_divisor_bound {m c U : ℕ} {S : Finset ℕ} (mo : Odd m) (hc : Odd c) (cu : c ≤ U)
    (pr : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (bal : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) :
    m.divisors.card ≤ c.primeFactorsList.length+5 := by
  apply divisor_component_count mo hc pr bal
  have bound := abundance_of_eq (F:=(4^m+1)*U) (fun q h=>(pr q h).1) bal
  push_cast at bound
  rw [pow_succ,pow_mul,show (2:ℚ)^2=4 by norm_num] at bound
  have cpos : (0:ℚ) < c := by exact_mod_cast hc.pos
  have cu' : (c:ℚ) ≤ U := by exact_mod_cast cu
  have up : (0:ℚ) < U := cpos.trans_le cu'
  have scale : (0:ℚ) < (4^m+1)*U := by positivity
  apply le_of_not_gt
  intro large
  have grow := mul_lt_mul_of_pos_left large scale
  have pay := mul_le_mul_of_nonneg_left cu' (by positivity : (0:ℚ) ≤ 4^m*2)
  nlinarith only [bound,grow,pay,up]

end OMA.ResidualGaussian

namespace Erdos1052.FurtherTree
open Finset
open scoped Classical

theorem fixed_linear_order_bound {m c U K : ℕ} {S Q : Finset ℕ}
    (mo : Odd m) (hc : Odd c) (cu : c ≤ U) (pr : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (bal : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q))
    (roots : ∀q∈Q,(2*q-1).Prime ∧ 5 < 2*q-1 ∧ 2*q-1∣4^m+1)
    (each : ∀d∈m.divisors.erase 1,(Q.filter (fun q=>orderOf (2:ZMod (2*q-1))=4*d)).card ≤ K) :
    (Q.image (fun q=>orderOf (2:ZMod (2*q-1)))).card ≤ c.primeFactorsList.length+4 ∧
      Q.card ≤ (c.primeFactorsList.length+4)*K := by
  have hm := mo.pos
  let I:=m.divisors.erase 1
  let R:=fun d : ℕ=>Q.filter (fun q=>orderOf (2:ZMod (2*q-1))=4*d)
  have cls (q : ℕ) (h : q∈Q) := order_class_of_root hm (roots q h).1 (roots q h).2.1 (roots q h).2.2
  have cnt : I.card ≤ c.primeFactorsList.length+4 := by
    dsimp [I]
    rw [card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩)]
    have h := OMA.ResidualGaussian.fixed_divisor_bound mo hc cu pr bal
    omega
  constructor
  · have sub : Q.image (fun q=>orderOf (2:ZMod (2*q-1)))⊆I.image (fun d=>4*d) := by
      intro w mem
      obtain ⟨q,h,rfl⟩ := mem_image.mp mem
      obtain ⟨d,di,ord⟩ := cls q h
      exact mem_image.mpr ⟨d,di,ord.symm⟩
    exact (card_le_card sub).trans ((card_image_le).trans cnt)
  · have sub : Q⊆I.biUnion R := by
      intro q h
      obtain ⟨d,di,ord⟩ := cls q h
      exact mem_biUnion.mpr ⟨d,di,mem_filter.mpr ⟨h,ord⟩⟩
    have sum : (∑d∈I,(R d).card) ≤ I.card*K := by simpa using (sum_le_sum each)
    exact (card_le_card sub).trans ((card_biUnion_le.trans sum).trans (Nat.mul_le_mul_right K cnt))

end Erdos1052.FurtherTree

namespace Erdos1052.FurtherTree
open Finset
theorem fixed_best_order_bound {m c U K : ℕ} {S Q : Finset ℕ}
    (mo : Odd m) (hc : Odd c) (cu : c ≤ U) (pr : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (bal : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q))
    (roots : ∀q∈Q,(2*q-1).Prime ∧ 5 < 2*q-1 ∧ 2*q-1∣4^m+1)
    (each : ∀d∈m.divisors.erase 1,(Q.filter (fun q=>orderOf (2:ZMod (2*q-1))=4*d)).card ≤ K) :
    let count:=min (2^(c.primeFactorsList.length+1)-1) (c.primeFactorsList.length+4)
    (Q.image (fun q=>orderOf (2:ZMod (2*q-1)))).card ≤ count ∧ Q.card ≤ count*K := by
  intro count
  dsimp only [count]
  rcases le_total (2^(c.primeFactorsList.length+1)-1) (c.primeFactorsList.length+4) with cmp|cmp
  · rw [min_eq_left cmp];exact fixed_one_class_reduction mo hc cu pr bal roots each
  · rw [min_eq_right cmp];exact fixed_linear_order_bound mo hc cu pr bal roots each
end Erdos1052.FurtherTree
/-! Localized Mersenne-exponent counting. The allocation estimates of
@itsrainingmani (#80713) and the threshold argument of @CBaquero
are combined at the actual root product of an arbitrary packet. -/

namespace Erdos1052.ClassThreshold
open Finset ArithmeticFunction

lemma omega_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ S, f i ≠ 0) :
    cardFactors (∏ i ∈ S, f i) = ∑ i ∈ S, cardFactors (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    have hn : ∀ i ∈ S, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [prod_insert hb, sum_insert hb, cardFactors_mul (hf b (mem_insert_self b S))
      (prod_ne_zero_iff.mpr hn), ih hn]

theorem cap_subset {S L : Finset ℕ} (sub : L ⊆ S)
    (cap : (∏ p ∈ S, (p+1)) < 2*(∏ p ∈ S, p)) :
    (∏ p ∈ L, (p+1)) < 2*(∏ p ∈ L, p) := by
  classical
  let R := S \ L
  have dis : Disjoint L R := Finset.disjoint_left.mpr (fun _ hl hr => (mem_sdiff.mp hr).2 hl)
  have union : L∪R=S := union_sdiff_of_subset sub
  have inc : (∏ p ∈ R, p) ≤ ∏ p ∈ R, (p+1) := prod_le_prod' fun _ _ => by omega
  rw [← union,prod_union dis,prod_union dis] at cap
  have less := (Nat.mul_le_mul_left (∏ p ∈ L, (p+1)) inc).trans_lt cap
  rw [← Nat.mul_assoc 2] at less
  exact Nat.lt_of_mul_lt_mul_right less

theorem shifts_two {F M : ℕ} {U : Finset ℕ} (fp : 0<F) (mp : 0<M)
    (pr : ∀ p∈U, p.Prime ∧ 2<p)
    (bal : F*(∏ p∈U,(p+1))=M*(∏ p∈U,p)) :
    (∑ p∈U,(p+1).factorization 2) ≤ M.factorization 2 := by
  have pu := Finset.prod_pos (f:=fun p : ℕ => p) (fun p h => (pr p h).1.pos)
  have oddp : Odd (∏ p∈U,p) := U.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    (fun p h => (pr p h).1.odd_of_ne_two (pr p h).2.ne')
  have z : (∏ p∈U,p).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd oddp.not_two_dvd_nat
  have eq := congrArg (fun x : ℕ => x.factorization 2) bal
  simp only [Nat.factorization_mul fp.ne' (Finset.prod_pos (fun p (_ : p∈U) => Nat.succ_pos p)).ne',
    Nat.factorization_mul mp.ne' pu.ne', Finsupp.add_apply, z, Nat.add_zero,
    Nat.factorization_prod (fun p (_ : p∈U) => (Nat.succ_pos p).ne'), Finsupp.finsetSum_apply] at eq
  change F.factorization 2 + (∑ p∈U,(p+1).factorization 2) = M.factorization 2 at eq
  omega

/-- The two-adic spend is local to the source factor and to its odd payout.
In particular its upper bound is independent of the exponent of the full seed. -/
theorem local_price {F M : ℕ} {U : Finset ℕ} (fp : 0<F) (mp : 0<M)
    (pr : ∀ p∈U, p.Prime ∧ 2<p) (cap : (∏ p∈U,(p+1)) < 2*(∏ p∈U,p))
    (bal : F*(∏ p∈U,(p+1))=M*(∏ p∈U,p)) :
    M < 2*F ∧ (∑ p∈U,(p+1).factorization 2) ≤ Nat.clog 2 F := by
  have pay : M < 2*F := by
    apply Nat.lt_of_mul_lt_mul_right (a:=∏ p∈U,p)
    rw [←bal]
    simpa [Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left cap fp
  have div := Nat.ordProj_dvd M 2
  have bd := Nat.le_of_dvd mp div
  change 2^M.factorization 2 ≤ M at bd
  have ceil := Nat.le_pow_clog (by decide : 1<2) F
  have small : M.factorization 2 ≤ Nat.clog 2 F := by
    by_contra! h
    have he := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show Nat.clog 2 F+1≤M.factorization 2 by omega)
    rw [pow_succ] at he
    omega
  exact ⟨pay,(shifts_two fp mp pr bal).trans small⟩

theorem local_leaves {R U : Finset ℕ} {M : ℕ} (mp : 0<M)
    (pr : ∀ p∈U, p.Prime ∧ 2<p) (rr : ∀ p∈R, p.Prime ∧ 2<p)
    (bal : (∏ p∈R,p)*(∏ p∈U,(p+1))=M*(∏ p∈U,p)) :
    R.card ≤ cardFactors (ordCompl[2] M) + (U.filter (fun p => ordCompl[2] (p+1)=1)).card := by
  classical
  have oddSet (T : Finset ℕ) (ts : ∀ p∈T,p.Prime ∧ 2<p) :
      ordCompl[2] (∏ p∈T,p) = ∏ p∈T,p := by
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    right
    exact (T.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
      (fun p h => (ts p h).1.odd_of_ne_two (ts p h).2.ne')).not_two_dvd_nat
  have count (T : Finset ℕ) (ts : ∀ p∈T,p.Prime ∧ 2<p) :
      cardFactors (∏ p∈T,p)=T.card := by
    rw [omega_finset_prod T (fun p => p) (fun _ h => (ts _ h).1.ne_zero)]
    rw [Finset.sum_congr rfl (fun p hp => cardFactors_apply_prime (ts p hp).1)]
    simp
  have hrp := Finset.prod_pos (f:=fun p : ℕ => p) (fun p h => (rr p h).1.pos)
  have hup := Finset.prod_pos (f:=fun p : ℕ => p) (fun p h => (pr p h).1.pos)
  have nz (p : ℕ) := (Nat.ordCompl_pos 2 (Nat.succ_pos p).ne').ne'
  have oddEq := congrArg (fun n : ℕ => ordCompl[2] n) bal
  simp only [Nat.ordCompl_mul,oddSet R rr,oddSet U pr] at oddEq
  have dist (A : Finset ℕ) : ordCompl[2] (∏ p∈A,(p+1)) = ∏ p∈A,ordCompl[2] (p+1) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert x T hx ih => rw [prod_insert hx,prod_insert hx,Nat.ordCompl_mul,ih]
  rw [dist] at oddEq
  have eq := congrArg cardFactors oddEq
  rw [cardFactors_mul hrp.ne' (prod_ne_zero_iff.mpr (fun p _ => nz p)),
    cardFactors_mul (Nat.ordCompl_pos 2 mp.ne').ne' hup.ne',count R rr,count U pr,
    omega_finset_prod U _ (fun p _ => nz p)] at eq
  have lo : U.card ≤ (U.filter (fun p => ordCompl[2] (p+1)=1)).card +
      ∑ p∈U,cardFactors (ordCompl[2] (p+1)) := by
    rw [Finset.card_filter,←Finset.sum_add_distrib]
    calc U.card = ∑ _ ∈ U,1 := by simp
         _ ≤ _ := Finset.sum_le_sum (fun p h => by
              by_cases one : ordCompl[2] (p+1)=1
              · simp [one]
              · simp only [one,if_false,zero_add]
                exact Nat.one_le_iff_ne_zero.mpr (fun z =>
                  (cardFactors_eq_zero_iff_eq_zero_or_one.mp z).elim (nz p) one))
  change R.card + (∑ p∈U,cardFactors (ordCompl[2] (p+1))) = cardFactors (ordCompl[2] M)+U.card at eq
  omega
theorem mersenne_threshold {S : Finset ℕ} {N : ℕ} (hp : ∀q∈S,q.Prime)
    (budget : (∑q∈S,(1+q).factorization 2)≤N) (X : ℕ) :
    (S.filter (fun q=>ordCompl[2] (1+q)=1)).card≤Nat.primeCounting X + N/(X+1) := by
  classical
  let M := S.filter (fun q => ordCompl[2] (1+q)=1)
  let v := fun q : ℕ => (1+q).factorization 2
  let small := M.filter (fun q => v q ≤ X)
  let large := M.filter (fun q => ¬ v q ≤ X)
  have form {q : ℕ} (hq : q ∈ M) : 2^(v q) = 1+q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    simpa only [(Finset.mem_filter.mp hq).2,Nat.mul_one] using h
  have smallLe : small.card ≤ Nat.primeCounting X := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn v
    · intro q hq
      obtain ⟨hM,hb⟩ := Finset.mem_filter.mp hq
      have eqm : q = mersenne (v q) := by unfold mersenne; have := form hM; omega
      have qp := (hp q (Finset.mem_filter.mp hM).1)
      exact Nat.mem_primesLE.mpr ⟨hb,Nat.Prime.of_mersenne (eqm ▸ qp)⟩
    · intro q hq p hp' eqv
      have qform := form (Finset.mem_filter.mp hq).1
      have pform := form (Finset.mem_filter.mp hp').1
      rw [eqv] at qform
      omega
  have largeSum : large.card*(X+1) ≤ N := by
    calc large.card*(X+1) = ∑ _q ∈ large, (X+1) := by simp
         _ ≤ ∑ q ∈ large, v q := Finset.sum_le_sum (fun q hq => by
           have h := (Finset.mem_filter.mp hq).2
           change ¬v q ≤ X at h
           omega)
         _ ≤ ∑ q ∈ S, v q := Finset.sum_le_sum_of_subset_of_nonneg
           (fun q h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1) (fun _ _ _ => Nat.zero_le _)
         _ ≤ N := budget
  have hl := (Nat.le_div_iff_mul_le (by omega : 0<X+1)).mpr largeSum
  have split : small.card+large.card=M.card := Finset.card_filter_add_card_filter_not _
  change M.card ≤ _
  omega
theorem count_logarithmic : ∃ K : ℕ, ∀ y N : ℕ,
    (∀ X : ℕ, y≤Nat.primeCounting X+N/(X+1)) → K≤y →
    (y:ℝ)^2*Real.log y≤6*(N:ℝ) := by
  obtain ⟨u,hu⟩ := Filter.eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε := (1/10:ℝ)) (by norm_num))
  obtain ⟨v,hv⟩ := Filter.eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop (3:ℝ))
  refine ⟨max 2 ⌈max u v⌉₊,?_⟩
  intro y N threshold hy
  have y2 : 2 ≤ y := (le_max_left _ _).trans hy
  have hr : max u v ≤ (y:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hy)
  have ly : 3 ≤ Real.log y := hv _ ((le_max_right _ _).trans hr)
  let z := (y:ℝ)*Real.log y/3
  let X := ⌊z⌋₊
  have yz : (y:ℝ) ≤ z := by dsimp [z]; nlinarith [mul_nonneg (Nat.cast_nonneg y) (sub_nonneg.mpr ly)]
  have yX : y ≤ X := Nat.le_floor yz
  have xlo : (y:ℝ) ≤ X := by exact_mod_cast yX
  have xhi : (X:ℝ) ≤ z := Nat.floor_le ((Nat.cast_nonneg y).trans yz)
  have zhi : z ≤ (X:ℝ)+1 := (Nat.lt_floor_add_one z).le
  have lx := Real.log_le_log (show 0 < (y:ℝ) by exact_mod_cast (show 0<y by omega)) xlo
  have h := hu (X:ℝ) (((le_max_left _ _).trans hr).trans xlo)
  rw [Nat.floor_natCast] at h
  have h' := (le_div_iff₀ (by linarith : 0 < Real.log X)).mp h
  have C : Real.log 4+1/10 ≤ 3/2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have pcount : 2*X.primeCounting ≤ y := by
    have ub : (X.primeCounting:ℝ)*Real.log y ≤ (3/2)*X :=
      (mul_le_mul_of_nonneg_left lx (by positivity)).trans (h'.trans (mul_le_mul_of_nonneg_right C (by positivity)))
    have rh : (2:ℝ)*X.primeCounting ≤ y := by
      by_contra! bad
      dsimp [z] at xhi
      nlinarith [mul_pos (sub_pos.mpr bad) (show 0<Real.log y by linarith)]
    exact_mod_cast rh
  have th := threshold X
  have gap : y - X.primeCounting ≤ (N)/(X+1) := by omega
  have mass := (Nat.le_div_iff_mul_le (by omega : 0<X+1)).mp gap
  have hyhalf : y ≤ 2*(y-X.primeCounting) := by omega
  have halfReal : (y:ℝ) ≤ 2*((y-X.primeCounting : ℕ):ℝ) := by exact_mod_cast hyhalf
  have massReal : ((y-X.primeCounting : ℕ):ℝ)*((X:ℝ)+1) ≤ ((N : ℕ):ℝ) := by exact_mod_cast mass
  calc (y:ℝ)^2*Real.log y = 3*((y:ℝ)*z) := by dsimp [z]; ring
       _ ≤ 3*((2*((y-X.primeCounting : ℕ):ℝ))*((X:ℝ)+1)) := by
         gcongr
       _ ≤ 6*((N : ℕ):ℝ) := by linarith
/-- The bound uses only the product of the roots involved in the packet.
In particular packets belonging to a common order need not spend against
the ambient exponent of a possibly imprimitive seed. -/
theorem packet_logarithmic : ∃ K : ℕ, ∀ {S R : Finset ℕ} {k c G : ℕ},
    Odd c → (∀ p∈S,p.Prime ∧ p≠2 ∧ ¬p∣c) → (∀ p∈R,p.Prime ∧ 2<p) →
    (∏q∈S,(q+1)) < 2*(∏q∈S,q) →
    (∏q∈R,q)*G*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q) →
    let y:=R.card-cardFactors c
    K≤y → (y:ℝ)^2*Real.log y≤6*(Nat.clog 2 (∏q∈R,q):ℝ) := by
  obtain ⟨K,analytic⟩:=count_logarithmic
  refine ⟨K,?_⟩
  intro S R k c G hc hp rr cap flat y hy
  obtain ⟨T,sub,i,_,e,ed,bal,_⟩:=OMA.ResidualGaussian.split hc hp flat
  have pr (q : ℕ) (hq : q∈T) : q.Prime ∧ 2<q :=
    ⟨(hp q (sub hq)).1,lt_of_le_of_ne (hp q (sub hq)).1.two_le (hp q (sub hq)).2.1.symm⟩
  have ep:=Nat.pos_of_dvd_of_pos ed hc.pos
  have po:=hc.of_dvd_nat ed
  have mp : 0<2^i*e:=Nat.mul_pos (by positivity) ep
  have prod:=Finset.prod_pos (f:=fun q : ℕ=>q) (fun q h=>(rr q h).1.pos)
  have price:=(local_price prod mp pr (cap_subset sub cap) bal).2
  have count:=local_leaves mp pr rr bal
  rw [Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr po.not_two_dvd_nat)] at count
  have factor : cardFactors e≤cardFactors c := by
    obtain ⟨z,ez⟩:=ed
    have z0 : z≠0 := by rintro rfl;simp_all
    rw [ez,cardFactors_mul ep.ne' z0];omega
  apply analytic y _ ?_ hy
  intro X
  have threshold:=mersenne_threshold (fun q h=>(pr q h).1) (by simpa only [add_comm 1] using price) X
  simp only [Nat.add_comm 1] at threshold
  dsimp [y]
  omega

end Erdos1052.ClassThreshold

namespace Erdos1052.FurtherTree
open Finset Polynomial ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

/-- A uniform constant in the cyclotomic estimate at two. For non-squarefree
indices the first Möbius term vanishes, saving an additional binary digit. -/
theorem cyclotomic_degree_cap {o : ℕ} (op : 0<o) :
    ((cyclotomic o ℤ).eval 2).natAbs ≤ 2^(o.totient+(if Squarefree o then 2 else 1)) := by
  classical
  let f:=fun i : ℕ=>1-(1/2:ℚ)^i
  let e:=fun i : ℕ=>μ (o/i)
  let T:=o.divisors.erase 1
  have incl (i : ℕ) (h : i∈T) : i∈o.divisors := (mem_erase.mp h).2
  have low (i : ℕ) (h : i∈T) : 2 ≤ i := by
    have := Nat.pos_of_mem_divisors (incl i h)
    have := (mem_erase.mp h).1
    omega
  have ratio:=cyclotomic_ratio o op
  have one : 1∈o.divisors:=Nat.mem_divisors.mpr ⟨one_dvd _,op.ne'⟩
  have comb : (∏i∈T,f i^e i)*f 1^e 1=∏i∈o.divisors,f i^e i := Finset.prod_erase_mul _ _ one
  have den : (1/2:ℚ)≤∏i∈T,f i := by
    have pr:=product_lower (fun i=>(1/2:ℚ)^i) (fun i h=>by positivity : ∀i∈T,0≤(1/2:ℚ)^i)
      (fun i h=>pow_le_one₀ (by norm_num) (by norm_num : (1/2:ℚ)≤1))
    have sm:=half_tail T 2 low
    norm_num at sm
    change (1/2:ℚ)≤∏i∈T,(1-(1/2:ℚ)^i)
    linarith
  have le_one (i : ℕ) (h : i∈T) : f i*(f i^e i)≤1 := by
    have fe:0<f i:=sub_pos.mpr (pow_lt_one₀ (by norm_num : (0:ℚ)≤1/2) (by norm_num) (by have:=low i h;omega))
    have fu:f i≤1:=sub_le_self _ (by positivity : (0:ℚ)≤(1/2:ℚ)^i)
    have wt : |e i|≤1:=by dsimp [e];rw [abs_moebius];split <;> decide
    have w:=abs_le.mp wt
    rcases (by omega : e i= -1 ∨ e i=0 ∨ e i=1) with n|z|p
    · rw [n,zpow_neg_one,mul_inv_cancel₀ fe.ne']
    · simpa [z] using fu
    · rw [p,zpow_one];exact (mul_le_mul_of_nonneg_left fu fe.le).trans (by simpa)
  have pos (i : ℕ) (h : i∈T) : 0 < f i := sub_pos.mpr
    (pow_lt_one₀ (by norm_num : (0:ℚ)≤1/2) (by norm_num) (by have:=low i h;omega))
  have dp := Finset.prod_le_one (fun i h=>mul_nonneg (pos i h).le (zpow_pos (pos i h) _).le) le_one
  rw [Finset.prod_mul_distrib] at dp
  have pp : 0≤∏i∈T,f i^e i:=prod_nonneg (fun i h=>(zpow_pos (pos i h) _).le)
  have upper : (∏i∈T,f i^e i)≤2:=by nlinarith only [dp,mul_le_mul_of_nonneg_right den pp]
  have fc : f 1=1/2:=by norm_num [f]
  have final : (∏i∈o.divisors,f i^e i)≤(2:ℚ)^(if Squarefree o then 2 else 1) := by
    rw [←comb,fc]
    by_cases so : Squarefree o
    · rw [if_pos so]
      have wi : |e 1|≤1:=by dsimp [e];rw [abs_moebius];split <;> decide
      have w:=abs_le.mp wi
      rcases (by omega : e 1= -1 ∨ e 1=0 ∨ e 1=1) with n|z|p
      · rw [n,zpow_neg_one];norm_num;linarith
      · rw [z,zpow_zero,mul_one];norm_num;linarith
      · rw [p,zpow_one];norm_num;linarith
    · have zero : e 1=0 := by simpa [e] using moebius_eq_zero_of_not_squarefree so
      rw [if_neg so,zero,zpow_zero,mul_one,pow_one];exact upper
  change (cyclotomic o ℚ).eval 2/2^o.totient=∏i∈o.divisors,f i^e i at ratio
  rw [←ratio] at final
  have bound := (div_le_iff₀ (by positivity : (0:ℚ)<2^o.totient)).mp final
  have evalue:=cyclotomic.eval_apply (2:ℤ) o (Int.castRingHom ℚ)
  have value : (cyclotomic o ℚ).eval 2=(((cyclotomic o ℤ).eval 2).natAbs:ℚ) := by
    rw [←Int.cast_natCast,Int.natAbs_of_nonneg (cyclotomic_pos' _ (by decide : (1:ℤ)<2)).le]
    simpa using evalue
  rw [value,mul_comm,←pow_add] at bound
  exact_mod_cast bound


theorem exact_order_packet_dvd {o : ℕ} (op : 0<o) {R : Finset ℕ}
    (pr : ∀p∈R,p.Prime ∧ orderOf (2:ZMod p)=o) :
    (∏p∈R,p)∣((cyclotomic o ℤ).eval 2).natAbs := by
  let C:=((cyclotomic o ℤ).eval 2).natAbs
  have pos : 0<(cyclotomic o ℤ).eval 2:=cyclotomic_pos' _ (by decide : (1:ℤ)<2)
  have cp : C≠0:=Int.natAbs_ne_zero.mpr pos.ne'
  have sub : R⊆C.primeFactors := by
    intro p h
    obtain ⟨pp,ord⟩:=pr p h
    let : Fact p.Prime:=⟨pp⟩
    have root : (cyclotomic o (ZMod p)).IsRoot 2 :=
      (IsPrimitiveRoot.iff_orderOf.mpr ord).isRoot_cyclotomic op
    have idn:=cyclotomic.eval_apply (2:ℤ) o (Int.castRingHom (ZMod p))
    have red : (Int.castRingHom (ZMod p)) ((cyclotomic o ℤ).eval 2)=(C:ZMod p) := by
      dsimp [C];rw [←Int.cast_natCast,Int.natAbs_of_nonneg pos.le]
    have zero : (C:ZMod p)=0 := by
      rw [←red,←idn];simpa using root
    exact Nat.mem_primeFactors.mpr ⟨pp,(ZMod.natCast_eq_zero_iff C p).mp zero,cp⟩
  exact (Finset.prod_dvd_prod_of_subset R C.primeFactors _ sub).trans (Nat.prod_primeFactors_dvd _)


theorem exact_order_missing_degree {R W : Finset ℕ} {o : ℕ}
    (op : 0<o) (dis : Disjoint R W)
    (pr : ∀p∈R∪W,p.Prime ∧ 2<p ∧ orderOf (2:ZMod p)=o) :
    Nat.clog 2 (∏q∈R,q)+Nat.log 2 (o+1)*W.card ≤
      o.totient+(if Squarefree o then 2 else 1) := by
  let N:=o.totient+(if Squarefree o then 2 else 1)
  let k:=Nat.log 2 (o+1)*W.card
  let Z:=∏q∈R,q
  have zp : 0<Z := prod_pos (fun q h=>(pr q (mem_union_left W h)).1.pos)
  have degree:=cyclotomic_degree_cap op
  have n0:=Int.natAbs_ne_zero.mpr (cyclotomic_pos' o (by decide : (1:ℤ)<2)).ne'
  have dv:=exact_order_packet_dvd op (fun p h=>⟨(pr p h).1,(pr p h).2.2⟩)
  have cap:=(Nat.le_of_dvd (Nat.pos_of_ne_zero n0) dv).trans degree
  rw [prod_union dis] at cap
  have minimum (q : ℕ) (h : q∈W) : o+1≤q := by
    obtain ⟨qp,q2,order⟩:=pr q (mem_union_right R h)
    let : Fact q.Prime:=⟨qp⟩
    have nz : (2:ZMod q)≠0 := by
      intro z
      have div:=(ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using z)
      exact (not_le_of_gt q2) (Nat.le_of_dvd (by decide) div)
    have div:=ZMod.orderOf_dvd_card_sub_one nz
    rw [order] at div
    have lim:=Nat.le_of_dvd (by omega : 0<q-1) div
    omega
  have lo : 2^k ≤ ∏q∈W,q := by
    calc 2^k=(2^Nat.log 2 (o+1))^W.card := by dsimp only [k];rw [pow_mul]
         _ = ∏_q∈W,2^Nat.log 2 (o+1) := by simp
         _ ≤ ∏q∈W,q := Finset.prod_le_prod' (fun q h=>(Nat.pow_log_le_self 2 (by omega : o+1≠0)).trans (minimum q h))
  have ap : 2^k*Z≤2^N := by
    change Z*(∏q∈W,q)≤2^N at cap
    rw [mul_comm];exact (Nat.mul_le_mul_left Z lo).trans cap
  have pk : 2^k≤2^N:= (Nat.le_mul_of_pos_right _ zp).trans ap
  have kn: k≤N:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pk
  have zle : Z≤2^(N-k) := by
    apply Nat.le_of_mul_le_mul_left (c:=2^k) _ (by positivity)
    rw [←pow_add,show k+(N-k)=N by omega];exact ap
  have c:=Nat.clog_le_of_le_pow zle
  change Nat.clog 2 Z+k≤N
  omega


/-- An order class pays both for the Mersenne exponents used by its retained
roots and for every support prime in the same order outside the packet. -/
theorem direct_order_degree_budget : ∃K : ℕ, ∀{c m U n : ℕ} {S R : Finset ℕ},
    0<n → Odd c → c≤U → (∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c) →
    (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q) →
    (∀q∈R,q∈S ∧ q∣4^m+1 ∧ orderOf (2:ZMod q)=4*n) →
    let y:=R.card-c.primeFactorsList.length
    let W:=(S\R).filter (fun w=>orderOf (2:ZMod w)=4*n)
    K≤y → (y:ℝ)^2*Real.log y+6*((Nat.log 2 (4*n+1)*W.card:ℕ):ℝ)≤6*(((4*n).totient+1:ℕ):ℝ) := by
  obtain ⟨K,price⟩:=Erdos1052.ClassThreshold.packet_logarithmic
  refine ⟨K,?_⟩
  intro c m U n S R np oc cu pr flat rr y W hy
  let Z:=∏p∈R,p
  have allp (q : ℕ) (h : q∈S) : q.Prime ∧ 2<q :=
    ⟨(pr q h).1,lt_of_le_of_ne (pr q h).1.two_le (pr q h).2.1.symm⟩
  have qp (p : ℕ) (hp : p∈R) := allp p (rr p hp).1
  have sd : Z∣4^m+1 := by
    have sub : R⊆(4^m+1).primeFactors := fun p h=>Nat.mem_primeFactors.mpr
      ⟨(qp p h).1,(rr p h).2.1,by positivity⟩
    exact (Finset.prod_dvd_prod_of_subset R _ _ sub).trans (Nat.prod_primeFactors_dvd _)
  obtain ⟨g,eqg⟩:=sd
  have ess : 4^m*c<(4^m+1)*U := (by nlinarith only [oc.pos] : 4^m*c<(4^m+1)*c).trans_le
    (Nat.mul_le_mul_left _ cu)
  have tw : 2^(2*m+1)=2*4^m := by rw [pow_succ,pow_mul];ring
  have cap : (∏q∈S,(q+1))<2*(∏q∈S,q) := by
    have ps:=Finset.prod_pos (f:=fun q:ℕ=>q) (fun q h=>(pr q h).1.pos)
    by_contra! bad
    have z:=Nat.mul_le_mul_left ((4^m+1)*U) bad
    have e:=Nat.mul_lt_mul_of_pos_right ess (show 0<2*(∏q∈S,q) by positivity)
    rw [tw] at flat
    nlinarith only [flat,z,e]
  have base : Z*(g*U)*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q) := by
    rw [←mul_assoc Z g U,←eqg];exact flat
  have pay:=price oc pr qp cap base hy
  change (y:ℝ)^2*Real.log y≤6*(Nat.clog 2 Z:ℝ) at pay
  have dis : Disjoint R W:=Finset.disjoint_left.mpr (fun q hr hw=>(mem_sdiff.mp (mem_filter.mp hw).1).2 hr)
  have whole (q : ℕ) (h : q∈R∪W) : q.Prime ∧ 2<q ∧ orderOf (2:ZMod q)=4*n := by
    rcases mem_union.mp h with hr|hw
    · exact ⟨(qp q hr).1,(qp q hr).2,(rr q hr).2.2⟩
    · obtain ⟨hs,o⟩:=mem_filter.mp hw
      have qq:=allp q (mem_sdiff.mp hs).1
      exact ⟨qq.1,qq.2,o⟩
  have non : ¬Squarefree (4*n) := fun sf=>(Nat.squarefree_iff_prime_squarefree.mp sf) 2 Nat.prime_two
    (show 2*2∣4*n from dvd_mul_right ..)
  have deg:=exact_order_missing_degree (o:=4*n) (by positivity) dis whole
  rw [if_neg non] at deg
  have mass : (Nat.clog 2 Z:ℝ)+((Nat.log 2 (4*n+1)*W.card:ℕ):ℝ)≤(((4*n).totient+1:ℕ):ℝ) := by exact_mod_cast deg
  linarith
end Erdos1052.FurtherTree

/-! The following packet-membership and squarefreeness arguments are from
OMA.LayerBudget.Generic in PR 70038, in the layer-budget argument extending
futurum-dev's component decomposition from PR 65946. -/
namespace OMA.Hereditary
open Finset
theorem S_mem {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ V * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ k * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

end OMA.Hereditary

/-! Disjoint two-prime obstructions in any extension of an odd core. -/
namespace OMA.Hereditary
open Finset
open scoped Classical

theorem pair_forces_core {C F k r h : ℕ} {S : Finset ℕ}
    (cp : 0<C) (ord : ∀q∈S,q.Prime ∧ q≠2)
    (flat : F*(∏q∈S,(q+1))=2^k*C*(∏q∈S,q))
    (rp : r.Prime) (r2 : r≠2) (hp : h.Prime) (h2 : h≠2)
    (source : r∣F) (edge : h^2∣r+1) : r∣C ∨ h∣C := by
  by_cases rc : r∣C
  · exact Or.inl rc
  right
  by_contra hc
  have cs (q : ℕ) (qp : q.Prime) (dv : q∣C) := Nat.mem_primeFactors.mpr ⟨qp,dv,cp.ne'⟩
  have eq : F*1*(∏q∈S,(q+1))=2^k*C*(∏q∈S,q) := by simpa using flat
  have mem:=S_mem ord cs eq rp r2 (fun mem=>rc (Nat.dvd_of_mem_primeFactors mem))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left source 1) _)
  have sq:=S_sq ord cs eq hp h2 (fun mem=>hc (Nat.dvd_of_mem_primeFactors mem))
  exact sq (dvd_mul_of_dvd_right ((by simpa [pow_two] using edge : h*h∣r+1).trans
    (Finset.dvd_prod_of_mem (fun q:ℕ=>q+1) mem)) _)

/-- Every disjoint (h,r) gives a distinct prime factor of the cofactor v.
The template p^(2z) works for every odd z. -/
theorem pair_packing {p z v F k : ℕ} {T : Finset (ℕ×ℕ)} {S : Finset ℕ}
    (pz : p.Prime) (vp : 0<v) (zo : Odd z)
    (rows : ∀t∈T,t.1.Prime ∧ t.2.Prime ∧ 2<t.1 ∧ t.1<t.2 ∧ t.1≠p ∧ t.2≠p ∧
      t.2∣p^2+1 ∧ t.1^2∣t.2+1)
    (sep : ∀i∈T,∀j∈T,i≠j → i.1≠j.1 ∧ i.1≠j.2 ∧ i.2≠j.1 ∧ i.2≠j.2)
    (source : p^(2*z)+1∣F) (ord : ∀q∈S,q.Prime ∧ q≠2)
    (flat : F*(∏q∈S,(q+1))=2^k*(p^(2*z)*v)*(∏q∈S,q)) :
    T.card≤v.primeFactors.card := by
  let f:=fun i:ℕ×ℕ=>if i.1∣v then i.1 else i.2
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    obtain ⟨hp,rp,h2,hr,hp',rp',src,edge⟩:=rows i hi
    have rd : i.2∣F := src.trans ((by simpa [pow_mul] using zo.nat_add_dvd_pow_add_pow (p^2) 1 :
      p^2+1∣p^(2*z)+1).trans source)
    have cut:=pair_forces_core (Nat.mul_pos (pow_pos pz.pos _) vp) ord flat rp (by omega) hp (by omega) rd edge
    have small {q : ℕ} (qp : q.Prime) (ne : q≠p) (d : q∣p^(2*z)*v) : q∣v :=
      (qp.dvd_mul.mp d).resolve_left (fun po=>ne ((Nat.prime_dvd_prime_iff_eq qp pz).mp (qp.dvd_of_dvd_pow po)))
    have sides : i.2∣v ∨ i.1∣v:=cut.imp (small rp rp') (small hp hp')
    dsimp only [f];split
    · rename_i dv;exact Nat.mem_primeFactors.mpr ⟨hp,dv,vp.ne'⟩
    · rename_i no;exact Nat.mem_primeFactors.mpr ⟨rp,sides.resolve_right no,vp.ne'⟩
  · intro i hi j hj same
    by_contra neq
    obtain ⟨a,b,c,d⟩:=sep i hi j hj neq
    dsimp only [f] at same
    split_ifs at same <;> contradiction

end OMA.Hereditary

/-! Every source prime in a balanced support may send a doubled odd prime
only to the fixed core. -/
namespace OMA.Hereditary
open Finset
theorem source_constraint {c F k : ℕ} {S : Finset ℕ} (cp : 0<c)
    (ord : ∀q∈S,q.Prime ∧ q≠2)
    (flat : F*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) :
    ∀r∈F.primeFactors,r=2 ∨ r∣c ∨ ∀h∈(r+1).primeFactors,h≠2 → h^2∣r+1 → h∣c := by
  intro r hr
  by_cases two : r=2
  · exact Or.inl two
  right
  by_cases rc : r∣c
  · exact Or.inl rc
  right
  intro h hh h2 edge
  exact (pair_forces_core cp ord flat (Nat.prime_of_mem_primeFactors hr) two
    (Nat.prime_of_mem_primeFactors hh) h2 (Nat.dvd_of_mem_primeFactors hr) edge).resolve_left rc
end OMA.Hereditary

/-! Arbitrarily many disjoint prime pairs (h,r) with h²∣r+1 and r≡1 mod 4. -/
namespace OMA.Hereditary
open Finset
open scoped Classical

theorem square_pair_above {h : ℕ} (oh : Odd h) (hp : 0<h) (B : ℕ) :
    ∃r>B,r.Prime ∧ r%4=1 ∧ h^2∣r+1 := by
  let t:=2*h^2
  let a:=t-1
  have t0 : 0<t := by dsimp [t];positivity
  have ca : a.Coprime t := (Nat.coprime_self_sub_left (by omega : 1≤t)).mpr (by simp)
  have c2 := ca.of_dvd_right (show 2∣t from dvd_mul_right ..)
  have cm : a.Coprime (4*h^2) := by
    rw [show 4*h^2=2*t by dsimp [t];ring]
    exact c2.mul_right ca
  obtain ⟨r,rb,rp,modr⟩:=Nat.forall_exists_prime_gt_and_modEq B (by positivity : 4*h^2≠0) cm
  have a1 : a+1=2*h^2:=by change t-1+1=t;omega
  obtain ⟨u,ue⟩:=oh
  have form : a=4*(2*u^2+2*u)+1 := by rw [ue] at a1;nlinarith
  have rm:=modr.of_dvd (dvd_mul_right 4 (h^2))
  have hm:=(modr.of_dvd (dvd_mul_left (h^2) 4)).add_right 1
  refine ⟨r,rb,rp,?_,Nat.modEq_zero_iff_dvd.mp (hm.trans ?_)⟩
  · change r%4=a%4 at rm
    rw [rm,form,Nat.mul_add_mod_self_left]
  · rw [a1];exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)

theorem prime_pairs (k : ℕ) : ∃T : Finset (ℕ×ℕ),T.card=k ∧
    (∀t∈T,t.1.Prime ∧ t.2.Prime ∧ 2<t.1 ∧ t.1<t.2 ∧ t.2%4=1 ∧ t.1^2∣t.2+1) ∧
    (∀i∈T,∀j∈T,i≠j → i.2<j.1 ∨ j.2 < i.1) := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨T,card,rows,sep⟩:=ih
    obtain ⟨h,large,hp⟩:=Nat.exists_infinite_primes (max 3 (T.sup Prod.snd+1))
    have h2 : 2<h := by have := (Nat.le_max_left 3 (T.sup Prod.snd+1)).trans large;omega
    obtain ⟨r,hr,rp,cls,edge⟩:=square_pair_above (hp.odd_of_ne_two h2.ne') hp.pos h
    have before (i : ℕ×ℕ) (hi : i∈T) : i.2<h := by
      have t:=((le_max_right 3 (T.sup Prod.snd+1)).trans large)
      have u:=Finset.le_sup (f:=Prod.snd) hi
      change i.2≤T.sup Prod.snd at u
      omega
    have fresh : (h,r)∉T := fun mem=>hr.asymm (before _ mem)
    refine ⟨insert (h,r) T,by rw [card_insert_of_notMem fresh,card],?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|inside
      · exact ⟨hp,rp,h2,hr,cls,edge⟩
      · exact rows i inside
    · intro i hi j hj neq
      rcases mem_insert.mp hi with rfl|old
      · rcases mem_insert.mp hj with rfl|oldj
        · exact (neq rfl).elim
        · exact Or.inr (before j oldj)
      · rcases mem_insert.mp hj with rfl|oldj
        · exact Or.inl (before i old)
        · exact sep i old j oldj neq

end OMA.Hereditary

/-! Simultaneous square roots of minus one give prime templates in arbitrarily high residue classes. -/
namespace OMA.Hereditary
open Finset
open scoped Classical

theorem simultaneous_square_primes (R : Finset ℕ)
    (pr : ∀r∈R,r.Prime ∧ r%4=1) (B : ℕ) :
    ∃p>B,p.Prime ∧ ∀r∈R,r∣p^2+1 := by
  have one (r : ℕ) (h : r∈R) : ∃a : ℕ,r∣a^2+1 := by
    obtain ⟨rp,cl⟩:=pr r h
    let : Fact r.Prime:=⟨rp⟩
    obtain ⟨z,ze⟩:=(@ZMod.exists_sq_eq_neg_one_iff r _).mpr (by omega : r%4≠3)
    refine ⟨z.val,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val,pow_two,←ze];ring
  choose! a ha using one
  have pair : Set.Pairwise R (fun r s : ℕ=>r.Coprime s) := by
    intro r hr s hs dif
    exact (Nat.coprime_primes (pr r hr).1 (pr s hs).1).mpr dif
  let x:=Nat.chineseRemainderOfFinset a id R (fun r h=>(pr r h).1.ne_zero) pair
  let M:=∏r∈R,r
  have m0 : 0<M:=Finset.prod_pos (f:=fun r:ℕ=>r) (fun r h=>(pr r h).1.pos)
  have residues (r : ℕ) (h : r∈R) : r∣x.val^2+1 :=
    Nat.modEq_zero_iff_dvd.mp ((((x.property r h).pow 2).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr (ha r h)))
  have cop : x.val.Coprime M := by
    apply Nat.Coprime.prod_right
    intro r h
    apply Nat.Coprime.symm
    apply (pr r h).1.coprime_iff_not_dvd.mpr
    intro d
    exact (pr r h).1.not_dvd_one ((Nat.dvd_add_right (d.trans (dvd_pow_self _ (by decide : 2≠0)))).mp (residues r h))
  obtain ⟨p,pb,pp,px⟩:=Nat.forall_exists_prime_gt_and_modEq B m0.ne' cop
  refine ⟨p,pb,pp,?_⟩
  intro r h
  have rd : r∣M:=Finset.dvd_prod_of_mem id h
  exact Nat.modEq_zero_iff_dvd.mp (((px.of_dvd rd).pow 2).add_right 1 |>.trans
    (Nat.modEq_zero_iff_dvd.mpr (residues r h)))
end OMA.Hereditary

/-! Infinitely many prime-square templates force arbitrarily many further repeated core primes. -/
namespace OMA.Hereditary
open Finset
open scoped Classical

/-- Given k and a height B, some prime p>B forces at least k other odd core
primes in every balanced extension of p^(2z), simultaneously for all odd z.
The exponent on two and the other source factors are unrestricted. -/
theorem many_forced_core_primes (k B : ℕ) : ∃p>B,p.Prime ∧
    ∀ {z v F a : ℕ} {S : Finset ℕ}, 0<v → Odd z → p^(2*z)+1∣F →
      (∀q∈S,q.Prime ∧ q≠2) → F*(∏q∈S,(q+1))=2^a*(p^(2*z)*v)*(∏q∈S,q) →
      k≤v.primeFactors.card := by
  obtain ⟨T,card,rows,sep⟩:=prime_pairs k
  let R:=T.image Prod.snd
  have pr (r : ℕ) (h : r∈R) : r.Prime ∧ r%4=1 := by
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
    have data:=rows i hi
    exact ⟨data.2.1,data.2.2.2.2.1⟩
  obtain ⟨p,big,pp,hit⟩:=simultaneous_square_primes R pr (max B (T.sup Prod.snd))
  refine ⟨p,(le_max_left ..).trans_lt big,pp,?_⟩
  intro z v F a S vp zo src ord flat
  rw [←card]
  apply pair_packing pp vp zo ?_ ?_ src ord flat
  swap
  · intro i hi j hj dif
    have il:=(rows i hi).2.2.2.1
    have jl:=(rows j hj).2.2.2.1
    rcases sep i hi j hj dif with h|h <;> omega
  intro i hi
  obtain ⟨hp,rp,h2,hr,_,edge⟩:=rows i hi
  have high: i.2<p := (Finset.le_sup (f:=Prod.snd) hi).trans_lt ((le_max_right ..).trans_lt big)
  exact ⟨hp,rp,h2,hr,(hr.trans high).ne,high.ne,hit _ (Finset.mem_image_of_mem Prod.snd hi),edge⟩

end OMA.Hereditary

/-! A prime-power factor of an actual unitary perfect number can force
arbitrarily many additional repeated odd prime factors. -/
namespace OMA.Hereditary
open Finset
open scoped Classical

theorem unitary_pair {n p r h : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (pm : p∈n.primeFactors) (rp : r.Prime) (r2 : r≠2) (hp : h.Prime) (h2 : h≠2)
    (source : r∣1+p^n.factorization p) (edge : h^2∣r+1) : r^2∣n ∨ h^2∣n := by
  obtain ⟨np,sum⟩:=OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect up
  have flat := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod np.ne').symm.trans sum
  have src (q : ℕ) (m : q∈n.primeFactors) : 1+q^n.factorization q∣2*n :=
    flat ▸ Finset.dvd_prod_of_mem (fun s : ℕ=>1+s^n.factorization s) m
  have rd : r∣n := ((rp.coprime_iff_not_dvd.mpr
    (fun d=>r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d)) : r.Coprime 2)).dvd_of_dvd_mul_left (source.trans (src p pm))
  by_cases big : r^2∣n
  · exact Or.inl big
  right
  have one : n.factorization r=1 := by
    have le:=(rp.dvd_iff_one_le_factorization np.ne').mp rd
    have lt:=mt ((rp.pow_dvd_iff_le_factorization np.ne').mpr) big
    omega
  have field:=src r (Nat.mem_primeFactors.mpr ⟨rp,rd,np.ne'⟩)
  rw [one,pow_one,Nat.add_comm] at field
  exact ((hp.coprime_iff_not_dvd.mpr (fun d=>h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d))).pow_left 2).dvd_of_dvd_mul_left (edge.trans field)

theorem unitary_pair_count {n p : ℕ} {T : Finset (ℕ×ℕ)} (up : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (ex : n.factorization p%4=2)
    (rows : ∀i∈T,i.1.Prime ∧ i.2.Prime ∧ 2 < i.1 ∧ i.1 < i.2 ∧ i.1≠p ∧ i.2≠p ∧ i.2∣p^2+1 ∧ i.1^2∣i.2+1)
    (sep : ∀i∈T,∀j∈T,i≠j → i.1≠j.1 ∧ i.1≠j.2 ∧ i.2≠j.1 ∧ i.2≠j.2) :
    T.card≤(n.primeFactors.filter (fun q=>q≠2 ∧ q≠p ∧ 2≤n.factorization q)).card := by
  have ppow:=(pp.dvd_iff_one_le_factorization up.2.ne').mpr (by omega : 1≤n.factorization p)
  have pm:=Nat.mem_primeFactors.mpr ⟨pp,ppow,up.2.ne'⟩
  let z:=2*(n.factorization p/4)+1
  have exponent : n.factorization p=2*z := by dsimp [z];omega
  have odd : Odd z:=⟨_,rfl⟩
  have root : p^2+1∣1+p^n.factorization p := by
    rw [exponent,Nat.add_comm 1,pow_mul]
    simpa using odd.nat_add_dvd_pow_add_pow (p^2) 1
  let f:=fun i:ℕ×ℕ=>if i.1^2∣n then i.1 else i.2
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    obtain ⟨hp,rp,h2,hr,hn,rn,rd,edge⟩:=rows i hi
    have sides:=unitary_pair up pm rp (by omega) hp (by omega) (rd.trans root) edge
    have present {q : ℕ} (qp : q.Prime) (lo : 2<q) (ne : q≠p) (dv : q^2∣n) :
        q∈n.primeFactors.filter (fun x=>x≠2 ∧ x≠p ∧ 2≤n.factorization x) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,(dvd_pow_self _ (by decide : 2≠0)).trans dv,up.2.ne'⟩,
        by omega,ne,(qp.pow_dvd_iff_le_factorization up.2.ne').mp dv⟩
    dsimp only [f];split
    · rename_i dv;exact present hp h2 hn dv
    · rename_i no;exact present rp (h2.trans hr) rn (sides.resolve_right no)
  · intro i hi j hj same
    by_contra neq
    obtain ⟨a,b,c,d⟩:=sep i hi j hj neq
    dsimp only [f] at same
    split_ifs at same <;> contradiction

/-- For any k there are arbitrarily large primes p for which v_p(n)≡2
modulo 4 forces k other repeated odd prime factors in every unitary perfect n. -/
theorem unitary_prime_square_templates (k B : ℕ) : ∃p>B,p.Prime ∧
    ∀n : ℕ,Erdos1052.IsUnitaryPerfect n → n.factorization p%4=2 →
       k≤(n.primeFactors.filter (fun q=>q≠2 ∧ q≠p ∧ 2≤n.factorization q)).card := by
  obtain ⟨T,card,rows,sep⟩:=prime_pairs k
  let R:=T.image Prod.snd
  have pr (r:ℕ) (h:r∈R) : r.Prime ∧ r%4=1 := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp h
    exact ⟨(rows i hi).2.1,(rows i hi).2.2.2.2.1⟩
  obtain ⟨p,above,pp,hit⟩:=simultaneous_square_primes R pr (max B (T.sup Prod.snd))
  refine ⟨p,(le_max_left ..).trans_lt above,pp,?_⟩
  intro n up ex
  rw [←card]
  apply unitary_pair_count up pp ex ?_ ?_
  swap
  · intro i hi j hj dif
    have il:=(rows i hi).2.2.2.1
    have jl:=(rows j hj).2.2.2.1
    rcases sep i hi j hj dif with h|h <;> omega
  intro i hi
  obtain ⟨hp,rp,h2,hr,_,edge⟩:=rows i hi
  have large : i.2<p:=(Finset.le_sup (f:=Prod.snd) hi).trans_lt ((le_max_right ..).trans_lt above)
  exact ⟨hp,rp,h2,hr,(hr.trans large).ne,large.ne,hit _ (mem_image_of_mem Prod.snd hi),edge⟩

end OMA.Hereditary

/-! Three disjoint necessary repeated prime divisors for 701 and its entire prime progression. -/
namespace OMA.Hereditary
open Finset
open scoped Classical

private theorem rows701 {p : ℕ} (phase : p ≡ 701 [MOD 245701]) :
    let T : Finset (ℕ×ℕ):={(3,17),(7,97),(5,149)}
    (∀i∈T,i.1.Prime ∧ i.2.Prime ∧ 2 < i.1 ∧ i.1 < i.2 ∧ i.1≠p ∧ i.2≠p ∧ i.2∣p^2+1 ∧ i.1^2∣i.2+1) ∧
    (∀i∈T,∀j∈T,i≠j → i.1≠j.1 ∧ i.1≠j.2 ∧ i.2≠j.1 ∧ i.2≠j.2) := by
  intro T
  have all : 245701∣p^2+1:=Nat.modEq_zero_iff_dvd.mp (((phase.pow 2).add_right 1).trans (by decide))
  have large : 701≤p := by
    change p%245701=701%245701 at phase
    have:=Nat.mod_le p 245701
    norm_num at phase
    omega
  have rows : ∀i∈T,i.1.Prime ∧ i.2.Prime ∧ 2 < i.1 ∧ i.1 < i.2 ∧ i.2<701 ∧ i.2∣245701 ∧ i.1^2∣i.2+1 := by decide +kernel
  refine ⟨?_,by decide +kernel⟩
  intro i hi
  obtain ⟨hp,rp,h2,hr,lo,dv,edge⟩:=rows i hi
  exact ⟨hp,rp,h2,hr,(hr.trans (lo.trans_le large)).ne,(lo.trans_le large).ne,dv.trans all,edge⟩

theorem original701 {p n : ℕ} (pp : p.Prime) (phase : p ≡ 701 [MOD 245701])
    (up : Erdos1052.IsUnitaryPerfect n) (ex : n.factorization p%4=2) :
    (3^2∣n ∨ 17^2∣n) ∧ (7^2∣n ∨ 97^2∣n) ∧ (5^2∣n ∨ 149^2∣n) ∧
    3≤(n.primeFactors.filter (fun q=>q≠2 ∧ q≠p ∧ 2≤n.factorization q)).card := by
  let T : Finset (ℕ×ℕ):={(3,17),(7,97),(5,149)}
  obtain ⟨rows,sep⟩:=rows701 phase
  have count:=unitary_pair_count up pp ex rows sep
  have pm:=Nat.mem_primeFactors.mpr ⟨pp,(pp.dvd_iff_one_le_factorization up.2.ne').mpr (by omega : 1≤n.factorization p),up.2.ne'⟩
  let z:=2*(n.factorization p/4)+1
  have e : n.factorization p=2*z := by dsimp [z];omega
  have odd : Odd z:=⟨_,rfl⟩
  have root : p^2+1∣1+p^n.factorization p := by
    rw [e,Nat.add_comm 1,pow_mul]
    simpa using odd.nat_add_dvd_pow_add_pow (p^2) 1
  have charge (i : ℕ×ℕ) (hi : i∈T) : i.1^2∣n ∨ i.2^2∣n := by
    obtain ⟨hp,rp,h2,hr,_,_,dvd,edge⟩:=rows i hi
    exact (unitary_pair up pm rp (by omega) hp (by omega) (dvd.trans root) edge).symm
  have ct : (({(3,17),(7,97),(5,149)} : Finset (ℕ×ℕ))).card=3 := by decide
  rw [ct] at count
  exact ⟨charge (3,17) (by decide),charge (7,97) (by decide),charge (5,149) (by decide),count⟩

theorem balanced701 {p z v F a : ℕ} {S : Finset ℕ} (pp : p.Prime) (phase : p ≡ 701 [MOD 245701])
    (vp : 0<v) (zo : Odd z) (source : p^(2*z)+1∣F) (ord : ∀q∈S,q.Prime ∧ q≠2)
    (bal : F*(∏q∈S,(q+1))=2^a*(p^(2*z)*v)*(∏q∈S,q)) : 3≤v.primeFactors.card := by
  obtain ⟨rows,sep⟩:=rows701 phase
  have h:=pair_packing pp vp zo rows sep source ord bal
  have ct : (({(3,17),(7,97),(5,149)} : Finset (ℕ×ℕ))).card=3 := by decide
  rw [ct] at h
  exact h

end OMA.Hereditary

/-! For every prescribed number of additional repeated primes, an entire
reduced arithmetic progression of prime bases has that requirement. -/
namespace OMA.Hereditary
open Finset
open scoped Classical

theorem unitary_prime_square_progression (k : ℕ) : ∃ M A : ℕ, 0<M ∧ A.Coprime M ∧
    (∀B : ℕ, ∃p>B,p.Prime ∧ p ≡ A [MOD M]) ∧
    ∀p : ℕ,p.Prime → M<p → p ≡ A [MOD M] → ∀n : ℕ,
      Erdos1052.IsUnitaryPerfect n → n.factorization p%4=2 →
      k≤(n.primeFactors.filter (fun q=>q≠2 ∧ q≠p ∧ 2≤n.factorization q)).card := by
  obtain ⟨T,card,rows,sep⟩:=prime_pairs k
  let R:=T.image Prod.snd
  let M:=∏r∈R,r
  have pr (r:ℕ) (h:r∈R) : r.Prime ∧ r%4=1 := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp h
    exact ⟨(rows i hi).2.1,(rows i hi).2.2.2.2.1⟩
  have mp : 0<M:=Finset.prod_pos (f:=fun r:ℕ=>r) (fun r h=>(pr r h).1.pos)
  obtain ⟨A,large,pp,hit⟩:=simultaneous_square_primes R pr M
  have cop := pp.coprime_iff_not_dvd.mpr (fun d=>large.not_ge (Nat.le_of_dvd mp d))
  refine ⟨M,A,mp,cop,fun B=>Nat.forall_exists_prime_gt_and_modEq B mp.ne' cop,?_⟩
  intro p ppr high modp n up ex
  rw [←card]
  apply unitary_pair_count up ppr ex ?_ ?_
  · intro i hi
    obtain ⟨hp,rp,h2,hr,_,edge⟩:=rows i hi
    have mem : i.2∈R:=mem_image_of_mem Prod.snd hi
    have div : i.2∣M:=Finset.dvd_prod_of_mem id mem
    have lim: i.2<p := (Nat.le_of_dvd mp div).trans_lt high
    have src : i.2∣p^2+1 := Nat.modEq_zero_iff_dvd.mp ((((modp.of_dvd div).pow 2).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr (hit _ mem)))
    exact ⟨hp,rp,h2,hr,(hr.trans lim).ne,lim.ne,src,edge⟩
  · intro i hi j hj d
    have a:=(rows i hi).2.2.2.1
    have b:=(rows j hj).2.2.2.1
    rcases sep i hi j hj d with h|h <;> omega

end OMA.Hereditary

/-! Arbitrarily large prime-square templates eliminate whole original
fixed-core direct-root balances for every binary exponent. -/
namespace OMA.Hereditary
open Finset
open scoped Classical

theorem direct_zero_templates (k B : ℕ) : ∃p>B,p.Prime ∧
    ∀ {z v : ℕ},Odd z → 0<v → ¬p∣v → v.primeFactors.card<k →
    let c:=p^(2*z)*v
    let U:=∏r∈c.primeFactors,(1+r^c.factorization r)
    ∀a (S : Finset ℕ), (∀q∈S,q.Prime ∧ q≠2) →
      (2^a+1)*U*(∏q∈S,(q+1))≠2^(a+1)*c*(∏q∈S,q) := by
  obtain ⟨p,pb,pp,rule⟩:=many_forced_core_primes k B
  refine ⟨p,pb,pp,?_⟩
  intro z v zo vp off low c U a S ord flat
  have nz : 2*z≠0:=by have:=zo.pos;omega
  have cm : p∈c.primeFactors:=Nat.mem_primeFactors.mpr ⟨pp,
    dvd_mul_of_dvd_left (dvd_pow_self p nz) v,(Nat.mul_pos (pow_pos pp.pos _) vp).ne'⟩
  have fac : c.factorization p=2*z := by
    dsimp only [c]
    rw [Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) vp.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd off,add_zero,pp.factorization_pow]
    simp
  have src : p^(2*z)+1∣U := by
    rw [Nat.add_comm _ 1,←fac];exact Finset.dvd_prod_of_mem (fun r:ℕ=>1+r^c.factorization r) cm
  exact (not_le_of_gt low) (rule vp zo (dvd_mul_of_dvd_right src (2^a+1)) ord flat)

end OMA.Hereditary

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset
open scoped Classical

private theorem width_mono {i j : ℕ} (i3 : 3 ≤ i) (ij : i ≤ j) :
    4*(2:ℚ)^j/(4*(2:ℚ)^j-3) ≤ 4*(2:ℚ)^i/(4*(2:ℚ)^i-3) := by
  have low := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) i3
  have le := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ij
  norm_num at low
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [le]

def H1 : Prop :=
  ∀c : ℕ, Odd c → (∀p∈c.primeFactors,2≤c.factorization p) → ∃B K : ℕ,
    ∀(m n : ℕ) (S Q : Finset ℕ), let U:=∏p∈c.primeFactors,(1+p^c.factorization p)
    let D:=fun i : ℕ=>4^i+1
    let t:=fun q : ℕ=>2*q-1
    let J:=Nat.clog 2
    let R:=Relation.ReflTransGen (fun x y : ℕ=>x∈S ∧ y∈S ∧ x∣1+y)
    let Z:=Q.image t
    Odd m → 5≤2*m → c<n → n∣m → Odd n.primeFactors.card →
    4≤S.card → S⊆Finset.Icc 3 (D m*U) →
    (∀p∈S,p.Prime ∧ ¬p∣4^m*c) →
    D m*U*(∏p∈S,(1+p))=2^(2*m+1)*c*(∏p∈S,p) →
    (∀r∈(D m*U).primeFactors,r=2 ∨ r∣c ∨ ∀h∈(r+1).primeFactors,h≠2 → h^2∣r+1 → h∣c) →
    1+U.factorization 5≤c.factorization 5+(if 5∣c then 0 else 1) →
    (∀q∈Q, let v:=t q
      let r:=ordCompl[2] (1+q)
      let d:=2^(J v)-v
      q∈S ∧ v∈S ∧ r∈S ∧ 32∣1+q ∧ (1+q).factorization 2%4=3 ∧
      r%3=1 ∧ r%5=1 ∧ q%3=1 ∧ q%5=2 ∧ (∀y∈S.erase v,¬q∣1+y) ∧
      (¬∃h∈Finset.Icc 1 B,∃p : ℕ,p.Prime ∧ (p%8=5 ∨ p%8=7) ∧ q=6*h*p+1) ∧ orderOf (2:ZMod v)=4*n ∧
      (∀x∈S,R x v → x%3=1 ∧ Odd ((1+x).factorization 2) ∧ (1+x).Coprime c ∧
        let g:=2^(J x)-x
        g^2<x → ∀i k : ℕ,2≤k → Odd k → Odd (Nat.log 2 (k^2)) → g/2^i≠k^2) ∧
      (d^2<v → d.bitIndices.IsChain (fun i k=>Odd (k-i)) ∧ (J v-Nat.log 2 d).Prime ∧
        ∀i∈d.bitIndices,2^(J v-i)-d/2^i∈S)) →
    (∀A⊆Q,∀f : ℕ→ℕ,(∀q∈A,f q∈S ∧ R (f q) (t q)) →
      (∏q∈A,((2:ℚ)^(J (f q))/(f q:ℚ)))≤4*(2:ℚ)^(2*B+3)/(4*(2:ℚ)^(2*B+3)-3)) →
    (∃w∈S,w∉Z ∧ w∣D n ∧ orderOf (2:ZMod w)=4*n ∧ c<w) →
    (∀r j : ℕ, r.Prime → 7≤r → (j≠0 ∨ r%8=3 ∨ r%8=5) → n=r^(j+1) →
      (if j=0 then 2 else 1)≤(((c.primeFactors∪S)\Z).filter (fun w=>orderOf (2:ZMod w)=4*n)).card) →
    (let y:=Q.card-c.primeFactorsList.length; let E:=(S\Z).filter (fun w=>orderOf (2:ZMod w)=4*n)
     (y:ℝ)^2*Real.log y+6*((Nat.log 2 (4*n+1)*E.card:ℕ):ℝ)≤6*(((4*n).totient+1:ℕ):ℝ)) →
    (∀u k : ℕ, Odd u → 7≤u → Odd k → D (u*k)∣D m → k.primeFactorsList.length≤
      c.primeFactorsList.length+(S.filter (fun w=>w∣D (u*k)/D u ∧ ¬w∣D u ∧ w∉Z)).card) → Q.card≤K

def H2 : Prop :=
  ∀c : ℕ, Odd c → (∀p∈c.primeFactors,2≤c.factorization p) → ∃B K : ℕ,
    ∀(m n : ℕ) (S Q : Finset ℕ), let U:=∏p∈c.primeFactors,(1+p^c.factorization p)
    let D:=fun i : ℕ=>4^i+1
    let t:=fun q : ℕ=>2*q-1
    let J:=Nat.clog 2
    let R:=Relation.ReflTransGen (fun x y : ℕ=>x∈S ∧ y∈S ∧ x∣1+y)
    let Z:=Q.image t
    Odd m → 5≤2*m → c<n → n∣m → Even n.primeFactors.card →
    4≤S.card → S⊆Finset.Icc 3 (D m*U) →
    (∀p∈S,p.Prime ∧ ¬p∣4^m*c) →
    D m*U*(∏p∈S,(1+p))=2^(2*m+1)*c*(∏p∈S,p) →
    (∀r∈(D m*U).primeFactors,r=2 ∨ r∣c ∨ ∀h∈(r+1).primeFactors,h≠2 → h^2∣r+1 → h∣c) →
    1+U.factorization 5≤c.factorization 5+(if 5∣c then 0 else 1) →
    (∀q∈Q, let v:=t q
      let r:=ordCompl[2] (1+q)
      let d:=2^(J v)-v
      q∈S ∧ v∈S ∧ r∈S ∧ 32∣1+q ∧ (1+q).factorization 2%4=3 ∧
      r%3=1 ∧ r%5=1 ∧ q%3=1 ∧ q%5=2 ∧ (∀y∈S.erase v,¬q∣1+y) ∧
      (¬∃h∈Finset.Icc 1 B,∃p : ℕ,p.Prime ∧ (p%8=5 ∨ p%8=7) ∧ q=6*h*p+1) ∧ orderOf (2:ZMod v)=4*n ∧
      (∀x∈S,R x v → x%3=1 ∧ Odd ((1+x).factorization 2) ∧ (1+x).Coprime c ∧
        let g:=2^(J x)-x
        g^2<x → ∀i k : ℕ,2≤k → Odd k → Odd (Nat.log 2 (k^2)) → g/2^i≠k^2) ∧
      (d^2<v → d.bitIndices.IsChain (fun i k=>Odd (k-i)) ∧ (J v-Nat.log 2 d).Prime ∧
        ∀i∈d.bitIndices,2^(J v-i)-d/2^i∈S)) →
    (∀A⊆Q,∀f : ℕ→ℕ,(∀q∈A,f q∈S ∧ R (f q) (t q)) →
      (∏q∈A,((2:ℚ)^(J (f q))/(f q:ℚ)))≤4*(2:ℚ)^(2*B+3)/(4*(2:ℚ)^(2*B+3)-3)) →
    (∃w∈S,w∉Z ∧ w∣D n ∧ orderOf (2:ZMod w)=4*n ∧ c<w) →
    (let y:=Q.card-c.primeFactorsList.length; let E:=(S\Z).filter (fun w=>orderOf (2:ZMod w)=4*n)
     (y:ℝ)^2*Real.log y+6*((Nat.log 2 (4*n+1)*E.card:ℕ):ℝ)≤6*(((4*n).totient+1:ℕ):ℝ)) →
    (∀u k : ℕ, Odd u → 7≤u → Odd k → D (u*k)∣D m → k.primeFactorsList.length≤
      c.primeFactorsList.length+(S.filter (fun w=>w∣D (u*k)/D u ∧ ¬w∣D u ∧ w∉Z)).card) → Q.card≤K

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro oddPart evenPart
  intro c hc square
  obtain ⟨Bo,Ko,oddBound⟩ := oddPart c hc square
  obtain ⟨Be,Ke,evenBound⟩ := evenPart c hc square
  obtain ⟨K0,price⟩:=Erdos1052.FurtherTree.direct_order_degree_budget
  let B:=max Bo Be
  let K:=max (max (4^c+2) (K0+c.primeFactorsList.length)) (max Ko Ke)
  refine ⟨B,2*B+3,(min (2^(c.primeFactorsList.length+1)-1) (c.primeFactorsList.length+4))*K,⟨B+1,by omega⟩,by omega,?_⟩
  intro a S b u T P D N R ha hsize hsub hp balance val Q qP Z W entries collect initial chain
  by_cases empty : Q=∅
  · simp [empty]
  obtain ⟨q₀,mem₀⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have a4 := (entries q₀ mem₀).1
  let m:=a/2
  have aeq : a=2*m := by dsimp [m];omega
  have mo : Odd m := Nat.odd_iff.mpr (by dsimp [m];omega)
  have power : 2^a=4^m := by rw [aeq,pow_mul];rfl
  have seed : N=D m := by change 2^a+1=4^m+1;rw [power]
  let U:=∏p∈c.primeFactors,(1+p^c.factorization p)
  have cu : c ≤ U := by
    calc c = ∏p∈c.primeFactors,p^(c.factorization p) := (Nat.prod_factorization_pow_eq_self hc.pos.ne').symm
         _ ≤ U := Finset.prod_le_prod' (fun p h=>by omega)
  have un : u=D m*U := by
    change (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))=_
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1.split_core (by omega) hc,power]
  have flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q) := by
    change u*(∏q∈S,(1+q))=2*b*(∏q∈S,q) at balance
    rw [un] at balance
    rw [power,pow_succ,power]
    dsimp [D,b] at balance
    rw [power] at balance
    linear_combination balance
  have form : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q) := by
    simpa only [←aeq,←power,Nat.add_comm _ 1] using flat
  have hpr (p : ℕ) (h : p∈S) : p.Prime ∧ p≠2 ∧ ¬p∣c := ⟨(hp p h).1,by
    rintro rfl;exact (hp 2 h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a≠0)) _),
    fun d=>(hp p h).2 (dvd_mul_of_dvd_right d _)⟩
  have hereditary:=OMA.Hereditary.source_constraint hc.pos
    (fun q h=>⟨(hpr q h).1,(hpr q h).2.1⟩) form
  let t:=fun q : ℕ=>2*q-1
  have source (q : ℕ) (h : q∈Q) : q∈S ∧ t q∈S ∧ 5 < t q := by
    obtain ⟨qT,s,ss,e,_⟩ := Finset.mem_filter.mp (qP h)
    obtain ⟨qs,_,dv,_⟩ := Finset.mem_filter.mp qT
    have lim := Nat.le_of_dvd (by omega : 0 < 1+q) dv
    have st : s=t q := by dsimp [t];omega
    exact ⟨qs,st ▸ ss,by dsimp [t];omega⟩
  have all (q : ℕ) (h : q∈Q) : (2*q-1).Prime ∧ 5 < 2*q-1 ∧ 2*q-1∣4^m+1 :=
    ⟨(hp _ (source q h).2.1).1,(source q h).2.2,by change 2*q-1∣D m;rw [←seed];exact (entries q h).2.1⟩
  apply (Erdos1052.FurtherTree.fixed_best_order_bound mo hc cu hpr form all ?_).2
  intro n ni
  obtain ⟨_,nd⟩ := Finset.mem_erase.mp ni
  have nm := (Nat.mem_divisors.mp nd).1
  have np := Nat.pos_of_dvd_of_pos nm mo.pos
  have no := mo.of_dvd_nat nm
  have block : D n∣D m := by
    obtain ⟨k,hk⟩ := nm
    have ko := (Nat.odd_mul.mp (hk ▸ mo)).2
    simpa [D,hk,pow_mul] using ko.nat_add_dvd_pow_add_pow (4^n) 1
  let V:=Q.filter (fun q=>orderOf (2:ZMod (2*q-1))=4*n)
  have subV : V⊆Q := Finset.filter_subset ..
  have ord q (v : q∈V) := (Finset.mem_filter.mp v).2
  change V.card ≤ K
  by_cases few : V.card≤K0+c.primeFactorsList.length
  · exact few.trans ((Nat.le_max_right ..).trans (Nat.le_max_left ..))
  by_cases small : n ≤ c
  · have sub : V⊆Finset.range (4^c+2) := by
      intro q h
      have dv := Erdos1052.FurtherTree.indexBlock np (all q (subV h)).1 (ord q h)
      have lim := Nat.le_of_dvd (by positivity : 0 < 4^n+1) dv
      have cap := Nat.pow_le_pow_right (by decide : 0 < 4) small
      exact Finset.mem_range.mpr (by omega)
    exact (by simpa using Finset.card_le_card sub : V.card ≤ 4^c+2).trans ((Nat.le_max_left ..).trans (Nat.le_max_left ..))
  have cn : c < n := by omega
  let ZV:=V.image t
  have zsub : ZV⊆Z := Finset.image_subset_image subV
  have zcard : ZV.card=V.card := Finset.card_image_of_injOn (by
    intro q _ p _ equal
    change 2*q-1=2*p-1 at equal
    omega)
  have each (v : ℕ) (hv : v∈ZV) : v∈S ∧ v∣4^m+1 ∧ orderOf (2:ZMod v)=4*n := by
    obtain ⟨q,h,rfl⟩:=Finset.mem_image.mp hv
    exact ⟨(source q (subV h)).2.1,(all q (subV h)).2.2,ord q h⟩
  have scale:=price np hc cu hpr form each (by rw [zcard];omega)
  rw [zcard] at scale
  have common (J0 : ℕ) (leB : J0 ≤ B) : (∀q∈V, let v:=t q
      let r:=ordCompl[2] (1+q)
      let d:=2^(Nat.clog 2 v)-v
      q∈S ∧ v∈S ∧ r∈S ∧ 32∣1+q ∧ (1+q).factorization 2%4=3 ∧
      r%3=1 ∧ r%5=1 ∧ q%3=1 ∧ q%5=2 ∧ (∀y∈S.erase v,¬q∣1+y) ∧
      (¬∃h∈Finset.Icc 1 J0,∃p : ℕ,p.Prime ∧ (p%8=5 ∨ p%8=7) ∧ q=6*h*p+1) ∧ orderOf (2:ZMod v)=4*n ∧
      (∀x∈S,R x v → x%3=1 ∧ Odd ((1+x).factorization 2) ∧ (1+x).Coprime c ∧
        let g:=2^(Nat.clog 2 x)-x
        g^2 < x → ∀i k : ℕ,2 ≤ k → Odd k → Odd (Nat.log 2 (k^2)) → g/2^i≠k^2) ∧
      (d^2 < v → d.bitIndices.IsChain (fun i k=>Odd (k-i)) ∧ (Nat.clog 2 v-Nat.log 2 d).Prime ∧
        ∀i∈d.bitIndices,2^(Nat.clog 2 v-i)-d/2^i∈S)) ∧
    (∀A⊆V,∀f : ℕ→ℕ,(∀q∈A,f q∈S ∧ R (f q) (t q)) →
      (∏q∈A,((2:ℚ)^(Nat.clog 2 (f q))/(f q:ℚ))) ≤ 4*(2:ℚ)^(2*J0+3)/(4*(2:ℚ)^(2*J0+3)-3)) := by
    constructor
    · intro q v
      have h := subV v
      obtain ⟨qT,s,ss,e,rv,qv,_,_,_,avoid⟩ := Finset.mem_filter.mp (qP h)
      obtain ⟨qs,rs,dv,valuation,r3,q3,_⟩ := Finset.mem_filter.mp qT
      have st : s=t q := by dsimp [t];omega
      obtain ⟨_,_,exclude,clean,digits⟩ := entries q h
      refine ⟨qs,(source q h).2.1,rs,dv,valuation,r3,rv,q3,qv,st ▸ avoid,?_,ord q v,clean,digits⟩
      rintro ⟨i,hi,p,pp,pe,eq⟩
      exact exclude ⟨i,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans leB⟩,p,pp,pe,eq⟩
    · intro A av f reach
      exact (collect A (av.trans subV) f reach).trans (width_mono (by omega) (by omega : 2*J0+3 ≤ 2*B+3))
  have joint (A : Finset ℕ) (av : A⊆V) :
      (∏q∈A,((2:ℚ)^(Nat.clog 2 (2*q-1))/(2*q-1:ℕ))) ≤ 32/29 :=
    (collect A (av.trans subV) t (fun q h=>⟨(source q (subV (av h))).2.1,.refl⟩)).trans
      (Erdos1052.FurtherTree.cutoff_three (by omega))
  have chains (i k : ℕ) (odd : Odd i) (i7 : 7 ≤ i) (ko : Odd k) (emb : D (i*k)∣D m) :
      k.primeFactorsList.length ≤ c.primeFactorsList.length+
        (S.filter (fun w=>w∣D (i*k)/D i ∧ ¬w∣D i ∧ w∉ZV)).card := by
    apply (chain i k odd i7 ko (seed.symm ▸ emb)).trans
    apply Nat.add_le_add_left (Finset.card_le_card ?_)
    intro w hw
    obtain ⟨ws,wd,old,abs⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨ws,wd,old,fun mem=>abs (zsub mem)⟩
  have hypP (p : ℕ) (ps : p∈S) : p.Prime ∧ ¬p∣4^m*c := by
    rw [←power];exact hp p ps
  have eqn : D m*U*(∏p∈S,(1+p))=2^(2*m+1)*c*(∏p∈S,p) := by
    change (4^m+1)*U*(∏p∈S,(1+p))=2^(2*m+1)*c*(∏p∈S,p)
    rw [←power,←aeq];exact flat
  obtain ⟨w,ws,wd,order,hi,abs⟩ := Erdos1052.FurtherTree.all_order_missing (by omega) hc hp flat cn no
      (by change D n∣N;rw [seed];exact block) (fun q h=>(source q (subV h)).2.1) joint
  have absent : w∉ZV := by rintro mem;obtain ⟨q,v,e⟩ := Finset.mem_image.mp mem;exact abs q v e.symm
  rcases Nat.even_or_odd n.primeFactors.card with ev|od
  · obtain ⟨data,profile⟩ := common Be (Nat.le_max_right ..)
    have res := evenBound m n S V mo (by omega) cn nm ev hsize (un ▸ hsub) hypP eqn hereditary val data profile
      ⟨w,ws,absent,wd,order,hi⟩ scale chains
    exact res.trans ((Nat.le_max_right ..).trans (Nat.le_max_right ..))
  · obtain ⟨data,profile⟩ := common Bo (Nat.le_max_left ..)
    have localPr (r j : ℕ) (rp : r.Prime) (r7 : 7 ≤ r) (qual : j≠0 ∨ r%8=3 ∨ r%8=5) (e : n=r^(j+1)) :
        (if j=0 then 2 else 1) ≤ (((c.primeFactors∪S)\ZV).filter (fun w=>orderOf (2:ZMod w)=4*n)).card := by
      have cnt := initial r j rp r7 qual (by rw [←e,seed];exact block)
      rw [←e] at cnt
      apply cnt.trans (Finset.card_le_card ?_)
      intro w h
      obtain ⟨room,wo⟩ := Finset.mem_filter.mp h
      obtain ⟨belongs,miss⟩ := Finset.mem_sdiff.mp room
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨belongs,fun h=>miss (zsub h)⟩,wo⟩
    have res := oddBound m n S V mo (by omega) cn nm od hsize (un ▸ hsub) hypP eqn hereditary val data profile ⟨w,ws,absent,wd,order,hi⟩ localPr scale chains
    exact res.trans ((Nat.le_max_left ..).trans (Nat.le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
