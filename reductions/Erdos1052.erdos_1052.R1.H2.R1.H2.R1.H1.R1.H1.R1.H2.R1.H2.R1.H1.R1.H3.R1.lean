import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Suppose precisely two odd primes occur repeatedly, in the ten-prime case of #39881.
A reciprocal sum over the two possible repeated divisors of the successors of ordinary primes
bounds the smaller prime independently of the exponent of two. If the larger prime is at
least a billion, it divides the exact Fermat component. At indices at least 18 the exponent
of two is coprime to the entire power of two plus one. The exceptional prime occurs there
to odd order. Its order is unchanged from the Fermat component.

The finite prime window and the bound on the product along a supplier forest use #39881
and the forest argument credited there to @computerfreak97. The factors for the two small
exceptional Fermat indices are from the FermatSearch factor table and are verified here. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

namespace Arithmetic
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (smooth_recip)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18 (prod_one_add_le_inv_one_sub)

theorem residueLeafCharge (T A : Finset ℕ) {y : ℕ} (yp : y.Prime) (y2 : y≠2)
    (apr : ∀r∈A,r.Prime) (big : ∀r∈A,7933≤r) (card : A.card≤55)
    (res : ∀p∈T,p%3=1) (odd : ∀p∈T,p%2=1) (hit : ∀p∈T,y∣p+1)
    (allowed : ∀p∈T,∀r : ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A)) :
    (∑p∈T,2/((p:ℚ)+1)) ≤ (34/25)*(1/(y:ℚ)) ∧
    (y%3=2 → (∑p∈T,2/((p:ℚ)+1)) ≤ (52/75)*(1/(y:ℚ))) := by
  classical
  let u (p : ℕ) := (p+1)/(2*y)
  have eq (p : ℕ) (hp : p∈T) : (2*y)*u p=p+1 := by
    apply Nat.mul_div_cancel'
    have cp := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun d => y2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two yp).mp d).symm)
    exact cp.mul_dvd_of_dvd_of_dvd (by have := odd p hp; omega) (hit p hp)
  have inj : Set.InjOn u T := by
    intro p hp q hq e
    have h := congrArg (fun t => (2*y)*t) e
    simpa only [eq p hp,eq q hq,Nat.add_right_cancel_iff] using h
  have pr {r : ℕ} (hr : r∈insert 2 (insert 223 A)) : r.Prime := by
    rcases Finset.mem_insert.mp hr with rfl|h
    · exact Nat.prime_two
    rcases Finset.mem_insert.mp h with rfl|h
    · norm_num
    exact apr r h
  have smooth (v : ℕ) (hv : v∈T.image u) : v≠0 ∧
      ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    have e := eq p hp
    refine ⟨?_,fun r rp d => allowed p hp r rp (e ▸ dvd_mul_of_dvd_right d _)⟩
    intro h
    rw [h,mul_zero] at e
    omega
  let U := T.image u
  let V := U.image (2*·)
  have disj : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro t hu hv
    obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp hu
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp hv
    obtain ⟨q,hq,eq'⟩ := Finset.mem_image.mp hw
    have h : p+1=2*(q+1) := by
      rw [←eq p hp,←eq q hq,ep,←e,←eq']
      ring
    have rp := res p hp
    have rq := res q hq
    omega
  have uv (v : ℕ) (h : v∈U∪V) : v≠0 ∧ ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
    rcases Finset.mem_union.mp h with h|h
    · exact smooth v h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    have sw := smooth w hw
    refine ⟨Nat.mul_ne_zero (by decide) sw.1,?_⟩
    intro r hp d
    rcases hp.dvd_mul.mp d with d|d
    · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d))
    · exact sw.2 r hp d
  have total : (∑w∈U∪V,1/(w:ℚ)) = (3/2)*(∑w∈U,1/(w:ℚ)) := by
    have vinj : Set.InjOn (fun w : ℕ => 2*w) U := by
      intro a ha b hb e
      change 2*a=2*b at e
      omega
    have vs : (∑w∈V,1/(w:ℚ)) = (1/2)*(∑w∈U,1/(w:ℚ)) := by
      dsimp only [V]
      rw [Finset.sum_image vinj,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      push_cast
      ring
    rw [Finset.sum_union disj,vs]
    ring
  have bound := (smooth_recip (insert 2 (insert 223 A)) (fun _ h=>pr h) (U∪V) uv).trans (ordinaryEuler A big card)
  rw [total] at bound
  have bound2 (hy : y%3=2) : (∑w∈U,1/(w:ℚ))≤52/75 := by
    have omitted : 1∉U∪V := by
      intro h
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨p,hp,e⟩ := Finset.mem_image.mp h
        have f := eq p hp
        rw [e,mul_one] at f
        have rp := res p hp
        omega
      · obtain ⟨w,_,h⟩ := Finset.mem_image.mp h
        omega
    have extra (x : ℕ) (h : x∈insert 1 (U∪V)) :
        x≠0 ∧ ∀r : ℕ,r.Prime → r∣x → r∈insert 2 (insert 223 A) := by
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨one_ne_zero,fun r hr d => (hr.not_dvd_one d).elim⟩
      exact uv x h
    have e := (smooth_recip (insert 2 (insert 223 A)) (fun _ h => pr h) _ extra).trans (ordinaryEuler A big card)
    rw [Finset.sum_insert omitted,total] at e
    norm_num only [Nat.cast_one,div_one] at e
    linarith
  have term (p : ℕ) (hp : p∈T) : 2/((p:ℚ)+1)=1/(y:ℚ)*(1/(u p:ℚ)) := by
    have eql : 2*(y:ℚ)*(u p:ℚ)=(p:ℚ)+1 := by exact_mod_cast eq p hp
    rw [←eql]; ring
  have equal : (∑p∈T,2/((p:ℚ)+1))=(∑w∈U,1/(w:ℚ))*(1/(y:ℚ)) := by
    rw [mul_comm]
    change _=(1/(y:ℚ))*(∑v∈T.image u,1/(v:ℚ))
    rw [Finset.sum_image inj,Finset.mul_sum]
    exact Finset.sum_congr rfl term
  rw [equal]
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith only [bound]) (by positivity)
  · exact fun h => mul_le_mul_of_nonneg_right (bound2 h) (by positivity)

theorem twoVariableForestTail (P F A : Finset ℕ) {B y z count : ℕ} (yp : y.Prime) (zp : z.Prime)
    (data : ∀p∈P, p.Prime ∧ p≠2) (fcard : F.card ≤ count)
    (cover : ∀p∈P, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r=z ∨ r=y ∨ r∈P∪F)
    (unique : ∀p∈P, ∀q∈P, ∀r∈P∪F, r∣p+1 → r∣q+1 → p=q)
    (y2 : y≠2) (z2 : z≠2) (apr : ∀r∈A,r.Prime) (abig : ∀r∈A,7933≤r) (acard : A.card≤55)
    (leafLarge : ∀p∈P,(∀r∈P, ¬r∣p+1) → ¬y∣p+1 → ¬z∣p+1 → B<p)
    (leafAllowed : ∀p∈P,(∀r∈P, ¬r∣p+1) → ∀r : ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A))
    (res : ∀p∈P,p%3=1) {cy cz : ℚ}
    (ys : 34/25≤cy ∨ (y%3=2 ∧ 52/75≤cy))
    (zs : 34/25≤cz ∨ (z%3=2 ∧ 52/75≤cz))
    {b : ℚ} (budget : 2*(count:ℚ)/(B+1)+4/((B:ℚ)+1)+cy*(1/(y:ℚ))+cz*(1/(z:ℚ))≤b) (small : b<1) :
    (∏p∈P, (1+1/(p:ℚ)))*(1-b)≤1 := by
  classical
  let child (A : Finset ℕ) (p : ℕ) : Prop := ∃r∈A, r∣p+1
  let pick (A : Finset ℕ) (p : ℕ) := if h : child A p then h.choose else 0
  have spec {A : Finset ℕ} {p : ℕ} (h : child A p) : pick A p∈A ∧ pick A p∣p+1 := by
    dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec
  have inject {A T : Finset ℕ} (hA : A⊆P∪F) (hT : T⊆P) (hc : ∀p∈T,child A p) :
      Set.InjOn (pick A) T := by
    intro p hp q hq he
    have cp := spec (hc p hp)
    have cq := spec (hc q hq)
    exact unique p (hT hp) q (hT hq) _ (hA cp.1) cp.2 (he ▸ cq.2)
  let I := P.filter (child P)
  let L := P \ I
  let D := L.filter (fun p => y∣p+1)
  let U0 := L \ D
  let Z := U0.filter (fun p => z∣p+1)
  let U := U0 \ Z
  let K := U.filter (child F)
  let H := U \ K
  have sI : I⊆P := Finset.filter_subset _ _
  have sL : L⊆P := Finset.sdiff_subset
  have sD : D⊆L := Finset.filter_subset _ _
  have sU0 : U0⊆L := Finset.sdiff_subset
  have sZ : Z⊆U0 := Finset.filter_subset _ _
  have sUU : U⊆U0 := Finset.sdiff_subset
  have sU : U⊆L := sUU.trans sU0
  have sK : K⊆U := Finset.filter_subset _ _
  have sH : H⊆U := Finset.sdiff_subset
  have noChild {p : ℕ} (hp : p∈L) : ∀r∈P, ¬r∣p+1 := by
    intro r hr dv
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp hp
    exact nI (Finset.mem_filter.mpr ⟨hpP,r,hr,dv⟩)
  have missY {p : ℕ} (hp : p∈U0) : ¬y∣p+1 :=
    fun dv => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨sU0 hp,dv⟩)
  have missZ {p : ℕ} (hp : p∈U) : ¬z∣p+1 :=
    fun dv => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨sUU hp,dv⟩)
  have high {p : ℕ} (hp : p∈U) : B<p :=
    leafLarge p (sL (sU hp)) (noChild (sU hp)) (missY (sUU hp)) (missZ hp)
  have ic (p : ℕ) (hp : p∈I) : child P p := (Finset.mem_filter.mp hp).2
  have kc (p : ℕ) (hp : p∈K) : child F p := (Finset.mem_filter.mp hp).2
  have kcard := (Finset.card_le_card_of_injOn (pick F) (fun p hp => (spec (kc p hp)).1)
    (inject Finset.subset_union_right (sK.trans (sU.trans sL)) kc)).trans fcard
  have kcharge : (∑p∈K,2/((p:ℚ)+1)) ≤ 2*(count:ℚ)/(B+1) := by
    have per (p : ℕ) (hp : p∈K) : (2:ℚ)/(p+1) ≤ 2/(B+1) := by
      have h : (B:ℚ) < p := by exact_mod_cast high (sK hp)
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    calc
      _ ≤ ∑ _p∈K, (2:ℚ)/(B+1) := Finset.sum_le_sum per
      _ = (K.card:ℚ)*(2/(B+1)) := by simp
      _ ≤ (count:ℚ)*(2/(B+1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast kcard) (by positivity)
      _ = _ := by ring
  have far {p : ℕ} (hp : p∈H) : p∈P := sL (sU (sH hp))
  have pure (p : ℕ) (hp : p∈H) (q : ℕ) (pr : q.Prime) (dv : q∣p+1) : q=2 := by
    by_contra q2
    obtain ⟨up,nK⟩ := Finset.mem_sdiff.mp hp
    have lp := sU up
    rcases cover p (far hp) q pr q2 dv with rz|ry|h
    · exact missZ up (rz ▸ dv)
    · exact missY (sUU up) (ry ▸ dv)
    rcases Finset.mem_union.mp h with h|h
    · exact noChild lp q h dv
    · exact nK (Finset.mem_filter.mpr ⟨up,q,h,dv⟩)
  have charge := dyadicTail (d:=1) H (fun p hp=>high (sH hp)) (by
    intro p hp
    refine ⟨(p+1).primeFactorsList.length,?_⟩
    rw [mul_one]
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega : p+1≠0)
    intro q pr dv
    exact pure p hp q pr dv)
  have group {a : ℕ} {c : ℚ} {T : Finset ℕ} (pr : a.Prime) (a2 : a≠2)
      (hyp : 34/25≤c ∨ (a%3=2 ∧ 52/75≤c)) (sub : T⊆L) (hit : ∀p∈T,a∣p+1) :
      (∑p∈T,2/((p:ℚ)+1))≤c*(1/(a:ℚ)) := by
    have parts := residueLeafCharge T A pr a2 apr abig acard (fun p hp=>res p (sL (sub hp)))
      (fun p hp=>(data p (sL (sub hp))).1.eq_two_or_odd.resolve_left (data p (sL (sub hp))).2) hit
      (fun p hp=>leafAllowed p (sL (sub hp)) (noChild (sub hp)))
    rcases hyp with h|⟨rm,h⟩
    · exact parts.1.trans (mul_le_mul_of_nonneg_right h (by positivity))
    · exact (parts.2 rm).trans (mul_le_mul_of_nonneg_right h (by positivity))
  have hitY := group yp y2 ys sD (fun p hp=>(Finset.mem_filter.mp hp).2)
  have hitZ := group zp z2 zs (sZ.trans sU0) (fun p hp=>(Finset.mem_filter.mp hp).2)
  have total : (∑p∈L,2/((p:ℚ)+1)) ≤ b := by
    have hk : (∑p∈H,2/((p:ℚ)+1))+(∑p∈K,2/((p:ℚ)+1))=∑p∈U,2/((p:ℚ)+1) := Finset.sum_sdiff sK
    have hz : (∑p∈U,2/((p:ℚ)+1))+(∑p∈Z,2/((p:ℚ)+1))=∑p∈U0,2/((p:ℚ)+1) := Finset.sum_sdiff sZ
    have hy : (∑p∈U0,2/((p:ℚ)+1))+(∑p∈D,2/((p:ℚ)+1))=∑p∈L,2/((p:ℚ)+1) := Finset.sum_sdiff sD
    linarith only [hk,hz,hy,charge,kcharge,hitY,hitZ,budget]
  have forest := forestLeafBound P I sI (pick P) (fun p hp => (data p hp).1.two_le)
    (fun p hp => (spec (ic p hp)).1) (inject Finset.subset_union_left sI ic)
    (fun p hp =>
      let ch := spec (ic p hp)
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (data _ ch.1).1 (data _ ch.1).2
        (data p (sI hp)).1 (data p (sI hp)).2 ch.2) total small
  have weq : (∏p∈P,(1+1/(p:ℚ))) = ∏p∈P,((p:ℚ)+1)/p := by
    apply Finset.prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (data p hp).1.ne_zero
    field_simp
  rwa [weq]

set_option maxHeartbeats 800000 in
theorem twoVariableConstraints {n y z0 B floorNat : ℕ} (opts : List ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 48≤n.factorization 2)
    (zp : z0.Prime) (hz : 2≤n.factorization z0) (yp : y.Prime) (hy : 2≤n.factorization y)
    (yl : 19423<y) (zl : 19423<z0) (yz : y≠z0)
    (simple : ∀r : ℕ, r.Prime → r≠2 → r≠z0 → r≠y → ¬r^2∣n)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (opt : ∀p∈opts, 19423<p ∧ p≤B)
    (length : opts.length≤51)
    (gap : ∀p : ℕ, p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 →
      p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (window : ∀p : ℕ, p.Prime → 40422<p → p≤B → p%3=1 →
      (∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423] ++ opts) →
      (∀q : ℕ, q.Prime → q≠2 → ¬q^2∣p+1) → p∈opts)
    {cy cz : ℚ}
    (ys : 34/25≤cy ∨ (y%3=2 ∧ 52/75≤cy))
    (zs : 34/25≤cz ∨ (z0%3=2 ∧ 52/75≤cz))
    {b : ℚ} (budget : 2*((10+opts.length:ℕ):ℚ)/(B+1)+4/((B:ℚ)+1)+cy*(1/(y:ℚ))+cz*(1/(z0:ℚ))≤b) (small : b<1)
    (floorCheck : (floorNat:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(z0:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-b)) :
    ∃X : Finset ℕ, X⊆opts.toFinset ∧
      (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368 ∧
      (floorNat:ℚ)/10000000000000 ≤ (∏p∈X,(1+1/(p:ℚ))) ∧
      (∀ {p r : ℕ}, p∈X → r∈opts → r.Prime → r≠z0 → r≠y → r∣p+1 → r∈X) ∧
      (∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
        r≠2 → r≠z0 → r≠y → r∣p+1 → r∣q+1 → False) := by
  classical
  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let C := core.toFinset
  let X := opts.toFinset.filter (fun p => p∈n.primeFactors ∧ p≠z0 ∧ p≠y)
  let F := C∪X
  let P := n.primeFactors.filter (fun p => p≠2 ∧ p≠z0 ∧ p≠y ∧ p∉F)
  let R (A : Finset ℕ) := ∏p∈A,(1+1/(p:ℚ))
  let f (p : ℕ) := 1+1/(p:ℚ)^n.factorization p
  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have sval {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠z0) (py : p≠y) :
      n.factorization p=1 := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have a := pr.factorization_pos_of_dvd hn0 d
    have a' := mt (pr.pow_dvd_iff_le_factorization hn0).mpr (simple p pr p2 pz py)
    omega
  have cdata {p : ℕ} (hp : p∈C) : p∈n.primeFactors ∧ 2<p ∧ p≤19423 := by
    have h : p∈core := List.mem_toFinset.mp hp
    have hpr : ∀q∈core, q.Prime ∧ 2<q ∧ q≤19423 := by
      intro q hq
      simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact ⟨Nat.mem_primeFactors.mpr ⟨(hpr p h).1,known p h,hn0⟩,(hpr p h).2⟩
  have xdata {p : ℕ} (hp : p∈X) : p∈n.primeFactors ∧ 19423<p ∧ p≤B ∧ p≠z0 ∧ p≠y := by
    obtain ⟨mem,prime,nz,ny⟩ := Finset.mem_filter.mp hp
    obtain ⟨lo,hi⟩ := opt p (List.mem_toFinset.mp mem)
    exact ⟨prime,lo,hi,nz,ny⟩
  have pdata {p : ℕ} (hp : p∈P) : p∈n.primeFactors ∧ p≠2 ∧ p≠z0 ∧ p≠y ∧ p∉F := Finset.mem_filter.mp hp
  have ordinary {p : ℕ} (hp : p∈P∪F) : p∈n.primeFactors ∧ p≠2 ∧ p≠z0 ∧ p≠y := by
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨mem,n2,nz,ny,_⟩ := pdata h
      exact ⟨mem,n2,nz,ny⟩
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨mem,lo,hi⟩ := cdata h
      exact ⟨mem,by omega,by omega,by omega⟩
    obtain ⟨mem,lo,_,hz,hy⟩ := xdata h
    exact ⟨mem,by omega,hz,hy⟩
  have expo {p : ℕ} (hp : p∈P∪F) : n.factorization p=1 :=
    let h:=ordinary hp; sval h.1 h.2.1 h.2.2.1 h.2.2.2
  have cMem {p : ℕ} (hp : p∈C) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_left _ hp)
  have xMem {p : ℕ} (hp : p∈X) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_right _ hp)
  have pMem {p : ℕ} (hp : p∈P) : p∈P∪F := Finset.mem_union_left _ hp
  have cp {r : ℕ} (hp : r.Prime) (h2 : r≠2) : r.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).symm
  have succDiv {p r : ℕ} (mem : p∈n.primeFactors) (o : n.factorization p%2=1)
      (hr : r.Prime) (r2 : r≠2) (dv : r∣p+1) : r∈n.primeFactors := by
    have v := Nat.mem_primeFactors.mp mem
    exact Nat.mem_primeFactors.mpr ⟨hr,component_divisor hn v.1 v.2.1 (cp hr r2)
      (dv.trans (by simpa only [pow_one] using odd_multiple_factor (b:=p) (d:=1) o)),hn0⟩
  have cover {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠z0) (py : p≠y) : p∈P∪F := by
    by_cases knownF : p∈F
    · exact Finset.mem_union_right _ knownF
    exact pMem (Finset.mem_filter.mpr ⟨hp,p2,pz,py,knownF⟩)
  have fcard : F.card ≤ 10+opts.length := by
    have ccard : C.card=10 := by decide
    have xc := (Finset.card_le_card (Finset.filter_subset (fun p => p∈n.primeFactors ∧ p≠z0 ∧ p≠y) opts.toFinset)).trans opts.toFinset_card_le
    exact (Finset.card_union_le C X).trans (by rw [ccard]; exact Nat.add_le_add_left xc _)
  let slots : List ℕ := [223,7933,19423]
  have spent : ∀r∈core,r∉slots → ∃t∈core,r∣t+1 := by
    intro r hr free
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨5,by decide,by decide⟩
    · exact ⟨19,by decide,by decide⟩
    · exact ⟨223,by decide,by decide⟩
    · exact ⟨607,by decide,by decide⟩
    · exact ⟨3967,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact ⟨19423,by decide,by decide⟩
    · exact ⟨7933,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact (free (by decide)).elim
  have openSlot {p r : ℕ} (hp : p∈P) (hr : r∈C) (d : r∣p+1) : r∈slots := by
    by_contra bad
    obtain ⟨t,ht,dr⟩ := spent r (List.mem_toFinset.mp hr) bad
    have htC : t∈C := List.mem_toFinset.mpr ht
    obtain ⟨rm,r2,rz,ry⟩ := ordinary (cMem hr)
    have pr := (Nat.mem_primeFactors.mp rm).1
    have eq := pairOddCollision hn (pdata hp).1 (cdata htC).1 (by simp [expo (pMem hp)])
      (by simp [expo (cMem htC)]) (cp pr r2) (simple r pr r2 rz ry) d dr
    exact (pdata hp).2.2.2.2 (eq ▸ Finset.mem_union_left _ htC)
  have divCover (p : ℕ) (hp : p∈P) (r : ℕ) (pr : r.Prime) (r2 : r≠2) (dv : r∣p+1) :
      r=z0 ∨ r=y ∨ r∈P∪F := by
    by_cases z : r=z0
    · exact Or.inl z
    by_cases e : r=y
    · exact Or.inr (Or.inl e)
    exact Or.inr (Or.inr (cover (succDiv (pdata hp).1 (by simp [expo (pMem hp)]) pr r2 dv) r2 z e))
  have leafOpts {p : ℕ} (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1)
      {r : ℕ} (pr : r.Prime) (r2 : r≠2) (dv : r∣p+1) : r=z0 ∨ r=y ∨ r∈slots++opts := by
    rcases divCover p hp r pr r2 dv with z|e|h
    · exact Or.inl z
    · exact Or.inr (Or.inl e)
    rcases Finset.mem_union.mp h with h|h
    · exact (leaf r h dv).elim
    rcases Finset.mem_union.mp h with h|h
    · exact Or.inr (Or.inr (List.mem_append_left opts (openSlot hp h dv)))
    · exact Or.inr (Or.inr (List.mem_append_right slots (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)))
  let names : List ℕ := [7933,19423,z0,y]++opts
  let A := names.toFinset.filter (·∈n.primeFactors)
  have ap (r : ℕ) (hr : r∈A) := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).2).1
  have abig (r : ℕ) (hr : r∈A) : 7933≤r := by
    rcases List.mem_append.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hr).1) with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    · have := (opt r h).1; omega
  have acard : A.card≤55 := by
    have le : A.card≤names.length := (Finset.card_le_card (Finset.filter_subset (·∈n.primeFactors) names.toFinset)).trans names.toFinset_card_le
    have len : names.length=4+opts.length := by simp [names]; omega
    clear * - le len length
    omega
  have lowerP {p : ℕ} (hp : p∈P) : 49468≤p := by
    obtain ⟨pm,p2,pz,py,pf⟩ := pdata hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    by_contra! low
    exact pf (Finset.mem_union_left _ (List.mem_toFinset.mpr (gap p pr p2 dv (simple p pr p2 pz py) low)))
  have resP {p : ℕ} (hp : p∈P) : p%3=1 := by
    have lo := lowerP hp
    have pr := (Nat.mem_primeFactors.mp (pdata hp).1).1
    have np : ¬3∣p := by intro d; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d; omega
    have ns : ¬3∣p+1 := fun d => (show (3:ℕ)∉slots by decide) (openSlot hp (show 3∈C by decide) d)
    omega
  have sufficient (p : ℕ) (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1) (miss : ¬y∣p+1) (missZ : ¬z0∣p+1) : B<p := by
    by_contra! bound
    obtain ⟨pm,p2,pz,py,pf⟩ := pdata hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    have lo := lowerP hp
    have residue := resP hp
    have inL := window p pr (by omega) bound residue (by
      intro r rpr r2 d
      rcases leafOpts hp leaf rpr r2 d with rz|ry|rs
      · exact (missZ (rz ▸ d)).elim
      · exact (miss (ry ▸ d)).elim
      · exact rs) (by
      intro q hq q2 ds
      by_cases qz : q=z0
      · subst q; exact missZ ((dvd_pow_self z0 (by decide : 2≠0)).trans ds)
      by_cases qy : q=y
      · subst q; exact miss ((dvd_pow_self y (by decide : 2≠0)).trans ds)
      exact simple q hq q2 qz qy (component_divisor hn pr dv ((cp hq q2).pow_left 2)
        (by simpa only [expo (pMem hp),pow_one] using ds)))
    exact pf (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inL,pm,pz,py⟩))
  have allowed (p : ℕ) (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1)
      (r : ℕ) (rpr : r.Prime) (d : r∣p+1) : r∈insert 2 (insert 223 A) := by
    by_cases r2 : r=2
    · exact Finset.mem_insert.mpr (Or.inl r2)
    by_cases rc : r=223
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl rc))
    apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
    have inNames : r∈names := by
      rcases leafOpts hp leaf rpr r2 d with rz|ry|rs
      · exact List.mem_append_left opts (by simp [rz])
      · exact List.mem_append_left opts (by simp [ry])
      rcases List.mem_append.mp rs with rs|rs
      · simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at rs
        rcases rs with bad|h|h
        · exact (rc bad).elim
        · exact List.mem_append_left opts (by simp [h])
        · exact List.mem_append_left opts (by simp [h])
      · exact List.mem_append_right _ rs
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inNames,succDiv (pdata hp).1 (by simp [expo (pMem hp)]) rpr r2 d⟩
  have tail := twoVariableForestTail P F A yp zp
    (fun p hp => ⟨(Nat.mem_primeFactors.mp (pdata hp).1).1,(ordinary (pMem hp)).2.1⟩) fcard
    divCover
    (by
      intro p hp q hq r hr dp dq
      obtain ⟨rm,r2,rz,ry⟩ := ordinary hr
      have prime := (Nat.mem_primeFactors.mp rm).1
      exact pairOddCollision hn (pdata hp).1 (pdata hq).1 (by simp [expo (pMem hp)])
        (by simp [expo (pMem hq)]) (cp prime r2) (simple r prime r2 rz ry) dp dq) (by omega) (by omega) ap abig acard sufficient allowed (fun _ h => resP h) ys zs budget small
  have memOf {p : ℕ} (pr : p.Prime) (pos : 0<n.factorization p) : p∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos pos.ne',hn0⟩
  have zmem := memOf zp (by omega)
  have ymem := memOf yp (by omega)
  have tmem := memOf Nat.prime_two (by omega)
  have allFac : n.primeFactors=insert 2 (insert z0 (insert y (P∪F))) := by
    ext p
    simp only [Finset.mem_insert]
    constructor
    · intro hp
      by_cases t : p=2
      · exact Or.inl t
      by_cases z : p=z0
      · exact Or.inr (Or.inl z)
      by_cases u : p=y
      · exact Or.inr (Or.inr (Or.inl u))
      exact Or.inr (Or.inr (Or.inr (cover hp t z u)))
    · rintro (rfl|rfl|rfl|h)
      · exact tmem
      · exact zmem
      · exact ymem
      · exact (ordinary h).1
  have noY : y∉P∪F := fun h => (ordinary h).2.2.2 rfl
  have noZ : z0∉insert y (P∪F) := by
    intro h; exact (ordinary ((Finset.mem_insert.mp h).resolve_left yz.symm)).2.2.1 rfl
  have no2 : 2∉insert z0 (insert y (P∪F)) := by
    intro h
    exact (ordinary ((Finset.mem_insert.mp ((Finset.mem_insert.mp h).resolve_left (by omega))).resolve_left (by omega))).2.1 rfl
  have pc : Disjoint P F := Finset.disjoint_left.mpr (fun _ hp => (pdata hp).2.2.2.2)
  have cx : Disjoint C X := Finset.disjoint_left.mpr (fun _ hc hx => (Nat.not_lt_of_ge (cdata hc).2.2) (xdata hx).2.1)
  have red (A : Finset ℕ) (sub : A⊆P∪F) : (∏p∈A,f p)=R A := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [f,expo (sub hp)]
  have bal : (∏p∈n.primeFactors,f p)=2 := unitComponentBalance hn
  change (∏p∈n.primeFactors,f p)=2 at bal
  rw [allFac,Finset.prod_insert no2,Finset.prod_insert noZ,Finset.prod_insert noY,
    Finset.prod_union pc,Finset.prod_union cx,red P (fun _ h=>pMem h),red C (fun _ h=>cMem h),
    red X (fun _ h=>xMem h),show R C=68719476736/34360432957 from coreRatioValue] at bal
  have exactG : f 2*f z0*f y*R X*R P=34360432957/34359738368 := by
    linear_combination (34360432957/68719476736:ℚ)*bal
  have one (p : ℕ) : 1≤f p := le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg p) _))
  have rone (A : Finset ℕ) : 1≤R A := by simpa only [Finset.prod_empty] using weightsBySubset (Finset.empty_subset A)
  have componentBound {p e : ℕ} (pr : p.Prime) (le : e≤n.factorization p) : f p≤1+1/(p:ℚ)^e := by
    have h : (1:ℚ)≤p := by exact_mod_cast pr.one_le
    have pos : (0:ℚ)<p := by exact_mod_cast pr.pos
    exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ h le))
  have co1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one 2) (one z0)) (one y)
  have cnon := zero_le_one.trans co1
  have amax := componentBound Nat.prime_two ha
  have zmax := componentBound zp hz
  have ymax := componentBound yp hy
  have cmax := mul_le_mul (mul_le_mul amax zmax (zero_le_one.trans (one z0)) (by norm_num))
    ymax (zero_le_one.trans (one y)) (by positivity)
  let M : ℚ := (1+1/(2:ℚ)^48)*(1+1/(z0:ℚ)^2)*(1+1/(y:ℚ)^2)
  have Mpos : 0<M := lt_of_lt_of_le zero_lt_one (co1.trans cmax)
  have boundHi : R X ≤ 34360432957/34359738368 := by
    rw [←exactG]
    calc
      R X = R X*1 := by ring
      _ ≤ R X*((f 2*f z0*f y)*R P) := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le co1 (rone P)) (zero_le_one.trans (rone X))
      _ = _ := by ring
  have lhs : M*((floorNat:ℚ)/10000000000000) ≤ M*R X := by
    calc
      _ = (floorNat:ℚ)/10000000000000*M := mul_comm _ _
      _ ≤ _ := floorCheck
      _ = (f 2*f z0*f y*R X)*(R P*(1-b)) := by rw [←exactG]; ring
      _ ≤ (f 2*f z0*f y*R X)*1 := mul_le_mul_of_nonneg_left tail (mul_nonneg cnon (zero_le_one.trans (rone X)))
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right cmax (zero_le_one.trans (rone X))
  have oddData {p : ℕ} (h : p∈X) : p∈n.primeFactors ∧ n.factorization p%2=1 :=
    ⟨(xdata h).1,by simp [expo (xMem h)]⟩
  refine ⟨X,Finset.filter_subset _ _,boundHi,(mul_le_mul_iff_right₀ Mpos).mp lhs,?_,?_⟩
  · intro p r hp hr pr rz ry d
    have rlo := (opt r hr).1
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,
      succDiv (oddData hp).1 (oddData hp).2 pr (by omega) d,rz,ry⟩
  · intro p q r hp hq ne pr r2 rz ry dp dq
    exact ne (pairOddCollision hn (oddData hp).1 (oddData hq).1 (oddData hp).2 (oddData hq).2
      (cp pr r2) (simple r pr r2 rz ry) dp dq)

theorem noRepeaterWindow (p : ℕ) (hp : p.Prime) (lo : 40422<p) (ub : p≤1000000000) (res : p%3=1)
    (factors : ∀q : ℕ,q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423]++([63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863]:List ℕ))
    (sq : ∀q : ℕ,q.Prime → q≠2 → ¬q^2∣p+1) : p∈([63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863]:List ℕ) := by
  let L : List ℕ := [63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863]
  let A : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  have sub : ∀q∈[223,7933,19423]++L, q∈[223,7933,19423]++65537::A := by decide
  have pa : p∈A := pairWindow64000000000 p hp lo (by omega) res
    (fun q pr q2 d => sub q (factors q pr q2 d)) (fun q pr q2 _ => sq q pr q2)
  by_contra bad
  have filter : ∀q∈A,q≤1000000000 → q∉L → 65537∣q+1 ∨ 262147∣q+1 := by decide
  rcases filter p pa ub bad with d|d
  · exact (by decide : 65537∉[223,7933,19423]++L) (factors 65537 (by norm_num) (by decide) d)
  · exact (by decide : 262147∉[223,7933,19423]++L) (factors 262147 (by norm_num) (by decide) d)

set_option maxHeartbeats 1800000 in
theorem noRepeaterGap (X : Finset ℕ)
    (sub : X ⊆ ([63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863]:List ℕ).toFinset)
    (hi : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (lo : (10000188451708:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (need : ∀ {p r : ℕ}, p∈X → r∈([63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863]:List ℕ) → r.Prime → r<1015424 → r∣p+1 → r∈X)
    (clash : ∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
      r≠2 → r<1015424 → r∣p+1 → r∣q+1 → False) : False := by
  let L : List ℕ := [63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863]
  have low := belowWeightWindow X L sub (by decide) (by decide) 10000188451708 lo
  have high := aboveWeightWindow X hi
  by_cases m63463 : 63463∈X
  · by_cases m131071 : 131071∈X
    · exact high [63463,131071] (by simp [m63463, m131071]) (by decide) (by decide) (by decide)
    · by_cases m155383 : 155383∈X
      · exact high [63463,155383] (by simp [m63463, m155383]) (by decide) (by decide) (by decide)
      · by_cases m524287 : 524287∈X
        · have m1015423 : 1015423∉X := fun h => clash (p:=1015423) (q:=63463) h m63463 (by decide) pairPrime7933 (by decide) (by decide) (by decide) (by decide)
          by_cases m1048573 : 1048573∈X
          · have m4194271 : 4194271∉X := fun h => m131071 (need (p:=4194271) h (by decide) pairPrime131071 (by decide) (by decide))
            have m8123383 : 8123383∉X := fun h => m1015423 (need (p:=8123383) h (by decide) pairPrime1015423 (by decide) (by decide))
            by_cases m8662657 : 8662657∈X
            · have m16777183 : 16777183∉X := fun h => clash (p:=16777183) (q:=1048573) h m1048573 (by decide) pairPrime524287 (by decide) (by decide) (by decide) (by decide)
              by_cases m17325313 : 17325313∈X
              · by_cases m33554167 : 33554167∈X
                · have m67108351 : 67108351∉X := fun h => m131071 (need (p:=67108351) h (by decide) pairPrime131071 (by decide) (by decide))
                  exact low [131071,155383,1015423,4194271,8123383,16777183,67108351] (by simp [m131071, m155383, m1015423, m4194271, m8123383, m16777183, m67108351]) (by decide)
                · exact low [131071,155383,1015423,4194271,8123383,16777183,33554167] (by simp [m131071, m155383, m1015423, m4194271, m8123383, m16777183, m33554167]) (by decide)
              · exact low [131071,155383,1015423,4194271,8123383,16777183,17325313] (by simp [m131071, m155383, m1015423, m4194271, m8123383, m16777183, m17325313]) (by decide)
            · exact low [131071,155383,1015423,4194271,8123383,8662657] (by simp [m131071, m155383, m1015423, m4194271, m8123383, m8662657]) (by decide)
          · exact low [131071,155383,1015423,1048573] (by simp [m131071, m155383, m1015423, m1048573]) (by decide)
        · exact low [131071,155383,524287] (by simp [m131071, m155383, m524287]) (by decide)
  · exact low [63463] (by simp [m63463]) (by decide)

theorem coefficientLe (p : ℕ) : (if p%3=2 then (52/75:ℚ) else 34/25) ≤ 34/25 := by
  split <;> norm_num

set_option maxHeartbeats 500000 in
theorem weightedMass {n y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne : y≠z)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (ha : 48≤padicValNat 2 n)
    (gap : ∀q:ℕ,q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423)
    (yl : 1015424≤y) (zl : 1015424≤z) :
    (131:ℚ)/100000000 < (if y%3=2 then (52/75:ℚ) else 34/25)/y + (if z%3=2 then (52/75:ℚ) else 34/25)/z := by
  by_contra! small
  let opts : List ℕ := [63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,277205023,536866807,554410111,636452863]
  obtain ⟨yp,y2,ys⟩ := (pair y).mp (Finset.mem_insert_self _ _)
  obtain ⟨zp,z2,zs⟩ := (pair z).mp (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
  have ordinary (p : ℕ) (pr : p.Prime) (p2 : p≠2) (pz : p≠z) (py : p≠y) : ¬p^2∣n := by
    intro sq
    rcases Finset.mem_insert.mp ((pair p).mpr ⟨pr,p2,sq⟩) with h|h
    · exact py h
    · exact pz (Finset.mem_singleton.mp h)
  have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have ht : 48≤n.factorization 2 := by simpa [Nat.factorization_def _ Nat.prime_two] using ha
  have ze := (zp.pow_dvd_iff_le_factorization n0).mp zs
  have ye := (yp.pow_dvd_iff_le_factorization n0).mp ys
  have rule (p : ℕ) : 34/25≤(if p%3=2 then (52/75:ℚ) else 34/25) ∨ (p%3=2 ∧ 52/75≤(if p%3=2 then (52/75:ℚ) else 34/25)) := by
    by_cases h : p%3=2
    · exact Or.inr ⟨h,by simp [h]⟩
    · exact Or.inl (by simp [h])
  have gaps (q : ℕ) (pr : q.Prime) (q2 : q≠2) (dv : q∣n) (sq : ¬q^2∣n) (ub : q<49468) :
      q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using (gap q pr dv sq ub).resolve_left q2
  have budget : 2*((10+opts.length:ℕ):ℚ)/((1000000000:ℚ)+1)+4/((1000000000:ℚ)+1)
      +(if y%3=2 then (52/75:ℚ) else 34/25)*(1/(y:ℚ))+(if z%3=2 then (52/75:ℚ) else 34/25)*(1/(z:ℚ)) ≤ 137/100000000 := by
    have b : 2*((10+opts.length:ℕ):ℚ)/((1000000000:ℚ)+1)+4/((1000000000:ℚ)+1)≤6/100000000 := by
      rw [show opts.length=18 by decide]
      norm_num
    simp only [div_eq_mul_inv,one_mul] at small ⊢
    linarith only [small,b]
  have bound {p : ℕ} (le : 1015424≤p) : 1+1/(p:ℚ)^2≤1+1/(1015424:ℚ)^2 := by
    apply add_le_add_right
    apply one_div_le_one_div_of_le (by norm_num)
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast le) 2
  let F : ℚ := 10000188451708/10000000000000
  have check : F*((1+1/(2:ℚ)^48)*(1+1/(z:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-137/100000000) := by
    calc
      _ ≤ F*((1+1/(2:ℚ)^48)*(1+1/(1015424:ℚ)^2)*(1+1/(1015424:ℚ)^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num [F] : 0≤F)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (bound zl) (by positivity)) (bound yl) (by positivity) (by positivity)
      _ ≤ _ := by norm_num [F]
  obtain ⟨X,sub,high,low,need,clash⟩ := twoVariableConstraints opts hn ht zp ze yp ye
    (by clear * - yl; omega) (by clear * - zl; omega) ne ordinary known
    (show ∀p∈opts,19423<p ∧ p≤1000000000 by decide) (by decide) gaps noRepeaterWindow
    (rule y) (rule z) (b:=137/100000000) budget (by norm_num) (floorNat:=10000188451708) check
  apply noRepeaterGap X sub high low
  · intro p r pr rr rp lim dv
    exact need pr rr rp (by omega) (by omega) dv
  · intro p q r pm qm diff rp r2 lim pd qd
    exact clash pm qm diff rp r2 (by omega) (by omega) pd qd

theorem boundTerm {p a : ℕ} (positive : 0<a) (ge : a≤p) :
    (if p%3=2 then (52/75:ℚ) else 34/25)/(p:ℚ) ≤ (34/25)/(a:ℚ) := by
  have ap : (0:ℚ)<a := by exact_mod_cast positive
  have lower : (a:ℚ)≤p := by exact_mod_cast ge
  calc
    _ ≤ (34/25)/(p:ℚ) := div_le_div_of_nonneg_right (coefficientLe p) (Nat.cast_nonneg p)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) ap lower

theorem smallPrime {n y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne : y≠z)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (ha : 48≤padicValNat 2 n)
    (gap : ∀q:ℕ,q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423) : min y z<2080000 ∧ (1000000000≤z → y<1040000) := by
  constructor
  · by_contra! large
    obtain ⟨l,r⟩ := le_min_iff.mp large
    have mass := weightedMass hn pair ne known ha gap (by omega) (by omega)
    have yb := boundTerm (by decide : 0<2080000) l
    have zb := boundTerm (by decide : 0<2080000) r
    linarith only [mass,yb,zb]
  · intro large
    by_contra! low
    have mass := weightedMass hn pair ne known ha gap (by omega) (by omega)
    have yb := boundTerm (by decide : 0<1040000) low
    have zb := boundTerm (by decide : 0<1000000000) large
    linarith only [mass,yb,zb]

theorem sqResidue_correct (m k : ℕ) :
    (fun x : ℕ => x*x%m)^[k] (2%m) = (2:ℕ)^(2^k)%m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ (2:ℕ) k,pow_mul,pow_two]
    exact (Nat.mul_mod _ _ _).symm

theorem dvdOfResidue {k m : ℕ} (pos : 1 < m) (value : ((fun x : ℕ => x*x%m)^[k] (2%m)) = m - 1) : m ∣ Nat.fermatNumber k := by
  apply Nat.dvd_of_mod_eq_zero
  unfold Nat.fermatNumber
  rw [Nat.add_mod,←sqResidue_correct,Nat.mod_eq_of_lt pos,value,Nat.sub_add_cancel (by omega),Nat.mod_self]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

theorem residueDivisor {n k t m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (n2 : 2∣n) (n5 : 5∣n)
    (threeSimple : ¬3^2∣n) (fiveSimple : ¬5^2∣n)
    (lk : 2≤k) (odd : Odd t) (eq : n.factorization 2=2^k*t)
    (md : m ∣ Nat.fermatNumber k) (res : m%3=2) :
    ∃ p : ℕ, p.Prime ∧ p∣m ∧ p%3=2 ∧ p≠2 ∧ p^2∣n ∧ Even (n.factorization p) := by
  obtain ⟨p,pr,pm,mod⟩ := exists_prime_mod3 m res
  have pf := pm.trans md
  have ntwo : p≠2 := fun h=>(Nat.odd_fermatNumber k).not_two_dvd_nat (h ▸ pf)
  have nf : ¬5∣Nat.fermatNumber k := by
    have cop := Nat.coprime_fermatNumber_fermatNumber (m:=1) (n:=k) (by omega)
    exact (show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mp (by simpa [Nat.fermatNumber] using cop)
  have nfive : p≠5 := fun h=>nf (h ▸ pf)
  have root := odd.nat_add_dvd_pow_add_pow ((2:ℕ)^(2^k)) 1
  rw [one_pow,←pow_mul,←eq] at root
  have pn := component_divisor hn Nat.prime_two n2
    (((Nat.prime_two.coprime_iff_not_dvd.mpr (fun dv=>ntwo ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp dv).symm))).symm)
    (pf.trans (show Nat.fermatNumber k ∣ 2^n.factorization 2+1 by simpa [Nat.fermatNumber] using root))
  have blocked := no_second_source (d:=1) (s:=3) (r:=5) hn pr pn nfive (by norm_num) n5 fiveSimple
    (by decide) (by decide) threeSimple (by simpa only [pow_one] using (show 3∣p+1 by omega))
  have even : Even (n.factorization p) := by
    rcases Nat.even_or_odd (n.factorization p) with yes|no
    · exact yes
    · exfalso
      apply blocked
      change n.factorization p%2=1
      obtain ⟨u,hu⟩ := no
      rw [hu]
      omega
  have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have pos := pr.factorization_pos_of_dvd n0 pn
  exact ⟨p,pr,pm,mod,ntwo,(pr.pow_dvd_iff_le_factorization n0).mpr (by omega),even⟩

theorem threeFromFactors {n k t a b r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (n2 : 2∣n) (n5 : 5∣n) (threeSimple : ¬3^2∣n) (fiveSimple : ¬5^2∣n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (lk : 2≤k) (odd : Odd t) (eq : n.factorization 2=2^k*t)
    (ar : a%3=2) (br : b%3=2) (ab : a.Coprime b)
    (md : ((fun x : ℕ => x*x%(a*b))^[k] (2%(a*b)))=a*b-1)
    (rem : (((fun x : ℕ => x*x%((a*b)*(a*b)))^[k] (2%((a*b)*(a*b))))+1)%((a*b)*(a*b))=(a*b)*r)
    (rcop : r.Coprime (a*b)) : 3≤S.card := by
  let M := a*b
  have ap : 1<a := by omega
  have bp : 1<b := by omega
  have mpos : 1 < M := by dsimp [M]; nlinarith
  have mdv : M∣Nat.fermatNumber k := dvdOfResidue mpos md
  obtain ⟨c,fc⟩ := mdv
  have fr : Nat.fermatNumber k % (M*M)=M*r := by
    change (2^(2^k)+1)%(M*M)=M*r
    rw [←Nat.mod_add_mod (2^(2^k)) (M*M) 1,←sqResidue_correct]
    exact rem
  rw [fc,Nat.mul_mod_mul_left] at fr
  have cr := Nat.mul_left_cancel (by omega : 0 < M) fr
  have mcc : M.Coprime c := by
    change M.gcd c=1
    rw [Nat.gcd_rec,cr,rcop.gcd_eq_one]
  have mr : M%3=1 := by dsimp [M]; rw [Nat.mul_mod,ar,br]
  have f3 : Nat.fermatNumber k % 3=2 := by
    obtain ⟨i,hi⟩ : ∃i,k=i+1 := ⟨k-1,by omega⟩
    have pow : (2:ℕ)^(2^k)%3=1 := by rw [hi,pow_succ',pow_mul,Nat.pow_mod]; norm_num
    unfold Nat.fermatNumber
    omega
  rw [fc,Nat.mul_mod,mr,one_mul,Nat.mod_mod] at f3
  have ad : a∣M := dvd_mul_right a b
  have bd : b∣M := dvd_mul_left b a
  have ask := fun (v : ℕ) (dv : v∣Nat.fermatNumber k) (rs : v%3=2) =>
    residueDivisor hn n2 n5 threeSimple fiveSimple lk odd eq dv rs
  obtain ⟨p,pp,pa,_,p2,ps,_⟩ := ask a (ad.trans (fc ▸ dvd_mul_right M c)) ar
  obtain ⟨q,qp,qb,_,q2,qs,_⟩ := ask b (bd.trans (fc ▸ dvd_mul_right M c)) br
  obtain ⟨w,wp,wc,_,w2,ws,_⟩ := ask c (fc ▸ dvd_mul_left c M) f3
  have distinct {p q a b : ℕ} (pr : p.Prime) (pd : p∣a) (qd : q∣b) (cop : a.Coprime b) : p≠q := by
    rintro rfl
    exact pr.not_dvd_one (by simpa only [cop.gcd_eq_one] using Nat.dvd_gcd pd qd)
  have pq := distinct pp pa qb ab
  have pw := distinct pp (pa.trans ad) wc mcc
  have qw := distinct qp (qb.trans bd) wc mcc
  have sub : ({p,q,w}:Finset ℕ)⊆S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨(hS p).mpr ⟨pp,p2,ps⟩,(hS q).mpr ⟨qp,q2,qs⟩,(hS w).mpr ⟨wp,w2,ws⟩⟩
  simpa [pq,pw,qw] using Finset.card_le_card sub

set_option maxRecDepth 4500 in
set_option maxHeartbeats 450000 in
theorem twoIndicesRequireThree {n k t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (n2 : 2∣n) (n5 : 5∣n) (threeSimple : ¬3^2∣n) (fiveSimple : ¬5^2∣n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (odd : Odd t) (eq : n.factorization 2=2^k*t)
    (idx : k=11 ∨ k=12) : 3≤S.card := by
  rcases idx with rfl|rfl
  · exact threeFromFactors (a:=974849) (b:=3560841906445833920513) (r:=1332705293834229015138251381) hn n2 n5 threeSimple fiveSimple hS
      (by decide) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact threeFromFactors (a:=114689) (b:=26017793) (r:=725581717398) hn n2 n5 threeSimple fiveSimple hS
      (by decide) odd eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


private theorem blockSound {k scale start count j : ℕ} (ok : (List.range count).all (fun i => ((fun x : ℕ => x*x%((1+scale*(start+i))))^[k] (2%((1+scale*(start+i))))) != (1+scale*(start+i))-1)=true)
    (lo : start≤j) (hi : j<start+count) : ((fun x : ℕ => x*x%(1+scale*j))^[k] (2%(1+scale*j))) ≠ (1+scale*j)-1 := by
  have ix : j-start ∈ List.range count := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp ok (j-start) ix
  simpa [show start+(j-start)=j by omega] using h


set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b7_1 : (List.range 384).all (fun i => ((fun x : ℕ => x*x%((1+512*(1+i))))^[7] (2%((1+512*(1+i))))) != (1+512*(1+i))-1)=true := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b7_385 : (List.range 384).all (fun i => ((fun x : ℕ => x*x%((1+512*(385+i))))^[7] (2%((1+512*(385+i))))) != (1+512*(385+i))-1)=true := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b7_769 : (List.range 384).all (fun i => ((fun x : ℕ => x*x%((1+512*(769+i))))^[7] (2%((1+512*(769+i))))) != (1+512*(769+i))-1)=true := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b7_1153 : (List.range 384).all (fun i => ((fun x : ℕ => x*x%((1+512*(1153+i))))^[7] (2%((1+512*(1153+i))))) != (1+512*(1153+i))-1)=true := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b7_1537 : (List.range 384).all (fun i => ((fun x : ℕ => x*x%((1+512*(1537+i))))^[7] (2%((1+512*(1537+i))))) != (1+512*(1537+i))-1)=true := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b7_1921 : (List.range 111).all (fun i => ((fun x : ℕ => x*x%((1+512*(1921+i))))^[7] (2%((1+512*(1921+i))))) != (1+512*(1921+i))-1)=true := by decide

private theorem cover7 (j : ℕ) (pos : 0<j) (hi : j<2032) : ((fun x : ℕ => x*x%(1+512*j))^[7] (2%(1+512*j))) ≠ (1+512*j)-1 := by
  by_cases stop1 : j<385
  · exact blockSound b7_1 (by omega) (by omega)
  by_cases stop385 : j<769
  · exact blockSound b7_385 (by omega) (by omega)
  by_cases stop769 : j<1153
  · exact blockSound b7_769 (by omega) (by omega)
  by_cases stop1153 : j<1537
  · exact blockSound b7_1153 (by omega) (by omega)
  by_cases stop1537 : j<1921
  · exact blockSound b7_1537 (by omega) (by omega)
  exact blockSound b7_1921 (by omega) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b8_1 : (List.range 384).all (fun i => ((fun x : ℕ => x*x%((1+1024*(1+i))))^[8] (2%((1+1024*(1+i))))) != (1+1024*(1+i))-1)=true := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b8_385 : (List.range 384).all (fun i => ((fun x : ℕ => x*x%((1+1024*(385+i))))^[8] (2%((1+1024*(385+i))))) != (1+1024*(385+i))-1)=true := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b8_769 : (List.range 247).all (fun i => ((fun x : ℕ => x*x%((1+1024*(769+i))))^[8] (2%((1+1024*(769+i))))) != (1+1024*(769+i))-1)=true := by decide

private theorem cover8 (j : ℕ) (pos : 0<j) (hi : j<1016) : ((fun x : ℕ => x*x%(1+1024*j))^[8] (2%(1+1024*j))) ≠ (1+1024*j)-1 := by
  by_cases stop1 : j<385
  · exact blockSound b8_1 (by omega) (by omega)
  by_cases stop385 : j<769
  · exact blockSound b8_385 (by omega) (by omega)
  exact blockSound b8_769 (by omega) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b9_1 : (List.range 384).all (fun i => ((fun x : ℕ => x*x%((1+2048*(1+i))))^[9] (2%((1+2048*(1+i))))) != (1+2048*(1+i))-1)=true := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b9_385 : (List.range 123).all (fun i => ((fun x : ℕ => x*x%((1+2048*(385+i))))^[9] (2%((1+2048*(385+i))))) != (1+2048*(385+i))-1)=true := by decide

private theorem cover9 (j : ℕ) (pos : 0<j) (hi : j<508) : ((fun x : ℕ => x*x%(1+2048*j))^[9] (2%(1+2048*j))) ≠ (1+2048*j)-1 := by
  by_cases stop1 : j<385
  · exact blockSound b9_1 (by omega) (by omega)
  exact blockSound b9_385 (by omega) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b10_1 : (List.range 253).all (fun i => ((fun x : ℕ => x*x%((1+4096*(1+i))))^[10] (2%((1+4096*(1+i))))) != (1+4096*(1+i))-1)=true := by decide

private theorem cover10 (j : ℕ) (pos : 0<j) (hi : j<254) : ((fun x : ℕ => x*x%(1+4096*j))^[10] (2%(1+4096*j))) ≠ (1+4096*j)-1 := by
  exact blockSound b10_1 (by omega) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b13_1 : (List.range 31).all (fun i => ((fun x : ℕ => x*x%((1+32768*(1+i))))^[13] (2%((1+32768*(1+i))))) != (1+32768*(1+i))-1)=true := by decide

private theorem cover13 (j : ℕ) (pos : 0<j) (hi : j<32) : ((fun x : ℕ => x*x%(1+32768*j))^[13] (2%(1+32768*j))) ≠ (1+32768*j)-1 := by
  exact blockSound b13_1 (by omega) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b14_1 : (List.range 15).all (fun i => ((fun x : ℕ => x*x%((1+65536*(1+i))))^[14] (2%((1+65536*(1+i))))) != (1+65536*(1+i))-1)=true := by decide

private theorem cover14 (j : ℕ) (pos : 0<j) (hi : j<16) : ((fun x : ℕ => x*x%(1+65536*j))^[14] (2%(1+65536*j))) ≠ (1+65536*j)-1 := by
  exact blockSound b14_1 (by omega) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b15_1 : (List.range 7).all (fun i => ((fun x : ℕ => x*x%((1+131072*(1+i))))^[15] (2%((1+131072*(1+i))))) != (1+131072*(1+i))-1)=true := by decide

private theorem cover15 (j : ℕ) (pos : 0<j) (hi : j<8) : ((fun x : ℕ => x*x%(1+131072*j))^[15] (2%(1+131072*j))) ≠ (1+131072*j)-1 := by
  exact blockSound b15_1 (by omega) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b16_1 : (List.range 3).all (fun i => ((fun x : ℕ => x*x%((1+262144*(1+i))))^[16] (2%((1+262144*(1+i))))) != (1+262144*(1+i))-1)=true := by decide

private theorem cover16 (j : ℕ) (pos : 0<j) (hi : j<4) : ((fun x : ℕ => x*x%(1+262144*j))^[16] (2%(1+262144*j))) ≠ (1+262144*j)-1 := by
  exact blockSound b16_1 (by omega) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b17_1 : (List.range 1).all (fun i => ((fun x : ℕ => x*x%((1+524288*(1+i))))^[17] (2%((1+524288*(1+i))))) != (1+524288*(1+i))-1)=true := by decide

private theorem cover17 (j : ℕ) (pos : 0<j) (hi : j<2) : ((fun x : ℕ => x*x%(1+524288*j))^[17] (2%(1+524288*j))) ≠ (1+524288*j)-1 := by
  exact blockSound b17_1 (by omega) (by omega)

set_option maxHeartbeats 600000 in
theorem smallFermatIndex {p k : ℕ} (pr : p.Prime) (dv : p∣Nat.fermatNumber k)
    (low : 7≤k) (cap : p<1040000) : k=11 ∨ k=12 := by
  have pos := pr.one_lt
  obtain ⟨j,hj⟩ := Nat.fermat_primeFactors_one_lt k p (by omega) pr dv
  have eq : p=1+2^(k+2)*j := by simpa only [Nat.add_comm, Nat.mul_comm] using hj
  have jp : 0<j := by
    by_contra! no
    have j0 : j=0 := by omega
    simp [j0] at eq
    omega
  have ly : 2^(k+2)≤p-1 := by
    exact Nat.le_of_dvd (by omega) ⟨j,by omega⟩
  have high : k≤17 := by
    by_contra! bad
    have big : (2:ℕ)^20≤2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at big
    omega
  have d := Nat.mod_eq_zero_of_dvd dv
  change ((2:ℕ)^2^k+1)%p=0 at d
  rw [Nat.add_mod,Nat.mod_eq_of_lt pos] at d
  have md := Nat.mod_lt ((2:ℕ)^2^k) (by omega : 0<p)
  have e : (2:ℕ)^2^k%p+1=p := by
    by_contra no
    have lt : (2:ℕ)^2^k%p+1<p := by omega
    rw [Nat.mod_eq_of_lt lt] at d
    omega
  have hit : ((fun x : ℕ => x*x%(p))^[k] (2%(p)))=p-1 := by rw [sqResidue_correct]; omega
  clear hj md d e dv pr ly
  interval_cases k
  · norm_num at eq
    rw [eq] at hit
    exact False.elim (cover7 j jp (by omega) hit)
  · norm_num at eq
    rw [eq] at hit
    exact False.elim (cover8 j jp (by omega) hit)
  · norm_num at eq
    rw [eq] at hit
    exact False.elim (cover9 j jp (by omega) hit)
  · norm_num at eq
    rw [eq] at hit
    exact False.elim (cover10 j jp (by omega) hit)
  · omega
  · omega
  · norm_num at eq
    rw [eq] at hit
    exact False.elim (cover13 j jp (by omega) hit)
  · norm_num at eq
    rw [eq] at hit
    exact False.elim (cover14 j jp (by omega) hit)
  · norm_num at eq
    rw [eq] at hit
    exact False.elim (cover15 j jp (by omega) hit)
  · norm_num at eq
    rw [eq] at hit
    exact False.elim (cover16 j jp (by omega) hit)
  · norm_num at eq
    rw [eq] at hit
    exact False.elim (cover17 j jp (by omega) hit)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (component_divisor)

theorem fermatResidue {k : ℕ} (low : 1≤k) : Nat.fermatNumber k%3=2 := by
  obtain ⟨i,hi⟩ : ∃i,k=i+1 := ⟨k-1,by omega⟩
  have pow : (2:ℕ)^(2^k)%3=1 := by rw [hi,pow_succ',pow_mul,Nat.pow_mod]; norm_num
  unfold Nat.fermatNumber
  omega

set_option maxHeartbeats 500000 in
theorem carrierStructure {n k t y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (n2 : 2∣n) (n5 : 5∣n)
    (s3 : ¬3^2∣n) (s5 : ¬5^2∣n)
    (pair : ∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne : y≠z)
    (low : 7≤k) (odd : Odd t) (eq : n.factorization 2=2^k*t) (small : y<1040000) :
    (∀p : ℕ,p.Prime → p∣Nat.fermatNumber k → 1040000≤p) ∧
    ¬y∣Nat.fermatNumber k ∧ z∣Nat.fermatNumber k ∧ z%3=2 ∧ Even (n.factorization z) ∧
    2^(k+2)∣z-1 ∧ z≤Nat.fermatNumber k ∧ Nat.fermatNumber k∣n ∧
    ∀p : ℕ,p.Prime → p∣Nat.fermatNumber k → p≠z →
      p%3=1 ∧ n.factorization p=1 ∧ 2^(k+2)∣p-1 := by
  have ca : ({y,z}:Finset ℕ).card=2 := by simp [ne]
  have allLarge (p : ℕ) (pr : p.Prime) (dv : p∣Nat.fermatNumber k) : 1040000≤p := by
    by_contra! little
    have cases := smallFermatIndex pr dv low little
    have third := twoIndicesRequireThree hn n2 n5 s3 s5 pair odd eq cases
    omega
  obtain ⟨yp,_,_⟩ := (pair y).mp (Finset.mem_insert_self _ _)
  have noY : ¬y∣Nat.fermatNumber k := fun dv=>Nat.not_le_of_gt small (allLarge y yp dv)
  have forced {p : ℕ} (pr : p.Prime) (dv : p∣Nat.fermatNumber k)
      (nTwo : p≠2) (sq : p^2∣n) : p=z := by
    rcases Finset.mem_insert.mp ((pair p).mpr ⟨pr,nTwo,sq⟩) with h|h
    · exact False.elim (noY (h ▸ dv))
    · exact Finset.mem_singleton.mp h
  have congr {p : ℕ} (pr : p.Prime) (dv : p∣Nat.fermatNumber k) : 2^(k+2)∣p-1 := by
    obtain ⟨b,hb⟩ := Nat.fermat_primeFactors_one_lt k p (by omega) pr dv
    exact ⟨b,by rw [hb,Nat.add_sub_cancel,mul_comm]⟩
  obtain ⟨w,wp,wd,wr,w2,ws,we⟩ := residueDivisor hn n2 n5 s3 s5 (by omega : 2≤k)
    odd eq (dvd_refl _) (fermatResidue (by omega : 1≤k))
  obtain rfl := forced wp wd w2 ws
  have fn : Nat.fermatNumber k∣n := by
    apply component_divisor hn Nat.prime_two n2 (Nat.coprime_two_right.mpr (Nat.odd_fermatNumber k))
    have root := odd.nat_add_dvd_pow_add_pow ((2:ℕ)^(2^k)) 1
    rw [one_pow,←pow_mul,←eq] at root
    simpa only [Nat.fermatNumber] using root
  refine ⟨allLarge,noY,wd,wr,we,congr wp wd,Nat.le_of_dvd (by unfold Nat.fermatNumber; positivity) wd,fn,?_⟩
  intro p pr dv other
  have lo := allLarge p pr dv
  have noSquare : ¬p^2∣n := by
    intro sq
    rcases Finset.mem_insert.mp ((pair p).mpr ⟨pr,by omega,sq⟩) with h|h
    · exact noY (h ▸ dv)
    · exact other (Finset.mem_singleton.mp h)
  have noTwo : p%3≠2 := by
    intro r
    obtain ⟨q,qp,qd,qr,q2,qs,_⟩ := residueDivisor hn n2 n5 s3 s5
      (by omega : 2≤k) odd eq dv r
    have same := (Nat.prime_dvd_prime_iff_eq qp pr).mp qd
    exact noSquare (same ▸ qs)
  have noZero : p%3≠0 := by
    intro zero
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero zero)
    omega
  have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have pos := pr.factorization_pos_of_dvd n0 (dv.trans fn)
  have limit := mt (pr.pow_dvd_iff_le_factorization n0).mpr noSquare
  exact ⟨by omega,by omega,congr pr dv⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (component_divisor no_second_source)

theorem rootCongruence {k t p : ℕ} (pr : p.Prime) (oddPrime : p≠2) (low : 2≤k)
    (dv : p ∣ (2:ℕ)^(2^k*t)+1) : 2^(k+2)∣p-1 := by
  have : Fact p.Prime := ⟨pr⟩
  have src : p∣((2:ℕ)^t)^(2^k)+1 := by rwa [←pow_mul,Nat.mul_comm t]
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt pr oddPrime src
  have p8 : p%8=1 := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le' low
    rw [hi,add_assoc,pow_add,←mul_assoc] at hj
    omega
  obtain ⟨v,hv⟩ := (ZMod.exists_sq_eq_two_iff oddPrime).mpr (Or.inl p8)
  have vd : p∣(v^t).val^(2^(k+1))+1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at src ⊢
    simp only [Nat.cast_pow,Nat.cast_ofNat] at src
    rw [ZMod.natCast_val,ZMod.cast_id,pow_succ',pow_mul,sq,←mul_pow,←hv]
    exact src
  obtain ⟨b,hb⟩ := Nat.pow_pow_add_primeFactors_one_lt pr oddPrime vd
  exact ⟨b,by rw [hb,Nat.add_sub_cancel,mul_comm]⟩

set_option maxHeartbeats 550000 in
theorem wholeSource {n y z k t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (n2 : 2∣n) (n5 : 5∣n)
    (s3 : ¬3^2∣n) (s5 : ¬5^2∣n)
    (pair : ∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (small : y<1040000) (low : 18≤k) (odd : Odd t) (eq : n.factorization 2=2^k*t) :
    (2^n.factorization 2+1)∣n ∧
    ∀p : ℕ,p.Prime → p∣2^n.factorization 2+1 → 2^(k+2)∣p-1 ∧ 1040000≤p ∧
       (p≠z → p%3=1 ∧ n.factorization p=1) := by
  have tpos : 0<t := by obtain ⟨u,hu⟩ := odd; omega
  have apos : 0<n.factorization 2 := eq ▸ Nat.mul_pos (Nat.two_pow_pos k) tpos
  have oddRoot : Odd (2^n.factorization 2+1) := (even_two.pow_of_ne_zero apos.ne').add_one
  have root : 2^n.factorization 2+1∣n :=
    component_divisor hn Nat.prime_two n2 (Nat.coprime_two_right.mpr oddRoot) (dvd_refl _)
  refine ⟨root,?_⟩
  intro p pr dv
  have p2 : p≠2 := fun h=>oddRoot.not_two_dvd_nat (h ▸ dv)
  have cg := rootCongruence pr p2 (by omega : 2≤k) (by simpa only [eq] using dv)
  have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) cg
  have minimum : (2:ℕ)^20≤2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at minimum
  have lo : 1040000≤p := by omega
  refine ⟨cg,lo,?_⟩
  intro other
  have noSquare : ¬p^2∣n := by
    intro sq
    rcases Finset.mem_insert.mp ((pair p).mpr ⟨pr,p2,sq⟩) with h|h
    · omega
    · exact other (Finset.mem_singleton.mp h)
  have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have pn := dv.trans root
  have pos := pr.factorization_pos_of_dvd n0 pn
  have upper := mt (pr.pow_dvd_iff_le_factorization n0).mpr noSquare
  have one : n.factorization p=1 := by omega
  refine ⟨?_,one⟩
  have notTwo : p%3≠2 := by
    intro res
    have blocked := no_second_source (d:=1) (s:=3) (r:=5) hn pr pn (by omega)
      (by norm_num) n5 s5 (by decide) (by decide) s3
      (by simpa only [pow_one] using (show 3∣p+1 by omega))
    exact blocked (by rw [one])
  have notZero : p%3≠0 := by
    intro zero
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero zero)
    omega
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

theorem oddValOfUnique {m z : ℕ} (zp : z.Prime) (zr : z%3=2) (mr : m%3=2)
    (only : ∀p : ℕ,p.Prime → p∣m → p%3=2 → p=z) : Odd (padicValNat z m) := by
  have nz : m≠0 := by omega
  rw [←Nat.factorization_def _ zp]
  rcases Nat.even_or_odd (m.factorization z) with ev|od
  · obtain ⟨u,hu⟩ := ev
    have pow : z^m.factorization z%3=1 := by
      rw [hu,←two_mul,pow_mul,Nat.pow_mod]
      have zs : z^2%3=1 := by rw [Nat.pow_mod,zr]
      norm_num [zs]
    let v := m/(z^m.factorization z)
    have mult : z^m.factorization z*v=m := Nat.ordProj_mul_ordCompl_eq_self m z
    have vr : v%3=2 := by
      rw [←mult,Nat.mul_mod,pow,one_mul,Nat.mod_mod] at mr
      exact mr
    obtain ⟨p,pr,pv,rc⟩ := exists_prime_mod3 v vr
    have same := only p pr (pv.trans (show v∣m by rw [←mult]; exact dvd_mul_left ..)) rc
    rw [same] at pv
    exact (Nat.not_dvd_ordCompl zp nz pv).elim
  · exact od

theorem noIndexCarrier {x t z : ℕ} (zp : z.Prime) (z2 : z≠2) (zr : z%3=2)
    (xr : x%3=1) (zd : z∣x+1) (ot : Odd t)
    (only : ∀p : ℕ,p.Prime → p∣x^t+1 → p%3=2 → p=z) :
    ¬z∣t ∧ Odd (padicValNat z (x^t+1)) ∧ padicValNat z (x^t+1)=padicValNat z (x+1) := by
  have : Fact z.Prime := ⟨zp⟩
  have zo : Odd z := Nat.odd_iff.mpr (zp.eq_two_or_odd.resolve_left z2)
  have noX : ¬z∣x := fun dv=>zp.not_dvd_one ((Nat.dvd_add_right dv).mp zd)
  have parity {d : ℕ} (sub : x^d+1∣x^t+1) : Odd (padicValNat z (x^d+1)) := by
    apply oddValOfUnique zp zr _ (fun p pp pd r=>only p pp (pd.trans sub) r)
    rw [Nat.add_mod,Nat.pow_mod,xr,one_pow]
    decide
  have base : x+1∣x^t+1 := by simpa using ot.nat_add_dvd_pow_add_pow x 1
  have v1 := parity (d:=1) (by simpa using base)
  simp only [pow_one] at v1
  have tZ : ¬z∣t := by
    rintro ⟨s,hs⟩
    have os : Odd s := (Nat.odd_mul.mp (hs ▸ ot)).2
    have fiber : x^z+1∣x^t+1 := by
      rw [hs,pow_mul]
      simpa using os.nat_add_dvd_pow_add_pow (x^z) 1
    have vz := parity fiber
    have lte := padicValNat.pow_add_pow zo zd noX zo
    rw [one_pow,padicValNat.self zp.one_lt] at lte
    obtain ⟨u,hu⟩ := v1
    obtain ⟨v,hv⟩ := vz
    omega
  have lte := padicValNat.pow_add_pow zo zd noX ot
  rw [one_pow,padicValNat.eq_zero_of_not_dvd tZ,Nat.add_zero] at lte
  exact ⟨tZ,parity (dvd_refl _),lte⟩

theorem sharedExponentSquare {a p : ℕ} (pr : p.Prime) (od : Odd p) (pa : p∣a) (pd : p∣2^a+1) :
    p^2 ∣ 2^a+1 := by
  have : Fact p.Prime := ⟨pr⟩
  obtain ⟨b,hb⟩ := pa
  let x := (2:ℕ)^b
  have eq : (2:ℕ)^a=x^p := by rw [hb,Nat.mul_comm p, pow_mul]
  have px : p∣x^p+1 := by simpa only [eq] using pd
  have base : p∣x+1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_pow,ZMod.pow_card] at px
    simpa only [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one] using px
  have nx : ¬p∣x := fun dv=>pr.not_dvd_one ((Nat.dvd_add_right dv).mp base)
  have lte := padicValNat.pow_add_pow od base nx od
  rw [one_pow,padicValNat.self pr.one_lt] at lte
  have pos := pr.factorization_pos_of_dvd (Nat.succ_ne_zero x) base
  rw [Nat.factorization_def _ pr] at pos
  change 0<padicValNat p (x+1) at pos
  rw [eq]
  apply (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (x^p))).mpr
  rw [Nat.factorization_def _ pr]
  change 2≤padicValNat p (x^p+1)
  omega

set_option maxHeartbeats 550000 in
theorem coprimeRoot {n y z k t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (n2 : 2∣n) (n5 : 5∣n)
    (s3 : ¬3^2∣n) (s5 : ¬5^2∣n)
    (pair : ∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne : y≠z)
    (small : y<1040000) (low : 18≤k) (odd : Odd t) (eq : n.factorization 2=2^k*t) :
    (n.factorization 2).Coprime (2^n.factorization 2+1) ∧
    Odd (padicValNat z (2^n.factorization 2+1)) ∧
    padicValNat z (2^n.factorization 2+1)=padicValNat z (Nat.fermatNumber k) := by
  have ⟨_,_,zf,zr,_,_,_,_,_⟩ := carrierStructure hn n2 n5 s3 s5 pair ne (by omega : 7≤k) odd eq small
  have ⟨root,all⟩ := wholeSource hn n2 n5 s3 s5 pair small low odd eq
  have ⟨zp,z2,_⟩ := (pair z).mp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let x := (2:ℕ)^(2^k)
  have xr : x%3=1 := by
    obtain ⟨i,hi⟩ : ∃i,k=i+1 := ⟨k-1,by omega⟩
    dsimp [x]
    rw [hi,pow_succ',pow_mul,Nat.pow_mod]
    norm_num
  have rex : (2:ℕ)^n.factorization 2=x^t := by rw [eq,pow_mul]
  have only (p : ℕ) (pr : p.Prime) (dv : p∣x^t+1) (res : p%3=2) : p=z := by
    by_contra ne
    obtain ⟨_,_,different⟩ := all p pr (by rwa [rex])
    have := (different ne).1
    omega
  obtain ⟨nt,parity,same⟩ := noIndexCarrier zp z2 zr xr zf odd only
  refine ⟨?_,by simpa only [rex] using parity,by simpa only [rex,Nat.fermatNumber,x] using same⟩
  apply Nat.coprime_of_dvd
  intro p pr pa pd
  have prof := all p pr pd
  by_cases same : p=z
  · subst p
    rw [eq] at pa
    rcases zp.dvd_mul.mp pa with dy|dt
    · exact z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp (zp.dvd_of_dvd_pow dy))
    · exact nt dt
  · have lo := prof.2.1
    have sq := sharedExponentSquare pr (Nat.odd_iff.mpr (pr.eq_two_or_odd.resolve_left (by omega))) pa pd
    have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
    have v := (pr.pow_dvd_iff_le_factorization n0).mp (sq.trans root)
    have one := (prof.2.2 same).2
    omega

end Arithmetic

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    128 ∣ padicValNat 2 n →
    (∃ k t z : ℕ, 7 ≤ k ∧ Odd t ∧ padicValNat 2 n = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1) →
    (padicValNat 2 n % 256 = 128 → ∀ d ∈ ([7,9,15,19] : List ℕ), ¬ d ∣ padicValNat 2 n / 128) →
    S.card ≠ 2 → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
     Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    128 ∣ a →
    (∃ k t z : ℕ, 7 ≤ k ∧ Odd t ∧ a = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1) →
    (a % 256 = 128 → ∀ d ∈ ([7,9,15,19] : List ℕ), ¬ d ∣ a / 128) →
    S.card = 2 →
    (∀ y z k t : ℕ, S={y,z} → y<z → 7≤k → Odd t → a=2^k*t →
      y<2080000 ∧ (10^9≤z → y<1040000 ∧ z∣Nat.fermatNumber k ∧ z%3=2 ∧ Even (n.factorization z) ∧
        (∀p : ℕ,p.Prime → p∣Nat.fermatNumber k → 1040000≤p ∧ (p≠z → p%3=1 ∧ n.factorization p=1)) ∧
        (18≤k → a.Coprime (2^a+1) ∧ Odd (padicValNat z (2^a+1)) ∧
          padicValNat z (2^a+1)=padicValNat z (Nat.fermatNumber k) ∧
          ∀p : ℕ,p.Prime → p∣2^a+1 → 2^(k+2)∣p-1 ∧ (p≠z → p%3=1 ∧ n.factorization p=1)))) →
    a ≤ A

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hadm rate h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48 hthin hge h8191 h7933 h19423 hgap h128 hF h7res
  by_cases card : S.card=2
  · apply le_trans (hB n hn hns S hS hadm rate h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48 hthin hge h8191 h7933 h19423 hgap h128 hF h7res card ?_) (le_max_right _ _)
    intro y z k t pair yl kl ot eq
    have ps : ∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n := pair ▸ hS
    have core : ∀q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),q∣n := by
      intro q mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h19
      · exact h31
      · exact h223
      · exact h607
      · exact h3967
      · exact h7933
      · exact h19423
    have ep : n.factorization 2=padicValNat 2 n := Nat.factorization_def _ Nat.prime_two
    have nd : 2∣n := Nat.dvd_of_factorization_pos (by rw [ep]; exact (lt_of_lt_of_le (by decide : 0<48) h48).ne')
    have simple {p : ℕ} (pr : p.Prime) (p2 : p≠2) (lo : p<25000) : ¬p^2∣n :=
      fun sq => (Nat.not_le_of_gt lo) (hge p ((hS p).mpr ⟨pr,p2,sq⟩))
    have s3 := simple Nat.prime_three (by decide) (by decide)
    have s5 := simple (by norm_num : Nat.Prime 5) (by decide) (by decide)
    have bounds := Arithmetic.smallPrime hn ps yl.ne core h48 hgap
    refine ⟨by simpa only [min_eq_left yl.le] using bounds.1,?_⟩
    intro big
    have small := bounds.2 big
    obtain ⟨larges,_,zf,zr,ze,_,_,_,others⟩ :=
      Arithmetic.carrierStructure hn nd h5 s3 s5 ps yl.ne kl ot (ep.trans eq) small
    refine ⟨small,zf,zr,ze,?_,?_⟩
    · intro p pr pd
      exact ⟨larges p pr pd,fun ne=>⟨(others p pr pd ne).1,(others p pr pd ne).2.1⟩⟩
    · intro high
      obtain ⟨cop,parity,value⟩ := Arithmetic.coprimeRoot hn nd h5 s3 s5 ps yl.ne small high ot (ep.trans eq)
      obtain ⟨_,all⟩ := Arithmetic.wholeSource hn nd h5 s3 s5 ps small high ot (ep.trans eq)
      rw [ep] at cop parity value all
      exact ⟨cop,parity,value,fun p pr dv=>⟨(all p pr dv).1,(all p pr dv).2.2⟩⟩
  · exact le_trans (hA n hn hns S hS hadm rate h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48 hthin hge h8191 h7933 h19423 hgap h128 hF h7res card) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
