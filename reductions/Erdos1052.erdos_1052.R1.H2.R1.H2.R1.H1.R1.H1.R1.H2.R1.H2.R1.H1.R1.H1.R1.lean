import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! In the 65537 branch with 19423 present, separate exactly two repeated odd
primes from three or more. With two, let y be the prime besides 65537. For
a terminal prime p, the quotients (p+1)/(2y) and their doubles are disjoint
because p is 1 modulo 3. A smooth-number reciprocal bound then sharpens the
range of y. If y is at least 350000, excluding the first eleven dyadic
shifts leaves too little mass to attain the unitary divisor ratio. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

namespace Partner
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (smooth_recip)

theorem sourceCharge (T A : Finset ℕ) {y : ℕ} (yp : y.Prime) (y2 : y≠2)
    (apr : ∀r∈A,r.Prime) (big : ∀r∈A,7933≤r) (card : A.card≤55)
    (res : ∀p∈T,p%3=1) (odd : ∀p∈T,p%2=1) (hit : ∀p∈T,y∣p+1)
    (allowed : ∀p∈T,∀r : ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A)) :
    (∑p∈T,2/((p:ℚ)+1)) ≤ (34/25)*(1/(y:ℚ)) ∧
    (y%3=2 → (∑p∈T,2/((p:ℚ)+1)) ≤ (52/75)*(1/(y:ℚ))) ∧
    ((∀p∈T,∀m∈([1,2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ),p+1≠m*y) →
      (∑p∈T,2/((p:ℚ)+1))≤(1049/38400)*(1/(y:ℚ))) := by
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
  have bound3 (missing : ∀p∈T,∀m∈([1,2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ),p+1≠m*y) : (∑w∈U,1/(w:ℚ))≤1049/38400 := by
    let M : List ℕ := [1,2,4,8,16,32,64,128,256,512,1024,2048]
    let ds : List ℕ := [1,2,4,8,16,32,64,128,256,512,1024]
    let C := ds.toFinset
    have disjC : Disjoint C (U∪V) := by
      apply Finset.disjoint_left.mpr
      intro v hc hv
      have hd : v∈ds := List.mem_toFinset.mp hc
      rcases Finset.mem_union.mp hv with h|h
      · obtain ⟨p,hp,e⟩ := Finset.mem_image.mp h
        have inM := (show ∀d∈ds,2*d∈M by decide) v hd
        apply missing p hp _ inM
        rw [←eq p hp,e]
        ring
      · obtain ⟨w,hw,e⟩ := Finset.mem_image.mp h
        obtain ⟨p,hp,d⟩ := Finset.mem_image.mp hw
        apply missing p hp _ ((show ∀d∈ds,d∈M by decide) v hd)
        rw [←eq p hp,d,←e]
        ring
    have cv (v : ℕ) (h : v∈C) : v≠0 ∧ ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
      have power := (show ∀d∈ds, ∃k∈List.range 11,d=2^k by decide) v (List.mem_toFinset.mp h)
      obtain ⟨k,_,rfl⟩ := power
      refine ⟨pow_ne_zero _ (by decide),?_⟩
      intro t ht d
      exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow d)))
    have allData (v : ℕ) (hv : v∈C∪(U∪V)) : v≠0 ∧ ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
      rcases Finset.mem_union.mp hv with h|h
      · exact cv v h
      · exact uv v h
    have bound := (smooth_recip (insert 2 (insert 223 A)) (fun _ h=>pr h) _ allData).trans (ordinaryEuler A big card)
    have value : (∑v∈C,1/(v:ℚ))=2047/1024 := by
      change (∑v∈({1,2,4,8,16,32,64,128,256,512,1024}:Finset ℕ),1/(v:ℚ))=_
      norm_num [Finset.sum_insert]
    rw [Finset.sum_union disjC,value,total] at bound
    linarith only [bound]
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
  · exact ⟨fun h => mul_le_mul_of_nonneg_right (bound2 h) (by positivity),
      fun h => mul_le_mul_of_nonneg_right (bound3 h) (by positivity)⟩

theorem sourceForestTail (P F A : Finset ℕ) {B y count : ℕ} (yp : y.Prime) (_yz : y≠65537)
    (data : ∀p∈P, p.Prime ∧ p≠2) (fcard : F.card ≤ count)
    (cover : ∀p∈P, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r=65537 ∨ r=y ∨ r∈P∪F)
    (unique : ∀p∈P, ∀q∈P, ∀r∈P∪F, r∣p+1 → r∣q+1 → p=q)
    (y2 : y≠2) (apr : ∀r∈A,r.Prime) (abig : ∀r∈A,7933≤r) (acard : A.card≤55)
    (leafLarge : ∀p∈P,(∀r∈P, ¬r∣p+1) → ¬y∣p+1 → B<p)
    (leafAllowed : ∀p∈P,(∀r∈P, ¬r∣p+1) → ∀r : ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A))
    (res : ∀p∈P,p%3=1) {c : ℚ} (cs : ((34/25≤c ∨ (y%3=2 ∧ 52/75≤c)) ∨ ((∀p∈P,∀m∈([1,2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ),p+1≠m*y) ∧ 1049/38400≤c)))
    {b : ℚ} (budget : 2*(count:ℚ)/(B+1) + 12/((B:ℚ)+1) +
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573) + c*(1/(y:ℚ)) ≤ b) (small : b<1) :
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
  let U := L \ D
  let K := U.filter (child F)
  let H := U \ K
  have sI : I⊆P := Finset.filter_subset _ _
  have sL : L⊆P := Finset.sdiff_subset
  have sD : D⊆L := Finset.filter_subset _ _
  have sU : U⊆L := Finset.sdiff_subset
  have sK : K⊆U := Finset.filter_subset _ _
  have sH : H⊆U := Finset.sdiff_subset
  have noChild {p : ℕ} (hp : p∈L) : ∀r∈P, ¬r∣p+1 := by
    intro r hr dv
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp hp
    exact nI (Finset.mem_filter.mpr ⟨hpP,r,hr,dv⟩)
  have high {p : ℕ} (hp : p∈U) : B<p := by
    obtain ⟨hpL,nD⟩ := Finset.mem_sdiff.mp hp
    exact leafLarge p (sL hpL) (noChild hpL) (fun dv => nD (Finset.mem_filter.mpr ⟨hpL,dv⟩))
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
  have pure (p : ℕ) (hp : p∈H) (r : ℕ) (hr : r.Prime) (r2 : r≠2) (d : r∣p+1) :
      r=65537 ∨ r=1048573 := by
    obtain ⟨hpU,nK⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp (sU hpU)
    rcases cover p hpP r hr r2 d with h|h|h
    · exact Or.inl h
    · subst r
      obtain ⟨hpL,nD⟩ := Finset.mem_sdiff.mp hpU
      exact (nD (Finset.mem_filter.mpr ⟨hpL,d⟩)).elim
    rcases Finset.mem_union.mp h with h|h
    · exact (nI (Finset.mem_filter.mpr ⟨hpP,r,h,d⟩)).elim
    · exact (nK (Finset.mem_filter.mpr ⟨hpU,r,h,d⟩)).elim
  have charge := twoPrimeLeafCharge H (B:=B) (by norm_num : Nat.Prime 65537)
    (by norm_num : Nat.Prime 1048573) (by decide)
    (fun p hp => high (sH hp))
    (fun p hp => (data p (far hp)).1.eq_two_or_odd.resolve_left (data p (far hp)).2) pure
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.reduceSub,
    show (65537:ℚ)-1=65536 by norm_num,show (1048573:ℚ)-1=1048572 by norm_num] at charge
  have hitParts := sourceCharge D A yp y2 apr abig acard
    (fun p hp => res p (sL (sD hp)))
    (fun p hp => (data p (sL (sD hp))).1.eq_two_or_odd.resolve_left (data p (sL (sD hp))).2)
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun p hp => leafAllowed p (sL (sD hp)) (noChild (sD hp)))
  have hitCharge : (∑p∈D,2/((p:ℚ)+1))≤c*(1/(y:ℚ)) := by
    rcases cs with (h|⟨mod,le⟩)|⟨absent,le⟩
    · exact hitParts.1.trans (mul_le_mul_of_nonneg_right h (by positivity))
    · exact (hitParts.2.1 mod).trans (mul_le_mul_of_nonneg_right le (by positivity))
    · exact (hitParts.2.2 (fun p hp => absent p (sL (sD hp)))).trans (mul_le_mul_of_nonneg_right le (by positivity))
  have total : (∑p∈L,2/((p:ℚ)+1)) ≤ b := by
    have split : (∑p∈H,2/((p:ℚ)+1)) + (∑p∈K,2/((p:ℚ)+1)) = ∑p∈U,2/((p:ℚ)+1) := Finset.sum_sdiff sK
    have rest : (∑p∈U,2/((p:ℚ)+1)) + (∑p∈D,2/((p:ℚ)+1)) = ∑p∈L,2/((p:ℚ)+1) := Finset.sum_sdiff sD
    rw [←rest,←split]
    linarith only [charge,kcharge,hitCharge,budget]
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
theorem sourceWindowConstraints {n y B floorNat : ℕ} (opts : List ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 48≤n.factorization 2)
    (hz : 2≤n.factorization 65537) (yp : y.Prime) (hy : 2≤n.factorization y)
    (yl : 40422<y) (yz : y≠65537)
    (simple : ∀r : ℕ, r.Prime → r≠2 → r≠65537 → r≠y → ¬r^2∣n)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (opt : ∀p∈opts, 19423<p ∧ p≤B ∧ p≠65537 ∧ p≠y)
    (length : opts.length≤51)
    (gap : ∀p : ℕ, p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 →
      p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (window : ∀p : ℕ, p.Prime → 40422<p → p≤B → p%3=1 →
      (∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423] ++ 65537 :: opts) →
      (∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) → p∈opts)
    {c : ℚ} (cs : ((34/25≤c ∨ (y%3=2 ∧ 52/75≤c)) ∨ ((∀p∈n.primeFactors,∀m∈([1,2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ),p+1≠m*y) ∧ 1049/38400≤c)))
    {b : ℚ} (budget : 2*((10+opts.length:ℕ):ℚ)/(B+1)+12/((B:ℚ)+1)+
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573)+c*(1/(y:ℚ))≤b) (small : b<1)
    (floorCheck : (floorNat:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-b)) :
    ∃X : Finset ℕ, X⊆opts.toFinset ∧
      (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368 ∧
      (floorNat:ℚ)/10000000000000 ≤ (∏p∈X,(1+1/(p:ℚ))) ∧
      (∀ {p r : ℕ}, p∈X → r∈opts → r.Prime → r∣p+1 → r∈X) ∧
      (∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
        r≠2 → r≠65537 → r≠y → r∣p+1 → r∣q+1 → False) := by
  classical
  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let C := core.toFinset
  let X := opts.toFinset.filter (·∈n.primeFactors)
  let F := C∪X
  let P := n.primeFactors.filter (fun p => p≠2 ∧ p≠65537 ∧ p≠y ∧ p∉F)
  let R (A : Finset ℕ) := ∏p∈A,(1+1/(p:ℚ))
  let f (p : ℕ) := 1+1/(p:ℚ)^n.factorization p
  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have sval {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠y) :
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
  have xdata {p : ℕ} (hp : p∈X) : p∈n.primeFactors ∧ 19423<p ∧ p≤B ∧ p≠65537 ∧ p≠y :=
    ⟨(Finset.mem_filter.mp hp).2,opt p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)⟩
  have pdata {p : ℕ} (hp : p∈P) : p∈n.primeFactors ∧ p≠2 ∧ p≠65537 ∧ p≠y ∧ p∉F := Finset.mem_filter.mp hp
  have ordinary {p : ℕ} (hp : p∈P∪F) : p∈n.primeFactors ∧ p≠2 ∧ p≠65537 ∧ p≠y := by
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
  have cover {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠y) : p∈P∪F := by
    by_cases knownF : p∈F
    · exact Finset.mem_union_right _ knownF
    exact pMem (Finset.mem_filter.mpr ⟨hp,p2,pz,py,knownF⟩)
  have fcard : F.card ≤ 10+opts.length := by
    have ccard : C.card=10 := by decide
    have xc := (Finset.card_le_card (Finset.filter_subset (·∈n.primeFactors) opts.toFinset)).trans opts.toFinset_card_le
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
      r=65537 ∨ r=y ∨ r∈P∪F := by
    by_cases z : r=65537
    · exact Or.inl z
    by_cases e : r=y
    · exact Or.inr (Or.inl e)
    exact Or.inr (Or.inr (cover (succDiv (pdata hp).1 (by simp [expo (pMem hp)]) pr r2 dv) r2 z e))
  have leafOpts {p : ℕ} (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1)
      {r : ℕ} (pr : r.Prime) (r2 : r≠2) (dv : r∣p+1) : r=65537 ∨ r=y ∨ r∈slots++opts := by
    rcases divCover p hp r pr r2 dv with z|e|h
    · exact Or.inl z
    · exact Or.inr (Or.inl e)
    rcases Finset.mem_union.mp h with h|h
    · exact (leaf r h dv).elim
    rcases Finset.mem_union.mp h with h|h
    · exact Or.inr (Or.inr (List.mem_append_left opts (openSlot hp h dv)))
    · exact Or.inr (Or.inr (List.mem_append_right slots (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)))
  let names : List ℕ := [7933,19423,65537,y]++opts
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
  have sufficient (p : ℕ) (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1) (miss : ¬y∣p+1) : B<p := by
    by_contra! bound
    obtain ⟨pm,p2,pz,py,pf⟩ := pdata hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    have lo := lowerP hp
    have residue := resP hp
    have inL := window p pr (by omega) bound residue (by
      intro r rpr r2 d
      rcases leafOpts hp leaf rpr r2 d with rz|ry|rs
      · exact List.mem_append_right slots (List.mem_cons.mpr (Or.inl rz))
      · exact (miss (ry ▸ d)).elim
      rcases List.mem_append.mp rs with h|h
      · exact List.mem_append_left (65537::opts) h
      · exact List.mem_append_right slots (List.mem_cons_of_mem _ h)) (by
      intro q hq q2 qz ds
      by_cases qy : q=y
      · subst q; exact miss ((dvd_pow_self y (by decide : 2≠0)).trans ds)
      exact simple q hq q2 qz qy (component_divisor hn pr dv ((cp hq q2).pow_left 2)
        (by simpa only [expo (pMem hp),pow_one] using ds)))
    exact pf (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inL,pm⟩))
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
  have tail := sourceForestTail P F A yp yz
    (fun p hp => ⟨(Nat.mem_primeFactors.mp (pdata hp).1).1,(ordinary (pMem hp)).2.1⟩) fcard
    divCover
    (by
      intro p hp q hq r hr dp dq
      obtain ⟨rm,r2,rz,ry⟩ := ordinary hr
      have prime := (Nat.mem_primeFactors.mp rm).1
      exact pairOddCollision hn (pdata hp).1 (pdata hq).1 (by simp [expo (pMem hp)])
        (by simp [expo (pMem hq)]) (cp prime r2) (simple r prime r2 rz ry) dp dq) (by omega) ap abig acard sufficient allowed (fun _ h => resP h) (by
      rcases cs with rate|⟨absent,le⟩
      · exact Or.inl rate
      · exact Or.inr ⟨fun p hp => absent p (pdata hp).1,le⟩) budget small
  have memOf {p : ℕ} (pr : p.Prime) (pos : 0<n.factorization p) : p∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos pos.ne',hn0⟩
  have zmem := memOf (by norm_num : Nat.Prime 65537) (by omega)
  have ymem := memOf yp (by omega)
  have tmem := memOf Nat.prime_two (by omega)
  have allFac : n.primeFactors=insert 2 (insert 65537 (insert y (P∪F))) := by
    ext p
    simp only [Finset.mem_insert]
    constructor
    · intro hp
      by_cases t : p=2
      · exact Or.inl t
      by_cases z : p=65537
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
  have noZ : 65537∉insert y (P∪F) := by
    intro h; exact (ordinary ((Finset.mem_insert.mp h).resolve_left yz.symm)).2.2.1 rfl
  have no2 : 2∉insert 65537 (insert y (P∪F)) := by
    intro h
    exact (ordinary ((Finset.mem_insert.mp ((Finset.mem_insert.mp h).resolve_left (by decide))).resolve_left (by omega))).2.1 rfl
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
  have exactG : f 2*f 65537*f y*R X*R P=34360432957/34359738368 := by
    linear_combination (34360432957/68719476736:ℚ)*bal
  have one (p : ℕ) : 1≤f p := le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg p) _))
  have rone (A : Finset ℕ) : 1≤R A := by simpa only [Finset.prod_empty] using weightsBySubset (Finset.empty_subset A)
  have componentBound {p e : ℕ} (pr : p.Prime) (le : e≤n.factorization p) : f p≤1+1/(p:ℚ)^e := by
    have h : (1:ℚ)≤p := by exact_mod_cast pr.one_le
    have pos : (0:ℚ)<p := by exact_mod_cast pr.pos
    exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ h le))
  have co1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one 2) (one 65537)) (one y)
  have cnon := zero_le_one.trans co1
  have amax := componentBound Nat.prime_two ha
  have zmax := componentBound (by norm_num : Nat.Prime 65537) hz
  have ymax := componentBound yp hy
  have cmax := mul_le_mul (mul_le_mul amax zmax (zero_le_one.trans (one 65537)) (by norm_num))
    ymax (zero_le_one.trans (one y)) (by norm_num)
  let M : ℚ := (1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)
  have Mpos : 0<M := lt_of_lt_of_le zero_lt_one (co1.trans cmax)
  have boundHi : R X ≤ 34360432957/34359738368 := by
    rw [←exactG]
    calc
      R X = R X*1 := by ring
      _ ≤ R X*((f 2*f 65537*f y)*R P) := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le co1 (rone P)) (zero_le_one.trans (rone X))
      _ = _ := by ring
  have lhs : M*((floorNat:ℚ)/10000000000000) ≤ M*R X := by
    calc
      _ = (floorNat:ℚ)/10000000000000*M := mul_comm _ _
      _ ≤ _ := floorCheck
      _ = (f 2*f 65537*f y*R X)*(R P*(1-b)) := by rw [←exactG]; ring
      _ ≤ (f 2*f 65537*f y*R X)*1 := mul_le_mul_of_nonneg_left tail (mul_nonneg cnon (zero_le_one.trans (rone X)))
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right cmax (zero_le_one.trans (rone X))
  have oddData {p : ℕ} (h : p∈X) : p∈n.primeFactors ∧ n.factorization p%2=1 :=
    ⟨(xdata h).1,by simp [expo (xMem h)]⟩
  refine ⟨X,Finset.filter_subset _ _,boundHi,(mul_le_mul_iff_right₀ Mpos).mp lhs,?_,?_⟩
  · intro p r hp hr pr d
    have rlo := (opt r hr).1
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,
      succDiv (oddData hp).1 (oddData hp).2 pr (by omega) d⟩
  · intro p q r hp hq ne pr r2 rz ry dp dq
    exact ne (pairOddCollision hn (oddData hp).1 (oddData hq).1 (oddData hp).2 (oddData hq).2
      (cp pr r2) (simple r pr r2 rz ry) dp dq)

set_option maxHeartbeats 1000000 in
theorem partnerByResidue {n y : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (hz : 65537∈S)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423)
    (pair : S.card=2) (hy : y∈S) (yz : y≠65537) : y<17000000 ∧ (y%3=2 → y<8500000) := by
  suffices ex : 8500000≤y →
      (∃c : ℚ,(34/25≤c ∨ (y%3=2 ∧ 52/75≤c)) ∧ c*(1/(y:ℚ))≤816/10000000000) → False by
    constructor
    · by_contra! large
      refine ex (by omega) ⟨34/25,Or.inl le_rfl,?_⟩
      have lower : (17000000:ℚ)≤y := by exact_mod_cast large
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<17000000) lower
      linarith only [h]
    · intro mod
      by_contra! large
      refine ex large ⟨52/75,Or.inr ⟨mod,le_rfl⟩,?_⟩
      have lower : (8500000:ℚ)≤y := by exact_mod_cast large
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<8500000) lower
      linarith only [h]
  intro large ⟨c,cs,hit⟩
  obtain ⟨yp,y2,ysq⟩ := (hS y).mp hy
  have cnt : (S.erase 65537).card=1 := by rw [Finset.card_erase_of_mem hz,pair]
  obtain ⟨u,e⟩ := Finset.card_eq_one.mp cnt
  have hyE := Finset.mem_erase.mpr ⟨yz,hy⟩
  rw [e,Finset.mem_singleton] at hyE
  subst u
  have mass := otherRepeatedMass hn hS hz known ha gap
  rw [e,Finset.sum_singleton] at mass
  have ypos : (0:ℚ)<y := by exact_mod_cast yp.pos
  have lt := (div_lt_div_iff₀ (by norm_num : (0:ℚ)<1000000000) ypos).mp mass
  have ycap : y<1000000000 := by exact_mod_cast (by linarith : (y:ℚ)<1000000000)
  have excluded := noListedPartner hn hS hz known ha gap pair hy yz
  let opts : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  have notOpt : y∉opts := fun h => excluded ((show ∀p∈opts,p<1000000000 → p∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) by decide) y h ycap)
  have opt (r : ℕ) (hr : r∈opts) : 19423<r ∧ r≤64000000000 ∧ r≠65537 ∧ r≠y := by
    obtain ⟨l,b,z⟩ := (show ∀p∈opts,19423<p ∧ p≤64000000000 ∧ p≠65537 by decide) r hr
    exact ⟨l,b,z,fun eq=>notOpt (eq ▸ hr)⟩
  have simple (r : ℕ) (pr : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y) : ¬r^2∣n := by
    intro sq
    have er := Finset.mem_erase.mpr ⟨rz,(hS r).mpr ⟨pr,r2,sq⟩⟩
    rw [e,Finset.mem_singleton] at er
    exact ry er
  have nn := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have za := (hS 65537).mp hz
  have ez := (za.1.pow_dvd_iff_le_factorization nn).mp za.2.2
  have ey := (yp.pow_dvd_iff_le_factorization nn).mp ysq
  have en2 : 48≤n.factorization 2 := by simpa [Nat.factorization_def _ Nat.prime_two] using ha
  have narrow (q : ℕ) (pr : q.Prime) (n2 : q≠2) (d : q∣n) (sq : ¬q^2∣n) (ub : q<49468) :
      q∈([3,5,7,19,31,223,607,3967,7933,19423]: List ℕ) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using (gap q pr d sq ub).resolve_left n2
  have yl : (8500000:ℚ)≤y := by exact_mod_cast large
  have i2 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<(8500000:ℚ)^2) (pow_le_pow_left₀ (by norm_num) yl 2)
  have budget : 2*((10+opts.length:ℕ):ℚ)/64000000001+12/64000000001+
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573)+c*(1/(y:ℚ))≤84/1000000000 := by
    rw [show opts.length=43 by decide]
    norm_num at hit ⊢
    linarith only [hit]
  have floorCheck : (10000201301987:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-84/1000000000) := by
    norm_num at i2 ⊢
    linarith only [i2]
  obtain ⟨X,sub,hi,lo,need,clash⟩ := sourceWindowConstraints opts hn en2 ez yp ey (by omega) yz simple known opt
    (by decide) narrow pairWindow64000000000 (Or.inl cs) (b:=84/1000000000)
    (by simpa only [Nat.cast_ofNat,show (64000000000:ℚ)+1=64000000001 by norm_num] using budget) (by norm_num) floorCheck
  apply canonicalGap X sub hi lo need
  intro p q r hp hq ne pr r2 rz mem dp dq
  have ry : r≠y := by
    intro eq
    subst r
    rcases List.mem_append.mp mem with hs|ho
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs; omega
    · exact notOpt ho
  exact clash hp hq ne pr r2 rz ry dp dq

set_option maxHeartbeats 1000000 in
theorem forcedDyadicPrime {n y : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (hz : 65537∈S)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423)
    (pair : S.card=2) (hy : y∈S) (yz : y≠65537) (large : 350000≤y) :
    ∃p∈n.primeFactors, ∃m∈([1,2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ),p+1=m*y := by
  by_contra! missing
  obtain ⟨yp,y2,ysq⟩ := (hS y).mp hy
  have cnt : (S.erase 65537).card=1 := by rw [Finset.card_erase_of_mem hz,pair]
  obtain ⟨u,e⟩ := Finset.card_eq_one.mp cnt
  have hyE := Finset.mem_erase.mpr ⟨yz,hy⟩
  rw [e,Finset.mem_singleton] at hyE
  subst u
  have mass := otherRepeatedMass hn hS hz known ha gap
  rw [e,Finset.sum_singleton] at mass
  have ypos : (0:ℚ)<y := by exact_mod_cast yp.pos
  have lt := (div_lt_div_iff₀ (by norm_num : (0:ℚ)<1000000000) ypos).mp mass
  have ycap : y<1000000000 := by exact_mod_cast (by linarith : (y:ℚ)<1000000000)
  have excluded := noListedPartner hn hS hz known ha gap pair hy yz
  let opts : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  have notOpt : y∉opts := fun h => excluded ((show ∀p∈opts,p<1000000000 → p∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) by decide) y h ycap)
  have opt (r : ℕ) (hr : r∈opts) : 19423<r ∧ r≤64000000000 ∧ r≠65537 ∧ r≠y := by
    obtain ⟨l,b,z⟩ := (show ∀p∈opts,19423<p ∧ p≤64000000000 ∧ p≠65537 by decide) r hr
    exact ⟨l,b,z,fun eq=>notOpt (eq ▸ hr)⟩
  have simple (r : ℕ) (pr : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y) : ¬r^2∣n := by
    intro sq
    have er := Finset.mem_erase.mpr ⟨rz,(hS r).mpr ⟨pr,r2,sq⟩⟩
    rw [e,Finset.mem_singleton] at er
    exact ry er
  have nn := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have za := (hS 65537).mp hz
  have ez := (za.1.pow_dvd_iff_le_factorization nn).mp za.2.2
  have ey := (yp.pow_dvd_iff_le_factorization nn).mp ysq
  have en2 : 48≤n.factorization 2 := by simpa [Nat.factorization_def _ Nat.prime_two] using ha
  have narrow (q : ℕ) (pr : q.Prime) (n2 : q≠2) (d : q∣n) (sq : ¬q^2∣n) (ub : q<49468) :
      q∈([3,5,7,19,31,223,607,3967,7933,19423]: List ℕ) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using (gap q pr d sq ub).resolve_left n2
  have yl : (350000:ℚ)≤y := by exact_mod_cast large
  have i1 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<350000) yl
  have i2 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<(350000:ℚ)^2) (pow_le_pow_left₀ (by norm_num) yl 2)
  have budget : 2*((10+opts.length:ℕ):ℚ)/64000000001+12/64000000001+
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573)+(1049/38400)*(1/(y:ℚ))≤84/1000000000 := by
    rw [show opts.length=43 by decide]
    norm_num at i1 ⊢
    linarith
  have floorCheck : (10000201301987:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-84/1000000000) := by
    norm_num at i2 ⊢
    linarith only [i2]
  obtain ⟨X,sub,hi,lo,need,clash⟩ := sourceWindowConstraints opts hn en2 ez yp ey (by omega) yz simple known opt
    (by decide) narrow pairWindow64000000000 (Or.inr ⟨missing,le_rfl⟩) (b:=84/1000000000)
    (by simpa only [Nat.cast_ofNat,show (64000000000:ℚ)+1=64000000001 by norm_num] using budget) (by norm_num) floorCheck
  apply canonicalGap X sub hi lo need
  intro p q r hp hq ne pr r2 rz mem dp dq
  have ry : r≠y := by
    intro eq
    subst r
    rcases List.mem_append.mp mem with hs|ho
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs; omega
    · exact notOpt ho
  exact clash hp hq ne pr r2 rz ry dp dq

end Partner

/- If the exponent of y is twice an odd number, every odd divisor of y²+1
divides n. Start at an odd prime q of (y²+1)/2 and follow simple prime
divisors of successive p+1. At each vertex there are natural numbers D and b
with y²+1+b=Dq and b+2≤D. Equality requires D to be a power of two. A return
to y forces equality and D=y+1. The only Mersenne primes in the interval
are 131071 and 524287. Their square components force 13 or 149 respectively.

In the absence of a third repeated odd prime at most (y²+1)/2, all ordinary
primes on the chains therefore lie in the fixed catalogue certified below.
An odd prime factor of y²+1 is one modulo four. Removing the power of 65537
leaves a squarefree product of eligible catalogue and core primes. The table
of possible products misses every square y² in the required range. -/
namespace SquareComponent
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

theorem notMersenneInRange {y : ℕ} (pr : y.Prime) (lo : 40422<y) (hi : y<17000000)
    (no17 : y≠131071) (no19 : y≠524287) : ∀k : ℕ, y+1≠2^k := by
  intro k eq
  have hk : k<25 := by
    by_contra! h
    have le : (2:ℕ)^25≤2^k := Nat.pow_le_pow_right (by decide) h
    rw [←eq] at le
    norm_num at le
    omega
  have tab : ∀i∈List.range 25, let r := 2^i-1
      40422<r → r<17000000 → r∈([131071,524287]:List ℕ) ∨
      ∃d∈([3,7,47]:List ℕ),1<d ∧ d<r ∧ r%d=0 := by decide
  have e : 2^k-1=y := by omega
  have t:=tab k (List.mem_range.mpr hk)
  dsimp only at t
  rw [e] at t
  rcases t lo hi with h|⟨d,_,hd,lt,div⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h.elim no17 no19
  · rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero div) with h|h <;> omega

theorem noReturnToPartner {y D b : ℕ} (hy : 2≤y) (notPow : ∀k : ℕ,y+1≠2^k)
    (form : y*y+1+b=D*y) (gap : b+2≤D) (sharp : b+2=D → ∃k : ℕ,D=2^k) : False := by
  have above : y+1≤D := by
    by_contra! h
    have small : D≤y := by omega
    have le := Nat.mul_le_mul_right y small
    omega
  obtain ⟨u,du⟩ := Nat.exists_eq_add_of_le above
  have eq : 1+b=y+u*y := by rw [du] at form; nlinarith only [form]
  have cap : u*y≤u := by omega
  have double := Nat.mul_le_mul_left u hy
  have zero : u=0 := by omega
  have exactD : D=y+1 := by omega
  have exactB : b+2=D := by rw [zero,zero_mul,add_zero] at eq; omega
  obtain ⟨k,h⟩ := sharp exactB
  exact notPow k (exactD ▸ h)

theorem successorInvariant {y p r D b : ℕ} (hp : 2≤D) (rpos : 0<r) (twice : 2*r≤p+1)
    (dv : r∣p+1) (form : y*y+1+b=D*p) (gap : b+2≤D)
    (sharp : b+2=D → ∃k : ℕ,D=2^k) :
    ∃D' b' : ℕ, y*y+1+b'=D'*r ∧ b'+2≤D' ∧ (b'+2=D' → ∃k : ℕ,D'=2^k) := by
  obtain ⟨a,ea⟩ := dv
  have a2 : 2≤a := by
    exact Nat.le_of_mul_le_mul_left (show r*2≤r*a by simpa [ea,Nat.mul_comm 2 r] using twice) rpos
  refine ⟨D*a,b+D,?_,?_,?_⟩
  · calc
      _ = D*(p+1) := by rw [Nat.mul_add,Nat.mul_one,←form]; omega
      _ = _ := by rw [ea]; ring
  · have le:=Nat.mul_le_mul_left D a2
    omega
  · intro e
    have eqA : a=2 := by
      by_contra h
      have le:=Nat.mul_le_mul_left D (show 3≤a by omega)
      omega
    subst a
    obtain ⟨k,ek⟩ := sharp (by omega)
    exact ⟨k+1,by rw [ek,pow_succ]⟩

theorem boundedSubsetProduct {L : List ℕ} {T : Finset ℕ} {limit : ℕ}
    (allowed : ∀x∈T,x∈L) (pos : ∀x∈T,0<x) (cap : (∏x∈T,x)≤limit) :
    (∏x∈T,x) ∈ L.foldr (fun q rest => rest ++ ((rest.map (q * ·)).filter (· ≤ limit))) [1] := by
  let subsetProducts (limit : ℕ) (L : List ℕ) : List ℕ :=
    L.foldr (fun q rest => rest ++ ((rest.map (q * ·)).filter (· ≤ limit))) [1]
  have subNil (limit : ℕ) : subsetProducts limit [] = [1] := rfl
  have subCons (limit q : ℕ) (qs : List ℕ) : subsetProducts limit (q::qs) =
      subsetProducts limit qs ++ (((subsetProducts limit qs).map (q * ·)).filter (· ≤ limit)) := rfl

  have product_mem {L : List ℕ} {T : Finset ℕ} {limit : ℕ}
      (allowed : ∀ x ∈ T, x ∈ L) (pos : ∀ x ∈ T, 0 < x) (cap : ∏ x ∈ T, x ≤ limit) :
      (∏ x ∈ T, x) ∈ subsetProducts limit L := by
    induction L generalizing T with
    | nil =>
      have ht : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => List.not_mem_nil (allowed x hx))
      simp [ht,subNil]
    | cons q qs ih =>
      rw [subCons, List.mem_append]
      by_cases hq : q ∈ T
      · right
        have allow : ∀ x ∈ T.erase q, x ∈ qs := by
          intro x hx
          exact (List.mem_cons.mp (allowed x (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
        have eq := Finset.mul_prod_erase T (fun x : ℕ => x) hq
        have le : (∏ x ∈ T.erase q, x) ≤ ∏ x ∈ T, x := by
          rw [← eq]
          exact Nat.le_mul_of_pos_left _ (pos q hq)
        refine List.mem_filter.mpr ⟨?_, by simpa using cap⟩
        exact List.mem_map.mpr ⟨_, ih allow (fun x hx => pos x (Finset.mem_erase.mp hx).2) (le.trans cap),eq⟩
      · left
        exact ih (fun x hx => (List.mem_cons.mp (allowed x hx)).resolve_left (fun e => hq (e ▸ hx))) pos cap

  exact product_mem allowed pos cap


set_option maxRecDepth 2048 in
set_option maxHeartbeats 18000000 in
theorem squarePrimeWindow (p : ℕ) (hp : p.Prime) (lo : 40422<p) (cap : p≤144500000000000)
    (residue : p%3=1)
    (available : ∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423] ++ 65537 :: ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927,274881314803,325863244831,325865498407,463740895231,515542442143,532373602687,549766863847,567712300543,834314167327,1031068510657,1099494588481,1099500093463,1099503239167,1099515821983,1099533727693,1099533854623,1262235776071,1262237019103,1303452979327,1855021114927,1915540342783,1978134937087,2199006445567,2199031119673,2199032677837,2270846231293,2524471241377,2606874264703,2606940764671,3337294889281,3710028077383,3710042229853,3956269874173,3956270102527,4124278611967,4124339537407,4258896200641,4258921712767,4259057737663,4398101036863,4398113619967,4398180729727,4541698404343,5213747286343,5213778052177,6674589778561,7662161135647,7662309277663,8517792401281,8518082981791,8796067856383,8796160130047,9083557654021,10097802027007,10097886208567,10097896152823,10427556104353,10427623834591,10427695949023,14839708646911,14839926038527,15324322285567,16497339872017,17035853220037,17035920164917,18166910517247,20195604054013,20195899905151,20195922280447,27570257275207,30649003275661,30649237372927,30649354287367,35184036545023,35184094183423,36333535232317,36333586956817,36333747604471,40391536395577,41709988235263,43073225293831,61298007075607,61298357828293,61299175726933,61299643920583,65989359488071,65989432598527,68144663854327,70367653662847,70367987107381,70368206127103,70368542818303,70368993732391,70369549481983,70369713815047,70369817919487,72667062076093,72667495208941,80783079724063,80784921744217,83420448834847,83420490962047,83422104469471,86145896177617,86146450587661,98894591664391,122596714608013,131978718976141,136286825887231,140735307325567,140738098997191,140738696310271,140739427633663,140740317144703]: List ℕ))
    (sq : ∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) : p∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927,274881314803,325863244831,325865498407,463740895231,515542442143,532373602687,549766863847,567712300543,834314167327,1031068510657,1099494588481,1099500093463,1099503239167,1099515821983,1099533727693,1099533854623,1262235776071,1262237019103,1303452979327,1855021114927,1915540342783,1978134937087,2199006445567,2199031119673,2199032677837,2270846231293,2524471241377,2606874264703,2606940764671,3337294889281,3710028077383,3710042229853,3956269874173,3956270102527,4124278611967,4124339537407,4258896200641,4258921712767,4259057737663,4398101036863,4398113619967,4398180729727,4541698404343,5213747286343,5213778052177,6674589778561,7662161135647,7662309277663,8517792401281,8518082981791,8796067856383,8796160130047,9083557654021,10097802027007,10097886208567,10097896152823,10427556104353,10427623834591,10427695949023,14839708646911,14839926038527,15324322285567,16497339872017,17035853220037,17035920164917,18166910517247,20195604054013,20195899905151,20195922280447,27570257275207,30649003275661,30649237372927,30649354287367,35184036545023,35184094183423,36333535232317,36333586956817,36333747604471,40391536395577,41709988235263,43073225293831,61298007075607,61298357828293,61299175726933,61299643920583,65989359488071,65989432598527,68144663854327,70367653662847,70367987107381,70368206127103,70368542818303,70368993732391,70369549481983,70369713815047,70369817919487,72667062076093,72667495208941,80783079724063,80784921744217,83420448834847,83420490962047,83422104469471,86145896177617,86146450587661,98894591664391,122596714608013,131978718976141,136286825887231,140735307325567,140738098997191,140738696310271,140739427633663,140740317144703]: List ℕ) := by
  let slots : List ℕ := [223,7933,19423]
  let cands : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927,274881314803,325863244831,325865498407,463740895231,515542442143,532373602687,549766863847,567712300543,834314167327,1031068510657,1099494588481,1099500093463,1099503239167,1099515821983,1099533727693,1099533854623,1262235776071,1262237019103,1303452979327,1855021114927,1915540342783,1978134937087,2199006445567,2199031119673,2199032677837,2270846231293,2524471241377,2606874264703,2606940764671,3337294889281,3710028077383,3710042229853,3956269874173,3956270102527,4124278611967,4124339537407,4258896200641,4258921712767,4259057737663,4398101036863,4398113619967,4398180729727,4541698404343,5213747286343,5213778052177,6674589778561,7662161135647,7662309277663,8517792401281,8518082981791,8796067856383,8796160130047,9083557654021,10097802027007,10097886208567,10097896152823,10427556104353,10427623834591,10427695949023,14839708646911,14839926038527,15324322285567,16497339872017,17035853220037,17035920164917,18166910517247,20195604054013,20195899905151,20195922280447,27570257275207,30649003275661,30649237372927,30649354287367,35184036545023,35184094183423,36333535232317,36333586956817,36333747604471,40391536395577,41709988235263,43073225293831,61298007075607,61298357828293,61299175726933,61299643920583,65989359488071,65989432598527,68144663854327,70367653662847,70367987107381,70368206127103,70368542818303,70368993732391,70369549481983,70369713815047,70369817919487,72667062076093,72667495208941,80783079724063,80784921744217,83420448834847,83420490962047,83422104469471,86145896177617,86146450587661,98894591664391,122596714608013,131978718976141,136286825887231,140735307325567,140738098997191,140738696310271,140739427633663,140740317144703]
  let bases := slots ++ cands
  let subsetProducts (limit : ℕ) (L : List ℕ) : List ℕ :=
    L.foldr (fun q rest => rest ++ ((rest.map (q * ·)).filter (· ≤ limit))) [1]
  have subCons (limit q : ℕ) (qs : List ℕ) : subsetProducts limit (q::qs) =
      subsetProducts limit qs ++ (((subsetProducts limit qs).map (q * ·)).filter (· ≤ limit)) := rfl

  have product_mem {L : List ℕ} {T : Finset ℕ} {limit : ℕ}
      (allowed : ∀ x ∈ T, x ∈ L) (pos : ∀ x ∈ T, 0 < x) (cap : ∏ x ∈ T, x ≤ limit) :
      (∏ x ∈ T, x) ∈ subsetProducts limit L := boundedSubsetProduct allowed pos cap

  let oddProducts : List ℕ := [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,70370080608631,4194271,70368052118593,36333531038047,34071669738793,1048573,70368004933123,35183993553691,18166855428349,17592101109859,9083428238461,8517960082459,4397999325283,1015423,68143363097473,34071672917641,17592521302399,17035937493409,8796261158911,8248669936009,4258959241633,1064745141379,524287,61298357304007,61297655808001,35184036020737,17592013553929,9083436376831,8796058943521,4541718450559,4258984102921,2199001759777,549753192451,532373078401,262147,30649587863467,30649237110781,17592252889597,8796124216549,4541778827011,4398088191901,2270889544579,2129520483301,1099515559837,274880266231,266190093181,137440264189,155383,43072948088809,18167001380863,18166793478409,10427496903433,5213747130961,2692059109879,2606889026089,1346029632631,1262235620689,651718410793,162930418459,157779472009,81465286921,40733187301,131071,70367669260297,36333539569633,15324501637831,15324326264833,8795958673921,4397978222857,2270846100223,2199002152993,1135423115647,1064739933193,549747294241,137437511683,133092508033,68718821377,34359869437,20366205193,63463,70368604940281,68143917090841,68142339146809,40391208044569,35184528874393,34071178172641,17592262374649,7419939173743,7419854260249,4258897279513,2129448100321,1099516338919,1064730364729,549758201191,515534255329,266181020473,66545588299,64441789849,33272825881,16636635061,9861071329,8318158873,19423,41710574875681,41710455540769,40392460872109,21536476588801,20855605654561,20855122721089,12361823958049,10768307585953,10427563992361,5384153161729,2270889787303,2270863799329,1303445501473,651722585641,336509554399,325863225409,168254786911,157780468009,81465325633,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849,7933,59360449230211,59359600081891,40391584604419,39114807475171,34072495448323,29680224357283,17035987771651,17035939031299,16497626118439,8796214219171,8518123856131,8517926610019,5048980562179,4398135410563,4258964379931,2199067447459,927507011413,927496397059,532370548483,266185206811,137441708029,133093392739,68720857981,64442797339,33273151843,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243,503451979,65987954339509,154082659,40392306808873,23941825803397,20195768197789,9778547788117,223,61298533201069,53396717778721,31650164473633,30648645484321,26698359117601,26698001068801,15324501768679,15324326395681,13785128638273,13349001329953,8796214226881,7662455490073,7662309343009,7419957087241,6463388727073,3831169285921,3710042227849,3592686393691,3446282159401,1668647444641,1668623574721,1135424601889,1099533854401,957792321313,834323715073,478888853281,478887483169,463755278509,247265318401,239448080161,239442535489,141928988449,123633454753,119721297961,61816720129,26072616103,26072317729,14965162273,7482579241,3863544799,3741311809,1931772511,1811514409,935322433,233831779,226439329,116916001,58458781,61298299369513,59360390779363,30649178914147,34650409,36333483316357,35184822258007,18166758983383,9083500768123,29228833,30648565105309,29679629291359,15324297167071,7662250884451,4541663758039,14152249,59358367565479,14839666190677,14370519136327,7419840171463,3709969618603,2199018906367,1854949428679,4331329,37520817481153,35185044366007,18166767616159,4541714643517,4398131087167,2270859487423,1135444903363,673014894007,567711623359,274879132327,1769059,59359301118853,30649500890467,29679826580797,15324751329763,14370743806597,7419912860989,1854987502807,1796343196957,927494635933,463753509673,274881694597,231872332189,112269791317,34360432957]
  have productTable : subsetProducts 72250000000000 bases = oddProducts := by
    have h0 : subsetProducts 72250000000000 (bases.drop 167) = [1] := rfl
    have h1 : subsetProducts 72250000000000 (bases.drop 163) = [1] := by
      change subsetProducts 72250000000000 (140738098997191 :: 140738696310271 :: 140739427633663 :: 140740317144703 :: (bases.drop 167)) = _
      rw [subCons 72250000000000 140738098997191 _,subCons 72250000000000 140738696310271 _,subCons 72250000000000 140739427633663 _,subCons 72250000000000 140740317144703 _,h0]
      decide
    have h2 : subsetProducts 72250000000000 (bases.drop 159) = [1] := by
      change subsetProducts 72250000000000 (122596714608013 :: 131978718976141 :: 136286825887231 :: 140735307325567 :: (bases.drop 163)) = _
      rw [subCons 72250000000000 122596714608013 _,subCons 72250000000000 131978718976141 _,subCons 72250000000000 136286825887231 _,subCons 72250000000000 140735307325567 _,h1]
      decide
    have h3 : subsetProducts 72250000000000 (bases.drop 155) = [1] := by
      change subsetProducts 72250000000000 (83422104469471 :: 86145896177617 :: 86146450587661 :: 98894591664391 :: (bases.drop 159)) = _
      rw [subCons 72250000000000 83422104469471 _,subCons 72250000000000 86145896177617 _,subCons 72250000000000 86146450587661 _,subCons 72250000000000 98894591664391 _,h2]
      decide
    have h4 : subsetProducts 72250000000000 (bases.drop 151) = [1] := by
      change subsetProducts 72250000000000 (80783079724063 :: 80784921744217 :: 83420448834847 :: 83420490962047 :: (bases.drop 155)) = _
      rw [subCons 72250000000000 80783079724063 _,subCons 72250000000000 80784921744217 _,subCons 72250000000000 83420448834847 _,subCons 72250000000000 83420490962047 _,h3]
      decide
    have h5 : subsetProducts 72250000000000 (bases.drop 147) = [1,70369817919487,70369713815047] := by
      change subsetProducts 72250000000000 (70369713815047 :: 70369817919487 :: 72667062076093 :: 72667495208941 :: (bases.drop 151)) = _
      rw [subCons 72250000000000 70369713815047 _,subCons 72250000000000 70369817919487 _,subCons 72250000000000 72667062076093 _,subCons 72250000000000 72667495208941 _,h4]
      decide
    have h6 : subsetProducts 72250000000000 (bases.drop 143) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103] := by
      change subsetProducts 72250000000000 (70368206127103 :: 70368542818303 :: 70368993732391 :: 70369549481983 :: (bases.drop 147)) = _
      rw [subCons 72250000000000 70368206127103 _,subCons 72250000000000 70368542818303 _,subCons 72250000000000 70368993732391 _,subCons 72250000000000 70369549481983 _,h5]
      decide
    have h7 : subsetProducts 72250000000000 (bases.drop 139) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527] := by
      change subsetProducts 72250000000000 (65989432598527 :: 68144663854327 :: 70367653662847 :: 70367987107381 :: (bases.drop 143)) = _
      rw [subCons 72250000000000 65989432598527 _,subCons 72250000000000 68144663854327 _,subCons 72250000000000 70367653662847 _,subCons 72250000000000 70367987107381 _,h6]
      decide
    have h8 : subsetProducts 72250000000000 (bases.drop 135) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293] := by
      change subsetProducts 72250000000000 (61298357828293 :: 61299175726933 :: 61299643920583 :: 65989359488071 :: (bases.drop 139)) = _
      rw [subCons 72250000000000 61298357828293 _,subCons 72250000000000 61299175726933 _,subCons 72250000000000 61299643920583 _,subCons 72250000000000 65989359488071 _,h7]
      decide
    have h9 : subsetProducts 72250000000000 (bases.drop 131) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577] := by
      change subsetProducts 72250000000000 (40391536395577 :: 41709988235263 :: 43073225293831 :: 61298007075607 :: (bases.drop 135)) = _
      rw [subCons 72250000000000 40391536395577 _,subCons 72250000000000 41709988235263 _,subCons 72250000000000 43073225293831 _,subCons 72250000000000 61298007075607 _,h8]
      decide
    have h10 : subsetProducts 72250000000000 (bases.drop 127) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423] := by
      change subsetProducts 72250000000000 (35184094183423 :: 36333535232317 :: 36333586956817 :: 36333747604471 :: (bases.drop 131)) = _
      rw [subCons 72250000000000 35184094183423 _,subCons 72250000000000 36333535232317 _,subCons 72250000000000 36333586956817 _,subCons 72250000000000 36333747604471 _,h9]
      decide
    have h11 : subsetProducts 72250000000000 (bases.drop 123) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661] := by
      change subsetProducts 72250000000000 (30649003275661 :: 30649237372927 :: 30649354287367 :: 35184036545023 :: (bases.drop 127)) = _
      rw [subCons 72250000000000 30649003275661 _,subCons 72250000000000 30649237372927 _,subCons 72250000000000 30649354287367 _,subCons 72250000000000 35184036545023 _,h10]
      decide
    have h12 : subsetProducts 72250000000000 (bases.drop 119) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013] := by
      change subsetProducts 72250000000000 (20195604054013 :: 20195899905151 :: 20195922280447 :: 27570257275207 :: (bases.drop 123)) = _
      rw [subCons 72250000000000 20195604054013 _,subCons 72250000000000 20195899905151 _,subCons 72250000000000 20195922280447 _,subCons 72250000000000 27570257275207 _,h11]
      decide
    have h13 : subsetProducts 72250000000000 (bases.drop 115) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017] := by
      change subsetProducts 72250000000000 (16497339872017 :: 17035853220037 :: 17035920164917 :: 18166910517247 :: (bases.drop 119)) = _
      rw [subCons 72250000000000 16497339872017 _,subCons 72250000000000 17035853220037 _,subCons 72250000000000 17035920164917 _,subCons 72250000000000 18166910517247 _,h12]
      decide
    have h14 : subsetProducts 72250000000000 (bases.drop 111) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023] := by
      change subsetProducts 72250000000000 (10427695949023 :: 14839708646911 :: 14839926038527 :: 15324322285567 :: (bases.drop 115)) = _
      rw [subCons 72250000000000 10427695949023 _,subCons 72250000000000 14839708646911 _,subCons 72250000000000 14839926038527 _,subCons 72250000000000 15324322285567 _,h13]
      decide
    have h15 : subsetProducts 72250000000000 (bases.drop 107) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567] := by
      change subsetProducts 72250000000000 (10097886208567 :: 10097896152823 :: 10427556104353 :: 10427623834591 :: (bases.drop 111)) = _
      rw [subCons 72250000000000 10097886208567 _,subCons 72250000000000 10097896152823 _,subCons 72250000000000 10427556104353 _,subCons 72250000000000 10427623834591 _,h14]
      decide
    have h16 : subsetProducts 72250000000000 (bases.drop 103) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383] := by
      change subsetProducts 72250000000000 (8796067856383 :: 8796160130047 :: 9083557654021 :: 10097802027007 :: (bases.drop 107)) = _
      rw [subCons 72250000000000 8796067856383 _,subCons 72250000000000 8796160130047 _,subCons 72250000000000 9083557654021 _,subCons 72250000000000 10097802027007 _,h15]
      decide
    have h17 : subsetProducts 72250000000000 (bases.drop 99) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647] := by
      change subsetProducts 72250000000000 (7662161135647 :: 7662309277663 :: 8517792401281 :: 8518082981791 :: (bases.drop 103)) = _
      rw [subCons 72250000000000 7662161135647 _,subCons 72250000000000 7662309277663 _,subCons 72250000000000 8517792401281 _,subCons 72250000000000 8518082981791 _,h16]
      decide
    have h18 : subsetProducts 72250000000000 (bases.drop 95) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343] := by
      change subsetProducts 72250000000000 (4541698404343 :: 5213747286343 :: 5213778052177 :: 6674589778561 :: (bases.drop 99)) = _
      rw [subCons 72250000000000 4541698404343 _,subCons 72250000000000 5213747286343 _,subCons 72250000000000 5213778052177 _,subCons 72250000000000 6674589778561 _,h17]
      decide
    have h19 : subsetProducts 72250000000000 (bases.drop 91) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663] := by
      change subsetProducts 72250000000000 (4259057737663 :: 4398101036863 :: 4398113619967 :: 4398180729727 :: (bases.drop 95)) = _
      rw [subCons 72250000000000 4259057737663 _,subCons 72250000000000 4398101036863 _,subCons 72250000000000 4398113619967 _,subCons 72250000000000 4398180729727 _,h18]
      decide
    have h20 : subsetProducts 72250000000000 (bases.drop 87) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967] := by
      change subsetProducts 72250000000000 (4124278611967 :: 4124339537407 :: 4258896200641 :: 4258921712767 :: (bases.drop 91)) = _
      rw [subCons 72250000000000 4124278611967 _,subCons 72250000000000 4124339537407 _,subCons 72250000000000 4258896200641 _,subCons 72250000000000 4258921712767 _,h19]
      decide
    have h21 : subsetProducts 72250000000000 (bases.drop 83) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383] := by
      change subsetProducts 72250000000000 (3710028077383 :: 3710042229853 :: 3956269874173 :: 3956270102527 :: (bases.drop 87)) = _
      rw [subCons 72250000000000 3710028077383 _,subCons 72250000000000 3710042229853 _,subCons 72250000000000 3956269874173 _,subCons 72250000000000 3956270102527 _,h20]
      decide
    have h22 : subsetProducts 72250000000000 (bases.drop 79) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377] := by
      change subsetProducts 72250000000000 (2524471241377 :: 2606874264703 :: 2606940764671 :: 3337294889281 :: (bases.drop 83)) = _
      rw [subCons 72250000000000 2524471241377 _,subCons 72250000000000 2606874264703 _,subCons 72250000000000 2606940764671 _,subCons 72250000000000 3337294889281 _,h21]
      decide
    have h23 : subsetProducts 72250000000000 (bases.drop 75) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567] := by
      change subsetProducts 72250000000000 (2199006445567 :: 2199031119673 :: 2199032677837 :: 2270846231293 :: (bases.drop 79)) = _
      rw [subCons 72250000000000 2199006445567 _,subCons 72250000000000 2199031119673 _,subCons 72250000000000 2199032677837 _,subCons 72250000000000 2270846231293 _,h22]
      decide
    have h24 : subsetProducts 72250000000000 (bases.drop 71) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327] := by
      change subsetProducts 72250000000000 (1303452979327 :: 1855021114927 :: 1915540342783 :: 1978134937087 :: (bases.drop 75)) = _
      rw [subCons 72250000000000 1303452979327 _,subCons 72250000000000 1855021114927 _,subCons 72250000000000 1915540342783 _,subCons 72250000000000 1978134937087 _,h23]
      decide
    have h25 : subsetProducts 72250000000000 (bases.drop 67) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693] := by
      change subsetProducts 72250000000000 (1099533727693 :: 1099533854623 :: 1262235776071 :: 1262237019103 :: (bases.drop 71)) = _
      rw [subCons 72250000000000 1099533727693 _,subCons 72250000000000 1099533854623 _,subCons 72250000000000 1262235776071 _,subCons 72250000000000 1262237019103 _,h24]
      decide
    have h26 : subsetProducts 72250000000000 (bases.drop 63) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481] := by
      change subsetProducts 72250000000000 (1099494588481 :: 1099500093463 :: 1099503239167 :: 1099515821983 :: (bases.drop 67)) = _
      rw [subCons 72250000000000 1099494588481 _,subCons 72250000000000 1099500093463 _,subCons 72250000000000 1099503239167 _,subCons 72250000000000 1099515821983 _,h25]
      decide
    have h27 : subsetProducts 72250000000000 (bases.drop 59) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847] := by
      change subsetProducts 72250000000000 (549766863847 :: 567712300543 :: 834314167327 :: 1031068510657 :: (bases.drop 63)) = _
      rw [subCons 72250000000000 549766863847 _,subCons 72250000000000 567712300543 _,subCons 72250000000000 834314167327 _,subCons 72250000000000 1031068510657 _,h26]
      decide
    have h28 : subsetProducts 72250000000000 (bases.drop 55) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407] := by
      change subsetProducts 72250000000000 (325865498407 :: 463740895231 :: 515542442143 :: 532373602687 :: (bases.drop 59)) = _
      rw [subCons 72250000000000 325865498407 _,subCons 72250000000000 463740895231 _,subCons 72250000000000 515542442143 _,subCons 72250000000000 532373602687 _,h27]
      decide
    have h29 : subsetProducts 72250000000000 (bases.drop 51) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671] := by
      change subsetProducts 72250000000000 (141928988671 :: 239447164927 :: 274881314803 :: 325863244831 :: (bases.drop 55)) = _
      rw [subCons 72250000000000 141928988671 _,subCons 72250000000000 239447164927 _,subCons 72250000000000 274881314803 _,subCons 72250000000000 325863244831 _,h28]
      decide
    have h30 : subsetProducts 72250000000000 (bases.drop 47) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873] := by
      change subsetProducts 72250000000000 (68719738873 :: 119721977887 :: 119723583487 :: 137437872127 :: (bases.drop 51)) = _
      rw [subCons 72250000000000 68719738873 _,subCons 72250000000000 119721977887 _,subCons 72250000000000 119723583487 _,subCons 72250000000000 137437872127 _,h29]
      decide
    have h31 : subsetProducts 72250000000000 (bases.drop 43) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847] := by
      change subsetProducts 72250000000000 (39444906847 :: 59860992511 :: 61816720351 :: 68718952447 :: (bases.drop 47)) = _
      rw [subCons 72250000000000 39444906847 _,subCons 72250000000000 59860992511 _,subCons 72250000000000 61816720351 _,subCons 72250000000000 68718952447 _,h30]
      decide
    have h32 : subsetProducts 72250000000000 (bases.drop 39) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951] := by
      change subsetProducts 72250000000000 (28983805951 :: 33273350167 :: 34360131583 :: 34360786951 :: (bases.drop 43)) = _
      rw [subCons 72250000000000 28983805951 _,subCons 72250000000000 33273350167 _,subCons 72250000000000 34360131583 _,subCons 72250000000000 34360786951 _,h31]
      decide
    have h33 : subsetProducts 72250000000000 (bases.drop 35) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087] := by
      change subsetProducts 72250000000000 (15454180087 :: 16110701317 :: 16636960663 :: 17180131327 :: (bases.drop 39)) = _
      rw [subCons 72250000000000 15454180087 _,subCons 72250000000000 16110701317 _,subCons 72250000000000 16636960663 _,subCons 72250000000000 17180131327 _,h32]
      decide
    have h34 : subsetProducts 72250000000000 (bases.drop 31) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087] := by
      change subsetProducts 72250000000000 (4930645087 :: 5091590143 :: 7482616927 :: 7482723967 :: (bases.drop 35)) = _
      rw [subCons 72250000000000 4930645087 _,subCons 72250000000000 5091590143 _,subCons 72250000000000 7482616927 _,subCons 72250000000000 7482723967 _,h33]
      decide
    have h35 : subsetProducts 72250000000000 (bases.drop 27) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503] := by
      change subsetProducts 72250000000000 (2147477503 :: 2147483647 :: 3741361951 :: 4295032831 :: (bases.drop 31)) = _
      rw [subCons 72250000000000 2147477503 _,subCons 72250000000000 2147483647 _,subCons 72250000000000 3741361951 _,subCons 72250000000000 4295032831 _,h34]
      decide
    have h36 : subsetProducts 72250000000000 (bases.drop 23) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343] := by
      change subsetProducts 72250000000000 (1073733343 :: 1073758207 :: 1108813087 :: 2079620083 :: (bases.drop 27)) = _
      rw [subCons 72250000000000 1073733343 _,subCons 72250000000000 1073758207 _,subCons 72250000000000 1108813087 _,subCons 72250000000000 2079620083 _,h35]
      decide
    have h37 : subsetProducts 72250000000000 (bases.drop 19) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023] := by
      change subsetProducts 72250000000000 (277205023 :: 536866807 :: 554410111 :: 636452863 :: (bases.drop 23)) = _
      rw [subCons 72250000000000 277205023 _,subCons 72250000000000 536866807 _,subCons 72250000000000 554410111 _,subCons 72250000000000 636452863 _,h36]
      decide
    have h38 : subsetProducts 72250000000000 (bases.drop 15) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167] := by
      change subsetProducts 72250000000000 (33554167 :: 67108351 :: 116916223 :: 116917561 :: (bases.drop 19)) = _
      rw [subCons 72250000000000 33554167 _,subCons 72250000000000 67108351 _,subCons 72250000000000 116916223 _,subCons 72250000000000 116917561 _,h37]
      decide
    have h39 : subsetProducts 72250000000000 (bases.drop 11) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,70370080608631] := by
      change subsetProducts 72250000000000 (8123383 :: 8662657 :: 16777183 :: 17325313 :: (bases.drop 15)) = _
      rw [subCons 72250000000000 8123383 _,subCons 72250000000000 8662657 _,subCons 72250000000000 16777183 _,subCons 72250000000000 17325313 _,h38]
      decide
    have h40 : subsetProducts 72250000000000 (bases.drop 7) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,70370080608631,4194271,70368052118593,36333531038047,34071669738793,1048573,70368004933123,35183993553691,18166855428349,17592101109859,9083428238461,8517960082459,4397999325283,1015423,68143363097473,34071672917641,17592521302399,17035937493409,8796261158911,8248669936009,4258959241633,1064745141379,524287,61298357304007,61297655808001,35184036020737,17592013553929,9083436376831,8796058943521,4541718450559,4258984102921,2199001759777,549753192451,532373078401] := by
      change subsetProducts 72250000000000 (524287 :: 1015423 :: 1048573 :: 4194271 :: (bases.drop 11)) = _
      rw [subCons 72250000000000 524287 _,subCons 72250000000000 1015423 _,subCons 72250000000000 1048573 _,subCons 72250000000000 4194271 _,h39]
      decide
    have h41 : subsetProducts 72250000000000 (bases.drop 3) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,70370080608631,4194271,70368052118593,36333531038047,34071669738793,1048573,70368004933123,35183993553691,18166855428349,17592101109859,9083428238461,8517960082459,4397999325283,1015423,68143363097473,34071672917641,17592521302399,17035937493409,8796261158911,8248669936009,4258959241633,1064745141379,524287,61298357304007,61297655808001,35184036020737,17592013553929,9083436376831,8796058943521,4541718450559,4258984102921,2199001759777,549753192451,532373078401,262147,30649587863467,30649237110781,17592252889597,8796124216549,4541778827011,4398088191901,2270889544579,2129520483301,1099515559837,274880266231,266190093181,137440264189,155383,43072948088809,18167001380863,18166793478409,10427496903433,5213747130961,2692059109879,2606889026089,1346029632631,1262235620689,651718410793,162930418459,157779472009,81465286921,40733187301,131071,70367669260297,36333539569633,15324501637831,15324326264833,8795958673921,4397978222857,2270846100223,2199002152993,1135423115647,1064739933193,549747294241,137437511683,133092508033,68718821377,34359869437,20366205193,63463,70368604940281,68143917090841,68142339146809,40391208044569,35184528874393,34071178172641,17592262374649,7419939173743,7419854260249,4258897279513,2129448100321,1099516338919,1064730364729,549758201191,515534255329,266181020473,66545588299,64441789849,33272825881,16636635061,9861071329,8318158873] := by
      change subsetProducts 72250000000000 (63463 :: 131071 :: 155383 :: 262147 :: (bases.drop 7)) = _
      rw [subCons 72250000000000 63463 _,subCons 72250000000000 131071 _,subCons 72250000000000 155383 _,subCons 72250000000000 262147 _,h40]
      decide
    have h42 : subsetProducts 72250000000000 (bases.drop 0) = [1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071,61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023,30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567,14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791,8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767,4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293,2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983,1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831,274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951,34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831,3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561,116916223,67108351,33554167,17325313,16777183,8662657,8123383,70370080608631,4194271,70368052118593,36333531038047,34071669738793,1048573,70368004933123,35183993553691,18166855428349,17592101109859,9083428238461,8517960082459,4397999325283,1015423,68143363097473,34071672917641,17592521302399,17035937493409,8796261158911,8248669936009,4258959241633,1064745141379,524287,61298357304007,61297655808001,35184036020737,17592013553929,9083436376831,8796058943521,4541718450559,4258984102921,2199001759777,549753192451,532373078401,262147,30649587863467,30649237110781,17592252889597,8796124216549,4541778827011,4398088191901,2270889544579,2129520483301,1099515559837,274880266231,266190093181,137440264189,155383,43072948088809,18167001380863,18166793478409,10427496903433,5213747130961,2692059109879,2606889026089,1346029632631,1262235620689,651718410793,162930418459,157779472009,81465286921,40733187301,131071,70367669260297,36333539569633,15324501637831,15324326264833,8795958673921,4397978222857,2270846100223,2199002152993,1135423115647,1064739933193,549747294241,137437511683,133092508033,68718821377,34359869437,20366205193,63463,70368604940281,68143917090841,68142339146809,40391208044569,35184528874393,34071178172641,17592262374649,7419939173743,7419854260249,4258897279513,2129448100321,1099516338919,1064730364729,549758201191,515534255329,266181020473,66545588299,64441789849,33272825881,16636635061,9861071329,8318158873,19423,41710574875681,41710455540769,40392460872109,21536476588801,20855605654561,20855122721089,12361823958049,10768307585953,10427563992361,5384153161729,2270889787303,2270863799329,1303445501473,651722585641,336509554399,325863225409,168254786911,157780468009,81465325633,20366433379,19722560929,10183226401,5091681181,3018004009,2545792033,1232641849,7933,59360449230211,59359600081891,40391584604419,39114807475171,34072495448323,29680224357283,17035987771651,17035939031299,16497626118439,8796214219171,8518123856131,8517926610019,5048980562179,4398135410563,4258964379931,2199067447459,927507011413,927496397059,532370548483,266185206811,137441708029,133093392739,68720857981,64442797339,33273151843,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243,503451979,65987954339509,154082659,40392306808873,23941825803397,20195768197789,9778547788117,223,61298533201069,53396717778721,31650164473633,30648645484321,26698359117601,26698001068801,15324501768679,15324326395681,13785128638273,13349001329953,8796214226881,7662455490073,7662309343009,7419957087241,6463388727073,3831169285921,3710042227849,3592686393691,3446282159401,1668647444641,1668623574721,1135424601889,1099533854401,957792321313,834323715073,478888853281,478887483169,463755278509,247265318401,239448080161,239442535489,141928988449,123633454753,119721297961,61816720129,26072616103,26072317729,14965162273,7482579241,3863544799,3741311809,1931772511,1811514409,935322433,233831779,226439329,116916001,58458781,61298299369513,59360390779363,30649178914147,34650409,36333483316357,35184822258007,18166758983383,9083500768123,29228833,30648565105309,29679629291359,15324297167071,7662250884451,4541663758039,14152249,59358367565479,14839666190677,14370519136327,7419840171463,3709969618603,2199018906367,1854949428679,4331329,37520817481153,35185044366007,18166767616159,4541714643517,4398131087167,2270859487423,1135444903363,673014894007,567711623359,274879132327,1769059,59359301118853,30649500890467,29679826580797,15324751329763,14370743806597,7419912860989,1854987502807,1796343196957,927494635933,463753509673,274881694597,231872332189,112269791317,34360432957] := by
      change subsetProducts 72250000000000 (223 :: 7933 :: 19423 :: (bases.drop 3)) = _
      rw [subCons 72250000000000 223 _,subCons 72250000000000 7933 _,subCons 72250000000000 19423 _,h41]
      decide
    exact h42
  let coveredRow (u : ℕ) : Prop := ∀ k ∈ List.range 48, ∀ j ∈ List.range 3,
      let p := 2^k*65537^j*u-1
      0 < k → 40422 < p → p ≤ 144500000000000 → p%3=1 →
      p ∈ cands ∨ ∃ d : ℕ, 1<d ∧ d<p ∧ d∣p
  let checkEntry (ds : List ℕ) (u k j : ℕ) : Bool :=
    let p := 2^k*65537^j*u-1
    if k=0 ∨ p≤40422 ∨ 144500000000000<p ∨ p%3≠1 then true
    else if p∈cands then true
    else ds.any fun d => decide (1<d ∧ d<p ∧ p%d=0)
  let checkRow (ds : List ℕ) (u : ℕ) : Bool :=
    (List.range 48).all fun k => (List.range 3).all fun j => checkEntry ds u k j
  have rowSound {u : ℕ} (ds : List ℕ) (ok : checkRow ds u = true) : coveredRow u := by
    intro k hk j hj
    dsimp only
    intro kp l h r
    have val : checkEntry ds u k j = true := List.all_eq_true.mp (List.all_eq_true.mp ok k hk) j hj
    unfold checkEntry at val
    dsimp only at val
    rw [if_neg (by omega)] at val
    by_cases mem : 2^k*65537^j*u-1 ∈ cands
    · exact Or.inl mem
    · rw [if_neg mem] at val
      obtain ⟨d,hd,w⟩ := List.any_eq_true.mp val
      have w' := of_decide_eq_true w
      exact Or.inr ⟨d,w'.1,w'.2.1,Nat.dvd_of_mod_eq_zero w'.2.2⟩
  have rows0 : ∀u∈([1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [7,13,19,31,37,41,47,53,223,233,241,401,431,433,2351,2957,3079,4159,4721,13367,31489] (by decide)
    · exact rowSound [41] (by decide)
    · exact rowSound [53] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [19] (by decide)
    · exact rowSound [9717443] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [] (by decide)
  have rows1 : ∀u∈([61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [17] (by decide)
    · exact rowSound [] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [33391] (by decide)
    · exact rowSound [] (by decide)
    · exact rowSound [13] (by decide)
    · exact rowSound [113] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [5] (by decide)
  have rows2 : ∀u∈([30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [7] (by decide)
    · exact rowSound [17] (by decide)
    · exact rowSound [5666209] (by decide)
    · exact rowSound [86531] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [4903] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [197] (by decide)
    · exact rowSound [5,31] (by decide)
    · exact rowSound [5,5431] (by decide)
    · exact rowSound [5,7] (by decide)
    · exact rowSound [5,883] (by decide)
  have rows3 : ∀u∈([14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5,43] (by decide)
    · exact rowSound [7,1570897] (by decide)
    · exact rowSound [5,23] (by decide)
    · exact rowSound [11,83] (by decide)
    · exact rowSound [5,103] (by decide)
    · exact rowSound [5,19] (by decide)
    · exact rowSound [5,431] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [7,103] (by decide)
    · exact rowSound [5,137] (by decide)
    · exact rowSound [5,19] (by decide)
    · exact rowSound [157] (by decide)
  have rows4 : ∀u∈([8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [13,43] (by decide)
    · exact rowSound [5,11] (by decide)
    · exact rowSound [5,7] (by decide)
    · exact rowSound [19,31] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [5,7] (by decide)
    · exact rowSound [5,4409] (by decide)
    · exact rowSound [5,29,180797] (by decide)
    · exact rowSound [5,7,2167447] (by decide)
    · exact rowSound [5,53] (by decide)
    · exact rowSound [5,7] (by decide)
    · exact rowSound [5,13,19] (by decide)
  have rows5 : ∀u∈([4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [79,18583] (by decide)
    · exact rowSound [5,13,105437] (by decide)
    · exact rowSound [5,13,61] (by decide)
    · exact rowSound [5,11,52567] (by decide)
    · exact rowSound [5,7] (by decide)
    · exact rowSound [5,7] (by decide)
    · exact rowSound [5,29] (by decide)
    · exact rowSound [2579,2399297] (by decide)
    · exact rowSound [1049,1459] (by decide)
    · exact rowSound [5,3407] (by decide)
    · exact rowSound [5,13] (by decide)
    · exact rowSound [5,19] (by decide)
  have rows6 : ∀u∈([2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5,7,11] (by decide)
    · exact rowSound [5,41] (by decide)
    · exact rowSound [5,17,4421] (by decide)
    · exact rowSound [5,307] (by decide)
    · exact rowSound [5,29] (by decide)
    · exact rowSound [5,2671] (by decide)
    · exact rowSound [5,7,67] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [7,79] (by decide)
    · exact rowSound [5,7,101] (by decide)
    · exact rowSound [5,6367] (by decide)
    · exact rowSound [5,11,17] (by decide)
  have rows7 : ∀u∈([1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5,7,17] (by decide)
    · exact rowSound [5,13,23] (by decide)
    · exact rowSound [7,61,283] (by decide)
    · exact rowSound [5,157,2243] (by decide)
    · exact rowSound [5,7,109] (by decide)
    · exact rowSound [5,541] (by decide)
    · exact rowSound [5,23] (by decide)
    · exact rowSound [5,47,751] (by decide)
    · exact rowSound [5,7,617] (by decide)
    · exact rowSound [31,41,2239,27329] (by decide)
    · exact rowSound [5,13] (by decide)
    · exact rowSound [13,257,953] (by decide)
  have rows8 : ∀u∈([274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5,7,11] (by decide)
    · exact rowSound [5,23,6133] (by decide)
    · exact rowSound [7,11,17,41] (by decide)
    · exact rowSound [5,11,29,31] (by decide)
    · exact rowSound [5,7,11,19] (by decide)
    · exact rowSound [5,7,11,17] (by decide)
    · exact rowSound [5,7,13,598193] (by decide)
    · exact rowSound [5,11,31,26627] (by decide)
    · exact rowSound [7,23,29,1973,192767] (by decide)
    · exact rowSound [13,43,271,883,7759,440717] (by decide)
    · exact rowSound [5,13,373] (by decide)
    · exact rowSound [7,37,59,577] (by decide)
  have rows9 : ∀u∈([34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5,7,11] (by decide)
    · exact rowSound [5,7,19,283] (by decide)
    · exact rowSound [7,23,29,79] (by decide)
    · exact rowSound [5,7,11,13,293] (by decide)
    · exact rowSound [5,7,17,367] (by decide)
    · exact rowSound [5,7,563] (by decide)
    · exact rowSound [5,13,43,24733,459421] (by decide)
    · exact rowSound [5,103,2087,447263,4014497] (by decide)
    · exact rowSound [5,7,19,16381,84463] (by decide)
    · exact rowSound [5,89,137,281] (by decide)
    · exact rowSound [5,7,19,1051789] (by decide)
    · exact rowSound [13,19,29,61,109,241,13807,204331] (by decide)
  have rows10 : ∀u∈([3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [11,13,41,137,311,673,971,21647] (by decide)
    · exact rowSound [5,7,17,9241] (by decide)
    · exact rowSound [5,11,29,1511] (by decide)
    · exact rowSound [5,7,17] (by decide)
    · exact rowSound [5,7,28201] (by decide)
    · exact rowSound [5,7,17,83,257] (by decide)
    · exact rowSound [5,7,17] (by decide)
    · exact rowSound [5,7,31,97,3623] (by decide)
    · exact rowSound [11,17,19,31,73,179,1171] (by decide)
    · exact rowSound [5,7,29,59,2297] (by decide)
    · exact rowSound [5,7,11,31,67,137] (by decide)
    · exact rowSound [11,13,41,59,79,101,4789] (by decide)
  have rows11 : ∀u∈([116916223,67108351,33554167,17325313,16777183,8662657,8123383,70370080608631,4194271,70368052118593,36333531038047,34071669738793]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5,7,11,17,19] (by decide)
    · exact rowSound [7,11,31,53,761,18583] (by decide)
    · exact rowSound [5,17,79,277,73523] (by decide)
    · exact rowSound [5,7,13,29,31,109,4021] (by decide)
    · exact rowSound [5,7,17,19,47,33773] (by decide)
    · exact rowSound [5,23,109,311,20479,29833] (by decide)
    · exact rowSound [5,7,23,29,53,79,211,6263] (by decide)
    · exact rowSound [727] (by decide)
    · exact rowSound [7,13,19,31,37,43,229,233,3061,20333,31013] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [] (by decide)
    · exact rowSound [5] (by decide)
  have rows12 : ∀u∈([1048573,70368004933123,35183993553691,18166855428349,17592101109859,9083428238461,8517960082459,4397999325283,1015423,68143363097473,34071672917641,17592521302399]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5,7,13,359] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [] (by decide)
    · exact rowSound [67] (by decide)
    · exact rowSound [17,19] (by decide)
    · exact rowSound [13,43] (by decide)
    · exact rowSound [61] (by decide)
    · exact rowSound [5,13] (by decide)
    · exact rowSound [5,7,11,13,103,281,6197,69383,611837] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [751] (by decide)
    · exact rowSound [7,131] (by decide)
  have rows13 : ∀u∈([17035937493409,8796261158911,8248669936009,4258959241633,1064745141379,524287,61298357304007,61297655808001,35184036020737,17592013553929,9083436376831,8796058943521]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [17,29] (by decide)
    · exact rowSound [11,13] (by decide)
    · exact rowSound [] (by decide)
    · exact rowSound [5,13] (by decide)
    · exact rowSound [11,401,619,38039] (by decide)
    · exact rowSound [5,7,13,19,59,67,20897,22039] (by decide)
    · exact rowSound [] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [47] (by decide)
    · exact rowSound [61,137] (by decide)
    · exact rowSound [613,80317] (by decide)
    · exact rowSound [13,227] (by decide)
  have rows14 : ∀u∈([4541718450559,4258984102921,2199001759777,549753192451,532373078401,262147,30649587863467,30649237110781,17592252889597,8796124216549,4541778827011,4398088191901]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [23] (by decide)
    · exact rowSound [7,23,3301] (by decide)
    · exact rowSound [5,7,59] (by decide)
    · exact rowSound [7,31,43,59] (by decide)
    · exact rowSound [11,1237,71699,308801] (by decide)
    · exact rowSound [5,7,11,23,31,47,2017,2503,306253] (by decide)
    · exact rowSound [] (by decide)
    · exact rowSound [81371] (by decide)
    · exact rowSound [5,3358099] (by decide)
    · exact rowSound [13] (by decide)
    · exact rowSound [29] (by decide)
    · exact rowSound [19,47,79] (by decide)
  have rows15 : ∀u∈([2270889544579,2129520483301,1099515559837,274880266231,266190093181,137440264189,155383,43072948088809,18167001380863,18166793478409,10427496903433,5213747130961]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [11,31,167] (by decide)
    · exact rowSound [7,20261,106627] (by decide)
    · exact rowSound [5,7] (by decide)
    · exact rowSound [7,11,127] (by decide)
    · exact rowSound [29,409,453421,1660499] (by decide)
    · exact rowSound [7,17,137,857581] (by decide)
    · exact rowSound [5,7,11,37,47,89,251,195887] (by decide)
    · exact rowSound [] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [] (by decide)
    · exact rowSound [5,7] (by decide)
    · exact rowSound [11,13] (by decide)
  have rows16 : ∀u∈([2692059109879,2606889026089,1346029632631,1262235620689,651718410793,162930418459,157779472009,81465286921,40733187301,131071,70367669260297,36333539569633]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [11,191,1721] (by decide)
    · exact rowSound [11] (by decide)
    · exact rowSound [31,4801,26183] (by decide)
    · exact rowSound [7,11] (by decide)
    · exact rowSound [5,683] (by decide)
    · exact rowSound [7,193,19001,76423] (by decide)
    · exact rowSound [29,61,859,6427] (by decide)
    · exact rowSound [7,11,67,1392851] (by decide)
    · exact rowSound [7,23,47,59] (by decide)
    · exact rowSound [7,11,13,37,43,61,71,311,521,8941] (by decide)
    · exact rowSound [251] (by decide)
    · exact rowSound [5] (by decide)
  have rows17 : ∀u∈([15324501637831,15324326264833,8795958673921,4397978222857,2270846100223,2199002152993,1135423115647,1064739933193,549747294241,137437511683,133092508033,68718821377]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [7] (by decide)
    · exact rowSound [5,17] (by decide)
    · exact rowSound [29,1973] (by decide)
    · exact rowSound [5,7,17] (by decide)
    · exact rowSound [5,7] (by decide)
    · exact rowSound [5,211] (by decide)
    · exact rowSound [5,7] (by decide)
    · exact rowSound [5,89,114967] (by decide)
    · exact rowSound [53,191] (by decide)
    · exact rowSound [5,97] (by decide)
    · exact rowSound [5,2927,9377] (by decide)
    · exact rowSound [5,13,89] (by decide)
  have rows18 : ∀u∈([34359869437,20366205193,63463,70368604940281,68143917090841,68142339146809,40391208044569,35184528874393,34071178172641,17592262374649,7419939173743,7419854260249]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5,31] (by decide)
    · exact rowSound [5,83903] (by decide)
    · exact rowSound [5,7,17,47,59,311,373] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [23] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [5,13] (by decide)
    · exact rowSound [7,53] (by decide)
  have rows19 : ∀u∈([4258897279513,2129448100321,1099516338919,1064730364729,549758201191,515534255329,266181020473,66545588299,64441789849,33272825881,16636635061,9861071329]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5,7109] (by decide)
    · exact rowSound [59,43517] (by decide)
    · exact rowSound [13,17,139] (by decide)
    · exact rowSound [13,79,139,373] (by decide)
    · exact rowSound [17,59,2069,12953] (by decide)
    · exact rowSound [7,17,347] (by decide)
    · exact rowSound [5,7,29] (by decide)
    · exact rowSound [7,17,19,29,359] (by decide)
    · exact rowSound [11,13,17,179,241,46933] (by decide)
    · exact rowSound [7,19,23,181] (by decide)
    · exact rowSound [7,11,19,53,743] (by decide)
    · exact rowSound [7,11,13,109,64577] (by decide)
  have rows20 : ∀u∈([8318158873,19423,41710574875681,41710455540769,40392460872109,21536476588801,20855605654561,20855122721089,12361823958049,10768307585953,10427563992361,5384153161729]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5,17,43,2753] (by decide)
    · exact rowSound [5,7,11,13,2693,5023,6373,27259,27823] (by decide)
    · exact rowSound [19] (by decide)
    · exact rowSound [17] (by decide)
    · exact rowSound [] (by decide)
    · exact rowSound [1189933] (by decide)
    · exact rowSound [29] (by decide)
    · exact rowSound [13] (by decide)
    · exact rowSound [13] (by decide)
    · exact rowSound [5,7] (by decide)
    · exact rowSound [29,601] (by decide)
    · exact rowSound [241] (by decide)
  have rows21 : ∀u∈([2270889787303,2270863799329,1303445501473,651722585641,336509554399,325863225409,168254786911,157780468009,81465325633,20366433379,19722560929,10183226401]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5,41] (by decide)
    · exact rowSound [43,191,4591] (by decide)
    · exact rowSound [5,107] (by decide)
    · exact rowSound [7,11,1762793] (by decide)
    · exact rowSound [7,11,37] (by decide)
    · exact rowSound [7,13,19,727] (by decide)
    · exact rowSound [7,17,89,4139] (by decide)
    · exact rowSound [11,13,17,569] (by decide)
    · exact rowSound [5,23,2251] (by decide)
    · exact rowSound [11,13,17,107,2797] (by decide)
    · exact rowSound [7,13,17,3911,6329] (by decide)
    · exact rowSound [11,37,47,193] (by decide)
  have rows22 : ∀u∈([5091681181,3018004009,2545792033,1232641849,7933,59360449230211,59359600081891,40391584604419,39114807475171,34072495448323,29680224357283,17035987771651]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [13,31,41,67,257,3907] (by decide)
    · exact rowSound [13,31,41,43,181,449] (by decide)
    · exact rowSound [5,7,71,109] (by decide)
    · exact rowSound [11,19,43,53,461,2129] (by decide)
    · exact rowSound [5,7,11,13,41,67,1031,2801] (by decide)
    · exact rowSound [3331] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [1237] (by decide)
    · exact rowSound [4406177] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [37,2083] (by decide)
  have rows23 : ∀u∈([17035939031299,16497626118439,8796214219171,8518123856131,8517926610019,5048980562179,4398135410563,4258964379931,2199067447459,927507011413,927496397059,532370548483]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [113,2701109] (by decide)
    · exact rowSound [7,43] (by decide)
    · exact rowSound [7,1039] (by decide)
    · exact rowSound [7,283] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [7,4561] (by decide)
    · exact rowSound [5,23] (by decide)
    · exact rowSound [7,17,113] (by decide)
    · exact rowSound [7,19,29] (by decide)
    · exact rowSound [5,43,347] (by decide)
    · exact rowSound [7,13,101,269] (by decide)
    · exact rowSound [5,7,237361] (by decide)
  have rows24 : ∀u∈([266185206811,137441708029,133093392739,68720857981,64442797339,33273151843,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [11,47,233,23609] (by decide)
    · exact rowSound [11,19,29,1453,22433] (by decide)
    · exact rowSound [11,13,23,43,1789] (by decide)
    · exact rowSound [11,19,11149,2249693] (by decide)
    · exact rowSound [7,13,19,37,4993] (by decide)
    · exact rowSound [5,7,11,1549] (by decide)
    · exact rowSound [7,11,19,37,653] (by decide)
    · exact rowSound [13,19,31,151] (by decide)
    · exact rowSound [7,11,17,953] (by decide)
    · exact rowSound [7,13,17,277,7577,212123] (by decide)
    · exact rowSound [7,19,47,1049,130223] (by decide)
    · exact rowSound [5,13,53,181,13477] (by decide)
  have rows25 : ∀u∈([503451979,65987954339509,154082659,40392306808873,23941825803397,20195768197789,9778547788117,223,61298533201069,53396717778721,31650164473633,30648645484321]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [7,11,53,157,1879,68261] (by decide)
    · exact rowSound [13] (by decide)
    · exact rowSound [7,19,23,47,103,131,241,90841,96589] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [14449] (by decide)
    · exact rowSound [] (by decide)
    · exact rowSound [5,29] (by decide)
    · exact rowSound [5,7,13,17,19,439,839,12497] (by decide)
    · exact rowSound [197] (by decide)
    · exact rowSound [31] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [7] (by decide)
  have rows26 : ∀u∈([26698359117601,26698001068801,15324501768679,15324326395681,13785128638273,13349001329953,8796214226881,7662455490073,7662309343009,7419957087241,6463388727073,3831169285921]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [11] (by decide)
    · exact rowSound [19] (by decide)
    · exact rowSound [17,461] (by decide)
    · exact rowSound [11,16339] (by decide)
    · exact rowSound [5,13] (by decide)
    · exact rowSound [5,191] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [17,2480563] (by decide)
    · exact rowSound [11,31] (by decide)
    · exact rowSound [5,13] (by decide)
    · exact rowSound [11,97] (by decide)
  have rows27 : ∀u∈([3710042227849,3592686393691,3446282159401,1668647444641,1668623574721,1135424601889,1099533854401,957792321313,834323715073,478888853281,478887483169,463755278509]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [23,181,4933] (by decide)
    · exact rowSound [11,13,17] (by decide)
    · exact rowSound [7,461059] (by decide)
    · exact rowSound [7,290209] (by decide)
    · exact rowSound [79,37097,84503] (by decide)
    · exact rowSound [7,439,449] (by decide)
    · exact rowSound [29,43,83,9623] (by decide)
    · exact rowSound [5,17,1327] (by decide)
    · exact rowSound [5,29,461] (by decide)
    · exact rowSound [13,59,2803,3541] (by decide)
    · exact rowSound [7,11,31] (by decide)
    · exact rowSound [11,41,41719,6017647] (by decide)
  have rows28 : ∀u∈([247265318401,239448080161,239442535489,141928988449,123633454753,119721297961,61816720129,26072616103,26072317729,14965162273,7482579241,3863544799]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [11,17,89,13789,32261] (by decide)
    · exact rowSound [19,29,43,71,283369] (by decide)
    · exact rowSound [19,107,701,2857] (by decide)
    · exact rowSound [11,43,59,137,8150033] (by decide)
    · exact rowSound [5,7,71] (by decide)
    · exact rowSound [13,29,631,1511,1050331] (by decide)
    · exact rowSound [11,13,19,37,251,331] (by decide)
    · exact rowSound [5,7,19,3391] (by decide)
    · exact rowSound [11,23,41,241,419] (by decide)
    · exact rowSound [5,11,17,19] (by decide)
    · exact rowSound [7,37,61,1601] (by decide)
    · exact rowSound [7,17,43,181,30241] (by decide)
  have rows29 : ∀u∈([3741311809,1931772511,1811514409,935322433,233831779,226439329,116916001,58458781,61298299369513,59360390779363,30649178914147,34650409]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [7,37,257,659,5531] (by decide)
    · exact rowSound [7,17,23] (by decide)
    · exact rowSound [17,19,23,733,1697,2089] (by decide)
    · exact rowSound [5,13,383,1451] (by decide)
    · exact rowSound [17,19,41,53,73,131,167,6917] (by decide)
    · exact rowSound [7,11,17,19,43,59,167] (by decide)
    · exact rowSound [7,13,19,23,41,73,107,113,53527,517549] (by decide)
    · exact rowSound [7,11,19,67,73,239,439,683] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [] (by decide)
    · exact rowSound [7,11,19,23,31,89,2341,19379,1075409] (by decide)
  have rows30 : ∀u∈([36333483316357,35184822258007,18166758983383,9083500768123,29228833,30648565105309,29679629291359,15324297167071,7662250884451,4541663758039,14152249,59358367565479]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [8443] (by decide)
    · exact rowSound [139] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [5,883] (by decide)
    · exact rowSound [5,7,11,17,23,115831] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [17] (by decide)
    · exact rowSound [7,19] (by decide)
    · exact rowSound [13] (by decide)
    · exact rowSound [13,167] (by decide)
    · exact rowSound [7,13,19,23,29,59,103,127,181,96289,2473241] (by decide)
    · exact rowSound [439] (by decide)
  have rows31 : ∀u∈([14839666190677,14370519136327,7419840171463,3709969618603,2199018906367,1854949428679,4331329,37520817481153,35185044366007,18166767616159,4541714643517,4398131087167]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5,23] (by decide)
    · exact rowSound [5,7] (by decide)
    · exact rowSound [5,13] (by decide)
    · exact rowSound [5,29] (by decide)
    · exact rowSound [5,211,677] (by decide)
    · exact rowSound [7,163,12613] (by decide)
    · exact rowSound [7,11,19,71,97,463,3911,48353] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [] (by decide)
    · exact rowSound [5,479] (by decide)
    · exact rowSound [5,67,151] (by decide)
  have rows32 : ∀u∈([2270859487423,1135444903363,673014894007,567711623359,274879132327,1769059,59359301118853,30649500890467,29679826580797,15324751329763,14370743806597,7419912860989]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5,59] (by decide)
    · exact rowSound [5,7] (by decide)
    · exact rowSound [5,79,76387] (by decide)
    · exact rowSound [19,53,313,337] (by decide)
    · exact rowSound [5,7,13,29] (by decide)
    · exact rowSound [7,11,13,23,31,37,41,43,103,257,373,991,34819] (by decide)
    · exact rowSound [5] (by decide)
    · exact rowSound [7] (by decide)
    · exact rowSound [233] (by decide)
    · exact rowSound [5,7] (by decide)
    · exact rowSound [5,131] (by decide)
    · exact rowSound [13,23] (by decide)
  have rows33 : ∀u∈([1854987502807,1796343196957,927494635933,463753509673,274881694597,231872332189,112269791317,34360432957]:List ℕ), coveredRow u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowSound [5,11,127] (by decide)
    · exact rowSound [5,257,1163] (by decide)
    · exact rowSound [5,11,65123] (by decide)
    · exact rowSound [5,523] (by decide)
    · exact rowSound [5,67,156139] (by decide)
    · exact rowSound [7,31,337,3631] (by decide)
    · exact rowSound [5,11,31,83] (by decide)
    · exact rowSound [5,7,15359] (by decide)
  have coverTable : ∀u∈oddProducts,coveredRow u := by
    intro u hu
    change u∈([1,70369817919487,70369713815047,70369549481983,70368993732391,70368542818303,70368206127103,70367987107381,70367653662847,68144663854327,65989432598527,65989359488071] ++
      ([61299643920583,61299175726933,61298357828293,61298007075607,43073225293831,41709988235263,40391536395577,36333747604471,36333586956817,36333535232317,35184094183423,35184036545023] ++
      ([30649354287367,30649237372927,30649003275661,27570257275207,20195922280447,20195899905151,20195604054013,18166910517247,17035920164917,17035853220037,16497339872017,15324322285567] ++
      ([14839926038527,14839708646911,10427695949023,10427623834591,10427556104353,10097896152823,10097886208567,10097802027007,9083557654021,8796160130047,8796067856383,8518082981791] ++
      ([8517792401281,7662309277663,7662161135647,6674589778561,5213778052177,5213747286343,4541698404343,4398180729727,4398113619967,4398101036863,4259057737663,4258921712767] ++
      ([4258896200641,4124339537407,4124278611967,3956270102527,3956269874173,3710042229853,3710028077383,3337294889281,2606940764671,2606874264703,2524471241377,2270846231293] ++
      ([2199032677837,2199031119673,2199006445567,1978134937087,1915540342783,1855021114927,1303452979327,1262237019103,1262235776071,1099533854623,1099533727693,1099515821983] ++
      ([1099503239167,1099500093463,1099494588481,1031068510657,834314167327,567712300543,549766863847,532373602687,515542442143,463740895231,325865498407,325863244831] ++
      ([274881314803,239447164927,141928988671,137437872127,119723583487,119721977887,68719738873,68718952447,61816720351,59860992511,39444906847,34360786951] ++
      ([34360131583,33273350167,28983805951,17180131327,16636960663,16110701317,15454180087,7482723967,7482616927,5091590143,4930645087,4295032831] ++
      ([3741361951,2147483647,2147477503,2079620083,1108813087,1073758207,1073733343,636452863,554410111,536866807,277205023,116917561] ++
      ([116916223,67108351,33554167,17325313,16777183,8662657,8123383,70370080608631,4194271,70368052118593,36333531038047,34071669738793] ++
      ([1048573,70368004933123,35183993553691,18166855428349,17592101109859,9083428238461,8517960082459,4397999325283,1015423,68143363097473,34071672917641,17592521302399] ++
      ([17035937493409,8796261158911,8248669936009,4258959241633,1064745141379,524287,61298357304007,61297655808001,35184036020737,17592013553929,9083436376831,8796058943521] ++
      ([4541718450559,4258984102921,2199001759777,549753192451,532373078401,262147,30649587863467,30649237110781,17592252889597,8796124216549,4541778827011,4398088191901] ++
      ([2270889544579,2129520483301,1099515559837,274880266231,266190093181,137440264189,155383,43072948088809,18167001380863,18166793478409,10427496903433,5213747130961] ++
      ([2692059109879,2606889026089,1346029632631,1262235620689,651718410793,162930418459,157779472009,81465286921,40733187301,131071,70367669260297,36333539569633] ++
      ([15324501637831,15324326264833,8795958673921,4397978222857,2270846100223,2199002152993,1135423115647,1064739933193,549747294241,137437511683,133092508033,68718821377] ++
      ([34359869437,20366205193,63463,70368604940281,68143917090841,68142339146809,40391208044569,35184528874393,34071178172641,17592262374649,7419939173743,7419854260249] ++
      ([4258897279513,2129448100321,1099516338919,1064730364729,549758201191,515534255329,266181020473,66545588299,64441789849,33272825881,16636635061,9861071329] ++
      ([8318158873,19423,41710574875681,41710455540769,40392460872109,21536476588801,20855605654561,20855122721089,12361823958049,10768307585953,10427563992361,5384153161729] ++
      ([2270889787303,2270863799329,1303445501473,651722585641,336509554399,325863225409,168254786911,157780468009,81465325633,20366433379,19722560929,10183226401] ++
      ([5091681181,3018004009,2545792033,1232641849,7933,59360449230211,59359600081891,40391584604419,39114807475171,34072495448323,29680224357283,17035987771651] ++
      ([17035939031299,16497626118439,8796214219171,8518123856131,8517926610019,5048980562179,4398135410563,4258964379931,2199067447459,927507011413,927496397059,532370548483] ++
      ([266185206811,137441708029,133093392739,68720857981,64442797339,33273151843,8318329609,8055350659,4159168771,2079612151,1232653339,1039786243] ++
      ([503451979,65987954339509,154082659,40392306808873,23941825803397,20195768197789,9778547788117,223,61298533201069,53396717778721,31650164473633,30648645484321] ++
      ([26698359117601,26698001068801,15324501768679,15324326395681,13785128638273,13349001329953,8796214226881,7662455490073,7662309343009,7419957087241,6463388727073,3831169285921] ++
      ([3710042227849,3592686393691,3446282159401,1668647444641,1668623574721,1135424601889,1099533854401,957792321313,834323715073,478888853281,478887483169,463755278509] ++
      ([247265318401,239448080161,239442535489,141928988449,123633454753,119721297961,61816720129,26072616103,26072317729,14965162273,7482579241,3863544799] ++
      ([3741311809,1931772511,1811514409,935322433,233831779,226439329,116916001,58458781,61298299369513,59360390779363,30649178914147,34650409] ++
      ([36333483316357,35184822258007,18166758983383,9083500768123,29228833,30648565105309,29679629291359,15324297167071,7662250884451,4541663758039,14152249,59358367565479] ++
      ([14839666190677,14370519136327,7419840171463,3709969618603,2199018906367,1854949428679,4331329,37520817481153,35185044366007,18166767616159,4541714643517,4398131087167] ++
      ([2270859487423,1135444903363,673014894007,567711623359,274879132327,1769059,59359301118853,30649500890467,29679826580797,15324751329763,14370743806597,7419912860989] ++
      ([1854987502807,1796343196957,927494635933,463753509673,274881694597,231872332189,112269791317,34360432957]))))))))))))))))))))))))))))))))):List ℕ) at hu
    simp only [List.mem_append] at hu
    rcases hu with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · exact rows0 u h
    · exact rows1 u h
    · exact rows2 u h
    · exact rows3 u h
    · exact rows4 u h
    · exact rows5 u h
    · exact rows6 u h
    · exact rows7 u h
    · exact rows8 u h
    · exact rows9 u h
    · exact rows10 u h
    · exact rows11 u h
    · exact rows12 u h
    · exact rows13 u h
    · exact rows14 u h
    · exact rows15 u h
    · exact rows16 u h
    · exact rows17 u h
    · exact rows18 u h
    · exact rows19 u h
    · exact rows20 u h
    · exact rows21 u h
    · exact rows22 u h
    · exact rows23 u h
    · exact rows24 u h
    · exact rows25 u h
    · exact rows26 u h
    · exact rows27 u h
    · exact rows28 u h
    · exact rows29 u h
    · exact rows30 u h
    · exact rows31 u h
    · exact rows32 u h
    · exact rows33 u h
  let a := (p+1)/2
  let k := a.factorization 2
  let m := a / 2^k
  let j := m.factorization 65537
  let t := m / 65537^j
  have odd := hp.eq_two_or_odd.resolve_left (show p≠2 by omega)
  have ha : 2*a=p+1 := by dsimp [a]; omega
  have ha0 : 0<a := by omega
  have em : 2^k*m=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have dm : m∣a := Nat.ordCompl_dvd a 2
  have hm : m≠0 := (Nat.ordCompl_pos 2 ha0.ne').ne'
  have m2 : ¬2∣m := Nat.not_dvd_ordCompl Nat.prime_two ha0.ne'
  have et : 65537^j*t=m := Nat.ordProj_mul_ordCompl_eq_self m 65537
  have dt : t∣m := Nat.ordCompl_dvd m 65537
  have tz : ¬65537∣t := Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 65537) hm
  have da : a∣p+1 := ha ▸ dvd_mul_left a 2
  have dshift := dt.trans (dm.trans da)
  have t2 : ¬2∣t := fun h => m2 (h.trans dt)
  have ss : Squarefree t := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr hd
    have dr := (dvd_mul_right r r).trans hd
    have r2 : r≠2 := by rintro rfl; exact t2 dr
    have rz : r≠65537 := by rintro rfl; exact tz dr
    exact sq r hr r2 rz (by simpa only [pow_two] using hd.trans dshift)
  have allow (r : ℕ) (hr : r∈t.primeFactors) : r∈bases := by
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hr
    have r2 : r≠2 := by rintro rfl; exact t2 div
    have rz : r≠65537 := by rintro rfl; exact tz div
    rcases List.mem_append.mp (available r pr r2 (div.trans dshift)) with h|h
    · exact List.mem_append_left cands h
    · exact List.mem_append_right slots ((List.mem_cons.mp h).resolve_left rz)
  have eq := Nat.prod_primeFactors_of_squarefree ss
  have bound : ∏r∈t.primeFactors,r ≤ 72250000000000 := by
    rw [eq]
    have le := Nat.le_of_dvd ha0 (dt.trans dm)
    clear * - le ha cap
    omega
  have mem := product_mem (L:=bases) allow (fun r hr=>(Nat.mem_primeFactors.mp hr).1.pos) bound
  rw [productTable,eq] at mem
  have hk : k+1<48 := by
    by_contra! h
    have hlarge : (2:ℕ)^47≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have le := Nat.le_of_dvd ha0 (show 2^k∣a from ⟨m,em.symm⟩)
    norm_num at hlarge
    clear * - hlarge le ha cap
    omega
  have hj : j<3 := by
    by_contra! h
    have hlarge : (65537:ℕ)^3≤65537^j := Nat.pow_le_pow_right (by decide) h
    have le := Nat.le_of_dvd ha0 ((show 65537^j∣m from ⟨t,et.symm⟩).trans dm)
    norm_num at hlarge
    clear * - hlarge le ha cap
    omega
  have form : 2^(k+1)*65537^j*t-1=p := by rw [mul_assoc,et,pow_succ',mul_assoc,em,ha]; omega
  have row := coverTable t mem (k+1) (List.mem_range.mpr hk) j (List.mem_range.mpr hj)
  dsimp only at row
  rw [form] at row
  rcases row (by omega) lo cap residue with hc|⟨d,hd1,hdp,hd⟩
  · exact hc
  · rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

set_option maxRecDepth 1200 in
set_option maxHeartbeats 1200000 in
theorem squareProductExclusion (y t j : ℕ) (lo : 40422<y) (cap : y<17000000)
    (form : y^2+1=2*(65537^j*t)) (jcap : j<3) (isfree : Squarefree t)
    (allowed : ∀q∈t.primeFactors,q∈([5,7933,1048573,8662657,17325313,116917561,16110701317,68719738873,1031068510657,1099494588481,1099533727693,2199031119673,2199032677837,2270846231293,2524471241377,3337294889281,3710042229853,3956269874173,4258896200641,5213778052177,6674589778561,8517792401281,9083557654021,10427556104353,16497339872017,17035853220037,17035920164917,20195604054013,30649003275661,36333535232317,36333586956817,40391536395577,61298357828293,61299175726933,70367987107381,72667062076093,72667495208941,80784921744217,86145896177617,86146450587661,122596714608013,131978718976141]:List ℕ)) : False := by
  let bases : List ℕ := [5,7933,1048573,8662657,17325313,116917561,16110701317,68719738873,1031068510657,1099494588481,1099533727693,2199031119673,2199032677837,2270846231293,2524471241377,3337294889281,3710042229853,3956269874173,4258896200641,5213778052177,6674589778561,8517792401281,9083557654021,10427556104353,16497339872017,17035853220037,17035920164917,20195604054013,30649003275661,36333535232317,36333586956817,40391536395577,61298357828293,61299175726933,70367987107381,72667062076093,72667495208941,80784921744217,86145896177617,86146450587661,122596714608013,131978718976141]
  let subsetProducts (limit : ℕ) (L : List ℕ) : List ℕ :=
    L.foldr (fun q rest => rest ++ ((rest.map (q * ·)).filter (· ≤ limit))) [1]
  have subCons (limit q : ℕ) (qs : List ℕ) : subsetProducts limit (q::qs) =
      subsetProducts limit qs ++ (((subsetProducts limit qs).map (q * ·)).filter (· ≤ limit)) := rfl

  have product_mem {L : List ℕ} {T : Finset ℕ} {limit : ℕ}
      (allowed : ∀ x ∈ T, x ∈ L) (pos : ∀ x ∈ T, 0 < x) (cap : ∏ x ∈ T, x ≤ limit) :
      (∏ x ∈ T, x) ∈ subsetProducts limit L := boundedSubsetProduct allowed pos cap

  let oddProducts : List ℕ := [1,131978718976141,122596714608013,86146450587661,86145896177617,80784921744217,72667495208941,72667062076093,70367987107381,61299175726933,61298357828293,40391536395577,36333586956817,36333535232317,30649003275661,20195604054013,17035920164917,17035853220037,16497339872017,10427556104353,9083557654021,8517792401281,6674589778561,5213778052177,4258896200641,3956269874173,3710042229853,3337294889281,2524471241377,2270846231293,2199032677837,2199031119673,1099533727693,1099494588481,1031068510657,68719738873,16110701317,116917561,17325313,8662657,1048573,122596597690453,18166855428349,9083428238461,7933,127806193547761,927507011413,137441708029,68720857981,8318329609,5,100978020270065,85179600824585,85179266100185,82486699360085,52137780521765,45417788270105,42588962006405,33372948892805,26068890260885,21294481003205,19781349370865,18550211149265,16686474446405,12622356206885,11354231156465,10995163389185,10995155598365,5497668638465,5497472942405,5155342553285,343598694365,80553506585,584587805,86626565,43313285,5242865,90834277141745,45417141192305,39665,4637535057065,687208540145,343604289905,41591648045]
  have productTable : subsetProducts 144500000000000 bases = oddProducts := by
    have h0 : subsetProducts 144500000000000 (bases.drop 42) = [1] := rfl
    have h1 : subsetProducts 144500000000000 (bases.drop 38) = [1,131978718976141,122596714608013,86146450587661,86145896177617] := by
      change subsetProducts 144500000000000 (86145896177617 :: 86146450587661 :: 122596714608013 :: 131978718976141 :: (bases.drop 42)) = _
      rw [subCons 144500000000000 86145896177617 _,subCons 144500000000000 86146450587661 _,subCons 144500000000000 122596714608013 _,subCons 144500000000000 131978718976141 _,h0]
      decide
    have h2 : subsetProducts 144500000000000 (bases.drop 34) = [1,131978718976141,122596714608013,86146450587661,86145896177617,80784921744217,72667495208941,72667062076093,70367987107381] := by
      change subsetProducts 144500000000000 (70367987107381 :: 72667062076093 :: 72667495208941 :: 80784921744217 :: (bases.drop 38)) = _
      rw [subCons 144500000000000 70367987107381 _,subCons 144500000000000 72667062076093 _,subCons 144500000000000 72667495208941 _,subCons 144500000000000 80784921744217 _,h1]
      decide
    have h3 : subsetProducts 144500000000000 (bases.drop 30) = [1,131978718976141,122596714608013,86146450587661,86145896177617,80784921744217,72667495208941,72667062076093,70367987107381,61299175726933,61298357828293,40391536395577,36333586956817] := by
      change subsetProducts 144500000000000 (36333586956817 :: 40391536395577 :: 61298357828293 :: 61299175726933 :: (bases.drop 34)) = _
      rw [subCons 144500000000000 36333586956817 _,subCons 144500000000000 40391536395577 _,subCons 144500000000000 61298357828293 _,subCons 144500000000000 61299175726933 _,h2]
      decide
    have h4 : subsetProducts 144500000000000 (bases.drop 26) = [1,131978718976141,122596714608013,86146450587661,86145896177617,80784921744217,72667495208941,72667062076093,70367987107381,61299175726933,61298357828293,40391536395577,36333586956817,36333535232317,30649003275661,20195604054013,17035920164917] := by
      change subsetProducts 144500000000000 (17035920164917 :: 20195604054013 :: 30649003275661 :: 36333535232317 :: (bases.drop 30)) = _
      rw [subCons 144500000000000 17035920164917 _,subCons 144500000000000 20195604054013 _,subCons 144500000000000 30649003275661 _,subCons 144500000000000 36333535232317 _,h3]
      decide
    have h5 : subsetProducts 144500000000000 (bases.drop 22) = [1,131978718976141,122596714608013,86146450587661,86145896177617,80784921744217,72667495208941,72667062076093,70367987107381,61299175726933,61298357828293,40391536395577,36333586956817,36333535232317,30649003275661,20195604054013,17035920164917,17035853220037,16497339872017,10427556104353,9083557654021] := by
      change subsetProducts 144500000000000 (9083557654021 :: 10427556104353 :: 16497339872017 :: 17035853220037 :: (bases.drop 26)) = _
      rw [subCons 144500000000000 9083557654021 _,subCons 144500000000000 10427556104353 _,subCons 144500000000000 16497339872017 _,subCons 144500000000000 17035853220037 _,h4]
      decide
    have h6 : subsetProducts 144500000000000 (bases.drop 18) = [1,131978718976141,122596714608013,86146450587661,86145896177617,80784921744217,72667495208941,72667062076093,70367987107381,61299175726933,61298357828293,40391536395577,36333586956817,36333535232317,30649003275661,20195604054013,17035920164917,17035853220037,16497339872017,10427556104353,9083557654021,8517792401281,6674589778561,5213778052177,4258896200641] := by
      change subsetProducts 144500000000000 (4258896200641 :: 5213778052177 :: 6674589778561 :: 8517792401281 :: (bases.drop 22)) = _
      rw [subCons 144500000000000 4258896200641 _,subCons 144500000000000 5213778052177 _,subCons 144500000000000 6674589778561 _,subCons 144500000000000 8517792401281 _,h5]
      decide
    have h7 : subsetProducts 144500000000000 (bases.drop 14) = [1,131978718976141,122596714608013,86146450587661,86145896177617,80784921744217,72667495208941,72667062076093,70367987107381,61299175726933,61298357828293,40391536395577,36333586956817,36333535232317,30649003275661,20195604054013,17035920164917,17035853220037,16497339872017,10427556104353,9083557654021,8517792401281,6674589778561,5213778052177,4258896200641,3956269874173,3710042229853,3337294889281,2524471241377] := by
      change subsetProducts 144500000000000 (2524471241377 :: 3337294889281 :: 3710042229853 :: 3956269874173 :: (bases.drop 18)) = _
      rw [subCons 144500000000000 2524471241377 _,subCons 144500000000000 3337294889281 _,subCons 144500000000000 3710042229853 _,subCons 144500000000000 3956269874173 _,h6]
      decide
    have h8 : subsetProducts 144500000000000 (bases.drop 10) = [1,131978718976141,122596714608013,86146450587661,86145896177617,80784921744217,72667495208941,72667062076093,70367987107381,61299175726933,61298357828293,40391536395577,36333586956817,36333535232317,30649003275661,20195604054013,17035920164917,17035853220037,16497339872017,10427556104353,9083557654021,8517792401281,6674589778561,5213778052177,4258896200641,3956269874173,3710042229853,3337294889281,2524471241377,2270846231293,2199032677837,2199031119673,1099533727693] := by
      change subsetProducts 144500000000000 (1099533727693 :: 2199031119673 :: 2199032677837 :: 2270846231293 :: (bases.drop 14)) = _
      rw [subCons 144500000000000 1099533727693 _,subCons 144500000000000 2199031119673 _,subCons 144500000000000 2199032677837 _,subCons 144500000000000 2270846231293 _,h7]
      decide
    have h9 : subsetProducts 144500000000000 (bases.drop 6) = [1,131978718976141,122596714608013,86146450587661,86145896177617,80784921744217,72667495208941,72667062076093,70367987107381,61299175726933,61298357828293,40391536395577,36333586956817,36333535232317,30649003275661,20195604054013,17035920164917,17035853220037,16497339872017,10427556104353,9083557654021,8517792401281,6674589778561,5213778052177,4258896200641,3956269874173,3710042229853,3337294889281,2524471241377,2270846231293,2199032677837,2199031119673,1099533727693,1099494588481,1031068510657,68719738873,16110701317] := by
      change subsetProducts 144500000000000 (16110701317 :: 68719738873 :: 1031068510657 :: 1099494588481 :: (bases.drop 10)) = _
      rw [subCons 144500000000000 16110701317 _,subCons 144500000000000 68719738873 _,subCons 144500000000000 1031068510657 _,subCons 144500000000000 1099494588481 _,h8]
      decide
    have h10 : subsetProducts 144500000000000 (bases.drop 2) = [1,131978718976141,122596714608013,86146450587661,86145896177617,80784921744217,72667495208941,72667062076093,70367987107381,61299175726933,61298357828293,40391536395577,36333586956817,36333535232317,30649003275661,20195604054013,17035920164917,17035853220037,16497339872017,10427556104353,9083557654021,8517792401281,6674589778561,5213778052177,4258896200641,3956269874173,3710042229853,3337294889281,2524471241377,2270846231293,2199032677837,2199031119673,1099533727693,1099494588481,1031068510657,68719738873,16110701317,116917561,17325313,8662657,1048573,122596597690453,18166855428349,9083428238461] := by
      change subsetProducts 144500000000000 (1048573 :: 8662657 :: 17325313 :: 116917561 :: (bases.drop 6)) = _
      rw [subCons 144500000000000 1048573 _,subCons 144500000000000 8662657 _,subCons 144500000000000 17325313 _,subCons 144500000000000 116917561 _,h9]
      decide
    have h11 : subsetProducts 144500000000000 (bases.drop 0) = [1,131978718976141,122596714608013,86146450587661,86145896177617,80784921744217,72667495208941,72667062076093,70367987107381,61299175726933,61298357828293,40391536395577,36333586956817,36333535232317,30649003275661,20195604054013,17035920164917,17035853220037,16497339872017,10427556104353,9083557654021,8517792401281,6674589778561,5213778052177,4258896200641,3956269874173,3710042229853,3337294889281,2524471241377,2270846231293,2199032677837,2199031119673,1099533727693,1099494588481,1031068510657,68719738873,16110701317,116917561,17325313,8662657,1048573,122596597690453,18166855428349,9083428238461,7933,127806193547761,927507011413,137441708029,68720857981,8318329609,5,100978020270065,85179600824585,85179266100185,82486699360085,52137780521765,45417788270105,42588962006405,33372948892805,26068890260885,21294481003205,19781349370865,18550211149265,16686474446405,12622356206885,11354231156465,10995163389185,10995155598365,5497668638465,5497472942405,5155342553285,343598694365,80553506585,584587805,86626565,43313285,5242865,90834277141745,45417141192305,39665,4637535057065,687208540145,343604289905,41591648045] := by
      change subsetProducts 144500000000000 (5 :: 7933 :: (bases.drop 2)) = _
      rw [subCons 144500000000000 5 _,subCons 144500000000000 7933 _,h10]
      decide
    exact h11
  let covered (u : ℕ) : Prop := ∀i∈List.range 3,
    let m := 2*(65537^i*u)-1
    40422^2 < m → m < 17000000^2 → ∃v : ℕ, v^2 < m ∧ m < (v+1)^2
  have checkRow {u : ℕ} (ws : List ℕ) (ok : ∀i∈List.range 3,
      let m := 2*(65537^i*u)-1
      40422^2 < m → m < 17000000^2 → ∃v∈ws,v^2 < m ∧ m < (v+1)^2) : covered u := by
    intro i hi
    dsimp only
    intro l b
    obtain ⟨v,_,hv⟩ := ok i hi l b
    exact ⟨v,hv⟩
  have rows0 : ∀u∈([1,131978718976141,122596714608013,86146450587661,86145896177617,80784921744217,72667495208941,72667062076093,70367987107381,61299175726933,61298357828293,40391536395577]:List ℕ), covered u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact checkRow [92683] (by decide)
    · exact checkRow [16246766] (by decide)
    · exact checkRow [15658653] (by decide)
    · exact checkRow [13126039] (by decide)
    · exact checkRow [13125996] (by decide)
    · exact checkRow [12711012] (by decide)
    · exact checkRow [12055496] (by decide)
    · exact checkRow [12055460] (by decide)
    · exact checkRow [11863219] (by decide)
    · exact checkRow [11072413] (by decide)
    · exact checkRow [11072340] (by decide)
    · exact checkRow [8987940] (by decide)
  have rows1 : ∀u∈([36333586956817,36333535232317,30649003275661,20195604054013,17035920164917,17035853220037,16497339872017,10427556104353,9083557654021,8517792401281,6674589778561,5213778052177]:List ℕ), covered u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact checkRow [8524504] (by decide)
    · exact checkRow [8524498] (by decide)
    · exact checkRow [7829304] (by decide)
    · exact checkRow [6355407] (by decide)
    · exact checkRow [5837108] (by decide)
    · exact checkRow [5837097] (by decide)
    · exact checkRow [5744099] (by decide)
    · exact checkRow [4566739] (by decide)
    · exact checkRow [4262289] (by decide)
    · exact checkRow [4127418] (by decide)
    · exact checkRow [3653652] (by decide)
    · exact checkRow [3229172] (by decide)
  have rows2 : ∀u∈([4258896200641,3956269874173,3710042229853,3337294889281,2524471241377,2270846231293,2199032677837,2199031119673,1099533727693,1099494588481,1031068510657,68719738873]:List ℕ), covered u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact checkRow [2918525] (by decide)
    · exact checkRow [2812923] (by decide)
    · exact checkRow [2723983] (by decide)
    · exact checkRow [2583522] (by decide)
    · exact checkRow [2246985] (by decide)
    · exact checkRow [2131124] (by decide)
    · exact checkRow [2097156] (by decide)
    · exact checkRow [2097155] (by decide)
    · exact checkRow [1482925] (by decide)
    · exact checkRow [1482898] (by decide)
    · exact checkRow [1436014] (by decide)
    · exact checkRow [370728] (by decide)
  have rows3 : ∀u∈([16110701317,116917561,17325313,8662657,1048573,122596597690453,18166855428349,9083428238461,7933,127806193547761,927507011413,137441708029]:List ℕ), covered u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact checkRow [179503] (by decide)
    · exact checkRow [3914696] (by decide)
    · exact checkRow [1506949] (by decide)
    · exact checkRow [1065574] (by decide)
    · exact checkRow [370729] (by decide)
    · exact checkRow [15658646] (by decide)
    · exact checkRow [6027745] (by decide)
    · exact checkRow [4262259] (by decide)
    · exact checkRow [8255060] (by decide)
    · exact checkRow [15987882] (by decide)
    · exact checkRow [1361988] (by decide)
    · exact checkRow [524293] (by decide)
  have rows4 : ∀u∈([68720857981,8318329609,5,100978020270065,85179600824585,85179266100185,82486699360085,52137780521765,45417788270105,42588962006405,33372948892805,26068890260885]:List ℕ), covered u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact checkRow [370731] (by decide)
    · exact checkRow [128983] (by decide)
    · exact checkRow [207246] (by decide)
    · exact checkRow [14211123] (by decide)
    · exact checkRow [13052172] (by decide)
    · exact checkRow [13052146] (by decide)
    · exact checkRow [12844197] (by decide)
    · exact checkRow [10211540] (by decide)
    · exact checkRow [9530769] (by decide)
    · exact checkRow [9229188] (by decide)
    · exact checkRow [8169816] (by decide)
    · exact checkRow [7220649] (by decide)
  have rows5 : ∀u∈([21294481003205,19781349370865,18550211149265,16686474446405,12622356206885,11354231156465,10995163389185,10995155598365,5497668638465,5497472942405,5155342553285,343598694365]:List ℕ), covered u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact checkRow [6526021] (by decide)
    · exact checkRow [6289888] (by decide)
    · exact checkRow [6091011] (by decide)
    · exact checkRow [5776932] (by decide)
    · exact checkRow [5024411] (by decide)
    · exact checkRow [4765339] (by decide)
    · exact checkRow [4689384] (by decide)
    · exact checkRow [4689382] (by decide)
    · exact checkRow [3315921] (by decide)
    · exact checkRow [3315862] (by decide)
    · exact checkRow [3211025] (by decide)
    · exact checkRow [828973] (by decide)
  have rows6 : ∀u∈([80553506585,584587805,86626565,43313285,5242865,90834277141745,45417141192305,39665,4637535057065,687208540145,343604289905,41591648045]:List ℕ), covered u := by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact checkRow [401381] (by decide)
    · exact checkRow [8753528] (by decide)
    · exact checkRow [3369642] (by decide)
    · exact checkRow [2382697] (by decide)
    · exact checkRow [828977] (by decide)
    · exact checkRow [13478447] (by decide)
    · exact checkRow [9530702] (by decide)
    · exact checkRow [72104] (by decide)
    · exact checkRow [3045499] (by decide)
    · exact checkRow [1172355] (by decide)
    · exact checkRow [828980] (by decide)
    · exact checkRow [288415] (by decide)
  have coverTable : ∀u∈oddProducts,covered u := by
    intro u hu
    change u∈([1,131978718976141,122596714608013,86146450587661,86145896177617,80784921744217,72667495208941,72667062076093,70367987107381,61299175726933,61298357828293,40391536395577] ++
      ([36333586956817,36333535232317,30649003275661,20195604054013,17035920164917,17035853220037,16497339872017,10427556104353,9083557654021,8517792401281,6674589778561,5213778052177] ++
      ([4258896200641,3956269874173,3710042229853,3337294889281,2524471241377,2270846231293,2199032677837,2199031119673,1099533727693,1099494588481,1031068510657,68719738873] ++
      ([16110701317,116917561,17325313,8662657,1048573,122596597690453,18166855428349,9083428238461,7933,127806193547761,927507011413,137441708029] ++
      ([68720857981,8318329609,5,100978020270065,85179600824585,85179266100185,82486699360085,52137780521765,45417788270105,42588962006405,33372948892805,26068890260885] ++
      ([21294481003205,19781349370865,18550211149265,16686474446405,12622356206885,11354231156465,10995163389185,10995155598365,5497668638465,5497472942405,5155342553285,343598694365] ++
      ([80553506585,584587805,86626565,43313285,5242865,90834277141745,45417141192305,39665,4637535057065,687208540145,343604289905,41591648045])))))):List ℕ) at hu
    simp only [List.mem_append] at hu
    rcases hu with h|h|h|h|h|h|h
    · exact rows0 u h
    · exact rows1 u h
    · exact rows2 u h
    · exact rows3 u h
    · exact rows4 u h
    · exact rows5 u h
    · exact rows6 u h
  have ysq : y^2<17000000^2 := Nat.pow_lt_pow_left cap (by decide)
  have low : 40422^2<y^2 := Nat.pow_lt_pow_left lo (by decide)
  have ge : 1≤65537^j := Nat.one_le_pow _ _ (by decide)
  have tcap : t≤144500000000000 := by
    have h := Nat.mul_le_mul_right t ge
    norm_num at ysq
    simp only [one_mul] at h
    omega
  have eq := Nat.prod_primeFactors_of_squarefree isfree
  have membership := product_mem (L:=bases) allowed (fun q hq=>(Nat.mem_primeFactors.mp hq).1.pos)
    (show (∏q∈t.primeFactors,q)≤144500000000000 by rw [eq];exact tcap)
  rw [productTable,eq] at membership
  have impossible := coverTable t membership j (List.mem_range.mpr jcap)
  dsimp only at impossible
  rw [show 2*(65537^j*t)-1=y^2 by omega] at impossible
  obtain ⟨v,vlo,vhi⟩ := impossible low ysq
  by_cases h : y≤v
  · exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left h 2)) vlo
  · exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left (show v+1≤y by omega) 2)) vhi

set_option maxHeartbeats 700000 in
/-- All primes reached by successive odd divisors of p+1 lie in the fixed table. The integer relation carried by each edge rules out the second repeated prime. -/
theorem reachablePrimesInTable {n y B C : ℕ} (candidates : List ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (known : ∀ t ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), t ∣ n)
    (gap : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → ¬q^2 ∣ n → q < 49468 →
      q ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ))
    (simple : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 65537 → r ≠ y → r≤C → ¬r^2 ∣ n)
    (ylo : 40422<y) (notPow : ∀k : ℕ,y+1≠2^k)
    (window : ∀ p : ℕ, p.Prime → 40422<p → p≤B → p%3=1 →
      (∀ q : ℕ, q.Prime → q≠2 → q∣p+1 → q ∈ [223,7933,19423] ++ 65537 :: candidates) →
      (∀ q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) → p∈candidates)
    (p : ℕ) (hp : p.Prime) (hdn : p∣n) (hodd : n.factorization p % 2 = 1)
    (lo : 40422 < p) (cap : p ≤ B) (scale : p≤C)
    (reach : ∃D b : ℕ, y*y+1+b=D*p ∧ b+2≤D ∧ (b+2=D → ∃k : ℕ,D=2^k)) : p∈candidates := by
  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let slots : List ℕ := [223,7933,19423]
  have coreData : ∀ t ∈ core, t.Prime ∧ t ≠ 2 ∧ t ≠ 65537 ∧ t ≤ 19423 := by
    intro t ht
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with h|h|h|h|h|h|h|h|h|h <;> subst t <;> norm_num

  have spent : ∀ r ∈ core, r ∉ slots → ∃ t ∈ core, r ∣ t+1 := by
    intro r hr free
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h <;> subst r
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


  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have cp {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) : r.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm)).symm
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have p2 : p ≠ 2 := by omega
    obtain ⟨D,b,form,margin,sharp⟩ := reach
    have next {q : ℕ} (hq : q.Prime) (q2 : q≠2) (d : q∣p+1) :
        ∃D' b' : ℕ, y*y+1+b'=D'*q ∧ b'+2≤D' ∧ (b'+2=D' → ∃k : ℕ,D'=2^k) :=
      successorInvariant (by omega) hq.pos
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hq q2 hp p2 d) d form margin sharp
    have distinct {q : ℕ} (hq : q.Prime) (q2 : q≠2) (d : q∣p+1) : q≠y := by
      rintro rfl
      obtain ⟨D',b',f,m,s⟩ := next hq q2 d
      exact noReturnToPartner (by omega) notPow f m s
    have shift (d : ℕ) (dc : d.Coprime 2) (hd : d ∣ p+1) : d ∣ n := by
      apply component_divisor hn hp hdn dc
      exact hd.trans (by simpa only [pow_one] using odd_multiple_factor (b:=p) (d:=1) hodd)
    have spentBy {r t : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (hz : r ≠ 65537) (ry : r ≠ y)
        (ht : t ∈ core) (dr : r ∣ p+1) (dt : r ∣ t+1) : False := by
      obtain ⟨pr,t2,tz,tlo⟩ := coreData t ht
      have htlt : t < p := by omega
      have rle := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hr h2 hp p2 dr
      have no := no_second_source hn hp hdn (by omega : p≠t) pr (known t ht) (simple t pr t2 tz (by omega) (by omega))
        ((cp hr h2).pow_left 2) (by rwa [add_comm]) (simple r hr h2 hz ry (by omega)) (d:=1)
        (by simpa only [pow_one] using dr)
      exact no hodd
    have res : p%3=1 := by
      have nonzero : ¬3 ∣ p := by
        intro h
        have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
        omega
      have nonneg : ¬3 ∣ p+1 := fun d => spentBy Nat.prime_three (by decide) (by decide) (by omega)
        (show 5 ∈ core by decide) d (by decide)
      omega
    apply window p hp lo cap res
    · intro q hq q2 div
      have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hq q2 hp p2 div
      have lt : q < p := by omega
      by_cases qz : q=65537
      · exact List.mem_append_right slots (List.mem_cons.mpr (Or.inl qz))
      have qy := distinct hq q2 div
      have sq := simple q hq q2 qz qy (by omega)
      have qn := shift q (cp hq q2) div
      by_cases qlow : q < 49468
      · have qc := gap q hq q2 qn sq qlow
        have slot : q ∈ slots := by
          by_contra no
          obtain ⟨t,ht,dt⟩ := spent q qc no
          exact spentBy hq q2 qz qy ht div dt
        exact List.mem_append_left (65537::candidates) slot
      · have simple : n.factorization q = 1 := by
          have ha := hq.factorization_pos_of_dvd hn0 qn
          have hb := mt (hq.pow_dvd_iff_le_factorization hn0).mpr sq
          omega
        have qq := ih q lt hq qn (by simp [simple]) (by omega) (by omega) (by omega) (next hq q2 div)
        exact List.mem_append_right slots (List.mem_cons_of_mem 65537 qq)
    · intro q hq q2 qz hd
      have qy := distinct hq q2 ((dvd_pow_self q (by decide : 2≠0)).trans hd)
      have qle := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hq q2 hp p2 ((dvd_pow_self q (by decide : 2≠0)).trans hd)
      exact simple q hq q2 qz qy (by omega) (shift (q^2) ((cp hq q2).pow_left 2) hd)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem excludeTwiceOddExponent {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (gap : ∀q : ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (simple : ∀r : ℕ,r.Prime → r≠2 → r≠65537 → r≠y → r≤(y^2+1)/2 → ¬r^2∣n)
    (yp : y.Prime) (yd : y∣n) (ylo : 40422<y) (cap : y<17000000)
 : n.factorization y%4≠2 := by
  intro phase
  let opts : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351,68718952447,68719738873,119721977887,119723583487,137437872127,141928988671,239447164927,274881314803,325863244831,325865498407,463740895231,515542442143,532373602687,549766863847,567712300543,834314167327,1031068510657,1099494588481,1099500093463,1099503239167,1099515821983,1099533727693,1099533854623,1262235776071,1262237019103,1303452979327,1855021114927,1915540342783,1978134937087,2199006445567,2199031119673,2199032677837,2270846231293,2524471241377,2606874264703,2606940764671,3337294889281,3710028077383,3710042229853,3956269874173,3956270102527,4124278611967,4124339537407,4258896200641,4258921712767,4259057737663,4398101036863,4398113619967,4398180729727,4541698404343,5213747286343,5213778052177,6674589778561,7662161135647,7662309277663,8517792401281,8518082981791,8796067856383,8796160130047,9083557654021,10097802027007,10097886208567,10097896152823,10427556104353,10427623834591,10427695949023,14839708646911,14839926038527,15324322285567,16497339872017,17035853220037,17035920164917,18166910517247,20195604054013,20195899905151,20195922280447,27570257275207,30649003275661,30649237372927,30649354287367,35184036545023,35184094183423,36333535232317,36333586956817,36333747604471,40391536395577,41709988235263,43073225293831,61298007075607,61298357828293,61299175726933,61299643920583,65989359488071,65989432598527,68144663854327,70367653662847,70367987107381,70368206127103,70368542818303,70368993732391,70369549481983,70369713815047,70369817919487,72667062076093,72667495208941,80783079724063,80784921744217,83420448834847,83420490962047,83422104469471,86145896177617,86146450587661,98894591664391,122596714608013,131978718976141,136286825887231,140735307325567,140738098997191,140738696310271,140739427633663,140740317144703]
  let cores : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let roots : List ℕ := [5,7933,1048573,8662657,17325313,116917561,16110701317,68719738873,1031068510657,1099494588481,1099533727693,2199031119673,2199032677837,2270846231293,2524471241377,3337294889281,3710042229853,3956269874173,4258896200641,5213778052177,6674589778561,8517792401281,9083557654021,10427556104353,16497339872017,17035853220037,17035920164917,20195604054013,30649003275661,36333535232317,36333586956817,40391536395577,61298357828293,61299175726933,70367987107381,72667062076093,72667495208941,80784921744217,86145896177617,86146450587661,122596714608013,131978718976141]
  let N := (y^2+1)/2
  let j := N.factorization 65537
  let t := N / 65537^j
  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have yo := yp.eq_two_or_odd.resolve_left (show y≠2 by omega)
  have squareMod : y^2%4=1 := by
    rw [Nat.pow_mod]
    rcases (show y%4=1 ∨ y%4=3 by omega) with h|h <;> rw [h]
  have hN : 2*N=y^2+1 := by dsimp [N]; omega
  have nOdd : ¬2∣N := by omega
  have nPos : 0<N := by omega
  have nDiv : N∣y^2+1 := hN ▸ dvd_mul_left N 2
  have ysq := Nat.pow_lt_pow_left cap (by decide : 2≠0)
  have nBound : N≤144500000000000 := by norm_num at ysq; clear * - hN ysq; omega
  have seed {q : ℕ} (d : q∣N) : ∃D b : ℕ, y*y+1+b=D*q ∧ b+2≤D ∧ (b+2=D → ∃k : ℕ,D=2^k) := by
    obtain ⟨k,hk⟩ := d
    have kpos : 0<k := Nat.pos_of_ne_zero (fun e => nPos.ne' (by simpa only [e,mul_zero] using hk))
    refine ⟨2*k,0,?_,by omega,fun e=>⟨1,by omega⟩⟩
    calc
      _ = 2*N := by simpa only [add_zero,pow_two] using hN.symm
      _ = _ := by rw [hk]; ring
  have cp {q : ℕ} (pr : q.Prime) (q2 : q≠2) : q.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun div => q2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp div).symm)).symm
  have force {d : ℕ} (hc : d.Coprime 2) (div : d∣N) : d∣n :=
    component_divisor hn yp yd hc (div.trans (nDiv.trans (odd_multiple_factor (b:=y) (d:=2) phase)))
  have impossibleSmall (q : ℕ) (pr : q.Prime) (q2 : q≠2) (qz : q≠65537) (qy : q≠y)
      (small : q<49468) (outside : q∉cores) (d : q∣N) : False :=
    outside (gap q pr q2 (force (cp pr q2) d) (simple q pr q2 qz qy (Nat.le_of_dvd nPos d)) small)
  have no17 : y≠131071 := by
    rintro rfl
    exact impossibleSmall 13 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have no19 : y≠524287 := by
    rintro rfl
    exact impossibleSmall 149 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have nonM := notMersenneInRange yp ylo cap no17 no19
  have notY {q : ℕ} (dq : q∣N) : q≠y := by
    rintro rfl
    obtain ⟨D,b,f,m,e⟩ := seed dq
    exact noReturnToPartner (by omega) nonM f m e
  have tN : t∣N := Nat.ordCompl_dvd N 65537
  have tz : ¬65537∣t := Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 65537) nPos.ne'
  have zform : 65537^j*t=N := Nat.ordProj_mul_ordCompl_eq_self N 65537
  have jcap : j<3 := by
    by_contra! le
    have big : (65537:ℕ)^3≤65537^j := Nat.pow_le_pow_right (by decide) le
    have lim := Nat.le_of_dvd nPos (show 65537^j∣N from ⟨t,zform.symm⟩)
    norm_num at big
    clear * - big lim nBound
    omega
  have squarefree : Squarefree t := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q pr dv
    have dt := (dvd_mul_right q q).trans dv
    have dN := dt.trans tN
    have q2 : q≠2 := by rintro rfl; exact nOdd dN
    have qz : q≠65537 := by rintro rfl; exact tz dt
    exact simple q pr q2 qz (notY dN) (Nat.le_of_dvd nPos dN) (force ((cp pr q2).pow_left 2) (by simpa only [pow_two] using dv.trans tN))
  have onlyRoots (q : ℕ) (hq : q∈t.primeFactors) : q∈roots := by
    obtain ⟨pr,dt,_⟩ := Nat.mem_primeFactors.mp hq
    have dN := dt.trans tN
    have q2 : q≠2 := by rintro rfl; exact nOdd dN
    have qz : q≠65537 := by rintro rfl; exact tz dt
    have qn := force (cp pr q2) dN
    have nsq := simple q pr q2 qz (notY dN) (Nat.le_of_dvd nPos dN)
    have catalog : q∈cores++opts := by
      by_cases small : q<49468
      · exact List.mem_append_left opts (gap q pr q2 qn nsq small)
      have vpos := pr.factorization_pos_of_dvd hn0 qn
      have vlim := mt (pr.pow_dvd_iff_le_factorization hn0).mpr nsq
      have val : n.factorization q=1 := by omega
      have hqle := (Nat.le_of_dvd nPos dN).trans nBound
      exact List.mem_append_right cores (reachablePrimesInTable (C:=N) opts hn known gap simple ylo nonM squarePrimeWindow q pr qn
        (by simp [val]) (by omega) hqle (Nat.le_of_dvd nPos dN) (seed dN))
    have four : q%4=1 := by
      let primeFact : Fact q.Prime := ⟨pr⟩
      have zero : ((y^2+1:ℕ):ZMod q)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (dN.trans nDiv)
      push_cast at zero
      have mod := ZMod.mod_four_ne_three_of_sq_eq_neg_one (show (y:ZMod q)^2 = -1 by linear_combination zero)
      have odd := pr.eq_two_or_odd.resolve_left q2
      omega
    exact (show ∀r∈cores++opts,r%4=1 → r∈roots by decide) q catalog four
  exact squareProductExclusion y t j ylo cap (by rw [zform,hN]) jcap squarefree onlyRoots

theorem thirdRepeaterFromSquare {n y : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (hy : y∈S)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (gap : ∀q : ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (lo : 40422<y) (cap : y<17000000) (phase : n.factorization y%4=2) :
    ∃r∈S, r≠65537 ∧ r≠y ∧ 2*r≤y^2+1 := by
  by_contra missing
  have simple (r : ℕ) (pr : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y)
      (size : r≤(y^2+1)/2) (sq : r^2∣n) : False :=
    missing ⟨r,(hS r).mpr ⟨pr,r2,sq⟩,rz,ry,by omega⟩
  have yd := (hS y).mp hy
  exact excludeTwiceOddExponent hn known gap simple yd.1
    ((dvd_pow_self y (by decide : 2≠0)).trans yd.2.2) lo cap phase

end SquareComponent

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    padicValNat 2 n % 32 = 16 →
    65537 ^ 16 ∣ n → (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    (∀ d ∈ ([3,7,17,31,41,43] : List ℕ), ¬ d ∣ padicValNat 2 n / 16) →
    (∏ z ∈ S.erase 65537, (1 + 5 / (z : ℚ))) ≤ 5001/5000 / (1 + 5/(65537:ℚ)) →
    ∀ y ∈ S, y ≠ 65537 → S = {65537,y} →
    40423 ≤ y → y < 17000000 → (y % 3 = 2 → y < 8500000) →
    4 ∣ n.factorization y → y ∉ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) →
    (350000 ≤ y → ∃ p ∈ n.primeFactors, ∃ m ∈ ([2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ), p+1=m*y) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    padicValNat 2 n % 32 = 16 →
    65537 ^ 16 ∣ n → (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    (∀ d ∈ ([3,7,17,31,41,43] : List ℕ), ¬ d ∣ padicValNat 2 n / 16) →
    (∏ z ∈ S.erase 65537, (1 + 5 / (z : ℚ))) ≤ 5001/5000 / (1 + 5/(65537:ℚ)) →
    3 ≤ S.card → S.card ≤ 121 →
    (1:ℚ)/1000000000 < (∑ p ∈ S.erase 65537, 1/(p:ℚ)) →
    (∃ p ∈ S, p ≠ 65537 ∧ 40423 ≤ p ∧ p < 1000000000*(S.card-1) ∧ p < 120000000000) →
    (∀ y ∈ S, y ≠ 65537 → y < 17000000 → n.factorization y % 4 = 2 →
      ∃ r ∈ S, r ≠ 65537 ∧ r ≠ y ∧ 2*r ≤ y^2+1) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hadm hweight h4 h3 h5 h7 h19 hres h16 hnot32 h31 h223 h607
    h3967 h48 hthin hge h8191 h7933 h19423 hgap hm4 hpow he oddcof budget card upper mass witness prior
  specialize hA n hn hns S hS hadm hweight h4 h3 h5 h7 h19 hres h16 hnot32 h31 h223 h607
    h3967 h48 hthin hge h8191 h7933 h19423 hgap hm4 hpow he oddcof budget
  specialize hB n hn hns S hS hadm hweight h4 h3 h5 h7 h19 hres h16 hnot32 h31 h223 h607
    h3967 h48 hthin hge h8191 h7933 h19423 hgap hm4 hpow he oddcof budget
  have hz := (hS 65537).mpr ⟨by norm_num,by decide,Nat.pow_dvd_of_le_of_pow_dvd (by decide : 2≤16) hpow⟩
  have known : ∀t∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),t∣n := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have narrow (q : ℕ) (pr : q.Prime) (q2 : q≠2) (dn : q∣n) (sq : ¬q^2∣n) (lo : q<49468) :
      q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using (hgap q pr dn sq lo).resolve_left q2
  have squareForce (y : ℕ) (hy : y∈S) (yz : y≠65537) (cap : y<17000000)
      (phase : n.factorization y%4=2) : ∃r∈S,r≠65537 ∧ r≠y ∧ 2*r≤y^2+1 := by
    have yd := (hS y).mp hy
    have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052.otherPrimeFloor hz hy yz yd.1.pos hthin
    have yodd := yd.1.eq_two_or_odd.resolve_left yd.2.1
    exact SquareComponent.thirdRepeaterFromSquare hn hS hy known narrow (by clear * - floor yodd; omega) cap phase
  by_cases pair : S.card=2
  · obtain ⟨y,hy,yz,ylo,_,_⟩ := witness
    have count : (S.erase 65537).card=1 := by rw [Finset.card_erase_of_mem hz,pair]
    obtain ⟨u,eq⟩ := Finset.card_eq_one.mp count
    have member := Finset.mem_erase.mpr ⟨yz,hy⟩
    rw [eq,Finset.mem_singleton] at member
    subst u
    have exactSet : S={65537,y} := by rw [←Finset.insert_erase hz,eq]
    obtain ⟨ub,mod⟩ := Partner.partnerByResidue hn hS hz known h48 hgap pair hy yz
    have proved := prior pair y hy
    have notTwo : n.factorization y%4≠2 := by
      intro phase
      obtain ⟨r,hr,rz,ry,_⟩ := squareForce y hy yz ub phase
      rw [exactSet,Finset.mem_insert,Finset.mem_singleton] at hr
      exact hr.elim rz ry
    have evenY := Nat.even_iff.mp proved.1
    have four : 4 ∣ n.factorization y := by clear * - notTwo evenY; omega
    refine (hA y hy yz exactSet ylo ub mod four proved.2.2 ?_).trans (le_max_left _ _)
    intro large
    obtain ⟨p,hp,m,hm,eq⟩ := Partner.forcedDyadicPrime hn hS hz known h48 hgap pair hy yz large
    refine ⟨p,hp,m,?_,eq⟩
    rcases List.mem_cons.mp hm with hm|hm
    · subst m
      rw [one_mul] at eq
      have po := (Nat.mem_primeFactors.mp hp).1.eq_two_or_odd
      have yd := (hS y).mp hy
      have yo := yd.1.eq_two_or_odd.resolve_left yd.2.1
      clear * - po yo eq large
      omega
    · exact hm
  · have atLeast : 3≤S.card := by clear * - card pair; omega
    exact (hB atLeast upper mass witness squareForce).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
