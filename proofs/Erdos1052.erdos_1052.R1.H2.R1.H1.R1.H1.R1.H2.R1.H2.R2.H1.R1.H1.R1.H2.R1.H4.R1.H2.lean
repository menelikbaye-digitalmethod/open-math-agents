import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1

/-! Quantitative terminal and predecessor sizes for the pure Fermat-source case. -/

namespace OMA.Thirteen43ResidualPhases
open Finset
abbrev permitted (x : ℕ) := x.Prime ∧ x∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)

end OMA.Thirteen43ResidualPhases
namespace OMA.Thirteen43Odd
open Finset
abbrev residual (a k q : ℕ) (V : Finset ℕ) :=
  (2^a+1)*2^20*(∏r∈V,(r+1)) = 2^(a+1)*(3^k*q)*(∏r∈V,r)

theorem member_of_seed {a k q r : ℕ} {V : Finset ℕ} (qp : q.Prime)
    (pr : ∀p∈V,p.Prime) (eqn : residual a k q V) (rp : r.Prime)
    (r2 : r≠2) (r3 : r≠3) (rq : r≠q) (seed : r∣2^a+1) : r∈V := by
  have all : r∣(2^a+1)*2^20*(∏p∈V,(p+1)) := (seed.mul_right _).mul_right _
  rw [eqn] at all
  rcases rp.dvd_mul.mp all with pot|prod
  · rcases rp.dvd_mul.mp pot with two|odd
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow two))).elim
    rcases rp.dvd_mul.mp odd with three|sup
    · exact (r3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp (rp.dvd_of_dvd_pow three))).elim
    · exact (rq ((Nat.prime_dvd_prime_iff_eq rp qp).mp sup)).elim
  · obtain ⟨p,hp,div⟩ := rp.prime.exists_mem_finset_dvd prod
    exact ((Nat.prime_dvd_prime_iff_eq rp (pr p hp)).mp div).symm ▸ hp

private theorem excluded_rhs {n k q r : ℕ} {S : Finset ℕ} (qp : q.Prime) (pr : ∀p∈S,p.Prime)
    (rp : r.Prime) (r2 : r≠2) (r3 : r≠3) (rq : r≠q) (rm : r∉S) :
    ¬r∣2^n*(3^k*q)*(∏p∈S,p) := by
  intro all
  rcases rp.dvd_mul.mp all with pot|prod
  · rcases rp.dvd_mul.mp pot with two|odd
    · exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow two))
    rcases rp.dvd_mul.mp odd with three|sup
    · exact r3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp (rp.dvd_of_dvd_pow three))
    · exact rq ((Nat.prime_dvd_prime_iff_eq rp qp).mp sup)
  · obtain ⟨p,hp,div⟩ := rp.prime.exists_mem_finset_dvd prod
    exact rm (((Nat.prime_dvd_prime_iff_eq rp (pr p hp)).mp div).symm ▸ hp)

theorem seed_terminal {a k q r : ℕ} {V : Finset ℕ} (qp : q.Prime) (pr : ∀p∈V,p.Prime)
    (eqn : residual a k q V) (rp : r.Prime) (r2 : r≠2) (r3 : r≠3) (rq : r≠q)
    (seed : r∣2^a+1) : r∈V ∧ ¬r^2∣2^a+1 ∧ ∀v∈V,¬r∣v+1 := by
  have rm := member_of_seed qp pr eqn rp r2 r3 rq seed
  let B := (2^a+1)/r
  have val : r*B=2^a+1 := Nat.mul_div_cancel' seed
  have den : r*(∏p∈V.erase r,p)=∏p∈V,p := Finset.mul_prod_erase V (fun x:ℕ => x) rm
  have cut : B*2^20*(∏p∈V,(p+1))=2^(a+1)*(3^k*q)*(∏p∈V.erase r,p) := by
    apply Nat.eq_of_mul_eq_mul_left rp.pos
    calc
      r*(B*2^20*(∏p∈V,(p+1))) = (r*B)*2^20*(∏p∈V,(p+1)) := by ring
      _ = (2^a+1)*2^20*(∏p∈V,(p+1)) := by rw [val]
      _ = 2^(a+1)*(3^k*q)*(∏p∈V,p) := eqn
      _ = r*(2^(a+1)*(3^k*q)*(∏p∈V.erase r,p)) := by rw [←den];ring
  have off := excluded_rhs (n:=a+1) (k:=k) qp (fun p m => pr p (mem_of_mem_erase m))
    rp r2 r3 rq (notMem_erase r V)
  refine ⟨rm,?_,?_⟩
  · intro sq
    have canc : r*r∣r*B := by simpa only [val,pow_two] using sq
    have d := Nat.dvd_of_mul_dvd_mul_left rp.pos canc
    exact off (cut ▸ (d.mul_right _).mul_right _)
  · intro v vm div
    have d := div.trans (Finset.dvd_prod_of_mem (fun p:ℕ=>p+1) vm)
    exact off (cut ▸ dvd_mul_of_dvd_right d _)

theorem fermat_factor_form {a k r : ℕ} (k3 : 3≤k) (exp : a=2^k)
    (rp : r.Prime) (r2 : r≠2) (seed : r∣2^a+1) :
    orderOf (2:ZMod r)=2*a ∧ 4*a∣r-1 := by
  have : Fact r.Prime := ⟨rp⟩
  have two : (2:ZMod r)≠0 := by
    intro h
    have dv := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast h)
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)
  have z : (2:ZMod r)^a+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr seed
  have minus : (2:ZMod r)^a= -1 := by linear_combination z
  have apos : 0<a := exp ▸ pow_pos (by decide) _
  have ord : orderOf (2:ZMod r)=2*a := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
    · rw [Nat.mul_comm 2 a,pow_mul,minus];norm_num
    · intro p pp dv
      have div : p∣2 := by
        rcases pp.dvd_mul.mp dv with yes|da
        · exact yes
        · exact pp.dvd_of_dvd_pow (exp ▸ da)
      have peq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp div
      subst p
      rw [Nat.mul_div_cancel_left a (by decide : 0<2)]
      intro one
      exact two (by simpa only [one,one_add_one_eq_two] using z)
  have ordvd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (a:=2) two)
  rw [ord] at ordvd
  have eigh : 8∣a := exp ▸ pow_dvd_pow 2 k3
  have eight : 8∣r-1 := (eigh.trans (dvd_mul_left a 2)).trans ordvd
  have lo := rp.two_le
  have r8 : r%8=1 := by omega
  obtain ⟨x,ex⟩ := (ZMod.exists_sq_eq_two_iff r2).mpr (.inl r8)
  have x0 : x≠0 := by rintro rfl;exact two (by simpa using ex)
  have even : 2*((r-1)/2)=r-1 := by omega
  have root : (2:ZMod r)^((r-1)/2)=1 := by
    rw [ex,←pow_two,←pow_mul,even]
    exact ZMod.pow_card_sub_one_eq_one x0
  have half := orderOf_dvd_of_pow_eq_one root
  rw [ord] at half
  have doubled := Nat.mul_dvd_mul_left 2 half
  rw [even,show 2*(2*a)=4*a by ring] at doubled
  exact ⟨ord,doubled⟩
end OMA.Thirteen43Odd

section
/- Exact odd-prime accounting for the pure Fermat case of the registered
257 balance. Each ordinary source is squarefree and is absent from all shifts. -/
namespace OMA.FermatBudget257
open Finset Thirteen43Odd Thirteen43ResidualPhases

private theorem factor_balance {D n j q : ℕ} {V : Finset ℕ} (qp : q.Prime)
    (pr : ∀p∈V,p.Prime)
    (bal : D*(∏r∈V,(r+1))=2^n*(3^j*q)*(∏r∈V,r)) (c : ℕ) (c2 : c≠2) :
    D.factorization c+(∑r∈V,(r+1).factorization c) =
      (if 3=c then j else 0)+(if q=c then 1 else 0)+(if c∈V then 1 else 0) := by
  have den : (∏r∈V,r)≠0 := (prod_pos (fun r m => (pr r m).pos)).ne'
  have num : (∏r∈V,(r+1))≠0 := (prod_pos (fun r _ => Nat.succ_pos r)).ne'
  have low : 0<2^n*(3^j*q)*(∏r∈V,r) := by have := qp.pos;positivity
  rw [←bal] at low
  have nz := (Nat.pos_of_mul_pos_right low).ne'
  have f := congrArg Nat.factorization bal
  rw [Nat.factorization_mul nz num,Nat.factorization_mul (a:=2^n*(3^j*q)) (by have := qp.pos;positivity) den,
    Nat.factorization_mul (a:=2^n) (by positivity) (by have := qp.pos;positivity),
    Nat.factorization_mul (a:=3^j) (by positivity) qp.ne_zero,qp.factorization,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
    Nat.factorization_prod (g:=fun r:ℕ=>r+1) (fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_prod (g:=fun r:ℕ=>r) (fun r m => (pr r m).ne_zero)] at f
  have values := congrArg (fun F : ℕ →₀ ℕ => F c) f
  have simple : (∑r∈V,r.factorization c)=if c∈V then 1 else 0 := by
    calc (∑r∈V,r.factorization c) = ∑r∈V, (if r=c then 1 else 0) := by
          apply sum_congr rfl
          intro r m
          rw [(pr r m).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,simple,
    Ne.symm c2,if_false,zero_add] using values

theorem ledger {a : ℕ} {W : Finset ℕ} (low : 19≤a)
    (pr : ∀r∈W,permitted r) (bal : residual a 7 257 W) {c : ℕ} (c2 : c≠2) :
    (2^a+1).factorization c+(∑r∈W,(r+1).factorization c) =
      (if 3=c then 7 else 0)+(if 257=c then 1 else 0)+(if c∈W then 1 else 0) := by
  have eqn : (2^a+1)*(∏r∈W,(r+1))=2^(a-19)*(3^7*257)*(∏r∈W,r) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2^20)
    calc
      _ = (2^a+1)*2^20*(∏r∈W,(r+1)) := by ring
      _ = _ := bal
      _ = _ := by rw [show a+1=(a-19)+20 by omega,pow_add];ring
  exact factor_balance (by decide +kernel : Nat.Prime 257) (fun r m=>(pr r m).1) eqn c c2

theorem ordinary {W : Finset ℕ} (pr : ∀r∈W,permitted r) {r : ℕ} (mem : r∈W) :
    19<r ∧ r.Prime ∧ r≠2 ∧ r≠3 ∧ r≠257 := by
  have bound : ∀r:Fin 20,¬permitted r.val := by decide +kernel
  have hi : 19<r := by
    by_contra! le
    exact bound ⟨r,by omega⟩ (pr r mem)
  exact ⟨hi,(pr r mem).1,by omega,by omega,fun same=>(pr _ mem).2 (by simp [same])⟩

theorem supported {a : ℕ} {W : Finset ℕ} (low : 19≤a) (pr : ∀r∈W,permitted r)
    (bal : residual a 7 257 W) {p c : ℕ} (pm : p∈W) (cp : c.Prime) (c2 : c≠2)
    (c3 : c≠3) (cq : c≠257) (dvd : c∣p+1) : c∈W := by
  by_contra off
  have l := ledger low pr bal c2
  simp only [if_neg c3.symm,if_neg cq.symm,if_neg off,zero_add] at l
  have pos : 0<(p+1).factorization c := cp.factorization_pos_of_dvd (Nat.succ_ne_zero p) dvd
  have cap := single_le_sum (f:=fun n:ℕ=>(n+1).factorization c) (fun _ _=>Nat.zero_le _) pm
  omega

theorem unique {a : ℕ} {W : Finset ℕ} (low : 19≤a) (pr : ∀r∈W,permitted r)
    (bal : residual a 7 257 W) {p q c : ℕ} (cm : c∈W) (pm : p∈W) (qm : q∈W)
    (one : c∣p+1) (two : c∣q+1) : p=q := by
  by_contra ne
  obtain ⟨_,cp,c2,c3,cq⟩ := ordinary pr cm
  have l := ledger low pr bal c2
  simp only [if_neg c3.symm,if_neg cq.symm,if_pos cm,zero_add] at l
  have pos : 0<(p+1).factorization c := cp.factorization_pos_of_dvd (Nat.succ_ne_zero p) one
  have pos' : 0<(q+1).factorization c := cp.factorization_pos_of_dvd (Nat.succ_ne_zero q) two
  have cap := single_le_sum (f:=fun n:ℕ=>(n+1).factorization c) (fun _ _=>Nat.zero_le _)
    (mem_erase.mpr ⟨Ne.symm ne,qm⟩ : q∈W.erase p)
  have rem := sum_erase_add W (fun n:ℕ=>(n+1).factorization c) pm
  omega

theorem paid_count {a : ℕ} {W : Finset ℕ} (low : 19≤a) (pr : ∀r∈W,permitted r)
    (bal : residual a 7 257 W) :
    (W.filter (fun r=>3∣r+1 ∨ 257∣r+1)).card ≤ 8 := by
  have count {c : ℕ} (cp : c.Prime) (c2 : c≠2) (off : c∉W) :
      (W.filter (fun r=>c∣r+1)).card ≤ (if 3=c then 7 else 0)+(if 257=c then 1 else 0) := by
    have l := ledger low pr bal c2
    simp only [if_neg off,add_zero] at l
    calc
      _ = ∑r∈W.filter (fun r=>c∣r+1),1 := by simp
      _ ≤ ∑r∈W.filter (fun r=>c∣r+1),(r+1).factorization c := sum_le_sum
        (fun r m=>cp.factorization_pos_of_dvd (Nat.succ_ne_zero r) (mem_filter.mp m).2)
      _ ≤ ∑r∈W,(r+1).factorization c :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>Nat.zero_le _)
      _ ≤ _ := by omega
  have h3 := count Nat.prime_three (by decide) (fun m=>(pr _ m).2 (by decide))
  have hq := count (by decide +kernel : Nat.Prime 257) (by decide) (fun m=>(pr _ m).2 (by decide))
  rw [filter_or]
  exact (card_union_le ..).trans (Nat.add_le_add h3 hq)

set_option maxHeartbeats 1500000 in
theorem sources {k a : ℕ} {W : Finset ℕ} (k4 : 4≤k) (shape : a=2^k)
    (pr : ∀r∈W,permitted r) (bal : residual a 7 257 W) :
    (∀r∈(2^a+1).primeFactors,r∈W ∧ 4*a∣r-1 ∧ ¬r^2∣2^a+1 ∧ ∀v∈W,¬r∣v+1) ∧
    (∏r∈(2^a+1).primeFactors,r)=2^a+1 := by
  have apos : 0<a := shape ▸ pow_pos (by decide) _
  have sixteen : 16∣a := shape ▸ pow_dvd_pow 2 k4
  obtain ⟨m,mv⟩ := sixteen
  have even3 : 2^a≡1 [MOD 3] := by rw [mv,pow_mul];simpa only [one_pow] using (by decide : 2^16≡1 [MOD 3]).pow m
  have even257 : 2^a≡1 [MOD 257] := by rw [mv,pow_mul];simpa only [one_pow] using (by decide : 2^16≡1 [MOD 257]).pow m
  change 2^a%3=1%3 at even3
  change 2^a%257=1%257 at even257
  have no2 : ¬2∣2^a+1 := by
    intro d
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 apos.ne')).mp d)
  have no3 : ¬3∣2^a+1 := by
    intro div
    have v := Nat.mod_eq_zero_of_dvd div
    rw [Nat.add_mod,even3] at v
    norm_num at v
  have no257 : ¬257∣2^a+1 := by
    intro div
    have v := Nat.mod_eq_zero_of_dvd div
    rw [Nat.add_mod,even257] at v
    norm_num at v
  have data {p : ℕ} (pm : p∈(2^a+1).primeFactors) :
      p∈W ∧ 4*a∣p-1 ∧ ¬p^2∣2^a+1 ∧ ∀v∈W,¬p∣v+1 := by
    have ⟨pp,sd,_⟩ := Nat.mem_primeFactors.mp pm
    have p2 : p≠2 := fun same=>no2 (same ▸ sd)
    have p3 : p≠3 := fun same=>no3 (same ▸ sd)
    have pq : p≠257 := fun same=>no257 (same ▸ sd)
    have v := seed_terminal (by decide +kernel : Nat.Prime 257) (fun p x=>(pr p x).1) bal pp p2 p3 pq sd
    exact ⟨v.1,(fermat_factor_form (by omega) shape pp p2 sd).2,v.2⟩
  refine ⟨fun _ m=>data m,?_⟩
  apply Nat.prod_primeFactors_of_squarefree
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro r rp sq
  have dv : r∣2^a+1 := (dvd_mul_right r r).trans sq
  have rm : r∈(2^a+1).primeFactors := Nat.mem_primeFactors.mpr ⟨rp,dv,by positivity⟩
  exact (data rm).2.2.1 (by simpa only [pow_two] using sq)

end OMA.FermatBudget257
end

section
/- A Fermat prime divisor is the largest actual vertex. The number of its
fellow source divisors is controlled by the eight exceptional charges and
distinct Mersenne prime exponents below its binary logarithm. -/
namespace OMA.FermatBudget257
open Finset Thirteen43Odd Thirteen43ResidualPhases

def exponents (L : ℕ) := (range (L+1)).filter fun h=>5≤h ∧ h.Prime ∧ (2^h-1).Prime

def actualExponents (W : Finset ℕ) (L : ℕ) := (exponents L).filter fun h=>2^h-1∈W

private theorem leaf_count {L : ℕ} {W : Finset ℕ} (lp : 0<L) (pr : ∀r∈W,permitted r)
    (bound : ∀r∈W,r≤2^L) (Y : Finset ℕ) (ydef : ∀r,r∈Y ↔ r∈W ∧ ∃h:ℕ,r+1=2^h) :
    Y.card≤(actualExponents W L).card := by
  classical
  let h (r : ℕ) := if m:r∈Y then ((ydef r).mp m).2.choose else 0
  have form (r : ℕ) (m : r∈Y) : r+1=2^(h r) := by
    simpa only [h,dif_pos m] using ((ydef r).mp m).2.choose_spec
  apply card_le_card_of_injOn h
  · intro r m
    have rm := ((ydef r).mp m).1
    obtain ⟨lower,rp,_,_,_⟩ := ordinary pr rm
    have f := form r m
    have five : 5≤h r := by
      by_contra! le
      have x := Nat.pow_le_pow_right (by decide : 0<2) (show h r≤4 by omega)
      omega
    have top : h r≤L := by
      by_contra! small
      have x := Nat.pow_le_pow_right (by decide : 0<2) (show L+1≤h r by omega)
      rw [pow_succ] at x
      have lim := bound r rm
      have base := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤L by omega)
      omega
    have mer : (2^(h r)-1).Prime := by rw [←f,Nat.add_sub_cancel];exact rp
    have hp := (Nat.prime_of_pow_sub_one_prime (by omega : h r≠1) mer).2
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),five,hp,mer⟩,?_⟩
    rwa [←f,Nat.add_sub_cancel]
  · intro r rm s sm same
    have re := form r rm
    have se := form s sm
    rw [same] at re
    omega

/-- At a binary height cutoff, each source on the boundary requires one
exceptional charge or a different actual Mersenne root below the cutoff. -/
theorem frontier_count {a L : ℕ} {W A : Finset ℕ} (low : 19≤a) (lp : 0<L)
    (pr : ∀r∈W,permitted r) (bal : residual a 7 257 W)
    (active : ∀r∈A,r∈W ∧ r≤2^L) (boundary : ∀r∈A,∀v∈W,v≤2^L → ¬r∣v+1) :
    A.card≤8+(actualExponents W L).card := by
  classical
  let V := W.filter fun r=>r≤2^L
  let X := V.filter fun p=>3∣p+1 ∨ 257∣p+1
  let Y := V.filter fun p=>∃h:ℕ,p+1=2^h
  let C := V\(X∪Y)
  have vsub : V⊆W := filter_subset .. 
  have asub : A⊆V := fun _ m=>mem_filter.mpr (active _ m)
  have xy : X∪Y⊆V := union_subset (filter_subset ..) (filter_subset ..)
  have child (p : ℕ) (pm : p∈C) : ∃c∈V\A,c∣p+1 := by
    have wm := (mem_sdiff.mp pm).1
    have off := (mem_sdiff.mp pm).2
    have no (h : 3∣p+1 ∨ 257∣p+1) : False := off (mem_union_left Y (mem_filter.mpr ⟨wm,h⟩))
    obtain ⟨h,b,od,sv⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
    change p+1=2^h*b at sv
    have bn : b≠1 := by
      rintro rfl
      exact off (mem_union_right X (mem_filter.mpr ⟨wm,h,by simpa using sv⟩))
    obtain ⟨c,cp,cd⟩ := Nat.exists_prime_and_dvd bn
    have c2 : c≠2 := by rintro rfl;obtain ⟨i,hi⟩ := od;omega
    have dv : c∣p+1 := cd.trans (sv ▸ dvd_mul_left b _)
    have c3 : c≠3 := fun eq=>no (.inl (eq ▸ dv))
    have cq : c≠257 := fun eq=>no (.inr (eq ▸ dv))
    have wp := vsub wm
    have member := supported low pr bal wp cp c2 c3 cq dv
    obtain ⟨_,pp,p2,_,_⟩ := ordinary pr wp
    have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le cp c2 pp p2 dv
    have pos := cp.two_le
    have top : p≤2^L := (mem_filter.mp wm).2
    have small : c∈V := mem_filter.mpr ⟨member,by omega⟩
    have ns : c∉A := fun m=>boundary c m p wp top dv
    exact ⟨c,mem_sdiff.mpr ⟨small,ns⟩,dv⟩
  let f (p : ℕ) := if m:p∈C then (child p m).choose else 0
  have pick (p : ℕ) (m : p∈C) : f p∈V\A ∧ f p∣p+1 := by
    simpa only [f,dif_pos m] using (child p m).choose_spec
  have inject : C.card≤(V\A).card := by
    apply card_le_card_of_injOn f (fun p m=>(pick p m).1)
    intro p pm q qm same
    have qv := (pick q qm).2
    rw [←same] at qv
    exact unique low pr bal (vsub (mem_sdiff.mp (pick p pm).1).1) (vsub (mem_sdiff.mp pm).1) (vsub (mem_sdiff.mp qm).1) (pick p pm).2 qv
  change (V\(X∪Y)).card≤(V\A).card at inject
  rw [card_sdiff_of_subset xy,card_sdiff_of_subset asub] at inject
  have aa := card_le_card asub
  have bb := card_le_card xy
  have cost : X.card≤8 := (card_le_card (show X⊆W.filter (fun p=>3∣p+1 ∨ 257∣p+1) from
    fun p m=>mem_filter.mpr ⟨vsub (mem_filter.mp m).1,(mem_filter.mp m).2⟩)).trans (paid_count low pr bal)
  have bound : ∀r∈V,r≤2^L := fun _ m=>(mem_filter.mp m).2
  have smallRoots := leaf_count lp (fun r m=>pr r (vsub m)) bound Y (fun _=>mem_filter)
  have incl : actualExponents V L⊆actualExponents W L := fun h m=>
    mem_filter.mpr ⟨(mem_filter.mp m).1,vsub (mem_filter.mp m).2⟩
  have leaves := smallRoots.trans (card_le_card incl)
  have cover := card_union_le X Y
  change A.card≤_
  omega

/-- Distribution of all small Fermat source factors in the unmodified solution. -/
theorem local_root_count {a k L : ℕ} {W : Finset ℕ} (low : 19≤a) (k4 : 4≤k) (shape : a=2^k)
    (lp : 0<L) (pr : ∀r∈W,permitted r) (bal : residual a 7 257 W) :
    ((2^a+1).primeFactors.filter (fun r=>r≤2^L)).card ≤ 8+(actualExponents W L).card := by
  have src := (sources k4 shape pr bal).1
  apply frontier_count low lp pr bal
  · intro r m
    exact ⟨(src _ (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩
  · intro r m v vm _
    exact (src _ (mem_filter.mp m).1).2.2.2 v vm

theorem count_sources {a k L : ℕ} {W : Finset ℕ} (low : 19≤a) (k4 : 4≤k) (shape : a=2^k)
    (lp : 0<L) (pr : ∀r∈W,permitted r) (bal : residual a 7 257 W)
    (cap : ∀r∈(2^a+1).primeFactors,r≤2^L) :
    (2^a+1).primeFactors.card ≤ 8+(exponents L).card := by
  have left := local_root_count low k4 shape lp pr bal
  rw [filter_eq_self.mpr cap] at left
  exact left.trans (Nat.add_le_add_left (card_le_card (filter_subset ..)) 8)

/-- The actual squarefree Fermat source turns the combinatorial bound into
a lower bound for its largest prime factor. -/
theorem index_bound {a k L : ℕ} {W : Finset ℕ} (low : 19≤a) (k4 : 4≤k) (shape : a=2^k)
    (lp : 0<L) (pr : ∀r∈W,permitted r) (bal : residual a 7 257 W)
    (cap : ∀r∈(2^a+1).primeFactors,r≤2^L) :
    a < L*(8+(exponents L).card) := by
  have num := count_sources low k4 shape lp pr bal cap
  have prod := (sources k4 shape pr bal).2
  have bound : (∏r∈(2^a+1).primeFactors,r) ≤ ∏_∈(2^a+1).primeFactors,2^L :=
    prod_le_prod' (fun r m=>cap r m)
  rw [prod,prod_const,←pow_mul] at bound
  have high : a<L*(2^a+1).primeFactors.card := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  exact high.trans_le (Nat.mul_le_mul_left L num)

end OMA.FermatBudget257
end

section
/- The price in distinct Mersenne roots gives a uniform, doubly exponential
lower bound in k for one actual prime factor of the kth Fermat number. -/
namespace OMA.FermatBudget257
open Finset Thirteen43Odd Thirteen43ResidualPhases

theorem odd_exponent_count (L : ℕ) : (exponents L).card≤L/2 := by
  classical
  calc
    _ ≤ (range (L/2)).card := by
      apply card_le_card_of_injOn (fun h:ℕ=>h/2-1)
      · intro h mem
        obtain ⟨bound,large,_⟩ := mem_filter.mp mem
        have top := mem_range.mp bound
        exact mem_range.mpr (show h/2-1<L/2 by omega)
      · intro r rm s sm same
        obtain ⟨_,rl,rp,_⟩ := mem_filter.mp rm
        obtain ⟨_,sl,sp,_⟩ := mem_filter.mp sm
        obtain ⟨i,iv⟩ := rp.odd_of_ne_two (by omega)
        obtain ⟨j,jv⟩ := sp.odd_of_ne_two (by omega)
        change r/2-1=s/2-1 at same
        omega
    _ = _ := card_range _

theorem factor_above {a k L : ℕ} {W : Finset ℕ} (low : 19≤a) (k4 : 4≤k) (shape : a=2^k)
    (lp : 0<L) (pr : ∀r∈W,permitted r) (bal : residual a 7 257 W)
    (enough : L*(8+(exponents L).card)≤a) :
    ∃r∈W,r.Prime ∧ r∣2^a+1 ∧ 4*a∣r-1 ∧ 2^L<r := by
  by_contra! missing
  have src := (sources k4 shape pr bal).1
  have upper (r : ℕ) (m : r∈(2^a+1).primeFactors) : r≤2^L := by
    have parts := src r m
    have q := Nat.mem_primeFactors.mp m
    exact missing r parts.1 q.1 q.2.1 parts.2.1
  exact (index_bound low k4 shape lp pr bal upper).not_ge enough

theorem growing_factor {a k : ℕ} {W : Finset ℕ} (k20 : 20≤k) (shape : a=2^k)
    (pr : ∀r∈W,permitted r) (bal : residual a 7 257 W) :
    ∃r∈W,r.Prime ∧ r∣2^a+1 ∧ 4*a∣r-1 ∧ 2^(2^(k/2))<r := by
  let L : ℕ := 2^(k/2)
  have huge : 1048576≤a := shape ▸ Nat.pow_le_pow_right (by decide : 0<2) k20
  have large : 16≤L := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤k/2)
  have square : L*L≤a := by
    change 2^(k/2)*2^(k/2)≤a
    rw [←pow_add,shape]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  apply factor_above (by omega) (by omega) shape (by omega : 0<L) pr bal
  have sparsity := odd_exponent_count L
  exact (Nat.mul_le_mul_left L (show 8+(exponents L).card≤L by omega)).trans square

end OMA.FermatBudget257
end

section
/- A finite upper bound on possible Mersenne exponents through 4096.
A nonsurviving index has a proper divisor, its Mersenne number has a
proper divisor, or it fails the necessary Lucas–Lehmer test. -/
namespace OMA.FermatBudget257.Sieve4096
open Finset
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in



private def possibleList : List ℕ := ([5,7,13,17,19,31,61,67,89,101,103,107,109,127,137,139,149,157,199,227,257,271,293,331,347,349,379,389,401,409,421,433,439,457,467,503,521,523,541,563,599,607,613,631,647,653,661,673,677,691,709,727,733,739,751,769,787,797,809,821,823,853,919,947,971,983,991,997,1061,1063,1069,1109,1123,1151,1163,1171,1217,1237,1259,1277,1279,1283,1289,1291,1297,1301,1307,1319,1373,1409,1427,1429,1471,1483,1487,1493,1549,1553,1567,1571,1579,1597,1601,1613,1619,1621,1637,1657,1669,1699,1733,1747,1753,1759,1783,1787,1831,1867,1873,1889,1907,1933,1949,1951,2027,2029,2053,2087,2089,2129,2137,2143,2153,2161,2203,2221,2237,2239,2243,2267,2269,2273,2281,2287,2293,2309,2311,2341,2347,2357,2371,2377,2381,2383,2423,2437,2441,2467,2473,2477,2503,2521,2551,2557,2633,2647,2659,2671,2683,2693,2713,2719,2729,2731,2749,2777,2789,2791,2797,2801,2803,2833,2851,2861,2879,2887,2927,2957,2969,2971,3019,3049,3061,3079,3089,3109,3169,3187,3191,3203,3209,3217,3229,3251,3253,3259,3271,3301,3307,3313,3331,3343,3371,3373,3389,3407,3413,3449,3461,3463,3467,3469,3547,3559,3583,3607,3613,3617,3631,3637,3643,3671,3673,3677,3691,3697,3709,3727,3739,3761,3769,3821,3833,3847,3877,3881,3889,3919,3929,3943,3947,4007,4027,4049,4051,4079,4091,4093] : List ℕ)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

def possible := possibleList.toFinset
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

def stop : Finset ℕ := ([67,101,103,109,137,139,149,157,199,227] : List ℕ).toFinset
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

def live := possible \ stop
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def entry (h c : ℕ) : Prop :=
  h<5 ∨ (if c=0 then h∈possibleList else
    (1<c ∧ c<h ∧ c∣h) ∨ (1<c ∧ c<2^h-1 ∧ c∣2^h-1))

private instance (h c : ℕ) : Decidable (entry h c) := by unfold entry;infer_instance
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem keeper {h c : ℕ} (valid : entry h c) (h5 : 5≤h) (hp : h.Prime) (hm : (2^h-1).Prime) : h∈possible := by
  rcases valid with small|row
  · omega
  · by_cases z:c=0
    · exact List.mem_toFinset.mpr (by simpa only [if_pos z] using row)
    · rw [if_neg z] at row
      rcases row with ⟨d1,dh,dv⟩|⟨d1,dh,dv⟩
      · rcases (Nat.dvd_prime hp).mp dv with e|e <;> omega
      · rcases (Nat.dvd_prime hm).mp dv with e|e <;> omega
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in


private def row0 : List ℕ := [0,0,0,0,0,0,2,0,2,3,2,23,2,0,2,3,2,0,2,0,2,3,2,47,2,5,2,3,2,233,2,0,2,3,2,5,2,223,2,3,2,13367,2,431,2,3,2,2351,2,7,2,3,2,6361,2,5,2,3,2,179951,2,0,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good0 : ∀i:Fin 64, entry (0+i.val) (row0.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row1 : List ℕ := [2,5,2,0,2,3,2,228479,2,439,2,3,2,7,2,2687,2,3,2,167,2,5,2,3,2,0,2,7,2,3,2,5,2,11447,2,3,2,0,2,0,2,3,2,0,2,0,2,3,2,3391,2,5,2,3,2,7,2,11,2,3,2,5,2,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good1 : ∀i:Fin 64, entry (64+i.val) (row1.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row2 : List ℕ := [2,3,2,263,2,7,2,3,2,0,2,0,2,3,2,11,2,5,2,3,2,0,2,18121,2,3,2,5,2,0,2,3,2,7,2,150287,2,3,2,2349023,2,13,2,3,2,730753,2,5,2,3,2,359,2,43441,2,3,2,5,2,11,2,3,2,383]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good2 : ∀i:Fin 64, entry (128+i.val) (row2.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row3 : List ℕ := [2,13821503,2,3,2,7487,2,0,2,3,2,7,2,5,2,3,2,11,2,15193,2,3,2,5,2,7,2,3,2,13,2,18287,2,3,2,0,2,1504073,2,3,2,1399,2,5,2,3,2,479,2,22000409,2,3,2,5,2,13,2,3,2,503,2,11,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good3 : ∀i:Fin 64, entry (192+i.val) (row3.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row4 : List ℕ := [2,0,2,7,2,3,2,23671,2,5,2,3,2,13822297,2,0,2,3,2,5,2,1121297,2,3,2,80929,2,9623,2,3,2,7,2,17,2,3,2,0,2,5,2,3,2,13,2,7,2,3,2,5,2,14608903,2,3,2,5344847,2,10960009,2,3,2,9511,2,11]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good4 : ∀i:Fin 64, entry (256+i.val) (row4.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row5 : List ℕ := [2,3,2,17,2,5,2,3,2,7,2,0,2,3,2,5,2,18199,2,3,2,11,2,7,2,3,2,0,2,0,2,3,2,931921,2,5,2,3,2,719,2,19,2,3,2,5,2,12479,2,3,2,7,2,25569151,2,3,2,13,2,0,2,3,2,1440847]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good5 : ∀i:Fin 64, entry (320+i.val) (row5.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row6 : List ℕ := [2,5,2,3,2,0,2,17,2,3,2,5,2,2383,2,3,2,0,2,13,2,3,2,11,2,0,2,3,2,7,2,5,2,3,2,839,2,0,2,3,2,5,2,7,2,3,2,863,2,0,2,3,2,19,2,0,2,3,2,887,2,5,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good6 : ∀i:Fin 64, entry (384+i.val) (row6.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row7 : List ℕ := [2,1256303,2,11,2,3,2,5,2,0,2,3,2,2767,2,11113,2,3,2,0,2,7,2,3,2,11,2,5,2,3,2,33385343,2,13,2,3,2,5,2,4871,2,3,2,983,2,17,2,3,2,7,2,20959,2,3,2,0,2,5,2,3,2,12619129,2,7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good7 : ∀i:Fin 64, entry (448+i.val) (row7.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row8 : List ℕ := [2,3,2,5,2,11,2,3,2,0,2,0,2,3,2,17,2,23,2,3,2,13,2,5,2,3,2,7,2,0,2,3,2,5,2,5471,2,3,2,19,2,7,2,3,2,3343,2,13,2,3,2,0,2,5,2,3,2,15854617,2,5711,2,3,2,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good8 : ∀i:Fin 64, entry (512+i.val) (row8.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row9 : List ℕ := [2,3463,2,3,2,7,2,11,2,3,2,554129,2,19,2,3,2,104369,2,5,2,3,2,0,2,3607,2,3,2,5,2,0,2,3,2,13,2,0,2,3,2,59233,2,110183,2,3,2,7,2,5,2,3,2,17,2,0,2,3,2,5,2,7,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good9 : ∀i:Fin 64, entry (576+i.val) (row9.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row10 : List ℕ := [2,35897,2,3189281,2,3,2,0,2,11,2,3,2,0,2,5,2,3,2,1319,2,0,2,3,2,5,2,23,2,3,2,11,2,0,2,3,2,0,2,7,2,3,2,1367,2,5,2,3,2,13,2,0,2,3,2,5,2,17,2,3,2,796337,2,19]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good10 : ∀i:Fin 64, entry (640+i.val) (row10.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row11 : List ℕ := [2,3,2,7,2,0,2,3,2,23,2,5,2,3,2,1439,2,7,2,3,2,5,2,0,2,3,2,17,2,0,2,3,2,11,2,0,2,3,2,1487,2,5,2,3,2,7,2,0,2,3,2,5,2,9815263,2,3,2,4567,2,7,2,3,2,13]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good11 : ∀i:Fin 64, entry (704+i.val) (row11.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row12 : List ℕ := [2,0,2,3,2,6864241,2,5,2,3,2,19,2,11,2,3,2,5,2,0,2,3,2,7,2,13,2,3,2,0,2,17,2,3,2,11,2,5,2,3,2,0,2,326023,2,3,2,5,2,19,2,3,2,0,2,0,2,3,2,66161,2,72953,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good12 : ∀i:Fin 64, entry (768+i.val) (row12.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row13 : List ℕ := [2,7,2,5,2,3,2,26849,2,29,2,3,2,5,2,7,2,3,2,23,2,0,2,3,2,6857,2,7215601,2,3,2,8258911,2,5,2,3,2,11,2,13,2,3,2,5,2,35081,2,3,2,26431,2,8831,2,3,2,16173559,2,7,2,3,2,19,2,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good13 : ∀i:Fin 64, entry (832+i.val) (row13.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row14 : List ℕ := [2,3,2,29,2,17,2,3,2,5,2,1170031,2,3,2,1823,2,11,2,3,2,7,2,0,2,3,2,13,2,5,2,3,2,13007,2,7,2,3,2,5,2,28111,2,3,2,7529,2,23,2,3,2,0,2,13,2,3,2,343081,2,5,2,3,2,7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good14 : ∀i:Fin 64, entry (896+i.val) (row14.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row15 : List ℕ := [2,31,2,3,2,5,2,23209,2,3,2,0,2,7,2,3,2,867577,2,11,2,3,2,0,2,5,2,3,2,23,2,0,2,3,2,5,2,0,2,3,2,7,2,17,2,3,2,19,2,3454817,2,3,2,6079,2,5,2,3,2,2039,2,40841,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good15 : ∀i:Fin 64, entry (960+i.val) (row15.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row16 : List ℕ := [2,5,2,13,2,3,2,2063,2,196271,2,3,2,17,2,5080711,2,3,2,7,2,5,2,3,2,33569,2,3575503,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,11,2,0,2,3,2,29,2,5,2,3,2,13,2,23,2,3,2,5,2,10722169]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good16 : ∀i:Fin 64, entry (1024+i.val) (row16.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row17 : List ℕ := [2,3,2,87281,2,43721,2,3,2,980719,2,7,2,3,2,2207,2,5,2,3,2,0,2,11,2,3,2,5,2,53617,2,3,2,19,2,0,2,3,2,7,2,33871,2,3,2,11,2,5,2,3,2,17,2,7,2,3,2,5,2,31,2,3,2,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good17 : ∀i:Fin 64, entry (1088+i.val) (row17.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row18 : List ℕ := [2,267497,2,3,2,13,2,19,2,3,2,0,2,5,2,3,2,7,2,0,2,3,2,5,2,11,2,3,2,4742897,2,7,2,3,2,256393,2,29,2,3,2,121687,2,5,2,3,2,11,2,57649,2,3,2,5,2,17,2,3,2,7,2,327511,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good18 : ∀i:Fin 64, entry (1152+i.val) (row18.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row19 : List ℕ := [2,0,2,23,2,3,2,2447,2,5,2,3,2,36871,2,531793,2,3,2,5,2,0,2,3,2,17,2,11,2,3,2,29,2,97423,2,3,2,7,2,5,2,3,2,0,2,13,2,3,2,5,2,7,2,3,2,31,2,19,2,3,2,0,2,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good19 : ∀i:Fin 64, entry (1216+i.val) (row19.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row20 : List ℕ := [2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,0,2,10444849,2,3,2,0,2,7,2,3,2,13,2,5,2,3,2,0,2,7927,2,3,2,5,2,2730967,2,3,2,11,2,31,2,3,2,7,2,13,2,3,2,17]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good20 : ∀i:Fin 64, entry (1280+i.val) (row20.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row21 : List ℕ := [2,5,2,3,2,19,2,7,2,3,2,5,2,23,2,3,2,8167,2,29,2,3,2,10937,2,37,2,3,2,0,2,5,2,3,2,7,2,8287,2,3,2,5,2,19,2,3,2,13,2,7,2,3,2,11,2,28875361,2,3,2,23,2,5,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good21 : ∀i:Fin 64, entry (1344+i.val) (row21.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row22 : List ℕ := [2,0,2,17,2,3,2,5,2,13,2,3,2,7,2,1699063,2,3,2,0,2,0,2,3,2,20063,2,5,2,3,2,2879,2,11,2,3,2,5,2,57881,2,3,2,2903,2,8719,2,3,2,31,2,14591,2,3,2,7,2,5,2,3,2,13,2,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good22 : ∀i:Fin 64, entry (1408+i.val) (row22.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row23 : List ℕ := [2,3,2,5,2,7,2,3,2,71089,2,0,2,3,2,0,2,71473,2,3,2,0,2,5,2,3,2,2999,2,19,2,3,2,5,2,11,2,3,2,3023,2,17,2,3,2,37,2,7,2,3,2,2522089,2,5,2,3,2,11,2,88799,2,3,2,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good23 : ∀i:Fin 64, entry (1472+i.val) (row23.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row24 : List ℕ := [2,29,2,3,2,23,2,101839,2,3,2,7,2,0,2,3,2,0,2,5,2,3,2,3119,2,7,2,3,2,5,2,0,2,3,2,0,2,11,2,3,2,19,2,0,2,3,2,3167,2,5,2,3,2,7,2,37,2,3,2,5,2,0,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good24 : ∀i:Fin 64, entry (1536+i.val) (row24.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row25 : List ℕ := [2,0,2,7,2,3,2,28927,2,2394193,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,25722871,2,3,2,7,2,23,2,3,2,0,2,11,2,3,2,31,2,5,2,3,2,17,2,13,2,3,2,5,2,0,2,3,2,11,2,16631]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good25 : ∀i:Fin 64, entry (1600+i.val) (row25.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row26 : List ℕ := [2,3,2,13337,2,0,2,3,2,7,2,5,2,3,2,23,2,41,2,3,2,5,2,7,2,3,2,19,2,10159,2,3,2,1235417,2,0,2,3,2,13,2,5,2,3,2,379399,2,29,2,3,2,5,2,17,2,3,2,175543,2,17231,2,3,2,11]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good26 : ∀i:Fin 64, entry (1664+i.val) (row26.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row27 : List ℕ := [2,7,2,3,2,0,2,5,2,3,2,37,2,1002817,2,3,2,5,2,0,2,3,2,17,2,0,2,3,2,7,2,0,2,3,2,41,2,5,2,3,2,29,2,7,2,3,2,5,2,10663,2,3,2,13,2,0,2,3,2,0,2,39359,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good27 : ∀i:Fin 64, entry (1728+i.val) (row27.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row28 : List ℕ := [2,11,2,5,2,3,2,7,2,28817,2,3,2,5,2,13,2,3,2,3623,2,7,2,3,2,23,2,17,2,3,2,120319,2,5,2,3,2,31,2,0,2,3,2,5,2,11,2,3,2,7,2,19,2,3,2,33247,2,43,2,3,2,17,2,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good28 : ∀i:Fin 64, entry (1792+i.val) (row28.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row29 : List ℕ := [2,3,2,11,2,1023551,2,3,2,5,2,0,2,3,2,14969,2,0,2,3,2,15017,2,605039,2,3,2,7,2,5,2,3,2,0,2,31,2,3,2,5,2,7,2,3,2,12147391,2,11,2,3,2,0,2,23,2,3,2,6301423,2,5,2,3,2,19]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good29 : ∀i:Fin 64, entry (1856+i.val) (row29.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row30 : List ℕ := [2,17,2,3,2,5,2,41,2,3,2,3863,2,0,2,3,2,13,2,7,2,3,2,29,2,5,2,3,2,0,2,0,2,3,2,5,2,19,2,3,2,37,2,13,2,3,2,7,2,11,2,3,2,122327,2,5,2,3,2,32392273,2,7,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good30 : ∀i:Fin 64, entry (1920+i.val) (row30.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row31 : List ℕ := [2,5,2,67559,2,3,2,11,2,11959,2,3,2,395407,2,1807097,2,3,2,4007,2,5,2,3,2,7,2,2171881,2,3,2,5,2,9338711,2,3,2,43,2,7,2,3,2,0,2,0,2,3,2,19,2,5,2,3,2,4079,2,13,2,3,2,5,2,23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good31 : ∀i:Fin 64, entry (1984+i.val) (row31.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row32 : List ℕ := [2,3,2,7,2,0,2,3,2,11,2,29,2,3,2,4127,2,5,2,3,2,326903,2,19,2,3,2,5,2,31,2,3,2,266369,2,7269671,2,3,2,0,2,0,2,3,2,7,2,5,2,3,2,22858111,2,11,2,3,2,5,2,7,2,3,2,341983]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good32 : ∀i:Fin 64, entry (2048+i.val) (row32.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row33 : List ℕ := [2,2231329,2,3,2,29,2,13,2,3,2,11,2,5,2,3,2,0,2,3273217,2,3,2,5,2,0,2,3,2,389663,2,0,2,3,2,19,2,7,2,3,2,0,2,5,2,3,2,17,2,0,2,3,2,5,2,11,2,3,2,13,2,41,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good33 : ∀i:Fin 64, entry (2112+i.val) (row33.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row34 : List ℕ := [2,7,2,248407,2,3,2,37,2,5,2,3,2,11,2,7,2,3,2,5,2,13,2,3,2,31,2,0,2,3,2,123593,2,47,2,3,2,53113,2,5,2,3,2,7,2,0,2,3,2,5,2,17,2,3,2,23,2,7,2,3,2,0,2,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good34 : ∀i:Fin 64, entry (2176+i.val) (row34.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row35 : List ℕ := [2,3,2,0,2,5,2,3,2,13,2,400679,2,3,2,5,2,37,2,3,2,7,2,31,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,43,2,0,2,3,2,5,2,0,2,3,2,29,2,0,2,3,2,5765471,2,11,2,3,2,7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good35 : ∀i:Fin 64, entry (2240+i.val) (row35.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row36 : List ℕ := [2,5,2,3,2,0,2,0,2,3,2,5,2,7,2,3,2,11,2,23,2,3,2,13,2,17,2,3,2,312623,2,5,2,3,2,4679,2,0,2,3,2,5,2,0,2,3,2,4703,2,13,2,3,2,0,2,7,2,3,2,17,2,5,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good36 : ∀i:Fin 64, entry (2304+i.val) (row36.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row37 : List ℕ := [2,23,2,0,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,7,2,71671,2,3,2,33503,2,5,2,3,2,4799,2,7,2,3,2,5,2,29,2,3,2,19289,2,19,2,3,2,14503,2,41,2,3,2,0,2,5,2,3,2,7,2,11]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good37 : ∀i:Fin 64, entry (2368+i.val) (row37.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row38 : List ℕ := [2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,8163193,2,31,2,3,2,11,2,5,2,3,2,4919,2,23,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,0,2,37,2,3,2,13,2,5,2,3,2,19,2,47,2,3,2,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good38 : ∀i:Fin 64, entry (2432+i.val) (row38.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row39 : List ℕ := [2,11,2,3,2,41,2,0,2,3,2,23,2,13,2,3,2,7,2,5,2,3,2,11,2,0,2,3,2,5,2,7,2,3,2,789673,2,17,2,3,2,43,2,25391,2,3,2,5087,2,5,2,3,2,4363889,2,0,2,3,2,5,2,0,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good39 : ∀i:Fin 64, entry (2496+i.val) (row39.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row40 : List ℕ := [2,13,2,11,2,3,2,17,2,7,2,3,2,31,2,5,2,3,2,19868617,2,29,2,3,2,5,2,13,2,3,2,766937,2,15559,2,3,2,7,2,23,2,3,2,19,2,5,2,3,2,36527,2,7,2,3,2,5,2,78511,2,3,2,15727,2,43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good40 : ∀i:Fin 64, entry (2560+i.val) (row40.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row41 : List ℕ := [2,3,2,37,2,11,2,3,2,0,2,5,2,3,2,7,2,19,2,3,2,5,2,0,2,3,2,11,2,7,2,3,2,37199,2,0,2,3,2,63913,2,5,2,3,2,17,2,0,2,3,2,5,2,364073,2,3,2,7,2,0,2,3,2,198839]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good41 : ∀i:Fin 64, entry (2624+i.val) (row41.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row42 : List ℕ := [2,7158119,2,3,2,0,2,5,2,3,2,5399,2,37,2,3,2,5,2,173249,2,3,2,585577,2,0,2,3,2,11,2,0,2,3,2,7,2,5,2,3,2,0,2,0,2,3,2,5,2,7,2,3,2,82231,2,13,2,3,2,41,2,0,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good42 : ∀i:Fin 64, entry (2688+i.val) (row42.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row43 : List ℕ := [2,4795727,2,5,2,3,2,31,2,11,2,3,2,5,2,625343,2,3,2,17,2,47,2,3,2,0,2,7,2,3,2,11,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,7,2,53,2,3,2,29,2,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good43 : ∀i:Fin 64, entry (2752+i.val) (row43.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row44 : List ℕ := [2,3,2,5639,2,7,2,3,2,5,2,11,2,3,2,19,2,0,2,3,2,22697,2,17,2,3,2,142151,2,5,2,3,2,7,2,0,2,3,2,5,2,3679817,2,3,2,0,2,7,2,3,2,47,2,19,2,3,2,13,2,5,2,3,2,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good44 : ∀i:Fin 64, entry (2816+i.val) (row44.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row45 : List ℕ := [2,43,2,3,2,5,2,0,2,3,2,7,2,11,2,3,2,17383,2,13,2,3,2,5807,2,5,2,3,2,110543,2,41,2,3,2,5,2,22869281,2,3,2,23,2,37,2,3,2,0,2,29,2,3,2,7,2,5,2,3,2,5879,2,17,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good45 : ∀i:Fin 64, entry (2880+i.val) (row45.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row46 : List ℕ := [2,5,2,7,2,3,2,13,2,88591,2,3,2,0,2,11,2,3,2,5927,2,5,2,3,2,0,2,0,2,3,2,5,2,13,2,3,2,11,2,19,2,3,2,29,2,7,2,3,2,41,2,5,2,3,2,671777,2,3217073,2,3,2,5,2,31]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good46 : ∀i:Fin 64, entry (2944+i.val) (row46.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row47 : List ℕ := [2,3,2,2023393,2,23,2,3,2,7,2,0,2,3,2,6047,2,5,2,3,2,13,2,7,2,3,2,5,2,18223,2,3,2,24329,2,17,2,3,2,11,2,0,2,3,2,43,2,5,2,3,2,7,2,0,2,3,2,5,2,22063999,2,3,2,37]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good47 : ∀i:Fin 64, entry (3008+i.val) (row47.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row48 : List ℕ := [2,7,2,3,2,17,2,0,2,3,2,15914447,2,5,2,3,2,0,2,11,2,3,2,5,2,19,2,3,2,7,2,29,2,3,2,13,2,0,2,3,2,11,2,5,2,3,2,24953,2,1123561,2,3,2,5,2,53,2,3,2,31,2,13,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good48 : ∀i:Fin 64, entry (3072+i.val) (row48.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row49 : List ℕ := [2,2001407,2,43,2,3,2,7,2,5,2,3,2,47,2,23,2,3,2,5,2,7,2,3,2,29,2,455473,2,3,2,12237289,2,0,2,3,2,19,2,5,2,3,2,11,2,19087,2,3,2,5,2,0,2,3,2,0,2,31,2,3,2,23,2,7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good49 : ∀i:Fin 64, entry (3136+i.val) (row49.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row50 : List ℕ := [2,3,2,0,2,5,2,3,2,0,2,13,2,3,2,5,2,0,2,3,2,644201,2,11,2,3,2,7,2,0,2,3,2,53,2,5,2,3,2,41,2,7,2,3,2,5,2,17,2,3,2,0,2,0,2,3,2,97711,2,0,2,3,2,13]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good50 : ∀i:Fin 64, entry (3200+i.val) (row50.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row51 : List ℕ := [2,5,2,3,2,7,2,0,2,3,2,5,2,29,2,3,2,17,2,7,2,3,2,19,2,11,2,3,2,37,2,5,2,3,2,6599,2,0,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,31,2,33191,2,3,2,2312809,2,5,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good51 : ∀i:Fin 64, entry (3264+i.val) (row51.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row52 : List ℕ := [2,26633,2,0,2,3,2,5,2,47,2,3,2,13,2,0,2,3,2,26777,2,17,2,3,2,7,2,5,2,3,2,6719,2,557927,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,11,2,31,2,3,2,17,2,5,2,3,2,0,2,298409]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good52 : ∀i:Fin 64, entry (3328+i.val) (row52.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row53 : List ℕ := [2,3,2,5,2,43,2,3,2,19,2,41,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,13,2,11,2,3,2,5,2,23,2,3,2,47,2,4442303,2,3,2,7,2,19,2,3,2,11,2,5,2,3,2,0,2,7,2,3,2,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good53 : ∀i:Fin 64, entry (3392+i.val) (row53.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row54 : List ℕ := [2,20743,2,3,2,0,2,0,2,3,2,0,2,0,2,3,2,23,2,5,2,3,2,7,2,59,2,3,2,5,2,11,2,3,2,6983,2,7,2,3,2,13,2,3582977,2,3,2,31,2,5,2,3,2,11,2,35111,2,3,2,5,2,562721,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good54 : ∀i:Fin 64, entry (3456+i.val) (row54.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row55 : List ℕ := [2,7,2,13,2,3,2,63487,2,105871,2,3,2,190783,2,5,2,3,2,7079,2,764857,2,3,2,5,2,0,2,3,2,53,2,11,2,3,2,426841,2,0,2,3,2,7,2,5,2,3,2,43,2,64279,2,3,2,5,2,7,2,3,2,21487,2,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good55 : ∀i:Fin 64, entry (3520+i.val) (row55.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row56 : List ℕ := [2,3,2,17,2,37,2,3,2,21559,2,5,2,3,2,59,2,13,2,3,2,5,2,0,2,3,2,23,2,0,2,3,2,0,2,7,2,3,2,7247,2,5,2,3,2,19,2,0,2,3,2,5,2,0,2,3,2,11,2,0,2,3,2,7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good56 : ∀i:Fin 64, entry (3584+i.val) (row56.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row57 : List ℕ := [2,41,2,3,2,13,2,5,2,3,2,4105399,2,7,2,3,2,5,2,19,2,3,2,0,2,0,2,3,2,0,2,13,2,3,2,29,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,111031,2,7,2,3,2,11,2,0,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good57 : ∀i:Fin 64, entry (3648+i.val) (row57.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row58 : List ℕ := [2,47,2,5,2,3,2,4351231,2,61,2,3,2,5,2,0,2,3,2,7,2,1314017,2,3,2,37,2,0,2,3,2,19,2,5,2,3,2,23,2,11,2,3,2,5,2,13,2,3,2,0,2,53,2,3,2,30137,2,0,2,3,2,7,2,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good58 : ∀i:Fin 64, entry (3712+i.val) (row58.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row59 : List ℕ := [2,3,2,7559,2,19,2,3,2,5,2,7,2,3,2,17,2,60689,2,3,2,91129,2,29,2,3,2,7607,2,5,2,3,2,13,2,37,2,3,2,5,2,11,2,3,2,0,2,8968759,2,3,2,43,2,7,2,3,2,0,2,5,2,3,2,11]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good59 : ∀i:Fin 64, entry (3776+i.val) (row59.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row60 : List ℕ := [2,23,2,3,2,5,2,0,2,3,2,7703,2,3390641,2,3,2,7,2,17,2,3,2,7727,2,5,2,3,2,53,2,7,2,3,2,5,2,0,2,3,2,0,2,11,2,3,2,13,2,0,2,3,2,17,2,5,2,3,2,7,2,47,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good60 : ∀i:Fin 64, entry (3840+i.val) (row60.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row61 : List ℕ := [2,5,2,531353,2,3,2,7823,2,7,2,3,2,407369,2,0,2,3,2,219689,2,5,2,3,2,0,2,2618047,2,3,2,5,2,31,2,3,2,7,2,0,2,3,2,0,2,11,2,3,2,59,2,5,2,3,2,37,2,17,2,3,2,5,2,63473]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good61 : ∀i:Fin 64, entry (3904+i.val) (row61.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row62 : List ℕ := [2,3,2,11,2,29,2,3,2,41,2,23,2,3,2,7,2,5,2,3,2,191473,2,13,2,3,2,5,2,7,2,3,2,24007,2,16756559,2,3,2,0,2,19,2,3,2,120391,2,5,2,3,2,8039,2,10800407,2,3,2,5,2,0,2,3,2,29]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good62 : ∀i:Fin 64, entry (3968+i.val) (row62.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private def row63 : List ℕ := [2,37,2,3,2,11,2,7,2,3,2,13,2,5,2,3,2,0,2,0,2,3,2,5,2,97369,2,3,2,31,2,17,2,3,2,7,2,13,2,3,2,5669617,2,5,2,3,2,0,2,7,2,3,2,5,2,61,2,3,2,0,2,0,2,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

private theorem good63 : ∀i:Fin 64, entry (4032+i.val) (row63.getD i.val 0) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in

theorem obligation {h : ℕ} (h5 : 5≤h) (bound : h<4096) (hp : h.Prime) (hm : (2^h-1).Prime) : h∈possible := by

  by_cases branch : h<2048
  · by_cases branch : h<1024
    · by_cases branch : h<512
      · by_cases branch : h<256
        · by_cases branch : h<128
          · by_cases branch : h<64
            · let i : Fin 64 := ⟨h-0,by omega⟩
              have v := good0 i
              have same : 0+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-64,by omega⟩
              have v := good1 i
              have same : 64+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<192
            · let i : Fin 64 := ⟨h-128,by omega⟩
              have v := good2 i
              have same : 128+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-192,by omega⟩
              have v := good3 i
              have same : 192+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
        · by_cases branch : h<384
          · by_cases branch : h<320
            · let i : Fin 64 := ⟨h-256,by omega⟩
              have v := good4 i
              have same : 256+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-320,by omega⟩
              have v := good5 i
              have same : 320+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<448
            · let i : Fin 64 := ⟨h-384,by omega⟩
              have v := good6 i
              have same : 384+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-448,by omega⟩
              have v := good7 i
              have same : 448+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
      · by_cases branch : h<768
        · by_cases branch : h<640
          · by_cases branch : h<576
            · let i : Fin 64 := ⟨h-512,by omega⟩
              have v := good8 i
              have same : 512+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-576,by omega⟩
              have v := good9 i
              have same : 576+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<704
            · let i : Fin 64 := ⟨h-640,by omega⟩
              have v := good10 i
              have same : 640+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-704,by omega⟩
              have v := good11 i
              have same : 704+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
        · by_cases branch : h<896
          · by_cases branch : h<832
            · let i : Fin 64 := ⟨h-768,by omega⟩
              have v := good12 i
              have same : 768+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-832,by omega⟩
              have v := good13 i
              have same : 832+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<960
            · let i : Fin 64 := ⟨h-896,by omega⟩
              have v := good14 i
              have same : 896+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-960,by omega⟩
              have v := good15 i
              have same : 960+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
    · by_cases branch : h<1536
      · by_cases branch : h<1280
        · by_cases branch : h<1152
          · by_cases branch : h<1088
            · let i : Fin 64 := ⟨h-1024,by omega⟩
              have v := good16 i
              have same : 1024+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-1088,by omega⟩
              have v := good17 i
              have same : 1088+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<1216
            · let i : Fin 64 := ⟨h-1152,by omega⟩
              have v := good18 i
              have same : 1152+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-1216,by omega⟩
              have v := good19 i
              have same : 1216+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
        · by_cases branch : h<1408
          · by_cases branch : h<1344
            · let i : Fin 64 := ⟨h-1280,by omega⟩
              have v := good20 i
              have same : 1280+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-1344,by omega⟩
              have v := good21 i
              have same : 1344+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<1472
            · let i : Fin 64 := ⟨h-1408,by omega⟩
              have v := good22 i
              have same : 1408+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-1472,by omega⟩
              have v := good23 i
              have same : 1472+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
      · by_cases branch : h<1792
        · by_cases branch : h<1664
          · by_cases branch : h<1600
            · let i : Fin 64 := ⟨h-1536,by omega⟩
              have v := good24 i
              have same : 1536+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-1600,by omega⟩
              have v := good25 i
              have same : 1600+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<1728
            · let i : Fin 64 := ⟨h-1664,by omega⟩
              have v := good26 i
              have same : 1664+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-1728,by omega⟩
              have v := good27 i
              have same : 1728+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
        · by_cases branch : h<1920
          · by_cases branch : h<1856
            · let i : Fin 64 := ⟨h-1792,by omega⟩
              have v := good28 i
              have same : 1792+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-1856,by omega⟩
              have v := good29 i
              have same : 1856+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<1984
            · let i : Fin 64 := ⟨h-1920,by omega⟩
              have v := good30 i
              have same : 1920+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-1984,by omega⟩
              have v := good31 i
              have same : 1984+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
  · by_cases branch : h<3072
    · by_cases branch : h<2560
      · by_cases branch : h<2304
        · by_cases branch : h<2176
          · by_cases branch : h<2112
            · let i : Fin 64 := ⟨h-2048,by omega⟩
              have v := good32 i
              have same : 2048+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-2112,by omega⟩
              have v := good33 i
              have same : 2112+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<2240
            · let i : Fin 64 := ⟨h-2176,by omega⟩
              have v := good34 i
              have same : 2176+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-2240,by omega⟩
              have v := good35 i
              have same : 2240+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
        · by_cases branch : h<2432
          · by_cases branch : h<2368
            · let i : Fin 64 := ⟨h-2304,by omega⟩
              have v := good36 i
              have same : 2304+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-2368,by omega⟩
              have v := good37 i
              have same : 2368+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<2496
            · let i : Fin 64 := ⟨h-2432,by omega⟩
              have v := good38 i
              have same : 2432+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-2496,by omega⟩
              have v := good39 i
              have same : 2496+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
      · by_cases branch : h<2816
        · by_cases branch : h<2688
          · by_cases branch : h<2624
            · let i : Fin 64 := ⟨h-2560,by omega⟩
              have v := good40 i
              have same : 2560+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-2624,by omega⟩
              have v := good41 i
              have same : 2624+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<2752
            · let i : Fin 64 := ⟨h-2688,by omega⟩
              have v := good42 i
              have same : 2688+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-2752,by omega⟩
              have v := good43 i
              have same : 2752+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
        · by_cases branch : h<2944
          · by_cases branch : h<2880
            · let i : Fin 64 := ⟨h-2816,by omega⟩
              have v := good44 i
              have same : 2816+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-2880,by omega⟩
              have v := good45 i
              have same : 2880+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<3008
            · let i : Fin 64 := ⟨h-2944,by omega⟩
              have v := good46 i
              have same : 2944+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-3008,by omega⟩
              have v := good47 i
              have same : 3008+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
    · by_cases branch : h<3584
      · by_cases branch : h<3328
        · by_cases branch : h<3200
          · by_cases branch : h<3136
            · let i : Fin 64 := ⟨h-3072,by omega⟩
              have v := good48 i
              have same : 3072+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-3136,by omega⟩
              have v := good49 i
              have same : 3136+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<3264
            · let i : Fin 64 := ⟨h-3200,by omega⟩
              have v := good50 i
              have same : 3200+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-3264,by omega⟩
              have v := good51 i
              have same : 3264+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
        · by_cases branch : h<3456
          · by_cases branch : h<3392
            · let i : Fin 64 := ⟨h-3328,by omega⟩
              have v := good52 i
              have same : 3328+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-3392,by omega⟩
              have v := good53 i
              have same : 3392+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<3520
            · let i : Fin 64 := ⟨h-3456,by omega⟩
              have v := good54 i
              have same : 3456+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-3520,by omega⟩
              have v := good55 i
              have same : 3520+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
      · by_cases branch : h<3840
        · by_cases branch : h<3712
          · by_cases branch : h<3648
            · let i : Fin 64 := ⟨h-3584,by omega⟩
              have v := good56 i
              have same : 3584+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-3648,by omega⟩
              have v := good57 i
              have same : 3648+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<3776
            · let i : Fin 64 := ⟨h-3712,by omega⟩
              have v := good58 i
              have same : 3712+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-3776,by omega⟩
              have v := good59 i
              have same : 3776+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
        · by_cases branch : h<3968
          · by_cases branch : h<3904
            · let i : Fin 64 := ⟨h-3840,by omega⟩
              have v := good60 i
              have same : 3840+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-3904,by omega⟩
              have v := good61 i
              have same : 3904+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
          · by_cases branch : h<4032
            · let i : Fin 64 := ⟨h-3968,by omega⟩
              have v := good62 i
              have same : 3968+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm
            · let i : Fin 64 := ⟨h-4032,by omega⟩
              have v := good63 i
              have same : 4032+i.val=h := by dsimp only [i];omega
              rw [same] at v
              exact keeper v h5 hp hm

end OMA.FermatBudget257.Sieve4096
end

section
namespace OMA.FermatBudget257.Sieve4096
open Finset
set_option maxRecDepth 16384 in

private theorem failed_test (h : ℕ) (large : 3≤h) (bad : LucasLehmer.sMod h (h-2)≠0) (p : (2^h-1).Prime) : False :=
  bad ((LucasLehmer.residue_eq_zero_iff_sMod_eq_zero h (by omega)).mp (lucas_lehmer_necessity h large p))
set_option maxRecDepth 16384 in
private theorem reject67 : ¬(2^67-1).Prime := fun p => failed_test 67 (by decide) (by decide +kernel) p
set_option maxRecDepth 16384 in

private theorem reject101 : ¬(2^101-1).Prime := fun p => failed_test 101 (by decide) (by decide +kernel) p
set_option maxRecDepth 16384 in

private theorem reject103 : ¬(2^103-1).Prime := fun p => failed_test 103 (by decide) (by decide +kernel) p
set_option maxRecDepth 16384 in

private theorem reject109 : ¬(2^109-1).Prime := fun p => failed_test 109 (by decide) (by decide +kernel) p
set_option maxRecDepth 16384 in

private theorem reject137 : ¬(2^137-1).Prime := fun p => failed_test 137 (by decide) (by decide +kernel) p
set_option maxRecDepth 16384 in

private theorem reject139 : ¬(2^139-1).Prime := fun p => failed_test 139 (by decide) (by decide +kernel) p
set_option maxRecDepth 16384 in

private theorem reject149 : ¬(2^149-1).Prime := fun p => failed_test 149 (by decide) (by decide +kernel) p
set_option maxRecDepth 16384 in

private theorem reject157 : ¬(2^157-1).Prime := fun p => failed_test 157 (by decide) (by decide +kernel) p
set_option maxRecDepth 16384 in

private theorem reject199 : ¬(2^199-1).Prime := fun p => failed_test 199 (by decide) (by decide +kernel) p
set_option maxRecDepth 16384 in

private theorem reject227 : ¬(2^227-1).Prime := fun p => failed_test 227 (by decide) (by decide +kernel) p
set_option maxRecDepth 16384 in

private theorem no_stop {h : ℕ} (m : h∈stop) : ¬(2^h-1).Prime := by

  have cases : h=67 ∨ h=101 ∨ h=103 ∨ h=109 ∨ h=137 ∨ h=139 ∨ h=149 ∨ h=157 ∨ h=199 ∨ h=227 := by simpa [stop] using m

  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact reject67

  · exact reject101

  · exact reject103

  · exact reject109

  · exact reject137

  · exact reject139

  · exact reject149

  · exact reject157

  · exact reject199

  · exact reject227
set_option maxRecDepth 16384 in

theorem contained : exponents 4096⊆live := by
  intro h mem
  obtain ⟨b,h5,hp,hm⟩ := mem_filter.mp mem
  have lim := mem_range.mp b
  have lt : h<4096 := by
    by_contra! bad
    have eq : h=4096 := by omega
    exact (by decide +kernel : ¬Nat.Prime 4096) (eq ▸ hp)
  exact mem_sdiff.mpr ⟨obligation h5 lt hp hm,fun m=>no_stop m hm⟩
set_option maxRecDepth 16384 in

theorem count : (exponents 4096).card≤248 := by
  exact (card_le_card contained).trans (by decide +kernel)
set_option maxRecDepth 16384 in

theorem count226 : (exponents 226).card≤10 := by
  have sub : exponents 226 ⊆ live.filter fun h=>h≤226 := by
    intro h mem
    obtain ⟨b,h5,hp,hm⟩ := mem_filter.mp mem
    have lim := mem_range.mp b
    exact mem_filter.mpr ⟨contained (mem_filter.mpr ⟨mem_range.mpr (by omega),h5,hp,hm⟩),by omega⟩
  exact (card_le_card sub).trans (by decide +kernel)

end OMA.FermatBudget257.Sieve4096
end

section
/- Quantitative consequence on the unmodified pure branch of PR 66296 H4. -/
namespace OMA.FermatBudget257
open Finset Thirteen43Odd Thirteen43ResidualPhases

theorem fixed_factor {a k : ℕ} {W : Finset ℕ} (k20 : 20≤k) (shape : a=2^k)
    (pr : ∀r∈W,permitted r) (bal : residual a 7 257 W) :
    ∃r∈W,r.Prime ∧ r∣2^a+1 ∧ 4*a∣r-1 ∧ 2^4096<r := by
  have large : 1048576≤a := shape ▸ Nat.pow_le_pow_right (by decide : 0<2) k20
  have small := Sieve4096.count
  exact factor_above (by omega) (by omega) shape (by decide) pr bal (by omega)

/-- A genuine Fermat source prime for the exact 257-supplier balance.
The statement does not need the residual sieve or an assumed number of factors. -/
theorem terminal_magnitude {a k : ℕ} {W : Finset ℕ} (k20 : 20≤k) (shape : a=2^k)
    (pr : ∀r∈W,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ))
    (bal : (2^a+1)*2^20*(∏r∈W,(r+1))=2^(a+1)*(3^7*257)*(∏r∈W,r)) :
    ∃r∈W,r.Prime ∧ r∣2^a+1 ∧ 4*a∣r-1 ∧ 2^(max 4096 (2^(k/2)))<r := by
  rcases le_total 4096 (2^(k/2)) with hi|lo
  · rw [max_eq_right hi]
    exact growing_factor k20 shape pr bal
  · rw [max_eq_left lo]
    exact fixed_factor k20 shape pr bal

end OMA.FermatBudget257
end

section
/- The large Fermat divisor has a large genuine predecessor. Ordinary odd
prime factors of its shift have multiplicity one and distinct suppliers. -/
namespace OMA.FermatBudget257
open Finset Thirteen43Odd Thirteen43ResidualPhases

def ordinaryFactors (r : ℕ) := ((((r+1).primeFactors).erase 2).erase 3).erase 257

private theorem split (T : Finset ℕ) (f : ℕ→ℕ) (p : ℕ) (off : p∉T → f p=1) :
    (∏r∈T,f r)=f p*(∏r∈T.erase p,f r) := by
  by_cases x:p∈T
  · exact (mul_prod_erase T f x).symm
  · rw [erase_eq_of_notMem x,off x,one_mul]

theorem shift_factors {a r : ℕ} {W : Finset ℕ} (low : 19≤a) (pr : ∀x∈W,permitted x)
    (bal : residual a 7 257 W) (rm : r∈W) (four : 4∣r-1) :
    (∀c∈ordinaryFactors r,c∈W ∧ c∣r+1) ∧ r+1 ≤ 2*3^7*257*(∏c∈ordinaryFactors r,c) := by
  classical
  have cost {p : ℕ} (p2 : p≠2) :
      (r+1).factorization p≤(if 3=p then 7 else 0)+(if 257=p then 1 else 0)+(if p∈W then 1 else 0) := by
    have inc := single_le_sum (f:=fun q:ℕ=>(q+1).factorization p) (fun _ _=>Nat.zero_le _) rm
    have all := ledger low pr bal p2
    omega
  have eligible {c : ℕ} (m : c∈ordinaryFactors r) : c∈W ∧ c∣r+1 ∧ (r+1).factorization c=1 := by
    obtain ⟨cq,m₁⟩ := mem_erase.mp m
    obtain ⟨c3,m₂⟩ := mem_erase.mp m₁
    obtain ⟨c2,m₃⟩ := mem_erase.mp m₂
    obtain ⟨cp,dv,_⟩ := Nat.mem_primeFactors.mp m₃
    have on := supported low pr bal rm cp c2 c3 cq dv
    have lim := cost c2
    simp only [if_neg c3.symm,if_neg cq.symm,if_pos on,zero_add] at lim
    have nz : 0<(r+1).factorization c := cp.factorization_pos_of_dvd (Nat.succ_ne_zero r) dv
    exact ⟨on,dv,by omega⟩
  refine ⟨fun _ m=>⟨(eligible m).1,(eligible m).2.1⟩,?_⟩
  let f := fun p:ℕ=>p^(r+1).factorization p
  have off (p : ℕ) (m : p∉(r+1).primeFactors) : f p=1 := by
    have z : (r+1).factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using m)
    simp [f,z]
  have b := split (r+1).primeFactors f 2 (off 2)
  have t := split ((r+1).primeFactors.erase 2) f 3 (fun no=>off 3 (fun have3=>no (mem_erase.mpr ⟨by decide,have3⟩)))
  have q := split (((r+1).primeFactors.erase 2).erase 3) f 257
    (fun no=>off 257 (fun have257=>no (mem_erase.mpr ⟨by decide,mem_erase.mpr ⟨by decide,have257⟩⟩)))
  have plain : (∏x∈ordinaryFactors r,f x)=(∏x∈ordinaryFactors r,x) := by
    apply prod_congr rfl
    intro x m
    simp only [f,(eligible m).2.2,pow_one]
  have raw := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero r)
  change r+1=∏x∈(r+1).primeFactors,f x at raw
  rw [b,t,q] at raw
  change r+1=f 2*(f 3*(f 257*(∏x∈ordinaryFactors r,f x))) at raw
  rw [plain] at raw
  have lim2 : (r+1).factorization 2≤1 := by
    by_contra! bad
    have dv := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr (show 2≤(r+1).factorization 2 by omega)
    have pos := (pr r rm).1.two_le
    change 4∣r+1 at dv
    omega
  have lim3 := cost (by decide : 3≠2)
  have limq := cost (by decide : 257≠2)
  have n3 : 3∉W := fun m=>(pr _ m).2 (by decide)
  have nq : 257∉W := fun m=>(pr _ m).2 (by decide)
  simp only [show ¬(257:ℕ)=3 by decide,show ¬(3:ℕ)=257 by decide,if_false,if_neg n3,if_neg nq,add_zero,zero_add] at lim3 limq
  have s2 : f 2≤2^1 := Nat.pow_le_pow_right (by decide : 0<2) lim2
  have s3 : f 3≤3^7 := Nat.pow_le_pow_right (by decide : 0<3) lim3
  have sq : f 257≤257^1 := Nat.pow_le_pow_right (by decide : 0<257) limq
  simp only [pow_one] at s2 sq
  calc
    r+1 = f 2*(f 3*(f 257*(∏x∈ordinaryFactors r,x))) := raw
    _ ≤ 2*(3^7*(257*(∏x∈ordinaryFactors r,x))) :=
      Nat.mul_le_mul s2 (Nat.mul_le_mul s3 (Nat.mul_le_mul_right _ sq))
    _ = _ := by ring

/-- A large source with one binary factor in its shift has a large ordinary
prime child; the exponent bound uses the real global odd costs. -/
theorem large_child {a r J : ℕ} {W : Finset ℕ} (low : 19≤a) (jp : 0<J)
    (pr : ∀x∈W,permitted x) (bal : residual a 7 257 W) (rm : r∈W) (four : 4∣r-1)
    (height : 2^(21+J*(8+(exponents J).card))≤r) :
    ∃c∈W,c∣r+1 ∧ 2^J<c := by
  by_contra! missing
  obtain ⟨support,product⟩ := shift_factors low pr bal rm four
  have order : J<21+J*(8+(exponents J).card) := by
    have m := Nat.mul_le_mul_left J (show 1≤8+(exponents J).card by omega)
    omega
  have far := (Nat.pow_lt_pow_right (by decide : 1<2) order).trans_le height
  have limited (c : ℕ) (m : c∈ordinaryFactors r) : c≤2^J := missing c (support c m).1 (support c m).2
  have count := frontier_count (A:=ordinaryFactors r) low jp pr bal
    (fun c m=>⟨(support c m).1, limited c m⟩) (by
      intro c m v vm vb dv
      have eq := unique low pr bal (support c m).1 rm vm (support c m).2 dv
      omega)
  have ordinaryCard : (ordinaryFactors r).card≤8+(exponents J).card :=
    count.trans (Nat.add_le_add_left (card_le_card (filter_subset ..)) 8)
  have edgeProduct : (∏x∈ordinaryFactors r,x) ≤ ∏_∈ordinaryFactors r,2^J := prod_le_prod' limited
  rw [prod_const,←pow_mul] at edgeProduct
  have all := edgeProduct.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left J ordinaryCard))
  have fin := product.trans (Nat.mul_le_mul (by decide : 2*3^7*257≤2^21) all)
  rw [←pow_add] at fin
  omega

theorem terminal_and_predecessor {a k : ℕ} {W : Finset ℕ} (k20 : 20≤k) (shape : a=2^k)
    (pr : ∀r∈W,permitted r) (bal : residual a 7 257 W) :
    ∃r∈W,∃c∈W,r.Prime ∧ r∣2^a+1 ∧ 4*a∣r-1 ∧ 2^(max 4096 (2^(k/2)))<r ∧
      c.Prime ∧ c∣r+1 ∧ ¬c∣2^a+1 ∧ 2^(max 226 (2^(k/4)))<c := by
  obtain ⟨r,rm,rp,rd,ord,high⟩ := terminal_magnitude k20 shape pr bal
  have low : 1048576≤a := shape ▸ Nat.pow_le_pow_right (by decide : 0<2) k20
  have four : 4∣r-1 := (dvd_mul_right 4 a).trans ord
  let J := 2^(k/4)
  have jbig : 32≤J := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤k/4 by omega)
  have possible : 21+(max 226 J)*(8+(exponents (max 226 J)).card) ≤ max 4096 (2^(k/2)) := by
    by_cases small : J≤226
    · rw [max_eq_left small]
      have ct := Sieve4096.count226
      exact (show 21+226*(8+(exponents 226).card)≤4096 by omega).trans (le_max_left ..)
    · rw [max_eq_right (by omega : 226≤J)]
      have ct := odd_exponent_count J
      have sp := Nat.mul_le_mul_left J (show 8+(exponents J).card+1≤J by omega)
      have sq : J*J≤2^(k/2) := by
        change 2^(k/4)*2^(k/4)≤2^(k/2)
        rw [←pow_add]
        exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
      have comparison : 21+J*(8+(exponents J).card)≤J*J := by rw [Nat.mul_add,Nat.mul_one] at sp;omega
      exact (comparison.trans sq).trans (le_max_right ..)
  have h := (Nat.pow_le_pow_right (by decide : 0<2) possible).trans high.le
  obtain ⟨c,cm,cd,cl⟩ := large_child (by omega : 19≤a) (by omega : 0 < max 226 J) pr bal rm four h
  have cs : ¬c∣2^a+1 := by
    intro div
    have mem : c∈(2^a+1).primeFactors := Nat.mem_primeFactors.mpr ⟨(pr _ cm).1,div,by positivity⟩
    exact ((sources (by omega) shape pr bal).1 c mem).2.2.2 r rm cd
  exact ⟨r,rm,c,cm,rp,rd,ord,high,(pr _ cm).1,cd,cs,cl⟩

end OMA.FermatBudget257
end


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  refine ⟨4096,226,by decide,by decide,?_⟩
  intro a k W high shape pr bal
  obtain ⟨r,rm,c,cm,rp,rd,ro,rBig,cp,cd,cs,cBig⟩ :=
    OMA.FermatBudget257.terminal_and_predecessor high shape pr bal
  have ne : r≠c := fun eq=>cs (eq ▸ rd)
  exact ⟨r,rm,c,cm,ne,rp,rd,ro,rBig,cp,cd,cs,cBig⟩
