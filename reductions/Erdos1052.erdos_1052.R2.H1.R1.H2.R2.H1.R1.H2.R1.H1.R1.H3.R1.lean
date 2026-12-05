import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1
import Mathlib

namespace MultiSpacing
/-- Two large odd prime successors divisible by 2q cannot be 2q and 4q:
one of the proposed primes would be a multiple of three. -/
theorem six {p r q : ℕ} (qp : q.Prime) (qlo : 5≤q) (pp : p.Prime) (rp : r.Prime)
    (lt : p<r) (hp : 2*q∣p+1) (hr : 2*q∣r+1) :
    6*q≤r+1 ∧ (q%3=2 → 4*q≤p+1) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hr
  have apos : 1≤a := by
    by_contra! z
    have az : a=0 := by omega
    simp [az] at ha
  have ab : a<b := by
    by_contra! rev
    have bad := Nat.mul_le_mul_left (2*q) rev
    omega
  have pl : 3<p := by
    have low:=Nat.mul_le_mul_left (2*q) apos
    omega
  have rl : 3<r := by omega
  have pn : ¬3∣p := by intro hd; rcases (Nat.dvd_prime pp).mp hd with he|he <;> omega
  have rn : ¬3∣r := by intro hd; rcases (Nat.dvd_prime rp).mp hd with he|he <;> omega
  have qn : ¬3∣q := by intro hd; rcases (Nat.dvd_prime qp).mp hd with he|he <;> omega
  constructor
  · have three : 3≤b := by
      by_contra! small
      have one : a=1 := by omega
      have two : b=2 := by omega
      rw [one,mul_one] at ha
      rw [two] at hb
      have rem : q%3=1 ∨ q%3=2 := by omega
      obtain oneq|twoq := rem
      · apply rn
        exact ⟨4*(q/3)+1,by omega⟩
      · apply pn
        exact ⟨2*(q/3)+1,by omega⟩
    have large := Nat.mul_le_mul_left (2*q) three
    omega
  · intro res
    have two : 2≤a := by
      by_contra! small
      have one : a=1 := by omega
      rw [one,mul_one] at ha
      apply pn
      exact ⟨2*(q/3)+1,by omega⟩
    have large := Nat.mul_le_mul_left (2*q) two
    omega
end MultiSpacing

namespace MultiSupplier
open Finset
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)


theorem total {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (odd : q≠2) :
    ∑ p∈(n.primeFactors.filter (fun p => q∣1+p^n.factorization p)),((1+p^n.factorization p)).factorization q=n.factorization q := by
  classical
  obtain ⟨pos,prod⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [sum_udiv_eq_prod pos.ne'] at prod
  have eqn := congrArg (fun v : ℕ => v.factorization q) prod
  have nz (p : ℕ) : (1+p^n.factorization p)≠0 := by simp
  change (∏ p∈n.primeFactors,(1+p^n.factorization p)).factorization q=(2*n).factorization q at eqn
  have full : ∑ p∈n.primeFactors,((1+p^n.factorization p)).factorization q=n.factorization q := by
    simpa only [Nat.factorization_prod_apply (fun p _ => nz p),
      Nat.factorization_mul (by decide : (2:ℕ)≠0) pos.ne',Finsupp.add_apply,
      Nat.prime_two.factorization,Finsupp.single_apply,if_neg (Ne.symm odd),zero_add] using eqn
  rw [←full]
  apply sum_subset (filter_subset ..)
  intro x xm absent
  exact Nat.factorization_eq_zero_of_not_dvd (fun d => absent (mem_filter.mpr ⟨xm,d⟩))

theorem pos {n q x : ℕ} (pr : q.Prime) (xm : x∈(n.primeFactors.filter (fun p => q∣1+p^n.factorization p))) : 1≤((1+x^n.factorization x)).factorization q :=
  pr.factorization_pos_of_dvd (by simp) (mem_filter.mp xm).2

theorem count_le {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pr : q.Prime) (odd : q≠2) :
    ((n.primeFactors.filter (fun p => q∣1+p^n.factorization p))).card≤n.factorization q := by
  rw [←total h odd]
  simpa using (sum_le_sum (f:=fun _ : ℕ => 1) (g:=fun x => ((1+x^n.factorization x)).factorization q)
    (s:=(n.primeFactors.filter (fun p => q∣1+p^n.factorization p))) (fun _ xm => pos pr xm))

theorem square_or_exact {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pr : q.Prime) (odd : q≠2) :
    (∃ x∈(n.primeFactors.filter (fun p => q∣1+p^n.factorization p)),q^2∣(1+x^n.factorization x)) ∨ ((n.primeFactors.filter (fun p => q∣1+p^n.factorization p))).card=n.factorization q := by
  classical
  by_cases sq : ∃ x∈(n.primeFactors.filter (fun p => q∣1+p^n.factorization p)),q^2∣(1+x^n.factorization x)
  · exact Or.inl sq
  right
  rw [←total h odd]
  have one (x : ℕ) (xm : x∈(n.primeFactors.filter (fun p => q∣1+p^n.factorization p))) : ((1+x^n.factorization x)).factorization q=1 := by
    have lo := pos pr xm
    have hi : ¬2≤((1+x^n.factorization x)).factorization q := fun big =>
      sq ⟨x,xm,(pr.pow_dvd_iff_le_factorization (by simp)).mpr big⟩
    omega
  simp [sum_congr rfl one]

theorem extra_if_square {n q x : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pr : q.Prime) (odd : q≠2) (xm : x∈(n.primeFactors.filter (fun p => q∣1+p^n.factorization p))) (sq : q^2∣(1+x^n.factorization x)) :
    ((n.primeFactors.filter (fun p => q∣1+p^n.factorization p))).card+1≤n.factorization q := by
  have extra := (pr.pow_dvd_iff_le_factorization (by simp)).mp sq
  have other : (((n.primeFactors.filter (fun p => q∣1+p^n.factorization p))).erase x).card≤∑ v∈((n.primeFactors.filter (fun p => q∣1+p^n.factorization p))).erase x,((1+v^n.factorization v)).factorization q := by
    simpa using (sum_le_sum (f:=fun _ : ℕ => 1) (g:=fun y => ((1+y^n.factorization y)).factorization q)
      (s:=((n.primeFactors.filter (fun p => q∣1+p^n.factorization p))).erase x) (fun _ m => pos pr (mem_of_mem_erase m)))
  have whole := sum_erase_add ((n.primeFactors.filter (fun p => q∣1+p^n.factorization p))) (fun v => ((1+v^n.factorization v)).factorization q) xm
  rw [total h odd] at whole
  rw [card_erase_of_mem xm] at other
  have nonempty := card_pos.mpr ⟨x,xm⟩
  omega
end MultiSupplier

namespace MultiSupplier
open Finset

theorem profile {n q p b r : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) (qp : q.Prime)
    (qlo : 5≤q) (pm : p∈n.primeFactors) (bm : b∈n.primeFactors) (rm : r∈n.primeFactors)
    (ps : n.factorization p=1) (bs : n.factorization b=1) (re : n.factorization r≠1)
    (pb : p<b) (d1 : 2*q∣p+1) (d2 : 2*q∣b+1) (d3 : q∣(1+r^n.factorization r)) :
    6*q≤b+1 ∧ (q%3=2 → 4*q≤p+1) ∧
    3≤n.factorization q ∧ 3≤((n.primeFactors.filter (fun p => q∣1+p^n.factorization p))).card ∧
    (n.factorization q=3 →
      (n.primeFactors.filter (fun p => q∣1+p^n.factorization p))={p,b,r} ∧ ∀ x∈(n.primeFactors.filter (fun p => q∣1+p^n.factorization p)),¬q^2∣(1+x^n.factorization x)) ∧
    (4≤n.factorization q → 4≤((n.primeFactors.filter (fun p => q∣1+p^n.factorization p))).card ∨
      (((n.primeFactors.filter (fun p => q∣1+p^n.factorization p))).card=3 ∧ ∃ x∈(n.primeFactors.filter (fun p => q∣1+p^n.factorization p)),q^2∣(1+x^n.factorization x))) := by
  classical
  have odd : q≠2 := by omega
  have spacing := MultiSpacing.six qp qlo (Nat.prime_of_mem_primeFactors pm)
    (Nat.prime_of_mem_primeFactors bm) pb d1 d2
  have pr : p≠r := by rintro rfl; exact re ps
  have br : b≠r := by rintro rfl; exact re bs
  have psrc : p∈(n.primeFactors.filter (fun p => q∣1+p^n.factorization p)) := by
    apply mem_filter.mpr ⟨pm,?_⟩
    simpa [ps,Nat.add_comm] using (dvd_mul_left q 2).trans d1
  have bsrc : b∈(n.primeFactors.filter (fun p => q∣1+p^n.factorization p)) := by
    apply mem_filter.mpr ⟨bm,?_⟩
    simpa [bs,Nat.add_comm] using (dvd_mul_left q 2).trans d2
  have rsrc : r∈(n.primeFactors.filter (fun p => q∣1+p^n.factorization p)) := mem_filter.mpr ⟨rm,d3⟩
  have sub : ({p,b,r}:Finset ℕ)⊆(n.primeFactors.filter (fun p => q∣1+p^n.factorization p)) := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  have card : ({p,b,r}:Finset ℕ).card=3 := by simp [pr,br,pb.ne]
  have count := card_le_card sub
  rw [card] at count
  have exp := count_le unit qp odd
  refine ⟨spacing.1,spacing.2,count.trans exp,count,?_,?_⟩
  · intro cube
    refine ⟨(eq_of_subset_of_card_le sub (by omega)).symm,?_⟩
    intro x xm sq
    have := extra_if_square unit qp odd xm sq
    omega
  · intro large
    by_cases four : 4≤((n.primeFactors.filter (fun p => q∣1+p^n.factorization p))).card
    · exact Or.inl four
    · right
      refine ⟨by omega,?_⟩
      rcases square_or_exact unit qp odd with sq|same
      · exact sq
      · omega
end MultiSupplier

namespace MultiCubic

theorem small_mod (v m : ℕ)
    (table : (List.range m).all (fun k => decide ((k*k+k+1)%m≠0))=true) (hm : 0 < m) :
    ¬m∣(v*v+v+1) := by
  have h := of_decide_eq_true (List.all_eq_true.mp table (v%m) (List.mem_range.mpr (Nat.mod_lt _ hm)))
  have a : v ≡ v%m [MOD m] := (Nat.mod_modEq v m).symm
  have same : (v*v+v+1) ≡ ((v%m)*(v%m)+(v%m)+1) [MOD m] := ((a.mul a).add a).add_right 1
  change (v*v+v+1)%m=((v%m)*(v%m)+(v%m)+1)%m at same
  exact fun dv => h (Eq.trans same.symm (Nat.mod_eq_zero_of_dvd dv))

theorem prime_away {m : ℕ} (big : 3 < m) (sq : ¬9∣m) :
    ∃ s : ℕ, s.Prime ∧ s≠3 ∧ s∣m := by
  by_cases three : 3∣m
  · obtain ⟨k,hk⟩ := three
    have kp : k≠1 := by omega
    have div := Nat.minFac_dvd k
    refine ⟨k.minFac,Nat.minFac_prime kp,?_,div.trans (hk ▸ dvd_mul_left k 3)⟩
    intro eqn
    rw [eqn] at div
    have fail := Nat.mul_dvd_mul_left 3 div
    exact sq (by simpa only [hk] using fail)
  · exact ⟨m.minFac,Nat.minFac_prime (by omega),fun eqn => three (eqn ▸ Nat.minFac_dvd m),Nat.minFac_dvd m⟩

theorem primitive {q s : ℕ} (large : 5≤q) (sp : s.Prime) (s3 : s≠3)
    (div : s∣((q-1)*(q-1)+(q-1)+1)) :
    3 < s ∧ s∣q^3+1 ∧ 6∣s-1 ∧ orderOf (q : ZMod s)=6 := by
  let v:=q-1
  have qe : q=v+1 := by dsimp [v]; omega
  have dv : s∣(v*v+v+1) := div
  have s2 : s≠2 := fun eqn => small_mod v 2 (by decide) (by decide) (eqn ▸ dv)
  have big : 2 < s := lt_of_le_of_ne sp.two_le s2.symm
  letI : Fact s.Prime := ⟨sp⟩
  letI : Fact (2 < s) := ⟨big⟩
  let x : ZMod s := q
  have hx : x^2-x+1=0 := by
    have raw := (ZMod.natCast_eq_zero_iff ((v*v+v+1)) s).mpr dv
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at raw
    dsimp only [x]; rw [qe]; push_cast
    linear_combination raw
  have h3 : x^3= -1 := by linear_combination (x+1)*hx
  have h6 : x^6=1 := by rw [show 6=3*2 by decide,pow_mul,h3]; norm_num
  have nonzero : x≠0 := by intro z; rw [z] at hx; simp at hx
  have thr : (3 : ZMod s)≠0 := by
    intro h
    have ds := (ZMod.natCast_eq_zero_iff 3 s).mp (by simpa using h)
    exact s3 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_three).mp ds)
  have h2 : x^2≠1 := by
    intro one
    have eqn : x=2 := by linear_combination one-hx
    rw [eqn] at one
    exact thr (by linear_combination one)
  have ord : orderOf x=6 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) h6
    intro d dp hd
    have pair : d∣2*3 := hd
    rcases dp.dvd_mul.mp pair with two|three
    · have eqn := (Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp two
      subst d
      change x^3≠1
      rw [h3]
      intro fail
      have bad : (2:ZMod s)=0 := by linear_combination -fail
      have ds := (ZMod.natCast_eq_zero_iff 2 s).mp (by simpa using bad)
      exact s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp ds)
    · have eqn := (Nat.prime_dvd_prime_iff_eq dp Nat.prime_three).mp three
      subst d
      exact h2
  have divides := ZMod.orderOf_dvd_card_sub_one nonzero
  rw [ord] at divides
  have seed : s∣q^3+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast; change x^3+1=0; rw [h3]; ring)
  exact ⟨by omega,seed,divides,ord⟩

end MultiCubic

namespace MultiSupplier
open Finset OMA.R_Erdos1052_erdos_1052_R2

open Finset

/-- A cubic receiver with two distinct simple donors leaves one unit of valuation
for all components in a set of repeated donors taken together. -/
theorem reserved {n s : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) (pr : s.Prime)
    (odd : s≠2) (cube : n.factorization s=3) {p b : ℕ} (pb : p≠b)
    (pd : p∈(n.primeFactors.filter (fun j => s∣1+j^n.factorization j))) (bd : b∈(n.primeFactors.filter (fun j => s∣1+j^n.factorization j))) (T : Finset ℕ) (sub : T⊆n.primeFactors)
    (np : p∉T) (nb : b∉T) :
    ∑ q∈T,((1+q^n.factorization q)).factorization s≤1 := by
  classical
  let F := fun q => ((1+q^n.factorization q)).factorization s
  let A := T.filter (fun q => s∣(1+q^n.factorization q))
  have same : ∑ q∈A,F q=∑ q∈T,F q := by
    apply sum_subset (filter_subset ..)
    intro x xm out
    exact Nat.factorization_eq_zero_of_not_dvd (fun d => out (mem_filter.mpr ⟨xm,d⟩))
  have sub' : insert p (insert b A) ⊆ (n.primeFactors.filter (fun j => s∣1+j^n.factorization j)) := by
    intro x hx
    simp only [mem_insert] at hx
    rcases hx with rfl|rfl|h
    · exact pd
    · exact bd
    · exact mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have bA : b∉A := fun hb => nb (mem_filter.mp hb).1
  have pA : p∉insert b A := by
    simp only [mem_insert,not_or]
    exact ⟨pb,fun hp => np (mem_filter.mp hp).1⟩
  have le := sum_le_sum_of_subset_of_nonneg (f:=F) sub' (fun _ _ _ => Nat.zero_le _)
  have total' : ∑ q∈(n.primeFactors.filter (fun j => s∣1+j^n.factorization j)),F q=3 := (total unit odd).trans cube
  rw [sum_insert pA,sum_insert bA,same,total'] at le
  have pge : 1≤F p := pos pr pd
  have bge : 1≤F b := pos pr bd
  change ∑ q∈T,F q≤1
  omega

/-- A finite collection of receivers with unit capacity cannot absorb every
non-3 factor of the indicated outputs if each output exceeds three times its input. -/
theorem escape_product (T : Finset ℕ) (nonempty : T.Nonempty) (prime : ∀ q∈T,Nat.Prime q)
    (A : ℕ → ℕ) (growth : ∀ q∈T,3*q<A q) (sq : ∀ q∈T,¬9∣A q)
    (cap : ∀ s∈T,∑ q∈T,(A q).factorization s≤1) :
    ∃ q∈T,∃ s : ℕ, s.Prime ∧ s≠3 ∧ s∉T ∧ s∣A q := by
  classical
  by_contra denied
  let P := ∏ q∈T,A q
  let D := ∏ q∈T,3*q
  have apos : ∀ q∈T,0<A q := fun q m => lt_of_le_of_lt (Nat.zero_le _) (growth q m)
  have dpos : ∀ q∈T,0<3*q := fun q m => Nat.mul_pos (by decide) (prime q m).pos
  have ppos : 0<P := prod_pos apos
  have dpositive : 0<D := prod_pos dpos
  have greater : D<P := prod_lt_prod_of_nonempty dpos growth nonempty
  have div : P∣D := by
    apply (Nat.factorization_le_iff_dvd ppos.ne' dpositive.ne').mp
    intro s
    change (∏ q∈T,A q).factorization s ≤ D.factorization s
    rw [Nat.factorization_prod_apply (fun q m => (apos q m).ne')]
    by_cases s3 : s=3
    · subst s
      have small : ∑ q∈T,(A q).factorization 3 ≤ ∑ _q∈T,1 := by
        apply sum_le_sum
        intro q qm
        have bound : ¬2≤(A q).factorization 3 := fun h =>
          sq q qm ((Nat.prime_three.pow_dvd_iff_le_factorization (apos q qm).ne').mpr h)
        omega
      refine small.trans ?_
      change _ ≤ (∏ q∈T,3*q).factorization 3
      rw [Nat.factorization_prod_apply (fun q m => (dpos q m).ne')]
      apply sum_le_sum
      intro q qm
      exact Nat.prime_three.factorization_pos_of_dvd (dpos q qm).ne' (dvd_mul_right 3 q)
    · by_cases inT : s∈T
      · refine (cap s inT).trans ((prime s inT).factorization_pos_of_dvd dpositive.ne' ?_)
        exact (dvd_mul_left s 3).trans (dvd_prod_of_mem (fun q : ℕ => 3*q) inT)
      · have eqn : ∑ q∈T,(A q).factorization s=0 := by
          apply sum_eq_zero
          intro q qm
          by_cases sp : s.Prime
          · exact Nat.factorization_eq_zero_of_not_dvd (fun dv => denied ⟨q,qm,s,sp,s3,inT,dv⟩)
          · exact Nat.factorization_eq_zero_of_not_prime _ sp
        rw [eqn]
        exact Nat.zero_le _
  exact greater.not_ge (Nat.le_of_dvd dpositive div)

open Finset

/-- Every nonempty set of eligible cubic receivers has a primitive successor
outside the set. Two distinct simple suppliers reserve two incoming valuations. -/
theorem cubic_cut {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (T : Finset ℕ) (nonempty : T.Nonempty) (sub : T⊆n.primeFactors)
    (cube : ∀ q∈T,5≤q ∧ n.factorization q=3)
    (twoRows : ∀ s∈T,∃ p∈(n.primeFactors.filter (fun j => s∣1+j^n.factorization j)),∃ b∈(n.primeFactors.filter (fun j => s∣1+j^n.factorization j)),
      p≠b ∧ n.factorization p=1 ∧ n.factorization b=1) :
    ∃ q∈T,∃ s∈n.primeFactors, s∉T ∧ 3 < s ∧ s∣q^3+1 ∧ 6∣s-1 ∧ orderOf (q:ZMod s)=6 := by
  let A := fun q => ((q-1)*(q-1)+(q-1)+1)
  have mulid (q : ℕ) (m : q∈T) : q^3+1=(q+1)*A q := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by have := (cube q m).1; omega)
    change q^3+1=(q+1)*((q-1)*(q-1)+(q-1)+1)
    rw [hk]
    simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  have dv (q : ℕ) (m : q∈T) : A q∣(1+q^n.factorization q) := by
    change A q ∣ 1+q^n.factorization q
    rw [(cube q m).2,Nat.add_comm,mulid q m]
    exact dvd_mul_left _ _
  have gr (q : ℕ) (m : q∈T) : 3*q < A q := by
    have lo := (cube q m).1
    let v:=q-1
    have qe : q=v+1 := by dsimp [v]; omega
    have big : 4≤v := by omega
    change 3*q < v*v+v+1
    nlinarith [Nat.mul_le_mul_right v big]
  have cap (s : ℕ) (m : s∈T) : ∑ q∈T,(A q).factorization s≤1 := by
    obtain ⟨p,pm,b,bm,ne,pe,be⟩ := twoRows s m
    have lo := (cube s m).1
    have lim := reserved unit (Nat.prime_of_mem_primeFactors (sub m)) (by omega)
      (cube s m).2 ne pm bm T sub
      (fun h => by have := (cube p h).2; omega) (fun h => by have := (cube b h).2; omega)
    refine le_trans (sum_le_sum (g:=fun q => ((1+q^n.factorization q)).factorization s) ?_) lim
    intro q qm
    exact (Nat.factorization_le_iff_dvd (by have := gr q qm; omega) (by simp)).mpr (dv q qm) s
  obtain ⟨q,qm,s,sp,s3,out,div⟩ := escape_product T nonempty
    (fun _ m => Nat.prime_of_mem_primeFactors (sub m)) A gr
    (fun q _ => MultiCubic.small_mod (q-1) 9 (by decide) (by decide)) cap
  obtain ⟨big,seed,period,ord⟩ := MultiCubic.primitive (cube q qm).1 sp s3 div
  obtain ⟨npos,prod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect unit
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod npos.ne'] at prod
  have cn : s∣(1+q^n.factorization q) := div.trans (dv q qm)
  have all := cn.trans (dvd_prod_of_mem (fun j : ℕ => 1+j^n.factorization j) (sub qm))
  change s ∣ (∏ j∈n.primeFactors,(1+j^n.factorization j)) at all
  rw [prod] at all
  have sn : s∣n := (sp.dvd_mul.mp all).resolve_left (fun d => by have := Nat.le_of_dvd (by decide : 0<2) d; omega)
  exact ⟨q,qm,s,Nat.mem_primeFactors.mpr ⟨sp,sn,npos.ne'⟩,out,big,seed,period,ord⟩
end MultiSupplier

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R1
open Finset

/-- Exact cubes have three unit suppliers. Every nonempty subset has an order-six successor outside it. -/
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let C := fun q => n.primeFactors.filter (fun p => q∣1+p^n.factorization p)
  let E := R.filter (fun q => 5≤q ∧ (∃ p ∈ S, ∃ b ∈ S, p<b ∧ 2*q∣p+1 ∧ 2*q∣b+1 ∧ 6*q≤b+1 ∧ (q%3=2 → 4*q≤p+1)) ∧ (∃ r ∈ R, r≠q ∧ q∣1+r^n.factorization r ∧ 2^((n.factorization r).factorization 2+1)∣q-1) ∧
    n.factorization q=3 ∧ (C q).card=3 ∧ (∀ x∈C q,¬q^2∣1+x^n.factorization x))
  4≤S.card → (∀ T⊆E, T.Nonempty →
    ∃ q∈T,∃ s∈n.primeFactors, s∉T ∧ 3 < s ∧ s∣q^3+1 ∧ 6∣s-1 ∧ orderOf (q:ZMod s)=6) → E.card≤K

/-- Primes of exponent at least four supplied by at least four distinct components. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let C := fun q => n.primeFactors.filter (fun p => q∣1+p^n.factorization p)
  4≤S.card → (R.filter (fun q => 5≤q ∧ (∃ p ∈ S, ∃ b ∈ S, p<b ∧ 2*q∣p+1 ∧ 2*q∣b+1 ∧ 6*q≤b+1 ∧ (q%3=2 → 4*q≤p+1)) ∧ (∃ r ∈ R, r≠q ∧ q∣1+r^n.factorization r ∧ 2^((n.factorization r).factorization 2+1)∣q-1) ∧
    4≤n.factorization q ∧ 4≤(C q).card)).card≤K

/-- Primes of exponent at least four with three suppliers, one contributing a square. -/
def H3 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let C := fun q => n.primeFactors.filter (fun p => q∣1+p^n.factorization p)
  4≤S.card → (R.filter (fun q => 5≤q ∧ (∃ p ∈ S, ∃ b ∈ S, p<b ∧ 2*q∣p+1 ∧ 2*q∣b+1 ∧ 6*q≤b+1 ∧ (q%3=2 → 4*q≤p+1)) ∧ (∃ r ∈ R, r≠q ∧ q∣1+r^n.factorization r ∧ 2^((n.factorization r).factorization 2+1)∣q-1) ∧
    4≤n.factorization q ∧ (C q).card=3 ∧ (∃ x ∈ C q, q^2∣1+x^n.factorization x))).card≤K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.H3 := by
  classical
  rintro ⟨A,ha⟩ ⟨B,hb⟩ ⟨D,hd⟩
  refine ⟨A+B+D,fun n unit => ?_⟩
  dsimp only
  intro many
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let C := fun q => n.primeFactors.filter (fun p => q∣1+p^n.factorization p)
  let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
    (∃ p ∈ S, ∃ b ∈ S, p<b ∧ 2*q∣p+1 ∧ 2*q∣b+1 ∧ 4*q≤b+1) ∧
    ∃ r ∈ R, r≠q ∧ q∣1+r^n.factorization r ∧ 2^((n.factorization r).factorization 2+1)∣q-1)
  let T1 := R.filter (fun q => 5≤q ∧ (∃ p ∈ S, ∃ b ∈ S, p<b ∧ 2*q∣p+1 ∧ 2*q∣b+1 ∧ 6*q≤b+1 ∧ (q%3=2 → 4*q≤p+1)) ∧ (∃ r ∈ R, r≠q ∧ q∣1+r^n.factorization r ∧ 2^((n.factorization r).factorization 2+1)∣q-1) ∧ n.factorization q=3 ∧ (C q).card=3 ∧ (∀ x∈C q,¬q^2∣1+x^n.factorization x))
  let T2 := R.filter (fun q => 5≤q ∧ (∃ p ∈ S, ∃ b ∈ S, p<b ∧ 2*q∣p+1 ∧ 2*q∣b+1 ∧ 6*q≤b+1 ∧ (q%3=2 → 4*q≤p+1)) ∧ (∃ r ∈ R, r≠q ∧ q∣1+r^n.factorization r ∧ 2^((n.factorization r).factorization 2+1)∣q-1) ∧ 4≤n.factorization q ∧ 4≤(C q).card)
  let T3 := R.filter (fun q => 5≤q ∧ (∃ p ∈ S, ∃ b ∈ S, p<b ∧ 2*q∣p+1 ∧ 2*q∣b+1 ∧ 6*q≤b+1 ∧ (q%3=2 → 4*q≤p+1)) ∧ (∃ r ∈ R, r≠q ∧ q∣1+r^n.factorization r ∧ 2^((n.factorization r).factorization 2+1)∣q-1) ∧ 4≤n.factorization q ∧ (C q).card=3 ∧ (∃ x ∈ C q, q^2∣1+x^n.factorization x))
  have cover : T⊆(T1∪T2)∪T3 := by
    intro q hq
    obtain ⟨qr,lo,_,_,⟨p,pm,b,bm,pb,d1,d2,_⟩,r,rm,rq,d3,period⟩ := mem_filter.mp hq
    obtain ⟨qf,_,_⟩ := mem_filter.mp qr
    obtain ⟨pf,_,pe⟩ := mem_filter.mp pm
    obtain ⟨bf,_,be⟩ := mem_filter.mp bm
    obtain ⟨rf,_,re⟩ := mem_filter.mp rm
    obtain ⟨space,res,ex,ct,cube,high⟩ := MultiSupplier.profile unit
      (Nat.prime_of_mem_primeFactors qf) lo pf bf rf pe be re pb d1 d2 d3
    by_cases eq3 : n.factorization q=3
    · obtain ⟨triple,simple⟩ := cube eq3
      have size : (C q).card=3 := by
        have bound := MultiSupplier.count_le unit (Nat.prime_of_mem_primeFactors qf) (by omega : q≠2)
        change (C q).card≤n.factorization q at bound
        change 3≤(C q).card at ct
        omega
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨qr,lo,⟨p,pm,b,bm,pb,d1,d2,space,res⟩,⟨r,rm,rq,d3,period⟩,eq3,size,simple⟩))
    · have four : 4≤n.factorization q := by omega
      rcases high four with manySources | ⟨size,squared⟩
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨qr,lo,⟨p,pm,b,bm,pb,d1,d2,space,res⟩,⟨r,rm,rq,d3,period⟩,four,manySources⟩))
      · exact mem_union_right _ (mem_filter.mpr
          ⟨qr,lo,⟨p,pm,b,bm,pb,d1,d2,space,res⟩,⟨r,rm,rq,d3,period⟩,four,size,squared⟩)
  have a : T1.card≤A := by
    apply ha n unit many
    intro U inc nonempty
    apply MultiSupplier.cubic_cut unit U nonempty
    · intro q qm
      exact (mem_filter.mp (mem_filter.mp (inc qm)).1).1
    · intro q qm
      obtain ⟨_,lo,_,_,ex,_,_⟩ := mem_filter.mp (inc qm)
      exact ⟨lo,ex⟩
    · intro q qm
      obtain ⟨_,_,⟨p,pm,b,bm,lt,d1,d2,_,_⟩,_,_⟩ := mem_filter.mp (inc qm)
      obtain ⟨pf,_,pe⟩ := mem_filter.mp pm
      obtain ⟨bf,_,be⟩ := mem_filter.mp bm
      refine ⟨p,mem_filter.mpr ⟨pf,?_⟩,b,mem_filter.mpr ⟨bf,?_⟩,lt.ne,pe,be⟩
      · simpa [pe,Nat.add_comm] using (dvd_mul_left q 2).trans d1
      · simpa [be,Nat.add_comm] using (dvd_mul_left q 2).trans d2
  have b : T2.card≤B := hb n unit many
  have d : T3.card≤D := hd n unit many
  change T.card≤_
  have c := card_le_card cover
  have ab := card_union_le T1 T2
  have abc := card_union_le (T1∪T2) T3
  omega
end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R1
