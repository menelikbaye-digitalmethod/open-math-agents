import OMAStatements.S_mo_479729
import Mathlib

/-! A reduction of Sun's inequality to log-concavity in the mass at fixed
part-size cap. H1 is handled by periodic polynomials, H2 is a finite
rectangle, and H3 is the range of a uniform tilted Fourier estimate. -/
/- Removing a column of height k converts partitions of m+k with k parts
to partitions of m with at most k parts. -/
namespace PartitionBoundary
open Multiset Nat.Partition OMA.S_mo_479729

private lemma increase_sum (s : Multiset ℕ) :
    (s.map Nat.succ).sum = s.sum+s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [ih]; omega

private lemma parts_bound (s : Multiset ℕ) (pos : ∀ x∈s, 0<x) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := pos x (by simp)
    have hs := ih (fun y hy => pos y (by simp [hy]))
    simp; omega

private lemma restore (s : Multiset ℕ) (pos : ∀ x∈s, 0<x) :
    (((s.filter (1 < ·)).map Nat.pred).map Nat.succ) +
      replicate (s.card-(s.filter (1 < ·)).card) 1 = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := pos x (by simp)
    have hs := ih (fun y hy => pos y (by simp [hy]))
    by_cases h : 1<x
    · simp only [filter_cons_of_pos _ h,map_cons,card_cons,Nat.add_sub_add_right,Multiset.cons_add,hs]
      rw [Nat.succ_pred_eq_of_pos hx]
    · obtain rfl : x=1 := by omega
      have le := Multiset.card_le_card (Multiset.filter_le (1 < ·) s)
      simp only [filter_cons_of_neg _ (lt_irrefl 1),card_cons]
      rw [show s.card+1-(s.filter (1 < ·)).card=(s.card-(s.filter (1 < ·)).card)+1 by omega,
        replicate_succ,Multiset.add_cons,hs]

private lemma strip_padded (s : Multiset ℕ) (pos : ∀ x∈s, 0<x) (r : ℕ) :
    (((s.map Nat.succ+replicate r 1).filter (1 < ·)).map Nat.pred)=s := by
  have h₁ : (s.map Nat.succ).filter (1 < ·) = s.map Nat.succ := by
    apply Multiset.filter_eq_self.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    have := pos y hy
    omega
  have h₂ : (replicate r 1).filter (1 < ·)=0 := by
    exact Multiset.filter_eq_nil.mpr (fun x hx => by
      have := (Multiset.eq_of_mem_replicate hx); omega)
  simp [filter_add,h₁,h₂,map_map]

theorem plateau (m k : ℕ) (mk : m ≤ k) : p (m+k) k = Fintype.card (Nat.Partition m) := by
  classical
  let A := {q : Nat.Partition (m+k) | q.parts.card = k}
  let dec (q : A) : Multiset ℕ := (q.1.parts.filter (1 < ·)).map Nat.pred
  have restoreQ (q : A) : (dec q).map Nat.succ+replicate (k-(dec q).card) 1 = q.1.parts := by
    have h := restore q.1.parts (fun _ => q.1.parts_pos)
    simpa only [dec,card_map,show q.1.parts.card=k from q.2] using h
  have bound (q : A) : (dec q).card ≤ k := by
    simpa only [dec,card_map,←show q.1.parts.card=k from q.2] using Multiset.card_le_card (Multiset.filter_le (1 < ·) q.1.parts)
  let down (q : A) : Nat.Partition m :=
    ⟨dec q,by
       intro x hx
       obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
       have := (Multiset.mem_filter.mp hy).2
       change 0 < y-1
       omega,by
       have h := congrArg Multiset.sum (restoreQ q)
       simp only [sum_add,increase_sum,sum_replicate,nsmul_eq_mul,mul_one,Nat.cast_id,q.1.parts_sum] at h
       have := bound q
       omega⟩
  have pb (r : Nat.Partition m) : r.parts.card ≤ k :=
    (parts_bound _ (fun _ => r.parts_pos)).trans (r.parts_sum.le.trans mk)
  let up (r : Nat.Partition m) : A := ⟨⟨r.parts.map Nat.succ+replicate (k-r.parts.card) 1,by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx|hx
    · obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hx; omega
    · rw [Multiset.eq_of_mem_replicate hx]; decide, by
    simp only [sum_add,increase_sum,sum_replicate,nsmul_eq_mul,mul_one,Nat.cast_id,r.parts_sum]
    have := pb r; omega⟩,by
    change (r.parts.map Nat.succ+replicate (k-r.parts.card) 1).card=k
    simp only [card_add,card_map,card_replicate]
    have := pb r; omega⟩
  let e : A ≃ Nat.Partition m :=
    ⟨down,up,fun q => Subtype.ext (Nat.Partition.ext (restoreQ q)),fun r => Nat.Partition.ext
      (strip_padded _ (fun _ => r.parts_pos) _)⟩
  simpa [A,p,Fintype.card_subtype] using Fintype.card_congr e

end PartitionBoundary

/- Explicit uniform estimates for the first three columns of the partition table. -/
namespace PartitionFewParts
open Multiset OMA.S_mo_479729

lemma one (n : ℕ) : p n 1 ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨i,hi⟩ := Multiset.card_eq_one.mp (Finset.mem_filter.mp ha).2
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp (Finset.mem_filter.mp hb).2
  have ei := a.parts_sum
  have ej := b.parts_sum
  rw [hi,sum_singleton] at ei
  rw [hj,sum_singleton] at ej
  exact Nat.Partition.ext (by rw [hi,hj,ei,ej])

lemma two (n : ℕ) : n/2 ≤ p n 2 := by
  classical
  let S := Finset.univ.filter (fun q : Nat.Partition n => q.parts.card=2)
  let mk (x : Fin (n/2)) : Nat.Partition n :=
    ⟨(x.val+1) ::ₘ {n-(x.val+1)},by
        intro y hy
        simp only [mem_cons,mem_singleton] at hy
        have := x.isLt
        omega,by simp only [sum_cons,sum_singleton]; have := x.isLt; omega⟩
  let f (x : Fin (n/2)) : ↥S := ⟨mk x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [mk]⟩⟩
  have inj : Function.Injective f := by
    intro x y eq
    have e := congrArg (fun q : ↥S => q.1.parts) eq
    have hx : x.val+1 ∈ (mk y).parts := by
      change (mk x).parts=(mk y).parts at e
      rw [←e]; simp [mk]
    simp only [mk,mem_cons,mem_singleton] at hx
    apply Fin.ext
    have := x.isLt
    have := y.isLt
    omega
  simpa [S,p,Fintype.card_subtype] using Fintype.card_le_of_injective f inj

lemma three (n : ℕ) : p n 3 ≤ (n/3)*(n/2) := by
  classical
  let S := Finset.univ.filter (fun q : Nat.Partition n => q.parts.card=3)
  have pick (q : ↥S) : ∃ a b c : ℕ, 0<a ∧ a≤b ∧ b≤c ∧ a+b+c=n ∧ q.1.parts={a,b,c} := by
    have len : (q.1.parts.sort (· ≤ ·)).length=3 :=
      (Multiset.length_sort ..).trans (Finset.mem_filter.mp q.2).2
    obtain ⟨a,b,c,ls⟩ := List.length_eq_three.mp len
    have ord := q.1.parts.pairwise_sort (· ≤ ·)
    rw [ls] at ord
    have ms := q.1.parts.sort_eq (· ≤ ·)
    rw [ls] at ms
    have sh : q.1.parts={a,b,c} := ms.symm
    have pos := q.1.parts_pos (i:=a) (by rw [sh]; simp)
    have sum := q.1.parts_sum
    rw [sh] at sum
    simp at sum ord
    exact ⟨a,b,c,pos,ord.1.1,ord.2,by omega,sh⟩
  choose a b c h using pick
  let f (q : ↥S) : Fin (n/3) × Fin (n/2) :=
    (⟨a q-1,by have := h q; omega⟩,⟨b q-1,by have := h q; omega⟩)
  have inj : Function.Injective f := by
    intro q r eq
    have hq := h q
    have hr := h r
    have ea := congrArg (fun t : Fin (n/3) × Fin (n/2) => t.1.val) eq
    have eb := congrArg (fun t : Fin (n/3) × Fin (n/2) => t.2.val) eq
    change a q-1=a r-1 at ea
    change b q-1=b r-1 at eb
    apply Subtype.ext
    apply Nat.Partition.ext
    rw [hq.2.2.2.2,hr.2.2.2.2,show a q=a r by omega,show b q=b r by omega,show c q=c r by omega]
  simpa [S,p,Fintype.card_subtype] using Fintype.card_le_of_injective f inj

theorem strict_two {n : ℕ} (hn : 6 ≤ n) : p n 1 * p n 3 < p n 2^2 := by
  calc
    p n 1 * p n 3 ≤ 1*((n/3)*(n/2)) := Nat.mul_le_mul (one n) (three n)
    _ < (n/2)*(n/2) := by rw [one_mul]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ ≤ p n 2^2 := by rw [pow_two]; exact Nat.mul_le_mul (two n) (two n)

end PartitionFewParts

/- Split a partition according to whether it contains a part of size one. -/
namespace PartitionRecurrence
open Multiset OMA.S_mo_479729
noncomputable section

lemma card_parts (n k : ℕ) : Fintype.card (({q : Nat.Partition n // q.parts.card=k}))=p n k := by
  classical
  simp [p,Fintype.card_subtype]

private lemma inc_sum (s : Multiset ℕ) : (s.map Nat.succ).sum = s.sum+s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [ih]; omega

private lemma map_back (s : Multiset ℕ) (h : ∀ x∈s, 0<x) :
    (s.map Nat.pred).map Nat.succ=s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [map_cons,Nat.succ_pred_eq_of_pos (h x (by simp)),
      ih (fun y hy => h y (by simp [hy]))]

private lemma withOne (n k : ℕ) :
    Nonempty ({q : ({q : Nat.Partition (n+1) // q.parts.card=(k+1)}) // 1∈q.1.parts} ≃ ({q : Nat.Partition n // q.parts.card=k})) := by
  refine ⟨{
      toFun q := by
        let t := q.1.1.parts.erase 1
        have he : 1 ::ₘ t=q.1.1.parts := Multiset.cons_erase q.2
        have hs := congrArg Multiset.sum he
        have hc := congrArg Multiset.card he
        simp only [sum_cons,q.1.1.parts_sum] at hs
        simp only [card_cons,q.1.2] at hc
        exact ⟨⟨t,fun hx => q.1.1.parts_pos (Multiset.erase_subset _ _ hx),by omega⟩,by change t.card=k; omega⟩
      invFun q := ⟨⟨⟨1 ::ₘ q.1.parts,by
        intro x hx
        rcases mem_cons.mp hx with rfl|hx
        · decide
        · exact q.1.parts_pos hx,by simp [q.1.parts_sum,Nat.add_comm]⟩,by simp [q.2]⟩,by simp⟩
      left_inv q := Subtype.ext (Subtype.ext (Nat.Partition.ext (Multiset.cons_erase q.2)))
      right_inv q := Subtype.ext (Nat.Partition.ext (Multiset.erase_cons_head ..))
  }⟩

private lemma withoutOne (n k : ℕ) (hk : k ≤ n) :
    Nonempty ({q : ({q : Nat.Partition (n+1) // q.parts.card=(k+1)}) // 1∉q.1.parts} ≃ ({q : Nat.Partition (n-k) // q.parts.card=(k+1)})) := by
  refine ⟨{
      toFun q := by
        let t := q.1.1.parts.map Nat.pred
        have back : t.map Nat.succ=q.1.1.parts := map_back _ (fun _ => q.1.1.parts_pos)
        have hs := congrArg Multiset.sum back
        have hc : t.card=k+1 := by simpa [t] using q.1.2
        rw [inc_sum,hc,q.1.1.parts_sum] at hs
        refine ⟨⟨t,?_,by omega⟩,hc⟩
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        have ip := q.1.1.parts_pos hi
        have ne : i≠1 := fun h => q.2 (h ▸ hi)
        change 0 < i-1
        omega
      invFun q := by
        let t := q.1.parts.map Nat.succ
        have hs : t.sum=n+1 := by rw [inc_sum,q.1.parts_sum,q.2]; omega
        refine ⟨⟨⟨t,?_,hs⟩,by simpa [t] using q.2⟩,?_⟩
        · intro x hx
          obtain ⟨_,_,rfl⟩ := mem_map.mp hx; omega
        · intro hx
          obtain ⟨i,hi,he⟩ := mem_map.mp hx
          have := q.1.parts_pos hi
          omega
      left_inv q := Subtype.ext (Subtype.ext (Nat.Partition.ext (map_back _ fun _ => q.1.1.parts_pos)))
      right_inv q := Subtype.ext (Nat.Partition.ext (by change ((q.1.parts.map Nat.succ).map Nat.pred)=_; simp [map_map]))
  }⟩

theorem split (n k : ℕ) (hk : k ≤ n) :
    p (n+1) (k+1)=p n k+p (n-k) (k+1) := by
  classical
  let e := ((Equiv.sumCompl (fun q : ({q : Nat.Partition (n+1) // q.parts.card=(k+1)}) => 1∈q.1.parts)).symm).trans
    (Equiv.sumCongr (Classical.choice (withOne n k)) (Classical.choice (withoutOne n k hk)))
  simpa only [Fintype.card_sum,card_parts] using Fintype.card_congr e

end
end PartitionRecurrence

/- Uniform binomial upper and lower estimates for partitions into exactly k parts. -/
namespace PartitionEstimates
open OMA.S_mo_479729 Nat

private lemma pascal_segment (b t k : ℕ) :
    b.choose (k+1) + t*b.choose k ≤ (b+t).choose (k+1) ∧
    (b+t).choose (k+1) ≤ b.choose (k+1)+t*(b+t-1).choose k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [←Nat.add_assoc,Nat.choose_succ_succ',Nat.succ_mul,Nat.succ_mul]
    simp only [Nat.add_sub_cancel]
    have mono := Nat.choose_le_choose k (show b ≤ b+t by omega)
    have mono' := Nat.mul_le_mul_left t (Nat.choose_le_choose k (show b+t-1 ≤ b+t by omega))
    omega

private lemma one_eq (n : ℕ) : p (n+1) 1=1 := by
  have low : 0<p (n+1) 1 := by
    apply Finset.card_pos.mpr
    exact ⟨Nat.Partition.indiscrete _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩
  exact Nat.le_antisymm (PartitionFewParts.one _) low

private lemma empty_of_lt (n k : ℕ) (h : n<k) : p n k=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hcard := (Finset.mem_filter.mp hq).2
  have lb (s : Multiset ℕ) (pos : ∀ x∈s, 0<x) : s.card ≤ s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      have := ih (fun y hy => pos y (by simp [hy]))
      have := pos x (by simp)
      simp; omega
  have := lb q.parts (fun _ => q.parts_pos)
  rw [q.parts_sum,hcard] at this
  omega

theorem bounds (n k : ℕ) :
    n.choose k ≤ (k+1).factorial*p (n+1) (k+1) ∧
      (k+1).factorial*p (n+1) (k+1) ≤ (n+(k+1).choose 2).choose k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases k with
    | zero => simp [one_eq]
    | succ k =>
      by_cases small : n<k+1
      · rw [empty_of_lt _ _ (by omega),Nat.choose_eq_zero_of_lt small]
        simp
      have pos : 0<n := by omega
      have prev := ih (n-1) (by omega) k
      rw [Nat.sub_add_cancel pos] at prev
      have decomp := PartitionRecurrence.split n (k+1) (by omega)
      rw [decomp,mul_add]
      have fac : (k+2).factorial=(k+2)*(k+1).factorial := Nat.factorial_succ _
      have ex : (k+2).choose 2=(k+1)+(k+1).choose 2 := by
        rw [Nat.choose_succ_succ (k+1) 1,Nat.choose_one_right]
      let B := n-1+(k+1).choose 2
      have base : n+(k+2).choose 2 = B+(k+2) := by dsimp [B]; omega
      have topStep := (pascal_segment B (k+2) k).1
      have prevLow := Nat.mul_le_mul_left (k+2) prev.1
      have prevHigh := Nat.mul_le_mul_left (k+2) prev.2
      change _ ≤ _ * _ + _ ∧ _ * _ + _ ≤ (n+(k+2).choose 2).choose (k+1)
      rw [base]
      change _ ≤ (k+2).factorial*p n (k+1)+_ ∧ (k+2).factorial*p n (k+1)+_ ≤ _
      rw [fac,mul_assoc]
      by_cases eq : n=k+1
      · subst n
        rw [Nat.sub_self,empty_of_lt 0 (k+2) (by omega),mul_zero,add_zero]
        have d : p (k+1) (k+1)=1 := by simpa using PartitionBoundary.plateau 0 (k+1) (by omega)
        constructor
        · rw [Nat.choose_self,d,mul_one]
          exact Nat.mul_pos (by omega) (Nat.factorial_pos _)
        · change _ ≤ (k+2)*B.choose k at prevHigh
          exact prevHigh.trans ((Nat.le_add_left _ _).trans topStep)
      · have rest := ih (n-(k+2)) (by omega) (k+1)
        rw [show n-(k+2)+1=n-(k+1) by omega] at rest
        have restUpper : (n-(k+2)+(k+2).choose 2)=B := by dsimp [B]; omega
        rw [restUpper,fac] at rest
        have lowStep := (pascal_segment (n-(k+2)) (k+2) k).2
        rw [Nat.sub_add_cancel (by omega : k+2 ≤ n)] at lowStep
        change _ ≤ _ ∧ _ ≤ _
        constructor
        · omega
        · change _ ≤ (k+2)*B.choose k at prevHigh
          omega

end PartitionEstimates

/- Bernoulli's inequality separates the two neighboring partition bounds. -/
namespace PartitionPowerGap
open Nat

lemma separate {x y j d : ℕ} (xp : 0<x) (hy : y≤x) (gap : (j+3)*d*(x-y)<2*x) :
    (j+1)*x^d < (j+3)*y^d := by
  have hx : 0<(x:ℝ) := by exact_mod_cast xp
  have hg : ((j:ℝ)+3)*d*((x:ℝ)-y)<2*x := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hy] using
      (show (((j+3)*d*(x-y):ℕ):ℝ) < ((2*x:ℕ):ℝ) by exact_mod_cast gap)
  have lb := one_add_mul_sub_le_pow (a:=(y:ℝ)/x) (by linarith [show 0 ≤ (y:ℝ)/x by positivity]) d
  have small : (j:ℝ)+1 < (j+3)*(1+(d:ℝ)*((y:ℝ)/x-1)) := by
    field_simp [hx.ne']
    nlinarith
  have h := small.trans_le (mul_le_mul_of_nonneg_left lb (show (0:ℝ) ≤ j+3 by positivity))
  rw [div_pow,←mul_div_assoc,lt_div_iff₀ (pow_pos hx _)] at h
  exact_mod_cast h

lemma scale (n j : ℕ) (hn : (j+3)^4 ≤ n) :
    (j+1)*(n+(j+3).choose 2)^(2*j+2) < (j+3)*(n-j)^(2*j+2) := by
  have large := (Nat.le_self_pow (by decide : 4≠0) (j+3)).trans hn
  have jn : j≤n := by omega
  have loss : j+(j+3).choose 2 ≤ (j+3)^2 := by
    rw [Nat.choose_two_right]
    have h := Nat.div_le_self ((j+3)*(j+3-1)) 2
    rw [show j+3-1=j+2 by omega] at h ⊢
    nlinarith
  apply separate (by omega) (by omega)
  have eq : n+(j+3).choose 2-(n-j)=j+(j+3).choose 2 := by omega
  rw [eq]
  calc
    (j+3)*(2*j+2)*(j+(j+3).choose 2) ≤ (j+3)*(2*j+2)*(j+3)^2 := Nat.mul_le_mul_left _ loss
    _ < 2*(j+3)^4 := by nlinarith [Nat.zero_le (j^3),Nat.zero_le (j^2),Nat.zero_le j]
    _ ≤ 2*(n+(j+3).choose 2) := by omega

end PartitionPowerGap

/- Strict log-concavity in the number of parts whenever n exceeds (k+1)^4. -/
namespace PartitionSparse
open OMA.S_mo_479729 Nat


private lemma coarse (n j : ℕ) :
    (n+1-j)^j ≤ (j.factorial*(j+1).factorial)*p (n+1) (j+1) ∧
    (j.factorial*(j+1).factorial)*p (n+1) (j+1) ≤ (n+(j+1).choose 2)^j := by
  obtain ⟨lower,upper⟩ := PartitionEstimates.bounds n j
  have lo := Nat.mul_le_mul_left j.factorial lower
  have hi := Nat.mul_le_mul_left j.factorial upper
  rw [←Nat.descFactorial_eq_factorial_mul_choose] at lo hi
  rw [mul_assoc]
  exact ⟨(Nat.pow_sub_le_descFactorial _ _).trans lo,hi.trans (Nat.descFactorial_le_pow _ _)⟩

lemma strict (n j : ℕ) (hn : (j+3)^4 ≤ n) :
    p (n+1) (j+1)*p (n+1) (j+3) < p (n+1) (j+2)^2 := by
  let weight := fun j : ℕ => j.factorial*(j+1).factorial
  let x := n+(j+3).choose 2
  let y := n-j
  let a := p (n+1) (j+1)
  let b := p (n+1) (j+2)
  let c := p (n+1) (j+3)
  have left : weight j*a ≤ x^j :=
    (coarse n j).2.trans (Nat.pow_le_pow_left (Nat.add_le_add_left
      (Nat.choose_le_choose 2 (by omega : j+1 ≤ j+3)) n) j)
  have right : weight (j+2)*c ≤ x^(j+2) := (coarse n (j+2)).2
  have center : y^(j+1) ≤ weight (j+1)*b := by
    simpa only [y,Nat.add_sub_add_right] using (coarse n (j+1)).1
  have prod := Nat.mul_le_mul left right
  rw [←pow_add,show j+(j+2)=2*j+2 by omega] at prod
  have sq := Nat.pow_le_pow_left center 2
  rw [←pow_mul,show (j+1)*2=2*j+2 by omega] at sq
  have sep := (Nat.mul_le_mul_left (j+1) prod).trans_lt ((PartitionPowerGap.scale n j hn).trans_le (Nat.mul_le_mul_left (j+3) sq))
  have ident : (j+1)*weight j*weight (j+2) = (j+3)*(weight (j+1))^2 := by
    simp only [weight,Nat.factorial_succ]
    ring
  have sc : ((j+3)*(weight (j+1))^2)*(a*c) < ((j+3)*(weight (j+1))^2)*b^2 := by
    calc
      ((j+3)*(weight (j+1))^2)*(a*c) = (j+1)*(weight j*a*(weight (j+2)*c)) := by rw [←ident]; ring
      _ < (j+3)*(weight (j+1)*b)^2 := sep
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left sc

theorem sparse {n k : ℕ} (hk : 2 ≤ k) (hn : (k+1)^4 < n) :
    p n (k-1)*p n (k+1) < p n k^2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  cases n with
  | zero => omega
  | succ n =>
    have h := strict n j (by rw [show j+3=2+j+1 by omega]; omega)
    rw [show 2+j-1=j+1 by omega,show 2+j+1=j+3 by omega,show 2+j=j+2 by omega]
    exact h

end PartitionSparse

/- The explicit neighboring binomial estimates already prove the complete
three-part column in Sun's range. -/
namespace PartitionThree
open Nat OMA.S_mo_479729

theorem strict {N : ℕ} (hn : 27≤N) : p N 2 * p N 4 < p N 3 ^ 2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  let a := p (27+m) 2
  let b := p (27+m) 3
  let c := p (27+m) 4
  have upper₂ := (PartitionEstimates.bounds (26+m) 1).2
  have lower₃ := (PartitionEstimates.bounds (26+m) 2).1
  have upper₄ := (PartitionEstimates.bounds (26+m) 3).2
  have lo := Nat.mul_le_mul_left ((2:ℕ).factorial) lower₃
  have hi := Nat.mul_le_mul_left ((3:ℕ).factorial) upper₄
  rw [←Nat.descFactorial_eq_factorial_mul_choose] at lo hi
  norm_num [Nat.choose_one_right,Nat.choose_two_right,Nat.factorial] at upper₂
  norm_num [Nat.descFactorial_succ,Nat.factorial] at lo hi
  have e : 26+m+1=27+m := by omega
  rw [e] at upper₂ lo hi
  change 2*a ≤ _ at upper₂
  change _ ≤ 2*(6*b) at lo
  change 6*(24*c) ≤ _ at hi
  have prod := Nat.mul_le_mul upper₂ hi
  have sq := Nat.pow_le_pow_left lo 2
  change a*c < b^2
  have h2 : 26+m+6-1=m+31 := by omega
  have h3 : 26+m+6-2=m+30 := by omega
  rw [show Nat.choose 4 2 = 6 by decide,h2,h3] at prod
  nlinarith [Nat.zero_le (m^2),Nat.zero_le (m^3),Nat.zero_le (m^4)]

end PartitionThree



namespace PartitionColumn4
open Nat OMA.S_mo_479729

theorem large {N : ℕ} (hn : 86≤N) : p N 3 * p N 5 < p N 4^2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  let a := p (86+m) 3
  have rawa := (PartitionEstimates.bounds (85+m) 2).2
  have ha := Nat.mul_le_mul_left ((2:ℕ).factorial) rawa
  rw [←Nat.descFactorial_eq_factorial_mul_choose] at ha
  rw [show Nat.choose (2+1) 2 = 3 by decide] at ha
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero] at ha
  rw [show 85+m+1=86+m by omega] at ha
  have abound : 12*a ≤ (m+87)*(m+88) := by
    rw [show 85+m+3-1=m+87 by omega] at ha
    convert ha using 1 <;> dsimp [a] <;> ring
  let b := p (86+m) 4
  have rawb := (PartitionEstimates.bounds (85+m) 3).1
  have hb := Nat.mul_le_mul_left ((3:ℕ).factorial) rawb
  rw [←Nat.descFactorial_eq_factorial_mul_choose] at hb
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero] at hb
  rw [show 85+m+1=86+m by omega] at hb
  have bbound : (m+83)*(m+84)*(m+85) ≤ 144*b := by
    rw [show 85+m-2=m+83 by omega, show 85+m-1=m+84 by omega] at hb
    convert hb using 1 <;> dsimp [b] <;> ring
  let c := p (86+m) 5
  have rawc := (PartitionEstimates.bounds (85+m) 4).2
  have hc := Nat.mul_le_mul_left ((4:ℕ).factorial) rawc
  rw [←Nat.descFactorial_eq_factorial_mul_choose] at hc
  rw [show Nat.choose (4+1) 2 = 10 by decide] at hc
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero] at hc
  rw [show 85+m+1=86+m by omega] at hc
  have cbound : 2880*c ≤ (m+92)*(m+93)*(m+94)*(m+95) := by
    rw [show 85+m+10-3=m+92 by omega, show 85+m+10-2=m+93 by omega, show 85+m+10-1=m+94 by omega] at hc
    convert hc using 1 <;> dsimp [c] <;> ring
  have prod := Nat.mul_le_mul abound cbound
  have sq := Nat.pow_le_pow_left bbound 2
  change a*c < b^2
  nlinarith only [prod,sq,Nat.zero_le (m^1),Nat.zero_le (m^2),Nat.zero_le (m^3),Nat.zero_le (m^4),Nat.zero_le (m^5),Nat.zero_le (m^6)]

end PartitionColumn4

namespace PartitionColumn5
open Nat OMA.S_mo_479729

theorem large {N : ℕ} (hn : 224≤N) : p N 4 * p N 6 < p N 5^2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  let a := p (224+m) 4
  have rawa := (PartitionEstimates.bounds (223+m) 3).2
  have ha := Nat.mul_le_mul_left ((3:ℕ).factorial) rawa
  rw [←Nat.descFactorial_eq_factorial_mul_choose] at ha
  rw [show Nat.choose (3+1) 2 = 6 by decide] at ha
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero] at ha
  rw [show 223+m+1=224+m by omega] at ha
  have abound : 144*a ≤ (m+227)*(m+228)*(m+229) := by
    rw [show 223+m+6-2=m+227 by omega, show 223+m+6-1=m+228 by omega] at ha
    convert ha using 1 <;> dsimp [a] <;> ring
  let b := p (224+m) 5
  have rawb := (PartitionEstimates.bounds (223+m) 4).1
  have hb := Nat.mul_le_mul_left ((4:ℕ).factorial) rawb
  rw [←Nat.descFactorial_eq_factorial_mul_choose] at hb
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero] at hb
  rw [show 223+m+1=224+m by omega] at hb
  have bbound : (m+220)*(m+221)*(m+222)*(m+223) ≤ 2880*b := by
    rw [show 223+m-3=m+220 by omega, show 223+m-2=m+221 by omega, show 223+m-1=m+222 by omega] at hb
    convert hb using 1 <;> dsimp [b] <;> ring
  let c := p (224+m) 6
  have rawc := (PartitionEstimates.bounds (223+m) 5).2
  have hc := Nat.mul_le_mul_left ((5:ℕ).factorial) rawc
  rw [←Nat.descFactorial_eq_factorial_mul_choose] at hc
  rw [show Nat.choose (5+1) 2 = 15 by decide] at hc
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero] at hc
  rw [show 223+m+1=224+m by omega] at hc
  have cbound : 86400*c ≤ (m+234)*(m+235)*(m+236)*(m+237)*(m+238) := by
    rw [show 223+m+15-4=m+234 by omega, show 223+m+15-3=m+235 by omega, show 223+m+15-2=m+236 by omega, show 223+m+15-1=m+237 by omega] at hc
    convert hc using 1 <;> dsimp [c] <;> ring
  have prod := Nat.mul_le_mul abound cbound
  have sq := Nat.pow_le_pow_left bbound 2
  change a*c < b^2
  nlinarith only [prod,sq,Nat.zero_le (m^1),Nat.zero_le (m^2),Nat.zero_le (m^3),Nat.zero_le (m^4),Nat.zero_le (m^5),Nat.zero_le (m^6),Nat.zero_le (m^7),Nat.zero_le (m^8)]

end PartitionColumn5

namespace PartitionDefect
open OMA.S_mo_479729

/-- Just below the plateau, the omitted partitions are counted by initial
values of the unrestricted partition function. -/
theorem formula (k r : ℕ) (h : r ≤ k+2) :
    p (k+r+k) k + ∑ j ∈ Finset.range r, Fintype.card (Nat.Partition j) =
      Fintype.card (Nat.Partition (k+r)) := by
  induction r generalizing k with
  | zero => simp [PartitionBoundary.plateau]
  | succ r ih =>
    have shifted := ih (k+1) (by omega)
    have small := PartitionBoundary.plateau r (k+1) (by omega)
    have step := PartitionRecurrence.split (k+(r+1)+k) k (by omega)
    rw [show k+(r+1)+k-k=r+(k+1) by omega,small] at step
    rw [show k+1+r=k+(r+1) by omega,show k+(r+1)+(k+1)=k+(r+1)+k+1 by omega,step] at shifted
    rw [Finset.sum_range_succ]
    omega

end PartitionDefect

/- A finite table for evaluating the exact partition counts, with
correctness proved against the catalogue's multiset definition. -/
namespace PartitionCertificates
open OMA.S_mo_479729

private lemma entry {K k : ℕ} (h : k≤K) (f : Fin (K+1) → ℕ) :
    (List.ofFn f).getD k 0 = f ⟨k,by omega⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using (show k<K+1 by omega)),List.getElem_ofFn]

private lemma empty_part (n : ℕ) : p (n+1) 0=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q h
  have he := Multiset.card_eq_zero.mp (Finset.mem_filter.mp h).2
  have sum := q.parts_sum
  rw [he,Multiset.sum_zero] at sum
  omega

private lemma too_many (n k : ℕ) (h : n<k) : p n k=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hc := (Finset.mem_filter.mp hq).2
  have bound (s : Multiset ℕ) (pos : ∀ a∈s, 0<a) : s.card ≤ s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have := ih (fun i hi => pos i (by simp [hi]))
      have := pos a (by simp)
      simp; omega
  have := bound q.parts (fun _ => q.parts_pos)
  rw [q.parts_sum,hc] at this
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem rows_exist : ∃ rows : ℕ → ℕ → List (List ℕ),
    (∀ K n d k : ℕ, d≤n → k≤K → ((rows K n).getD d []).getD k 0 = p (n-d) k) ∧
    (∀ i : Fin 226, ∀ j : Fin 76, 27 ≤ i.val → 1 ≤ j.val → j.val+26 ≤ i.val →
      let row := (rows 76 225).getD (225-i.val) []
      row.getD (j.val-1) 0 * row.getD (j.val+1) 0 < row.getD j.val 0 ^2) ∧
    (4*((rows 26 52).getD 0 []).getD 26 0 ≤ 5*((rows 26 52).getD 2 []).getD 25 0) ∧
    (∀ i : Fin 76,
      let tally := fun r : ℕ => ∑ j ∈ Finset.range r, ((rows 76 152).getD (152-2*j) []).getD j 0
      let x := tally (i.val-2)
      let y := tally i.val
      let z := tally (i.val+2)
      5*x ≤ 4*y ∧ 40*y ≤ 16*z+25*x ∧ x*z ≤ y^2) ∧
    (let v := fun j : ℕ => ((rows 39 78).getD (78-(j+j)) []).getD j 0
     5*v 39 ≤ 6*v 38 ∧
     (∀ i : Fin 39, v i.val*6^(38-i.val) ≤ v 38*5^(38-i.val)) ∧
     (∀ i : Fin 12, v (26+i.val-1)*v (26+i.val+1)<v (26+i.val)^2)) := by
  let rows (K : ℕ) : ℕ → List (List ℕ) := Nat.rec
    [List.ofFn (fun i : Fin (K+1) => if i.val=0 then 1 else 0)]
    (fun n past =>
      List.ofFn (fun i : Fin (K+1) => match i.val with
        | 0 => 0
        | j+1 => if j≤n then (past.getD 0 []).getD j 0 + (past.getD j []).getD (j+1) 0 else 0) :: past)
  have base_eq (K : ℕ) : rows K 0 = [List.ofFn (fun i : Fin (K+1) => if i.val=0 then 1 else 0)] := rfl
  have succ_eq (K n : ℕ) : rows K (n+1) =
      List.ofFn (fun i : Fin (K+1) => match i.val with
        | 0 => 0
        | j+1 => if j≤n then ((rows K n).getD 0 []).getD j 0 + ((rows K n).getD j []).getD (j+1) 0 else 0) :: rows K n := rfl
  refine ⟨rows,?_,?_,?_,?_,?_⟩
  · intro K n d k hd hk
    induction n generalizing d k with
    | zero =>
      obtain rfl : d=0 := by omega
      simp only [base_eq,List.getD_cons_zero,entry hk,Nat.zero_sub]
      by_cases z : k=0
      · subst k
        simp [p]
      · simp [z,too_many 0 k (by omega)]
    | succ n ih =>
      cases d with
      | succ d => simpa only [succ_eq,List.getD_cons_succ,Nat.succ_sub_succ_eq_sub] using ih d k (by omega) hk
      | zero =>
        simp only [succ_eq,List.getD_cons_zero,entry hk,Nat.sub_zero]
        cases k with
        | zero => exact (empty_part n).symm
        | succ j =>
          by_cases small : j≤n
          · simp only [small,if_true]
            rw [ih 0 j (by omega) (by omega),ih j (j+1) small hk,Nat.sub_zero]
            exact (PartitionRecurrence.split n j small).symm
          · simp [small,too_many (n+1) (j+1) (by omega)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end PartitionCertificates

namespace PartitionFiniteTriangle
open OMA.S_mo_479729

theorem small (n k : ℕ) (hn : 27 ≤ n) (hk : 1 ≤ k) (upper : k+26 ≤ n)
    (nb : n≤225) (kb : k≤75) : p n (k-1)*p n (k+1)<p n k^2 := by
  obtain ⟨rows,correct,verified,_⟩ := PartitionCertificates.rows_exist
  have h := verified ⟨n,by omega⟩ ⟨k,by omega⟩ hn hk upper
  dsimp only at h
  rw [correct 76 225 (225-n) (k-1) (by omega) (by omega),
    correct 76 225 (225-n) (k+1) (by omega) (by omega),
    correct 76 225 (225-n) k (by omega) (by omega),
    show 225-(225-n)=n by omega] at h
  exact h

end PartitionFiniteTriangle

namespace PartitionRatio


theorem positive (m : ℕ) : 0 < (Fintype.card (Nat.Partition m)) :=
  Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete _⟩

private theorem propagate (F : ℕ → ℕ) (fp : ∀ j, 0<F j) (baseCase : 4*F 26 ≤ 5*F 25) (lc : ∀ m : ℕ, 26 ≤ m →  F (m-1)*F (m+1)<F m^2)
    (m : ℕ) (hm : 26 ≤ m) : 4*F m ≤ 5*F (m-1) := by
  induction m,hm using Nat.le_induction with
  | base =>
    simpa only [Nat.reduceSub] using baseCase
  | succ m hm ih =>
    have a := Nat.mul_lt_mul_of_pos_left (lc m hm) (by decide : 0<4)
    have b := Nat.mul_le_mul_right (F m) ih
    have h : F (m-1)*(4*F (m+1)) ≤ F (m-1)*(5*F m) := by nlinarith only [a,b]
    simpa only [Nat.add_sub_cancel] using (Nat.le_of_mul_le_mul_left h (fp _))

theorem bound (lc : ∀ m : ℕ, 26 ≤ m → (Fintype.card (Nat.Partition (m-1)))*(Fintype.card (Nat.Partition (m+1)))<(Fintype.card (Nat.Partition m))^2)
    (m : ℕ) (hm : 26 ≤ m) : 4*(Fintype.card (Nat.Partition m)) ≤ 5*(Fintype.card (Nat.Partition (m-1))) :=
  by
    let F : ℕ → ℕ := fun j => Fintype.card (Nat.Partition j)
    obtain ⟨rows,correct,_,computed,_⟩ := PartitionCertificates.rows_exist
    have agree (j : ℕ) (hj : j≤26) :
        ((rows 26 52).getD (52-(j+j)) []).getD j 0 = F j := by
      rw [correct 26 52 (52-(j+j)) j (by omega) hj,show 52-(52-(j+j))=j+j by omega]
      exact PartitionBoundary.plateau j j (le_refl _)
    have base : 4*F 26 ≤ 5*F 25 := by
      rw [←agree 26 (le_refl _),←agree 25 (by decide)]
      exact computed
    exact propagate F positive base lc m hm

end PartitionRatio

namespace PartitionBandData
theorem inequalities (r : ℕ) (hr : r≤75) :
    5*(∑ t ∈ Finset.range (r-2), Fintype.card (Nat.Partition t)) ≤ 4*(∑ t ∈ Finset.range r, Fintype.card (Nat.Partition t)) ∧ 40*(∑ t ∈ Finset.range r, Fintype.card (Nat.Partition t)) ≤ 16*(∑ t ∈ Finset.range (r+2), Fintype.card (Nat.Partition t))+25*(∑ t ∈ Finset.range (r-2), Fintype.card (Nat.Partition t)) ∧ (∑ t ∈ Finset.range (r-2), Fintype.card (Nat.Partition t))*(∑ t ∈ Finset.range (r+2), Fintype.card (Nat.Partition t)) ≤ (∑ t ∈ Finset.range r, Fintype.card (Nat.Partition t))^2 := by
  obtain ⟨rows,correct,_,_,computed,_⟩ := PartitionCertificates.rows_exist
  let tally := fun r : ℕ => ∑ j ∈ Finset.range r, ((rows 76 152).getD (152-2*j) []).getD j 0
  have tally_eq (r : ℕ) (hr : r≤77) : tally r = (∑ t ∈ Finset.range r, Fintype.card (Nat.Partition t)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj := Finset.mem_range.mp hj
    rw [correct 76 152 (152-2*j) j (by omega) (by omega),show 152-(152-2*j)=j+j by omega]
    exact PartitionBoundary.plateau j j (le_refl _)
  have h := computed ⟨r,by omega⟩
  change 5*tally (r-2) ≤ 4*tally r ∧ 40*tally r ≤ 16*tally (r+2)+25*tally (r-2) ∧ tally (r-2)*tally (r+2) ≤ tally r^2 at h
  rwa [tally_eq (r-2) (by omega),tally_eq r (by omega),tally_eq (r+2) (by omega)] at h

end PartitionBandData

namespace PartitionBandAlgebra

private theorem compare (A B C x y z a b c : ℤ) (ha : a+x=A) (hb : b+y=B) (hc : c+z=C)
    (ap : 0<a) (An : 0≤A) (xn : 0≤x) (ordinary : A*C<B^2) (ratio : 4*B≤5*A)
    (tangent : 5*x≤4*y) (curvature : 40*y≤16*z+25*x) (logc : x*z≤y^2) :
    a*c < b^2 := by
  have h₁ : 0 ≤ 8*A*y-(5*A+4*B)*x := by
    nlinarith only [mul_nonneg An (sub_nonneg.mpr tangent),mul_nonneg (sub_nonneg.mpr ratio) xn]
  have h₂ : 0 ≤ A^2*z+B^2*x-2*A*B*y := by
    nlinarith only [mul_nonneg (sq_nonneg A) (sub_nonneg.mpr curvature),
      mul_nonneg (sub_nonneg.mpr ratio) h₁]
  have gap : 0 < (A^2*z+B^2*x-2*A*B*y)+A*(y^2-x*z)+a*(B^2-A*C) := by
    have h₃ := mul_nonneg An (sub_nonneg.mpr logc)
    have h₄ := mul_pos ap (sub_pos.mpr ordinary)
    linarith
  have identity : (A^2*z+B^2*x-2*A*B*y)+A*(y^2-x*z)+a*(B^2-A*C) = A*(b^2-a*c) := by
    rw [←ha,←hb,←hc]
    ring
  rw [identity] at gap
  exact sub_pos.mp (pos_of_mul_pos_right gap An)

/-- An exact criterion transferring log-concavity to the three counts after
subtracting nonnegative defects. The ratio bound is 5/4. -/
theorem transfer (A B C x y z a b c : ℕ) (ha : a+x=A) (hb : b+y=B) (hc : c+z=C)
    (positive : 0<b) (ordinary : A*C<B^2) (ratio : 4*B≤5*A)
    (tangent : 5*x≤4*y) (curvature : 40*y≤16*z+25*x) (logc : x*z≤y^2) :
    a*c < b^2 := by
  by_cases zero : a=0
  · simp [zero,pow_pos positive]
  have pos : 0<a := by omega
  exact_mod_cast compare A B C x y z a b c (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast pos) (by positivity) (by positivity)
    (by exact_mod_cast ordinary) (by exact_mod_cast ratio) (by exact_mod_cast tangent)
    (by exact_mod_cast curvature) (by exact_mod_cast logc)

end PartitionBandAlgebra

namespace PartitionTransfer

private theorem algebra (A B C x y z a b c U V : ℤ) (ha : a+x=A) (hb : b+y=B) (hc : c+z=C)
    (xy : x+U=y) (yz : y+V=z) (ap : 0<a) (An : 0<A) (yn : 0≤y)
    (ordinary : A*C<B^2) (rate : B^2*U≤A^2*V) : a*c < b^2 := by
  have transfer : 0≤A^2*z+B^2*x-2*A*B*y := by
    have prod := mul_nonneg (sq_nonneg (A-B)) yn
    rw [←xy] at prod ⊢
    rw [←yz,←xy]
    nlinarith only [prod,rate]
  have identity : (A*y-B*x)^2+a*(A^2*z+B^2*x-2*A*B*y)+a*A*(B^2-A*C) =
      A^2*(b^2-a*c) := by
    rw [←ha,←hb,←hc]
    ring
  have h := mul_pos (mul_pos ap An) (sub_pos.mpr ordinary)
  have h' := mul_nonneg ap.le transfer
  have result : 0<A^2*(b^2-a*c) := by linarith [sq_nonneg (A*y-B*x)]
  exact sub_pos.mp (pos_of_mul_pos_right result (sq_nonneg _))

theorem strict (A B C x y z a b c U V : ℕ) (ha : a+x=A) (hb : b+y=B) (hc : c+z=C)
    (xy : x+U=y) (yz : y+V=z) (ap : 0<a) (An : 0<A)
    (ordinary : A*C<B^2) (rate : B^2*U≤A^2*V) : a*c < b^2 := by
  exact_mod_cast algebra A B C x y z a b c U V (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast xy) (by exact_mod_cast yz)
    (by exact_mod_cast ap) (by exact_mod_cast An) (by positivity) (by exact_mod_cast ordinary)
    (by exact_mod_cast rate)

end PartitionTransfer

namespace PartitionMonotoneRatio

theorem cross (P : ℕ → ℕ) (pos : ∀ t, 0<P t)
    (lc : ∀ m : ℕ, 26 ≤ m → P (m-1)*P (m+1)<P m^2)
    (j t : ℕ) (hj : 25 ≤ j) (ht : j≤t) :
    P (t+1)*P j ≤ P t*P (j+1) := by
  induction t,ht using Nat.le_induction with
  | base => exact le_of_eq (mul_comm ..)
  | succ t ht ih =>
    have l := lc (t+1) (by omega)
    rw [Nat.add_sub_cancel] at l
    have a := Nat.mul_le_mul_right (P j) l.le
    have b := Nat.mul_le_mul_left (P (t+1)) ih
    apply Nat.le_of_mul_le_mul_left (c:=P t)
    · nlinarith only [a,b]
    · exact pos _

theorem two (P : ℕ → ℕ) (pos : ∀ t, 0<P t)
    (lc : ∀ m : ℕ, 26 ≤ m → P (m-1)*P (m+1)<P m^2)
    (j t : ℕ) (hj : 25 ≤ j) (ht : j+1≤t) :
    P (t+1)^2*P j ≤ P t^2*P (j+2) := by
  have a := Nat.mul_le_mul_left (P (t+1)) (cross P pos lc j t hj (by omega))
  have b := Nat.mul_le_mul_left (P t) (cross P pos lc (j+1) t (by omega) ht)
  nlinarith only [a,b]

end PartitionMonotoneRatio

namespace PartitionBand
open OMA.S_mo_479729 PartitionRatio PartitionBandData

theorem count (n k : ℕ) (hk : k≤n) (h : n ≤ 3*k+2) :
    p n k + (∑ t ∈ Finset.range (n-2*k), Fintype.card (Nat.Partition t)) = (Fintype.card (Nat.Partition (n-k))) := by
  by_cases full : n≤2*k
  · have eq := PartitionBoundary.plateau (n-k) k (by omega)
    simpa [show n-2*k=0 by omega,Nat.sub_add_cancel hk] using eq
  · have eq := PartitionDefect.formula k (n-2*k) (by omega)
    rwa [show k+(n-2*k)+k=n by omega,show k+(n-2*k)=n-k by omega] at eq

private theorem positive_count (n k : ℕ) (hk : 1≤k) (upper : k≤n) : 0<p n k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have bound := (PartitionEstimates.bounds m j).1
  have pos := Nat.choose_pos (by omega : j≤ m)
  by_contra! z
  rw [Nat.eq_zero_of_le_zero z,mul_zero] at bound
  omega

theorem strict (lc : ∀ m : ℕ, 26 ≤ m → (Fintype.card (Nat.Partition (m-1)))*(Fintype.card (Nat.Partition (m+1)))<(Fintype.card (Nat.Partition m))^2)
    (n k : ℕ) (hk : 1≤k) (hm : 26 ≤ n-k) (lo : 2*k≤n) (triangle : n+1≤3*k)
    (band : n≤2*k+75) : p n (k-1)*p n (k+1)<p n k^2 := by
  let r := n-2*k
  let m := n-k
  have L := count n (k+1) (by omega) (by omega)
  have M := count n k (by omega) (by omega)
  have R := count n (k-1) (by omega) (by omega)
  have d := inequalities r (by dsimp [r]; omega)
  rw [show n-2*(k+1)=r-2 by dsimp [r]; omega,
    show n-(k+1)=m-1 by dsimp [m]; omega] at L
  rw [show n-2*(k-1)=r+2 by dsimp [r]; omega,
    show n-(k-1)=m+1 by dsimp [m]; omega] at R
  rw [mul_comm (p n (k-1))]
  exact PartitionBandAlgebra.transfer ((Fintype.card (Nat.Partition (m-1)))) ((Fintype.card (Nat.Partition m))) ((Fintype.card (Nat.Partition (m+1)))) ((∑ t ∈ Finset.range (r-2), Fintype.card (Nat.Partition t))) ((∑ t ∈ Finset.range r, Fintype.card (Nat.Partition t))) ((∑ t ∈ Finset.range (r+2), Fintype.card (Nat.Partition t)))
    (p n (k+1)) (p n k) (p n (k-1)) L M R (positive_count n k hk (by omega))
    (lc m hm) (bound lc m hm) d.1 d.2.1 d.2.2

end PartitionBand

namespace PartitionThird
open OMA.S_mo_479729 PartitionRatio PartitionBandData

private lemma steps (j : ℕ) : (∑ t ∈ Finset.range j, Fintype.card (Nat.Partition t)) + ((Fintype.card (Nat.Partition j))+(Fintype.card (Nat.Partition (j+1))))=(∑ t ∈ Finset.range (j+2), Fintype.card (Nat.Partition t)) := by
  simp only [Finset.sum_range_succ]
  omega

theorem strict (lc : ∀ m : ℕ, 26 ≤ m → (Fintype.card (Nat.Partition (m-1)))*(Fintype.card (Nat.Partition (m+1)))<(Fintype.card (Nat.Partition m))^2)
    (n k : ℕ) (hk : 1 ≤ k) (hm : 26 ≤ n-k) (lo : 2*k≤n) (triangle : n+1≤3*k) :
    p n (k-1)*p n (k+1)<p n k^2 := by
  by_cases small : n≤2*k+75
  · exact PartitionBand.strict lc n k hk hm lo triangle small
  let r := n-2*k
  let m := n-k
  have L := PartitionBand.count n (k+1) (by omega) (by omega)
  have M := PartitionBand.count n k (by omega) (by omega)
  have R := PartitionBand.count n (k-1) (by omega) (by omega)
  rw [show n-2*(k+1)=r-2 by dsimp [r]; omega,
    show n-(k+1)=m-1 by dsimp [m]; omega] at L
  rw [show n-2*(k-1)=r+2 by dsimp [r]; omega,
    show n-(k-1)=m+1 by dsimp [m]; omega] at R
  have first := PartitionMonotoneRatio.two (fun t : ℕ => Fintype.card (Nat.Partition t)) positive lc (r-2) (m-1) (by dsimp [r]; omega)
    (by dsimp [m,r]; omega)
  have second := PartitionMonotoneRatio.two (fun t : ℕ => Fintype.card (Nat.Partition t)) positive lc (r-1) (m-1) (by dsimp [r]; omega)
    (by dsimp [m,r]; omega)
  have h₁ : m-1+1=m := by dsimp [m]; omega
  have h₂ : r-2+2=r := by dsimp [r]; omega
  have h₃ : r-1+2=r+1 := by dsimp [r]; omega
  have h₄ : r-2+1=r-1 := by dsimp [r]; omega
  rw [h₁,h₂] at first
  rw [h₁,h₃] at second
  have sum := Nat.add_le_add first second
  rw [←Nat.mul_add,←Nat.mul_add] at sum
  have xy := steps (r-2)
  rw [h₄,h₂] at xy
  have ap : 0<p n (k+1) := by
    have h := (PartitionEstimates.bounds (n-1) k).1
    rw [show n-1+1=n by omega] at h
    have pos := Nat.choose_pos (by omega : k≤n-1)
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero,mul_zero] at h
    omega
  rw [mul_comm (p n (k-1))]
  exact PartitionTransfer.strict _ _ _ _ _ _ _ _ _ _ _ L M R xy (steps r) ap (positive _)
    (lc m hm) sum

end PartitionThird

namespace PartitionOuter

open OMA.S_mo_479729

lemma first (n : ℕ) (hn : 0<n) : p n 0 * p n 2 < p n 1^2 := by
  classical
  have no : p n 0 = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q h
    have hc := (Finset.mem_filter.mp h).2
    have he := Multiset.card_eq_zero.mp hc
    have := q.parts_sum
    rw [he,Multiset.sum_zero] at this
    omega
  have pos : 0 < p n 1 := by
    apply Finset.card_pos.mpr
    exact ⟨Nat.Partition.indiscrete n,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [Nat.Partition.indiscrete_parts hn.ne']⟩⟩
  rw [no,zero_mul]
  exact pow_pos pos _

theorem assemble (ordinary : ∀ m : ℕ, 26 ≤ m → Fintype.card (Nat.Partition (m-1)) * Fintype.card (Nat.Partition (m+1)) <
    Fintype.card (Nat.Partition m)^2) (central : ∀ n k : ℕ, 226 ≤ n → 6 ≤ k → 3*k ≤ n → n ≤ (k+1)^4 →
    p n (k-1)*p n (k+1) < p n k^2) : type_of% @OMA.S_mo_479729.main := by
  intro n k hn hk upper
  have hm : 26 ≤ n-k := by omega
  by_cases low : k=1
  · subst k
    simpa using first n (by omega)
  by_cases sparse : (k+1)^4<n
  · exact PartitionSparse.sparse (by omega) sparse
  by_cases right : n<2*k
  · have L := PartitionBand.count n (k-1) (by omega) (by omega)
    have C := PartitionBoundary.plateau (n-k) k (by omega)
    have R := PartitionBoundary.plateau (n-(k+1)) (k+1) (by omega)
    rw [Nat.sub_add_cancel (by omega : k≤n)] at C
    rw [Nat.sub_add_cancel (by omega : k+1≤n)] at R
    have H := ordinary (n-k) hm
    rw [show n-k-1=n-(k+1) by omega,show n-k+1=n-(k-1) by omega,mul_comm] at H
    rw [R,C]
    exact (Nat.mul_le_mul_right _ (show p n (k-1) ≤ (Fintype.card (Nat.Partition (n-(k-1)))) by omega)).trans_lt H
  by_cases third : n+1≤3*k
  · exact PartitionThird.strict ordinary n k hk hm (by omega) third
  by_cases finite : n≤225
  · exact PartitionFiniteTriangle.small n k hn hk (by omega) finite (by omega)
  by_cases two : k=2
  · subst k
    simpa using PartitionFewParts.strict_two (n:=n) (by omega)
  by_cases three : k=3
  · subst k
    simpa using PartitionThree.strict (N:=n) hn
  by_cases four : k=4
  · subst k
    simpa using PartitionColumn4.large (N:=n) (by omega)
  by_cases five : k=5
  · subst k
    simpa using PartitionColumn5.large (N:=n) (by omega)
  exact central n k (by omega) (by omega) (by omega) (by omega)

end PartitionOuter

namespace PartitionMassPrefix
theorem all :
    let F := (fun j : ℕ => Fintype.card (Nat.Partition j))
    5*F 39 ≤ 6*F 38 ∧ (∀ j ≤ 38, F j*6^(38-j) ≤ F 38*5^(38-j)) ∧
      (∀ j, 26 ≤ j → j ≤ 37 → F (j-1)*F (j+1)<F j^2) := by
  obtain ⟨rows,correct,_,_,_,computed⟩ := PartitionCertificates.rows_exist
  let v := fun j : ℕ => ((rows 39 78).getD (78-(j+j)) []).getD j 0
  let F := (fun j : ℕ => Fintype.card (Nat.Partition j))
  have agree (j : ℕ) (hj : j ≤ 39) : v j=F j := by
    dsimp only [v]
    rw [correct 39 78 (78-(j+j)) j (by omega) hj,show 78-(78-(j+j))=j+j by omega]
    exact PartitionBoundary.plateau j j (le_refl _)
  change 5*v 39 ≤ 6*v 38 ∧
    (∀ i : Fin 39, v i.val*6^(38-i.val) ≤ v 38*5^(38-i.val)) ∧
    (∀ i : Fin 12, v (26+i.val-1)*v (26+i.val+1)<v (26+i.val)^2) at computed
  refine ⟨?_,?_,?_⟩
  · simpa only [agree 39 (by decide),agree 38 (by decide)] using computed.1
  · intro j hj
    have h := computed.2.1 ⟨j,by omega⟩
    simpa only [agree j (by omega),agree 38 (by decide)] using h
  · intro j lo hi
    have h := computed.2.2 ⟨j-26,by omega⟩
    dsimp only at h
    rw [show 26+(j-26)=j by omega,agree (j-1) (by omega),agree (j+1) (by omega),agree j (by omega)] at h
    exact h
end PartitionMassPrefix


namespace PartitionMassTransfer
open OMA.S_mo_479729


theorem positive (k m : ℕ) (hk : 1 ≤ k) : 0<(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) k m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have a := (PartitionEstimates.bounds (m+j) j).1
  have b := Nat.choose_pos (by omega : j ≤ m+j)
  by_contra! z
  change p (m+(j+1)) (j+1) ≤ 0 at z
  rw [show m+j+1=m+(j+1) by omega,Nat.eq_zero_of_le_zero z,mul_zero] at a
  omega

private theorem empty_of_lt (n k : ℕ) (h : n< k) : p n k=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hc := (Finset.mem_filter.mp hq).2
  have bound (s : Multiset ℕ) (pos : ∀ a∈s, 0< a) : s.card ≤ s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have := ih (fun i hi => pos i (by simp [hi]))
      have := pos a (by simp)
      simp; omega
  have b := bound q.parts (fun _ => q.parts_pos)
  rw [q.parts_sum,hc] at b
  omega

theorem recurrence (k m : ℕ) : (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) m=(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) k m+(if k+1 ≤ m then (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (m-(k+1)) else 0) := by
  have eq := PartitionRecurrence.split (m+k) k (by omega)
  rw [Nat.add_sub_cancel,show m+k+1=m+(k+1) by omega] at eq
  by_cases h : k+1 ≤ m
  · simpa only [if_pos h,Nat.sub_add_cancel h] using eq
  · rw [empty_of_lt _ _ (by omega : m< k+1)] at eq
    simpa only [if_neg h] using eq

theorem monotone (K : ℕ) (hk : 1 ≤ K) : Monotone ((fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) K) := by
  apply monotone_nat_of_le_succ
  intro m
  induction K,hk using Nat.le_induction generalizing m with
  | base =>
    have lo := positive 1 (m+1) (le_refl _)
    exact (PartitionFewParts.one _).trans lo
  | succ k hk outer =>
    induction m using Nat.strong_induction_on with
    | h m inner =>
      rw [recurrence k m,recurrence k (m+1)]
      apply Nat.add_le_add (outer m)
      split_ifs with a b c
      · have h := inner (m-(k+1)) (by omega)
        rwa [show m+1-(k+1)=m-(k+1)+1 by omega]
      · omega
      · exact Nat.zero_le _
      · rfl

theorem cross (f : ℕ → ℕ) (pos : ∀ x, 0< f x) {s m : ℕ}
    (lc : ∀ i, s< i → i ≤ m → f (i-1)*f (i+1) ≤ f i^2)
    (i h : ℕ) (si : s ≤ i) (ih : i ≤ h) (hm : h ≤ m) :
    f (h+1)*f i ≤ f h*f (i+1) := by
  induction h,ih using Nat.le_induction with
  | base => exact le_of_eq (mul_comm ..)
  | succ h ih prev =>
    have a := lc (h+1) (by omega) hm
    rw [Nat.add_sub_cancel] at a
    have t := Nat.mul_le_mul_right (f i) a
    have u := Nat.mul_le_mul_left (f (h+1)) (prev (by omega))
    apply Nat.le_of_mul_le_mul_left (c:=f h) _ (pos _)
    nlinarith only [t,u]

theorem inward (f : ℕ → ℕ) (pos : ∀ x, 0< f x) {s m : ℕ}
    (lc : ∀ i, s< i → i ≤ m → f (i-1)*f (i+1) ≤ f i^2)
    (i j d : ℕ) (si : s ≤ i) (ij : i ≤ j) (last : j+d ≤ m) :
    f (j+d)*f i ≤ f j*f (i+d) := by
  induction d generalizing i j with
  | zero => simp
  | succ d prev =>
    by_cases eq : i=j
    · subst j; exact le_of_eq (mul_comm ..)
    have c := cross f pos lc i (j+d) si (by omega) (by omega)
    have z := prev (i+1) j (by omega) (by omega) (by omega)
    rw [show i+1+d=i+(d+1) by omega] at z
    exact c.trans z

theorem strict_of_cross (n k : ℕ) (hk : 2 ≤ k) (hn : 3*k ≤ n)
    (cr₁ : (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-k)*(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-2*k) ≤ (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-k-1)*(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-2*k+1))
    (cr₂ : (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-k)*(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-2*k-1) ≤ (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-k-1)*(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-2*k))
    (mid : (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-k-1)*(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-3*k) ≤ (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-2*k)*(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-2*k-1))
    (strictMass : (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-k-1)*(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-k+1)<(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-k)^2) :
    p n (k-1)*p n (k+1)< p n k^2 := by
  let f := (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1)
  let m := n-k
  let s := n-3*k
  let t := n-2*k
  have hm : m=s+2*k := by dsimp [s,m]; omega
  have ht : t=s+k := by dsimp [s,t]; omega
  change f m*f t ≤ f (m-1)*f (t+1) at cr₁
  change f m*f (t-1) ≤ f (m-1)*f t at cr₂
  change f (m-1)*f s ≤ f t*f (t-1) at mid
  have mono := monotone (k+1) (by omega)
  have mg : f (t-1) ≤ f m := mono (by omega)
  have tg : f (t-1) ≤ f t := mono (by omega)
  have r (u : ℕ) (hu : k+1 ≤ u) : (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) k u+f (u-(k+1))=f u := by
    simpa only [if_pos hu] using (recurrence k u).symm
  have c := r m (by omega)
  rw [show m-(k+1)=t-1 by omega] at c
  have a := r (m+1) (by omega)
  rw [show m+1-(k+1)=t by omega] at a
  have b := r (t+1) (by omega)
  rw [show t+1-(k+1)=s by omega] at b
  have l := recurrence (k-1) (m+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k),if_pos (by omega : k ≤ m+1),show m+1-k=t+1 by omega] at l
  have combined : (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k-1) (m+1)+f (t+1)+f t=f (m+1)+f s := by omega
  have target : (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k-1) (m+1)*f (m-1)<(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) k m^2 := by
    change f (m-1)*f (m+1)< f m^2 at strictMass
    have id := congrArg (fun z : ℕ => f (m-1)*z) combined
    have c₂ := congrArg (fun z : ℕ => z^2) c
    have c₃ := congrArg (fun z : ℕ => z*f (t-1)) c
    have prod := Int.mul_nonneg (Int.sub_nonneg.mpr (show (f (t-1):ℤ) ≤ f m by exact_mod_cast mg))
      (Int.sub_nonneg.mpr (show (f (t-1):ℤ) ≤ f t by exact_mod_cast tg))
    zify at strictMass cr₁ cr₂ mid id c₂ c₃ ⊢
    nlinarith only [strictMass,cr₁,cr₂,mid,id,c₂,c₃,prod]
  change p (m+1+(k-1)) (k-1)*p (m-1+(k+1)) (k+1)< p (m+k) k^2 at target
  simpa only [show m+1+(k-1)=n by dsimp [m]; omega,
    show m-1+(k+1)=n by dsimp [m]; omega,show m+k=n by dsimp [m]; omega] using target

/-- Transferring log-concavity in the mass of partitions with a fixed cap on
the number of parts to log-concavity in the number of parts of a fixed mass. -/
theorem strict (n k : ℕ) (hk : 2 ≤ k) (hn : 3*k ≤ n)
    (lc : ∀ i, n-3*k< i → i ≤ n-k → (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (i-1)*(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (i+1) ≤ (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) i^2)
    (strictMass : (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-k-1)*(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-k+1)<(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (n-k)^2) :
    p n (k-1)*p n (k+1)< p n k^2 := by
  let f := (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1)
  let m := n-k
  let s := n-3*k
  let t := n-2*k
  have hm : m=s+2*k := by dsimp [s,m]; omega
  have ht : t=s+k := by dsimp [s,t]; omega
  have pos (i) : 0< f i := positive (k+1) i (by omega)
  have cr₁ := cross f pos lc t (m-1) (by omega) (by omega) (by dsimp [m]; omega)
  have cr₂ := cross f pos lc (t-1) (m-1) (by omega) (by omega) (by dsimp [m]; omega)
  have mid := inward f pos lc s t (k-1) (le_refl _) (by omega) (by change t+(k-1) ≤ m; omega)
  rw [show t+(k-1)=m-1 by omega,show s+(k-1)=t-1 by omega] at mid
  rw [show m-1+1=m by omega] at cr₁ cr₂
  rw [show t-1+1=t by omega] at cr₂
  exact strict_of_cross n k hk hn cr₁ cr₂ mid strictMass

end PartitionMassTransfer


namespace PartitionMassUniform
open PartitionMassTransfer OMA.S_mo_479729 PartitionRatio

private theorem grow (f : ℕ → ℕ) (c j d : ℕ) (jc : c ≤ j)
    (h : ∀ i, c ≤ i → 5*f (i+1) ≤ 6*f i) : 5^d*f (j+d) ≤ 6^d*f j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have z := Nat.mul_le_mul_left (5^d) (h (j+d) (by omega))
    have w := Nat.mul_le_mul_left 6 ih
    rw [pow_succ,pow_succ,←Nat.add_assoc]
    nlinarith only [z,w]

private theorem prefix_inward (f : ℕ → ℕ) (fp : ∀ i, 0< f i) (s k : ℕ) (small : s ≤ 37)
    (big : 39 ≤ k) (lc : ∀ i, 38 ≤ i → f (i-1)*f (i+1) ≤ f i^2)
    (anchor : 5*f 39 ≤ 6*f 38)
    (initial_bound : f s*6^(38-s) ≤ f 38*5^(38-s)) :
    f (s+2*k-1)*f s ≤ f (s+k)*f (s+k-1) := by
  let t := s+k
  let m := s+2*k
  let h := 38-s
  have all {m' : ℕ} : ∀ i, 37< i → i ≤ m' → f (i-1)*f (i+1) ≤ f i^2 :=
    fun i hi _ => lc i (by omega)
  have ratio (i : ℕ) (hi : 38 ≤ i) : 5*f (i+1) ≤ 6*f i := by
    have cmp := cross f fp (m:=i) all 38 i (by decide) hi (le_refl _)
    have a := Nat.mul_le_mul_left 5 cmp
    have b := Nat.mul_le_mul_left (f i) anchor
    apply Nat.le_of_mul_le_mul_left (c:=f 38) _ (fp _)
    nlinarith only [a,b]
  have g := grow f 38 t h (by dsimp [t]; omega) ratio
  have edge : f (t+h)*f s ≤ f t*f 38 := by
    have a := Nat.mul_le_mul_right (f s) g
    have b := Nat.mul_le_mul_right (f t) initial_bound
    change f s*6^h ≤ f 38*5^h at initial_bound
    change (f s*6^h)*f t ≤ (f 38*5^h)*f t at b
    apply Nat.le_of_mul_le_mul_left (c:=5^h) _ (pow_pos (by decide) _)
    nlinarith only [a,b]
  have mid := inward f fp (m:=m) all 38 (t+h) (t-1-38) (by decide)
    (by dsimp [t,h]; omega) (by dsimp [t,h,m]; omega)
  rw [show t+h+(t-1-38)=m-1 by dsimp [m,h,t]; omega,
    show 38+(t-1-38)=t-1 by dsimp [t]; omega] at mid
  have a := Nat.mul_le_mul_right (f s) mid
  have b := Nat.mul_le_mul_right (f (t-1)) edge
  change f (m-1)*f s ≤ f t*f (t-1)
  apply Nat.le_of_mul_le_mul_left (c:=f 38) _ (fp _)
  nlinarith only [a,b]

theorem central (n k : ℕ) (hn : 226 ≤ n) (hk : 6 ≤ k) (near : 3*k ≤ n)
    (lc : ∀ m : ℕ, 38 ≤ m → (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (m-1)*(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) (m+1)<(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1) m^2) :
    p n (k-1)*p n (k+1)< p n k^2 := by
  let s := n-3*k
  let t := n-2*k
  let m := n-k
  let f := (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) (k+1)
  have hs : m=s+2*k := by dsimp [m,s]; omega
  have ht : t=s+k := by dsimp [t,s]; omega
  have strict := lc m (by dsimp [m]; omega)
  by_cases start : 37 ≤ s
  · exact PartitionMassTransfer.strict n k (by omega) near
      (fun i hi _ => (lc _ (by change n-3*k< i at hi; dsimp [s] at start; omega)).le) strict
  have big : 39 ≤ k := by dsimp [s] at start; omega
  have all : ∀ i, 37< i → i ≤ m → f (i-1)*f (i+1) ≤ f i^2 := fun i hi _ => (lc i (by omega)).le
  have pos (i) : 0< f i := PartitionMassTransfer.positive (k+1) i (by omega)
  have c₁ := cross f pos all t (m-1) (by omega) (by omega) (by omega)
  have c₂ := cross f pos all (t-1) (m-1) (by omega) (by omega) (by omega)
  rw [show m-1+1=m by omega] at c₁ c₂
  rw [show t-1+1=t by omega] at c₂
  have eq (j : ℕ) (hj : j ≤ 39) : f j=(fun j : ℕ => Fintype.card (Nat.Partition j)) j := PartitionBoundary.plateau j (k+1) (by omega)
  have anchor : 5*f 39 ≤ 6*f 38 := by rw [eq 39 (by decide),eq 38 (by decide)]; exact PartitionMassPrefix.all.1
  have pre : f s*6^(38-s) ≤ f 38*5^(38-s) := by
    rw [eq s (by omega),eq 38 (by decide)]
    exact PartitionMassPrefix.all.2.1 s (by omega)
  have mid := prefix_inward f pos s k (by omega) big (fun i hi => (lc i hi).le) anchor pre
  rw [←hs,←ht] at mid
  exact PartitionMassTransfer.strict_of_cross n k (by omega) near c₁ c₂ mid strict

end PartitionMassUniform


namespace PartitionMassWhole
open OMA.S_mo_479729 PartitionMassTransfer PartitionRatio

/-- A single log-concavity statement with the number of allowed parts fixed
suffices for Sun's entire conjecture. -/
theorem sufficient (mass : ∀ K j : ℕ, 7 ≤ K → 38 ≤ j →
    (fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) K (j-1)*(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) K (j+1)<(fun k m : ℕ => OMA.S_mo_479729.p (m+k) k) K j^2) : type_of% @OMA.S_mo_479729.main := by
  apply PartitionOuter.assemble
  · intro m hm
    by_cases large : 38 ≤ m
    · have h := mass (m+1) m (by omega) large
      change p (m-1+(m+1)) (m+1)*p (m+1+(m+1)) (m+1)<p (m+(m+1)) (m+1)^2 at h
      simpa only [PartitionBoundary.plateau (m-1) (m+1) (by omega),
        PartitionBoundary.plateau (m+1) (m+1) (le_refl _),PartitionBoundary.plateau m (m+1) (by omega)] using h
    · exact PartitionMassPrefix.all.2.2 m hm (by omega)
  · intro n k hn hk near _
    exact PartitionMassUniform.central n k hn hk near (fun m hm => mass (k+1) m (by omega) hm)

end PartitionMassWhole


namespace OMA.R_mo_479729_R2
open OMA.S_mo_479729

/-- The fixed caps admit periodic-polynomial certificates. -/
def H1 : Prop := ∀ K m : ℕ, 7 ≤ K → K < 40 → 38 ≤ m →
  p ((m-1)+K) K * p ((m+1)+K) K < p (m+K) K^2

/-- The finite table between the first possible mass and the analytic range. -/
def H2 : Prop := ∀ K m : ℕ, 40 ≤ K → K ≤ 3200 → 38 ≤ m → m < 3200 →
  p ((m-1)+K) K * p ((m+1)+K) K < p (m+K) K^2

/-- Uniform strict mass log-concavity in the range of the Fourier estimate. -/
def H3 : Prop := ∀ K m : ℕ, 40 ≤ K → 3200 ≤ m →
  p ((m-1)+K) K * p ((m+1)+K) K < p (m+K) K^2

/-- Once the cap reaches the largest of three adjacent masses, all three
partition counts stabilize. A verified row at that cap covers every higher cap. -/
theorem above_last_row (m K L : ℕ) (hm : m+1 ≤ L) (hk : L ≤ K)
    (row : p ((m-1)+L) L * p ((m+1)+L) L < p (m+L) L^2) :
    p ((m-1)+K) K * p ((m+1)+K) K < p (m+K) K^2 := by
  rw [PartitionBoundary.plateau (m-1) K (by omega),PartitionBoundary.plateau (m+1) K (by omega),
    PartitionBoundary.plateau m K (by omega)]
  simpa only [PartitionBoundary.plateau (m-1) L (by omega),PartitionBoundary.plateau (m+1) L hm,
    PartitionBoundary.plateau m L (by omega)] using row

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_479729.main := by
  intro fixed finite large
  apply PartitionMassWhole.sufficient
  intro K m hK hm
  by_cases few : K < 40
  · exact fixed K m hK few hm
  by_cases big : 3200 ≤ m
  · exact large K m (by omega) big
  by_cases low : K ≤ 3200
  · exact finite K m (by omega) low hm (by omega)
  apply above_last_row m K 3200 (by omega) (by omega)
  exact finite 3200 m (by decide) (le_refl _) hm (by omega)
end OMA.R_mo_479729_R2
