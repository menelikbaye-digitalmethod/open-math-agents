import OMAStatements.S_oeis_a341209
import Mathlib
namespace RushVal

def V (d c s a : ℕ) : ℕ := 2^c*3^(d-c)+(2^c-1)*2^s+2^a

def values (d : ℕ) : Finset ℕ := (Finset.range (d+1)).biUnion fun c =>
  (Finset.range (d-c+1)).biUnion fun s => (Finset.range (s+1)).image fun a => V d c s a

end RushVal

namespace RushGrid
open OMA.S_oeis_a341209 Finset

private lemma sep_zero {L d : ℕ} (p q : Point L d) : separation p q=0 ↔ p=q := by
  simp only [separation,Finset.gcd_eq_zero_iff,Finset.mem_univ,true_implies]
  constructor
  · intro h; funext i; exact Fin.ext (Nat.eq_of_dist_eq_zero (h i))
  · rintro rfl; simp [Nat.dist_self]

private lemma sep_le {L d : ℕ} (p q : Point L d) : separation p q≤L := by
  by_contra! hh
  have all : ∀ i, Nat.dist (p i).val (q i).val=0 := by
    intro i
    have hp := (p i).isLt
    have hq := (q i).isLt
    have ht : Nat.dist (p i).val (q i).val≤L := by unfold Nat.dist; omega
    by_contra! hn
    have hdiv : separation p q ∣ Nat.dist (p i).val (q i).val := Finset.gcd_dvd (mem_univ i)
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
    omega
  have h : separation p q=0 := Finset.gcd_eq_zero_iff.mpr (fun i _ => all i)
  omega

private def ind (m g : ℕ) : ℤ := if m∣g then 1 else 0
private def eqI (m g : ℕ) : ℤ := if m=g then 1 else 0
private def cell {L : ℕ} (m : ℕ) (x : Fin (L+1)) : ℤ := ∑ y : Fin (L+1), ind m (Nat.dist x.val y.val)
private def block {L d : ℕ} (m : ℕ) (p : Point L d) : ℤ := ∏ i, cell m (p i)

private lemma indicator {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (∏ i, (if P i then (1:ℤ) else 0)) = if ∀ i, P i then 1 else 0 := by
  classical
  split_ifs with h
  · simp [h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)

private lemma sumBlock {L d : ℕ} (p : Point L d) (m : ℕ) :
    (∑ q : Point L d, ind m (separation p q))=block m p := by
  unfold block cell
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro q _
  simp only [ind,indicator,separation,Finset.dvd_gcd_iff,Finset.mem_univ,true_implies]
  split_ifs <;> simp_all

private lemma sumZero {L d : ℕ} (p : Point L d) : (∑ q : Point L d, eqI 0 (separation p q))=1 := by
  classical
  simp [eqI,eq_comm (a:=0),sep_zero]

private lemma sumOne {L d : ℕ} (p : Point L d) : (∑ q : Point L d, eqI 1 (separation p q))=label p := by
  classical
  simp only [eqI,eq_comm (a:=1),label,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

private theorem bridge7 {d : ℕ} (p : Point 7 d) :
    (label p:ℤ)=block 1 p-block 2 p-block 3 p-block 5 p+block 6 p-block 7 p+2 := by
  have finite (g : Fin 8) : eqI 1 g=ind 1 g-ind 2 g-ind 3 g-ind 5 g+ind 6 g-ind 7 g+2*eqI 0 g := by
    fin_cases g <;> decide
  have h (q : Point 7 d) := finite ⟨separation p q,by have := sep_le p q; omega⟩
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun q _ => h q)
  simpa only [Fin.val_mk,sumOne,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sumBlock,sumZero,mul_one] using hs

private theorem bridge11 {d : ℕ} (p : Point 11 d) :
    (label p:ℤ)=block 1 p-block 2 p-block 3 p-block 5 p+block 6 p-block 7 p+block 10 p-block 11 p+2 := by
  have finite (g : Fin 12) : eqI 1 g=ind 1 g-ind 2 g-ind 3 g-ind 5 g+ind 6 g-ind 7 g+ind 10 g-ind 11 g+2*eqI 0 g := by
    fin_cases g <;> decide
  have h (q : Point 11 d) := finite ⟨separation p q,by have := sep_le p q; omega⟩
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun q _ => h q)
  simpa only [Fin.val_mk,sumOne,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sumBlock,sumZero,mul_one] using hs
end RushGrid

namespace RushGrid
open OMA.S_oeis_a341209 Finset RushVal

private abbrev Coloring (d : ℕ) := Fin d → Fin 4
private def A {d} (f : Coloring d) := (univ.filter fun i => f i=0).card
private def S {d} (f : Coloring d) := (univ.filter fun i => (f i).val≤1).card
private def C {d} (f : Coloring d) := (univ.filter fun i => f i=2).card
private def T {d} (f : Coloring d) := (univ.filter fun i => (f i).val≤2).card
private def uval {d} (f : Coloring d) := V d (C f) (S f) (A f)

private lemma part {d} (f : Coloring d) : S f+C f=T f := by
  let t := univ.filter fun i => (f i).val≤2
  have h := Finset.card_filter_add_card_filter_not (s:=t) (p:=fun i => (f i).val≤1)
  have h1 : t.filter (fun i => (f i).val≤1)=univ.filter (fun i => (f i).val≤1) := by
    ext i; simp only [t,mem_filter,mem_univ,true_and]; omega
  have h2 : t.filter (fun i => ¬(f i).val≤1)=univ.filter (fun i => f i=2) := by
    ext i; simp only [t,mem_filter,mem_univ,true_and,Fin.ext_iff]; change (_ ↔ (f i).val=2); omega
  unfold S C T
  rw [h1,h2] at h
  simpa [t] using h

private lemma prod_if {d : ℕ} (P : Fin d → Prop) [DecidablePred P] (x y : ℤ) :
    (∏ i, if P i then x else y)=x^(univ.filter P).card*y^(d-(univ.filter P).card) := by
  have h := Finset.card_filter_add_card_filter_not (s:=univ) (p:=P)
  simp only [card_univ,Fintype.card_fin] at h
  rw [Finset.prod_ite]
  simp only [prod_const]
  rw [show d-#(univ.filter P)=#(univ.filter (fun i => ¬P i)) by omega]

private lemma pcenter {d} (f : Coloring d) : (∏ i, if f i=2 then (2:ℤ) else 3)=2^(C f)*3^(d-C f) := prod_if _ _ _
private lemma psmall {d} (f : Coloring d) : (∏ i, if (f i).val≤1 then (2:ℤ) else 1)=2^(S f) := by rw [prod_if]; simp [S]
private lemma ptop {d} (f : Coloring d) : (∏ i, if (f i).val≤2 then (2:ℤ) else 1)=2^(S f+C f) := by rw [prod_if,part]; simp [T]
private lemma pzero {d} (f : Coloring d) : (∏ i, if f i=0 then (2:ℤ) else 1)=2^(A f) := by rw [prod_if]; simp [A]

private lemma toInt {d} (f : Coloring d) : (uval f : ℤ) = 2^(C f)*3^(d-C f)+((2:ℤ)^(C f)-1)*2^(S f)+2^(A f) := by
  unfold uval V
  push_cast [Nat.cast_sub (Nat.one_le_two_pow)]
  rfl

private def col7 : Fin 8 → Fin 4 := ![0,1,2,3,3,2,1,0]
private def col11 : Fin 12 → Fin 4 := ![0,1,2,2,2,3,3,2,2,2,1,0]

private lemma row7 (x : Fin 8) :
    (cell 1 x = 8) ∧
    (cell 2 x = 4) ∧
    (cell 3 x = if col7 x=2 then 2 else 3) ∧
    (cell 5 x = if (col7 x).val≤2 then 2 else 1) ∧
    (cell 6 x = if (col7 x).val≤1 then 2 else 1) ∧
    (cell 7 x = if col7 x=0 then 2 else 1) := by
  fin_cases x <;> decide

private lemma label7 {d : ℕ} (p : Point 7 d) : (label p:ℤ)+(uval (fun i => col7 (p i)):ℤ)=(8:ℤ)^d-4^d+2 := by
  have h1 (x : Fin 8) := (row7 x).1
  have h2 (x : Fin 8) := (row7 x).2.1
  have h3 (x : Fin 8) := (row7 x).2.2.1
  have h5 (x : Fin 8) := (row7 x).2.2.2.1
  have h6 (x : Fin 8) := (row7 x).2.2.2.2.1
  have h7 (x : Fin 8) := (row7 x).2.2.2.2.2
  rw [bridge7,toInt]
  unfold block
  simp_rw [h1, h2, h3, h5, h6, h7]
  rw [pcenter (fun i => col7 (p i)), ptop (fun i => col7 (p i)), psmall (fun i => col7 (p i)), pzero (fun i => col7 (p i)),pow_add]
  simp only [prod_const,card_univ,Fintype.card_fin]
  ring

private lemma row11 (x : Fin 12) :
    (cell 1 x = 12) ∧
    (cell 2 x = 6) ∧
    (cell 3 x = 4) ∧
    (cell 5 x = if col11 x=2 then 2 else 3) ∧
    (cell 6 x = 2) ∧
    (cell 7 x = if (col11 x).val≤2 then 2 else 1) ∧
    (cell 10 x = if (col11 x).val≤1 then 2 else 1) ∧
    (cell 11 x = if col11 x=0 then 2 else 1) := by
  fin_cases x <;> decide

private lemma label11 {d : ℕ} (p : Point 11 d) : (label p:ℤ)+(uval (fun i => col11 (p i)):ℤ)=(12:ℤ)^d-6^d-4^d+2^d+2 := by
  have h1 (x : Fin 12) := (row11 x).1
  have h2 (x : Fin 12) := (row11 x).2.1
  have h3 (x : Fin 12) := (row11 x).2.2.1
  have h5 (x : Fin 12) := (row11 x).2.2.2.1
  have h6 (x : Fin 12) := (row11 x).2.2.2.2.1
  have h7 (x : Fin 12) := (row11 x).2.2.2.2.2.1
  have h10 (x : Fin 12) := (row11 x).2.2.2.2.2.2.1
  have h11 (x : Fin 12) := (row11 x).2.2.2.2.2.2.2
  rw [bridge11,toInt]
  unfold block
  simp_rw [h1, h2, h3, h5, h6, h7, h10, h11]
  rw [pcenter (fun i => col11 (p i)), ptop (fun i => col11 (p i)), psmall (fun i => col11 (p i)), pzero (fun i => col11 (p i)),pow_add]
  simp only [prod_const,card_univ,Fintype.card_fin]
  ring

end RushGrid

namespace RushGrid
open OMA.S_oeis_a341209 Finset RushVal

private lemma initCount {m d : ℕ} (h : m ≤ d) :
    (univ.filter (fun i : Fin d => i.val < m)).card = m := by
  conv_rhs => rw [←card_range m]
  apply card_bij (fun i _ => i.val)
  · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
  · intro i _ j _ h; exact Fin.ext h
  · intro x hx
    have h' := mem_range.mp hx
    exact ⟨⟨x,by omega⟩,mem_filter.mpr ⟨mem_univ _,h'⟩,rfl⟩

private lemma makeColors {d c s a : ℕ} (ht : s+c ≤ d) (ha : a ≤ s) :
    ∃ f : Coloring d, uval f = V d c s a := by
  let f : Coloring d := fun i => if i.val < a then 0 else if i.val < s then 1 else if i.val < s+c then 2 else 3
  have hA : A f = a := by
    have h : univ.filter (fun i => f i = 0) = univ.filter (fun i : Fin d => i.val < a) := by
      ext i; simp only [mem_filter,mem_univ,true_and,f]; split_ifs <;> simp_all
    rw [A,h,initCount (by omega)]
  have hS : S f = s := by
    have h : univ.filter (fun i => (f i).val ≤ 1) = univ.filter (fun i : Fin d => i.val < s) := by
      ext i; simp only [mem_filter,mem_univ,true_and,f]; split_ifs <;> norm_num <;> omega
    rw [S,h,initCount (by omega)]
  have hT : T f = s+c := by
    have h : univ.filter (fun i => (f i).val ≤ 2) = univ.filter (fun i : Fin d => i.val < s+c) := by
      ext i; simp only [mem_filter,mem_univ,true_and,f]; split_ifs <;> norm_num <;> omega
    rw [T,h,initCount ht]
  have hC := part f
  rw [hS,hT] at hC
  exact ⟨f,by simp only [uval,hA,hS,show C f = c by omega]⟩

private lemma attained {d x : ℕ} : x∈values d ↔ ∃ f : Coloring d, uval f = x := by
  simp only [values,mem_biUnion,mem_range,mem_image]
  constructor
  · rintro ⟨c,hc,s,hs,a,ha,rfl⟩
    exact makeColors (by omega) (by omega)
  · rintro ⟨f,rfl⟩
    have ht : T f ≤ d := by unfold T; simpa only [card_univ,Fintype.card_fin] using (card_filter_le (s:=univ) (fun i => (f i).val ≤ 2))
    have h := part f
    have hA : A f ≤ S f := by
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hi).2]; decide⟩
    exact ⟨C f,by omega,S f,by omega,A f,by omega,rfl⟩

private theorem labels_eq {L d : ℕ} (col : Fin (L+1) → Fin 4) (surj : Function.Surjective col)
    (K : ℤ) (h : ∀ p : Point L d, (label p:ℤ)+(uval (fun i => col (p i)):ℤ) = K) :
    distinctLabels L d = (values d).card := by
  let src := univ.image (@label L d)
  have bound {x : ℕ} (hx : x∈src) : (x:ℤ) ≤ K := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx; have := h p; omega
  change src.card = (values d).card
  apply card_bij (fun (x : ℕ) _ => (K-(x:ℤ)).toNat)
  · intro x hx
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    exact attained.mpr ⟨fun i => col (p i),by have := h p; omega⟩
  · intro x hx y hy he; have := bound hx; have := bound hy; omega
  · intro y hy
    obtain ⟨f,rfl⟩ := attained.mp hy
    choose p hp using fun i => surj (f i)
    have he : (fun i => col (p i)) = f := funext hp
    have hh := h p
    rw [he] at hh
    exact ⟨label p,mem_image.mpr ⟨p,mem_univ _,rfl⟩,by omega⟩

private theorem labels7 (d : ℕ) : distinctLabels 7 d = (values d).card := by
  apply labels_eq col7 (K:=(8:ℤ)^d-4^d+2) (h:=label7)
  intro x; fin_cases x <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩
private theorem labels11 (d : ℕ) : distinctLabels 11 d = (values d).card := by
  apply labels_eq col11 (K:=(12:ℤ)^d-6^d-4^d+2^d+2) (h:=label11)
  intro x; fin_cases x <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨5,rfl⟩
end RushGrid

namespace RushVal
open Finset

private def slide (d c : ℕ) := (range (d-c+1)).biUnion fun s => (range (s+1)).image fun a => V d c s a
private def unionTo (d k : ℕ) := (range k).biUnion (slide d)
private def low (d c : ℕ) := 2^c*3^(d-c)+2^c
private def high (d c : ℕ) := 2^c*3^(d-c)+2^d

private lemma cross {d c s t a b : ℕ} (hc : 0 < c) (hst : s < t) (ha : a ≤ s) : V d c s a < V d c t b := by
  let B := 2^c-1
  have hB : 1 ≤ B := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) hc
    dsimp [B]; omega
  have h1 : 2^a ≤ 2^s := Nat.pow_le_pow_right (by decide) ha
  have h2 : 2^s*2 ≤ 2^t := by rw [←pow_succ]; exact Nat.pow_le_pow_right (by decide) hst
  have h3 := Nat.mul_le_mul_left B h2
  have h4 := Nat.mul_le_mul_right (2^s) hB
  have hb : 0 < 2^b := by positivity
  change _+B*2^s+2^a < _+B*2^t+2^b
  nlinarith only [h1,h3,h4,hb]

private lemma bounds {d c x : ℕ} (hc : c ≤ d) (hx : x∈slide d c) : low d c ≤ x ∧ x ≤ high d c := by
  obtain ⟨s,hs,hh⟩ := mem_biUnion.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
  have hS := mem_range.mp hs; have hA := mem_range.mp ha
  have h1 : 1 ≤ 2^s := Nat.one_le_two_pow
  have h2 : 1 ≤ 2^a := Nat.one_le_two_pow
  have h3 : 1 ≤ 2^c := Nat.one_le_two_pow
  have hs' : 2^s ≤ 2^(d-c) := Nat.pow_le_pow_right (by decide) (by omega)
  have ha' : 2^a ≤ 2^(d-c) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul := Nat.mul_le_mul_left (2^c-1) hs'
  have hmin := Nat.mul_le_mul_left (2^c-1) h1
  have hd : 2^c*2^(d-c) = 2^d := by rw [←pow_add]; congr 1; omega
  have hx' : (2^c-1)+1 = 2^c := by omega
  unfold V high low
  constructor
  · omega
  · nlinarith only [hmul,ha',hd,congrArg (fun y : ℕ => y*2^(d-c)) hx']

private lemma ends {d c : ℕ} (hc : c ≤ d) : low d c ∈ slide d c ∧ high d c ∈ slide d c := by
  have hcc : 1 ≤ 2^c := Nat.one_le_two_pow
  have he : (2^c-1)+1 = 2^c := by omega
  constructor
  · refine mem_biUnion.mpr ⟨0,mem_range.mpr (by omega),mem_image.mpr ⟨0,by simp,?_⟩⟩
    simp [V,low]; omega
  · refine mem_biUnion.mpr ⟨d-c,by simp,mem_image.mpr ⟨d-c,by simp,?_⟩⟩
    have hd : 2^c*2^(d-c) = 2^d := by rw [←pow_add]; congr 1; omega
    unfold V high
    nlinarith only [hd,congrArg (fun y : ℕ => y*2^(d-c)) he]

private lemma card_slide_zero (d : ℕ) : (slide d 0).card = d+1 := by
  have eq : slide d 0 = (range (d+1)).image (fun a => 3^d+2^a) := by
    ext x
    simp only [slide,mem_biUnion,mem_range,mem_image,Nat.sub_zero,V,pow_zero,one_mul,
      Nat.sub_self,zero_mul,add_zero]
    constructor
    · rintro ⟨s,hs,a,ha,rfl⟩; exact ⟨a,by omega,rfl⟩
    · rintro ⟨a,ha,rfl⟩; exact ⟨a,ha,a,by omega,rfl⟩
  rw [eq,card_image_of_injective]; simp
  intro a b h
  exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) (Nat.add_left_cancel h)

private lemma card_slide_pos {d c : ℕ} (hc : 0 < c) : (slide d c).card = (d-c+2).choose 2 := by
  have disj : (↑(range (d-c+1)) : Set ℕ).PairwiseDisjoint (fun s => (range (s+1)).image fun a => V d c s a) := by
    intro s _ t _ hst
    apply Finset.disjoint_left.mpr
    rintro x hs ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    obtain ⟨b,hb,he⟩ := mem_image.mp ht
    rcases lt_or_gt_of_ne hst with h|h
    · have hh := cross (d:=d) (b:=b) hc h (Nat.le_of_lt_succ (mem_range.mp ha)); omega
    · have hh := cross (d:=d) (b:=a) hc h (Nat.le_of_lt_succ (mem_range.mp hb)); omega
  have hinj (s : ℕ) : Function.Injective (V d c s) := by
    intro a b h
    have hh := Nat.add_left_cancel h
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) hh
  unfold slide
  rw [card_biUnion disj]
  simp only [card_image_of_injective _ (hinj _),card_range]
  generalize d-c = m
  induction m with
  | zero => decide
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ' (m+2) 1,Nat.choose_one_right]
    norm_num at *
    omega

end RushVal

namespace RushVal
open Finset

private lemma three_two (t : ℕ) : 2*2^t ≤ 3^t+1 ∧ (2*2^t=3^t+1 ↔ t≤1) := by
  cases t with
  | zero => decide
  | succ t =>
    cases t with
    | zero => decide
    | succ m =>
      have h : 2*2^(m+2)<3^(m+2)+1 := by
        induction m with
        | zero => decide
        | succ m ih =>
          rw [show (m+1)+2=(m+2)+1 by omega,pow_succ 2,pow_succ 3]
          have hp : 0<3^(m+2) := by positivity
          omega
      change 2*2^(m+2) ≤ 3^(m+2)+1 ∧ (2*2^(m+2)=3^(m+2)+1 ↔ m+2≤1)
      exact ⟨h.le,⟨fun e => False.elim (h.ne e),fun e => by omega⟩⟩

private lemma gap {d c : ℕ} (hc : c+1≤d) : high d (c+1)≤low d c ∧
    (high d (c+1)=low d c ↔ d-(c+1)≤1) := by
  obtain ⟨t,hd⟩ : ∃ t, d=c+1+t := ⟨d-(c+1),by omega⟩
  subst d
  have he : c+1+t-c=t+1 := by omega
  have hp : 0<2^c := by positivity
  have lo : low (c+1+t) c=2^c*(3*3^t+1) := by unfold low; rw [he,pow_succ]; ring
  have hi : high (c+1+t) (c+1)=2^c*(2*3^t+2*2^t) := by
    unfold high; rw [show c+1+t-(c+1)=t by omega,pow_add,pow_succ]; ring
  rw [hi,lo]
  have h := three_two t
  rw [show c+1+t-(c+1)=t by omega]
  constructor
  · apply Nat.mul_le_mul_left; omega
  · constructor
    · intro q; have he := Nat.eq_of_mul_eq_mul_left hp q; apply h.2.1; omega
    · intro q; have := h.2.2 q; congr 1; omega

private lemma low_anti {d a b : ℕ} (hab : a ≤ b) (hd : b ≤ d) : low d b ≤ low d a := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    have h := (bounds hd (ends hd).1).2
    exact h.trans ((gap hd).1.trans (ih (by omega)))

private lemma add_slice {d b : ℕ} (hd : b+1 ≤ d) :
    (unionTo d (b+2)).card+(if d-(b+1)≤1 then 1 else 0)=
      (unionTo d (b+1)).card+(slide d (b+1)).card := by
  let F := unionTo d (b+1)
  let G := slide d (b+1)
  have hu : unionTo d (b+2)= F ∪ G := by simp [unionTo,F,G,Finset.range_add_one (n:=b+1),union_comm]
  have hleft {x : ℕ} (hx : x∈F) : low d b ≤ x := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
    have h' := mem_range.mp hi
    exact (low_anti (by omega : i≤b) (by omega)).trans (bounds (by omega : i≤d) h).1
  have hmin : low d b ∈ F := mem_biUnion.mpr ⟨b,by simp,(ends (by omega : b≤d)).1⟩
  have hmax : high d (b+1) ∈ G := (ends hd).2
  have hg := gap hd
  have inter : (F∩G).card=(if d-(b+1)≤1 then 1 else 0) := by
    split_ifs with h
    · have he := hg.2.2 h
      have hEq : F∩G={low d b} := by
        ext x; simp only [mem_inter,mem_singleton]
        constructor
        · rintro ⟨hF,hG⟩; have := hleft hF; have := (bounds hd hG).2; omega
        · rintro rfl; exact ⟨hmin,he ▸ hmax⟩
      rw [hEq,card_singleton]
    · have hne : high d (b+1)≠low d b := fun he => h (hg.2.1 he)
      have hEq : F∩G=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hF,hG⟩ := mem_inter.mp hx
        have := hleft hF; have := (bounds hd hG).2; omega
      rw [hEq,card_empty]
  rw [hu,←inter]
  exact card_union_add_card_inter F G

private lemma initial_union {d k : ℕ} (hk : k+2≤d) : (unionTo d (k+1)).card=
    d+1+∑ i ∈ range k,(d-(i+1)+2).choose 2 := by
  induction k with
  | zero => simpa [unionTo,range_one] using card_slide_zero d
  | succ k ih =>
    have hh := add_slice (d:=d) (b:=k) (by omega)
    rw [if_neg (by omega),add_zero,ih (by omega),card_slide_pos (by omega)] at hh
    rw [sum_range_succ]
    simpa only [Nat.add_assoc] using hh

private lemma total_choose (d : ℕ) : (∑ i ∈ range d, (d-(i+1)+2).choose 2)=(d+2).choose 3 := by
  have hr := sum_range_reflect (fun i => (i+2).choose 2) d
  have he : (∑ i ∈ range d, (d-(i+1)+2).choose 2) = ∑ i ∈ range d, (i+2).choose 2 := by
    rw [←hr]
    apply sum_congr rfl
    intro i _
    rw [show d-(i+1)=d-1-i by omega]
  rw [he]
  clear he hr
  induction d with
  | zero => decide
  | succ d ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ' (d+2) 2]; norm_num; omega

theorem value_card (n : ℕ) (hn : 0<n) : (values (n+1)).card=(n^3+6*n^2+17*n+6)/6 := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  have h0 := initial_union (d:=m+2) (k:=m) (by omega)
  have h1 := add_slice (d:=m+2) (b:=m) (by omega)
  have h2 := add_slice (d:=m+2) (b:=m+1) (by omega)
  rw [if_pos (by omega),card_slide_pos (by omega)] at h1 h2
  have hs := total_choose (m+2)
  rw [sum_range_succ,sum_range_succ] at hs
  have th : (unionTo (m+2) (m+3)).card+2=(m+3)+(m+4).choose 3 := by
    simp only [Nat.add_assoc,Nat.reduceAdd] at h0 h1 h2 hs
    omega
  have hf := Nat.descFactorial_eq_factorial_mul_choose (m+4) 3
  norm_num [Nat.descFactorial_succ,Nat.factorial_succ] at hf
  rw [show m+4-2=m+2 by omega] at hf
  change (unionTo (m+2) (m+3)).card=((m+1)^3+6*(m+1)^2+17*(m+1)+6)/6
  have hmul : 6*(unionTo (m+2) (m+3)).card=(m+1)^3+6*(m+1)^2+17*(m+1)+6 := by
    nlinarith only [hf,th]
  omega
end RushVal

theorem OMA.solution : type_of% @OMA.S_oeis_a341209.main := by
  intro n hn
  exact ⟨(RushGrid.labels7 _).trans (RushVal.value_card n hn),
    (RushGrid.labels11 _).trans (RushVal.value_card n hn)⟩
