import OMAStatements.S_oeis_a347753
import Mathlib.Tactic

/-! # The four vertex rails of a row of cubes

An affine graph x = a + by + cz is determined by its heights at
three corners of the unit yz square. The fourth height is determined
by the parallelogram identity. A graph through three vertex rails
has at most one corner height outside the allowed interval.
-/

namespace Conjectures.CubePlanes
abbrev Corner := Fin 4
abbrev Heights := ℤ × ℤ × ℤ
abbrev Triple (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin (n+1)

def height (h : Heights) : Corner → ℤ
  | 0 => h.1
  | 1 => h.2.1
  | 2 => h.2.2
  | 3 => h.2.1+h.2.2-h.1

def inside (n : ℕ) (x : ℤ) := 0≤x ∧ x≤n

def Enough (n : ℕ) (h : Heights) := ∀ i j : Corner, i≠j →
  inside n (height h i) ∨ inside n (height h j)

def liftTriple {n : ℕ} (t : Triple n) : Heights := (t.1.val,t.2.1.val,t.2.2.val)

def lift_inside {n : ℕ} (t : Triple n) (i : Fin 3) : inside n (height (liftTriple t) i.castSucc) := by
  fin_cases i <;> simp [inside,height,liftTriple] <;> omega

theorem lift_enough {n : ℕ} (t : Triple n) : Enough n (liftTriple t) := by
  intro i j h
  by_cases hi : i.val<3
  · exact Or.inl (lift_inside t ⟨_,hi⟩)
  · have hj : j.val<3 := by
      by_contra! bad
      exact h (Fin.ext (by omega))
    exact Or.inr (lift_inside t ⟨j.val,hj⟩)

def boundFin {n : ℕ} (x : ℤ) (h : inside n x) : Fin (n+1) :=
  ⟨x.toNat,by obtain ⟨_,_⟩ := h; omega⟩

theorem lift_exists {n : ℕ} (h : Heights) (e : ∀ i : Fin 3,inside n (height h i.castSucc)) :
    ∃ t : Triple n,liftTriple t=h := by
  obtain ⟨a,b,c⟩ := h
  have ha:=e 0; have hb:=e 1; have hc:=e 2
  let t : Triple n := (boundFin a ha,boundFin b hb,boundFin c hc)
  refine ⟨t,?_⟩
  have h0 (x : ℤ) (hx : inside n x) : ((boundFin x hx).val:ℤ)=x := Int.toNat_of_nonneg hx.1
  exact Prod.ext (h0 _ ha) (Prod.ext (h0 _ hb) (h0 _ hc))

theorem lift_inj {n : ℕ} : Function.Injective (@liftTriple n) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simpa [liftTriple,Prod.mk.injEq,Fin.ext_iff] using h

def flip (i : Corner) (h : Heights) : Heights :=
  match i with
  | 0 => (height h 3,height h 2,height h 1)
  | 1 => (height h 2,height h 3,height h 0)
  | 2 => (height h 1,height h 0,height h 3)
  | 3 => h

def perm (i j : Corner) : Corner :=
  ⟨(j.val ^^^ (3-i.val)),by
    fin_cases i <;> fin_cases j <;> decide⟩

theorem flip_height (h : Heights) (i j : Corner) :
    height (flip i h) j=height h (perm i j) := by
  fin_cases i <;> fin_cases j <;> simp [perm,flip,height] <;> ring

theorem flip_twice (i : Corner) (h : Heights) : flip i (flip i h)=h := by
  obtain ⟨a,b,c⟩ := h
  fin_cases i <;> simp [flip,height] <;> ring

theorem perm_three (i : Corner) : perm i 3=i := by fin_cases i <;> rfl
theorem perm_self (i : Corner) : perm i i=3 := by fin_cases i <;> rfl
theorem perm_inj (i : Corner) : Function.Injective (perm i) := by
  intro j k h
  have inv (u : Corner) : perm i (perm i u)=u := by fin_cases i <;> fin_cases u <;> rfl
  simpa only [inv] using congrArg (perm i) h

theorem flip_enough {n : ℕ} {h : Heights} (e : Enough n h) (i : Corner) :
    Enough n (flip i h) := by
  intro u v h
  simpa only [flip_height] using e _ _ (fun eq => h (perm_inj i eq))

def BadTriple (n : ℕ) := {t : Triple n // ¬inside n (height (liftTriple t) 3)}

def Graphs (n : ℕ) := {h : Heights // Enough n h}

def graphCode (n : ℕ) : Triple n ⊕ (Fin 3 × BadTriple n) → Graphs n
  | .inl t => ⟨liftTriple t,lift_enough t⟩
  | .inr (i,t) => ⟨flip i.castSucc (liftTriple t.val),flip_enough (lift_enough _) _⟩

theorem omitted {n : ℕ} (i : Fin 3) (t : BadTriple n) :
    ¬inside n (height (flip i.castSucc (liftTriple t.val)) i.castSucc) := by
  rw [flip_height,perm_self]; exact t.2

theorem omitted_unique {n : ℕ} {h : Heights} (en : Enough n h) {i j : Corner}
    (hi : ¬inside n (height h i)) (hj : ¬inside n (height h j)) : i=j := by
  by_contra ne
  exact (en _ _ ne).elim hi hj

theorem graphCode_inj (n : ℕ) : Function.Injective (graphCode n) := by
  intro a b eq
  have h:=congrArg Subtype.val eq
  cases a with
  | inl s =>
    cases b with
    | inl t => exact congrArg Sum.inl (lift_inj h)
    | inr b =>
      obtain ⟨i,t⟩:=b
      change liftTriple s=flip i.castSucc (liftTriple t.val) at h
      exact False.elim (omitted i t (by rw [← h]; exact lift_inside s i))
  | inr a =>
    obtain ⟨i,s⟩:=a
    cases b with
    | inl t =>
      change flip i.castSucc (liftTriple s.val)=liftTriple t at h
      exact False.elim (omitted i s (by rw [h]; exact lift_inside t i))
    | inr b =>
      obtain ⟨j,t⟩:=b
      change flip i.castSucc (liftTriple s.val)=flip j.castSucc (liftTriple t.val) at h
      have hi:=omitted i s
      rw [h] at hi
      have e:=omitted_unique (flip_enough (lift_enough t.val) j.castSucc) hi (omitted j t)
      have ij : i=j := Fin.ext (congrArg (fun u : Corner => u.val) e)
      subst j
      have eq' := congrArg (flip i.castSucc) h
      rw [flip_twice,flip_twice] at eq'
      have st : s=t := Subtype.ext (lift_inj eq')
      rw [st]

theorem graphCode_surj (n : ℕ) : Function.Surjective (graphCode n) := by
  classical
  rintro ⟨h,en⟩
  by_cases ok : ∀ i : Fin 3,inside n (height h i.castSucc)
  · obtain ⟨t,rfl⟩:=lift_exists h ok
    exact ⟨.inl t,rfl⟩
  push_neg at ok
  obtain ⟨i,hi⟩:=ok
  have e (j : Fin 3) : inside n (height (flip i.castSucc h) j.castSucc) := by
    rw [flip_height]
    have ne : i.castSucc≠perm i.castSucc j.castSucc := by
      intro hj
      have ce:=perm_inj _ ((perm_three i.castSucc).trans hj)
      have hv : (3:Corner).val=j.val := congrArg Fin.val ce
      change 3=j.val at hv
      omega
    exact (en _ _ ne).resolve_left hi
  obtain ⟨t,ht⟩:=lift_exists _ e
  have bad : ¬inside n (height (liftTriple t) 3) := by rwa [ht,flip_height,perm_three]
  exact ⟨.inr (i,⟨t,bad⟩),Subtype.ext (by change flip i.castSucc (liftTriple t)=h; rw [ht,flip_twice])⟩

noncomputable def graphEquiv (n : ℕ) := Equiv.ofBijective (graphCode n) ⟨graphCode_inj n,graphCode_surj n⟩

end Conjectures.CubePlanes

/-! # Counting the affine height charts

A missing fourth height lies below zero or above n. Complementing
each of the three input heights interchanges these cases. In the
lower case the input heights satisfy b+c<a, so their exact count is
the sum of the triangular numbers up to n.
-/

namespace Conjectures.CubePlanes
open Finset

def Lower (n : ℕ) := {t : Triple n // t.2.1.val+t.2.2.val<t.1.val}
def mirror {n : ℕ} (t : Triple n) : Triple n := (t.1.rev,t.2.1.rev,t.2.2.rev)

theorem mirror_twice {n : ℕ} (t : Triple n) : mirror (mirror t)=t := by simp [mirror]

theorem mirror_height {n : ℕ} (t : Triple n) :
    height (liftTriple (mirror t)) 3=(n:ℤ)-height (liftTriple t) 3 := by
  simp only [mirror,liftTriple,height,Fin.val_rev]
  have := t.1.isLt; have := t.2.1.isLt; have := t.2.2.isLt
  omega

theorem lower_iff {n : ℕ} (t : Triple n) :
    t.2.1.val+t.2.2.val<t.1.val ↔ height (liftTriple t) 3<0 := by
  simp only [height,liftTriple]; omega

def badCode (n : ℕ) : Bool × Lower n → BadTriple n
  | (false,t) => ⟨t.val,fun h => (not_lt_of_ge h.1) ((lower_iff _).mp t.2)⟩
  | (true,t) => ⟨mirror t.val,by
    have := (lower_iff _).mp t.2
    rw [mirror_height]
    intro h; obtain ⟨_,_⟩ := h; omega⟩

theorem bad_bijective (n : ℕ) : Function.Bijective (badCode n) := by
  constructor
  · rintro ⟨a,s⟩ ⟨b,t⟩ h
    have hv:=congrArg Subtype.val h
    cases a <;> cases b
    · exact Prod.ext rfl (Subtype.ext hv)
    · change s.val=mirror t.val at hv
      have hs:=(lower_iff _).mp s.2
      rw [hv,mirror_height] at hs
      have ht:=(lower_iff _).mp t.2
      omega
    · change mirror s.val=t.val at hv
      have ht:=(lower_iff _).mp t.2
      rw [← hv,mirror_height] at ht
      have hs:=(lower_iff _).mp s.2
      omega
    · change mirror s.val=mirror t.val at hv
      have hh:=congrArg mirror hv
      rw [mirror_twice,mirror_twice] at hh
      exact Prod.ext rfl (Subtype.ext hh)
  · rintro ⟨t,h⟩
    by_cases low : height (liftTriple t) 3<0
    · exact ⟨(false,⟨t,(lower_iff _).mpr low⟩),rfl⟩
    · have g : height (liftTriple (mirror t)) 3<0 := by
        rw [mirror_height]
        unfold inside at h
        omega
      exact ⟨(true,⟨mirror t,(lower_iff _).mpr g⟩),Subtype.ext (mirror_twice t)⟩

def LowerSlots (n : ℕ) := Σ a : Fin (n+1), Σ b : Fin a.val, Fin (a.val-b.val)

def lowerEquiv (n : ℕ) : Lower n ≃ LowerSlots n where
  toFun t := ⟨t.val.1,⟨t.val.2.1.val,by have := t.2; omega⟩,
    ⟨t.val.2.2.val,by change t.val.2.2.val<t.val.1.val-t.val.2.1.val; have := t.2; omega⟩⟩
  invFun s := ⟨(s.1,⟨s.2.1.val,by have := s.2.1.isLt; have := s.1.isLt; omega⟩,
    ⟨s.2.2.val,by have := s.2.2.isLt; have := s.1.isLt; omega⟩),
    by change s.2.1.val+s.2.2.val<s.1.val; have := s.2.2.isLt; have := s.2.1.isLt; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def triangular (a : ℕ) := ∑ b∈range a,(a-b)
def tetrahedral (n : ℕ) := ∑ a∈range (n+1),triangular a

theorem twice_triangular (a : ℕ) : 2*triangular a=a*(a+1) := by
  induction a with
  | zero => simp [triangular]
  | succ a ih =>
    have recu : triangular (a+1)=triangular a+(a+1) := by
      unfold triangular
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [recu,Nat.mul_add,ih]; ring

theorem six_tetrahedral (n : ℕ) : 6*tetrahedral n=n*(n+1)*(n+2) := by
  induction n with
  | zero => simp [tetrahedral,triangular]
  | succ n ih =>
    have e:=twice_triangular (n+1)
    rw [tetrahedral,sum_range_succ,← tetrahedral,Nat.mul_add,ih]
    nlinarith

theorem lower_card (n : ℕ) : Nat.card (Lower n)=tetrahedral n := by
  rw [Nat.card_congr (lowerEquiv n)]
  change Nat.card (Σ a : Fin (n+1),Σ b : Fin a.val,Fin (a.val-b.val))=_
  rw [Nat.card_sigma]
  simp only [Nat.card_sigma,Nat.card_fin]
  unfold tetrahedral triangular
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b : Fin a, (a-b.val))]
  apply sum_congr rfl
  intro a _
  exact Fin.sum_univ_eq_sum_range (fun b => a-b) _

theorem graph_count (n : ℕ) :
    Nat.card (Graphs n)=(n+1)*(2*(n+1)^2-1) := by
  rw [← Nat.card_congr (graphEquiv n)]
  change Nat.card (Triple n ⊕ Fin 3 × BadTriple n)=_
  have bc := Nat.card_congr (Equiv.ofBijective _ (bad_bijective n))
  have finiteLower : Finite (Lower n) := inferInstanceAs (Finite {t : Triple n // _})
  have finiteBad : Finite (BadTriple n) := inferInstanceAs (Finite {t : Triple n // _})
  rw [Nat.card_sum]
  have cb : Nat.card Bool=2 := by simp [Nat.card_eq_fintype_card]
  simp only [Triple,Nat.card_prod,← bc,lower_card,Nat.card_fin,cb]
  have h:=six_tetrahedral n
  have hp : 0<2*(n+1)^2 := by positivity
  have cut : 2*(n+1)^2-1+1=2*(n+1)^2 := by omega
  nlinarith only [h,congrArg (fun a : ℕ => (n+1)*a) cut,cut]

end Conjectures.CubePlanes

/-! # Real planes through vertices of a row of cubes

Every real affine plane in three dimensions has a unique expression as
a graph of x over (y,z), a graph of y over z, or a level of z. The graph
parameters here are its values at the first three corners of the unit
square. A cut must have vertices strictly on both sides. Three vertices
determine a plane precisely when their two difference vectors are
linearly independent, tested by their three two-by-two minors.
-/

namespace Conjectures.CubePlanes
abbrev Point := ℝ × ℝ × ℝ
abbrev Vertex (n : ℕ) := Fin (n+1) × Corner

def cy : Corner → ℝ | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1
def cz : Corner → ℝ | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1

def point {n : ℕ} (u : Vertex n) : Point := (u.1.val,cy u.2,cz u.2)

inductive Plane
  | graph (a b c : ℝ)
  | slant (a b : ℝ)
  | level (a : ℝ)

def affine (a b c y z : ℝ) := a+(b-a)*y+(c-a)*z

def eval : Plane → Point → ℝ
  | .graph a b c,(x,y,z) => x-affine a b c y z
  | .slant a b,(_,y,z) => y-(a+b*z)
  | .level a,(_,_,z) => z-a

def carrier (p : Plane) : Set Point := {q | eval p q=0}

theorem normalize (a b c d : ℝ) (hn : a≠0 ∨ b≠0 ∨ c≠0) :
    ∃ p : Plane, ∀ x y z : ℝ, (x,y,z)∈carrier p ↔ a*x+b*y+c*z=d := by
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b
      have hc : c≠0 := by simpa using hn
      refine ⟨.level (d/c),?_⟩
      intro x y z; change z-d/c=0 ↔ _
      field_simp; constructor <;> intro h <;> linarith
    · refine ⟨.slant (d/b) (-c/b),?_⟩
      intro x y z; change y-(d/b+(-c/b)*z)=0 ↔ _
      field_simp; constructor <;> intro h <;> linarith
  · refine ⟨.graph (d/a) ((d-b)/a) ((d-c)/a),?_⟩
    intro x y z; change x-affine _ _ _ _ _=0 ↔ _
    unfold affine; field_simp; constructor <;> intro h <;> linarith

theorem eval_iff {p q : Plane} (h : carrier p=carrier q) (x y z : ℝ) :
    eval p (x,y,z)=0 ↔ eval q (x,y,z)=0 := Set.ext_iff.mp h _

theorem carrier_inj : Function.Injective carrier := by
  intro p q h
  cases p with
  | graph a b c =>
    have e0:=(eval_iff h a 0 0).mp (by simp [eval,affine])
    have e1:=(eval_iff h b 1 0).mp (by simp [eval,affine])
    have e2:=(eval_iff h c 0 1).mp (by simp [eval,affine])
    cases q with
    | graph A B C =>
      simp [eval,affine] at e0 e1 e2
      congr 1 <;> linarith
    | slant A B => simp [eval] at e0 e1; linarith
    | level A => simp [eval] at e0 e2; linarith
  | slant a b =>
    have e0:=(eval_iff h 0 a 0).mp (by simp [eval])
    have e1:=(eval_iff h 1 a 0).mp (by simp [eval])
    have e2:=(eval_iff h 0 (a+b) 1).mp (by simp [eval])
    cases q with
    | graph A B C => simp only [eval] at e0 e1; linarith
    | slant A B => simp [eval] at e0 e2; congr 1 <;> linarith
    | level A => simp [eval] at e0 e2; linarith
  | level a =>
    have e0:=(eval_iff h 0 0 a).mp (by simp [eval])
    have e1:=(eval_iff h 1 0 a).mp (by simp [eval])
    have e2:=(eval_iff h 0 1 a).mp (by simp [eval])
    cases q with
    | graph A B C => simp only [eval] at e0 e1; linarith
    | slant A B => simp only [eval] at e0 e2; linarith
    | level A => simp [eval] at e0; congr 1 <;> linarith

def noncollinear (u v w : Point) : Prop :=
  (v.2.1-u.2.1)*(w.2.2-u.2.2)≠(w.2.1-u.2.1)*(v.2.2-u.2.2) ∨
  (v.1-u.1)*(w.2.1-u.2.1)≠(w.1-u.1)*(v.2.1-u.2.1) ∨
  (v.1-u.1)*(w.2.2-u.2.2)≠(w.1-u.1)*(v.2.2-u.2.2)

def Through (n : ℕ) (p : Plane) := ∃ u v w : Vertex n,
  eval p (point u)=0 ∧ eval p (point v)=0 ∧ eval p (point w)=0 ∧
  noncollinear (point u) (point v) (point w)

def Splits (n : ℕ) (p : Plane) := (∃ u : Vertex n,eval p (point u)<0) ∧
  ∃ v : Vertex n,0<eval p (point v)

def Cuts (n : ℕ) (p : Plane) := Through n p ∧ Splits n p

def RealCuts (n : ℕ) := {P : Set Point // ∃ p,Cuts n p ∧ P=carrier p}

theorem real_count (n : ℕ) : Nat.card (RealCuts n)=Nat.card {p : Plane // Cuts n p} := by
  let toSet (p : {p : Plane // Cuts n p}) : RealCuts n := ⟨carrier p.val,p.val,p.2,rfl⟩
  have bij : Function.Bijective toSet := by
    constructor
    · intro p q eq
      exact Subtype.ext (carrier_inj (congrArg Subtype.val eq))
    · rintro ⟨_,p,h,rfl⟩
      exact ⟨⟨p,h⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective toSet bij)).symm

theorem distinct_corners {n : ℕ} {a b c : ℝ} {u v w : Vertex n}
    (hu : eval (.graph a b c) (point u)=0) (hv : eval (.graph a b c) (point v)=0)
    (hw : eval (.graph a b c) (point w)=0) (h : noncollinear (point u) (point v) (point w)) :
    u.2≠v.2 ∧ u.2≠w.2 ∧ v.2≠w.2 := by
  have uniq (i j : Vertex n) (h₁ : eval (.graph a b c) (point i)=0)
      (h₂ : eval (.graph a b c) (point j)=0) (eq : i.2=j.2) : point i=point j := by
    simp only [point,eval,eq] at h₁ h₂ ⊢
    have hx : (i.1.val:ℝ)=j.1.val := by linarith
    rw [hx]
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · rw [uniq _ _ hu hv e] at h; simpa [noncollinear] using h
  · rw [uniq _ _ hu hw e] at h; simpa [noncollinear] using h
  · rw [uniq _ _ hv hw e] at h; simpa [noncollinear] using h

theorem three_corners {n : ℕ} (u v w : Vertex n)
    (hn : u.2≠v.2 ∧ u.2≠w.2 ∧ v.2≠w.2) : noncollinear (point u) (point v) (point w) := by
  left
  obtain ⟨i,a⟩:=u; obtain ⟨j,b⟩:=v; obtain ⟨k,c⟩:=w
  change a≠b ∧ a≠c ∧ b≠c at hn
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [point,cy,cz] at *

end Conjectures.CubePlanes

/-! # Which affine graphs meet three independent vertex rails? -/

namespace Conjectures.CubePlanes

def sample (a b c : ℝ) (i : Corner) := affine a b c (cy i) (cz i)
def Located (n : ℕ) (a b c : ℝ) (i : Corner) := ∃ x : Fin (n+1),sample a b c i=x.val

def graphPlane (h : Heights) : Plane := .graph h.1 h.2.1 h.2.2

theorem graphPlane_inj : Function.Injective graphPlane := by
  rintro ⟨a,b,c⟩ ⟨A,B,C⟩ eq
  obtain ⟨e,f,g⟩:=Plane.graph.inj eq
  have ea : a=A := by exact_mod_cast e
  have eb : b=B := by exact_mod_cast f
  have ec : c=C := by exact_mod_cast g
  simp [ea,eb,ec]

theorem sample_int (h : Heights) (i : Corner) :
    sample h.1 h.2.1 h.2.2 i=(height h i:ℝ) := by
  fin_cases i <;> simp [sample,affine,height,cy,cz] <;> ring

theorem located_inside (n : ℕ) (h : Heights) (i : Corner) :
    Located n h.1 h.2.1 h.2.2 i ↔ inside n (height h i) := by
  rw [Located,sample_int]
  constructor
  · rintro ⟨x,hx⟩
    have e : height h i=(x.val:ℤ) := by exact_mod_cast hx
    rw [e]; exact ⟨by positivity,by exact_mod_cast (show x.val≤n by omega)⟩
  · intro hx
    refine ⟨boundFin _ hx,?_⟩
    exact_mod_cast (Int.toNat_of_nonneg hx.1).symm

private theorem hits : ∀ u v w i j : Corner, u≠v → u≠w → v≠w → i≠j →
    i=u ∨ i=v ∨ i=w ∨ j=u ∨ j=v ∨ j=w := by decide +kernel

theorem choose_three {P : Corner → Prop} (en : ∀ i j, i≠j → P i ∨ P j) :
    ∃ i j k : Corner,i≠j ∧ i≠k ∧ j≠k ∧ P i ∧ P j ∧ P k := by
  by_cases a : P 0
  · by_cases b : P 1
    · by_cases c : P 2
      · exact ⟨0,1,2,by decide,by decide,by decide,a,b,c⟩
      · exact ⟨0,1,3,by decide,by decide,by decide,a,b,(en 2 3 (by decide)).resolve_left c⟩
    · have pc := fun (i : Corner) (h : 1≠i) => (en 1 i h).resolve_left b
      exact ⟨0,2,3,by decide,by decide,by decide,a,pc _ (by decide),pc _ (by decide)⟩
  · have pc := fun (i : Corner) (h : 0≠i) => (en 0 i h).resolve_left a
    exact ⟨1,2,3,by decide,by decide,by decide,pc _ (by decide),pc _ (by decide),pc _ (by decide)⟩

theorem through_graph (n : ℕ) (a b c : ℝ) :
    Through n (.graph a b c) ↔ ∀ i j : Corner,i≠j → Located n a b c i ∨ Located n a b c j := by
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,hn⟩ i j hij
    obtain ⟨uv,uw,vw⟩:=distinct_corners hu hv hw hn
    have yes (s : Vertex n) (h : eval (.graph a b c) (point s)=0) : Located n a b c s.2 :=
      ⟨s.1,(sub_eq_zero.mp h).symm⟩
    rcases hits _ _ _ _ _ uv uw vw hij with e|e|e|e|e|e
    · exact Or.inl (e ▸ yes u hu)
    · exact Or.inl (e ▸ yes v hv)
    · exact Or.inl (e ▸ yes w hw)
    · exact Or.inr (e ▸ yes u hu)
    · exact Or.inr (e ▸ yes v hv)
    · exact Or.inr (e ▸ yes w hw)
  · intro en
    obtain ⟨i,j,k,ij,ik,jk,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩:=choose_three en
    exact ⟨(x,i),(y,j),(z,k),sub_eq_zero.mpr hx.symm,sub_eq_zero.mpr hy.symm,
      sub_eq_zero.mpr hz.symm,three_corners _ _ _ ⟨ij,ik,jk⟩⟩

theorem through_integral (n : ℕ) (a b c : ℝ) (h : Through n (.graph a b c)) :
    ∃ t : Graphs n,graphPlane t.val=.graph a b c := by
  have en:=(through_graph ..).mp h
  have ss (i : Corner) (hi : Located n a b c i) : ∃ z : ℤ,sample a b c i=z := by
    obtain ⟨x,hx⟩:=hi
    exact ⟨x.val,by exact_mod_cast hx⟩
  have loc (i : Corner) : ∃ z : ℤ,sample a b c i=z := by
    by_cases hi : Located n a b c i
    · exact ss i hi
    have other (j : Corner) (ne : i≠j) := ss j ((en i j ne).resolve_left hi)
    fin_cases i
    · obtain ⟨s,hs⟩:=other 1 (by decide); obtain ⟨t,ht⟩:=other 2 (by decide); obtain ⟨u,hu⟩:=other 3 (by decide)
      refine ⟨s+t-u,?_⟩; simp [sample,affine,cy,cz] at *; push_cast; linarith
    · obtain ⟨s,hs⟩:=other 0 (by decide); obtain ⟨t,ht⟩:=other 2 (by decide); obtain ⟨u,hu⟩:=other 3 (by decide)
      refine ⟨s+u-t,?_⟩; simp [sample,affine,cy,cz] at *; push_cast; linarith
    · obtain ⟨s,hs⟩:=other 0 (by decide); obtain ⟨t,ht⟩:=other 1 (by decide); obtain ⟨u,hu⟩:=other 3 (by decide)
      refine ⟨s+u-t,?_⟩; simp [sample,affine,cy,cz] at *; push_cast; linarith
    · obtain ⟨s,hs⟩:=other 0 (by decide); obtain ⟨t,ht⟩:=other 1 (by decide); obtain ⟨u,hu⟩:=other 2 (by decide)
      refine ⟨t+u-s,?_⟩; simp [sample,affine,cy,cz] at *; push_cast; linarith
  obtain ⟨A,hA⟩:=loc 0; obtain ⟨B,hB⟩:=loc 1; obtain ⟨C,hC⟩:=loc 2
  simp [sample,affine,cy,cz] at hA hB hC
  subst a; subst b; subst c
  let t : Heights := (A,B,C)
  refine ⟨⟨t,?_⟩,rfl⟩
  intro i j ne
  exact (en i j ne).imp ((located_inside n t i).mp) ((located_inside n t j).mp)

theorem integral_through (n : ℕ) (h : Graphs n) : Through n (graphPlane h.val) := by
  apply (through_graph ..).mpr
  intro i j ne
  exact (h.2 i j ne).imp ((located_inside n h.val i).mpr) ((located_inside n h.val j).mpr)

theorem three_determine_constant (a b c r : ℝ) (i j k : Corner)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (hi : sample a b c i=r)
    (hj : sample a b c j=r) (hk : sample a b c k=r) :
    Plane.graph a b c=Plane.graph r r r := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [sample,affine,cy,cz] <;> congr 1 <;> linarith

theorem graph_splits {n : ℕ} {a b c : ℝ} (h : Through n (.graph a b c)) :
    Splits n (.graph a b c) ↔ Plane.graph a b c≠.graph 0 0 0 ∧
      Plane.graph a b c≠.graph n n n := by
  constructor
  · rintro ⟨⟨u,un⟩,⟨v,vp⟩⟩
    constructor
    · rintro he
      rw [he] at un; simp [eval,point,affine] at un; exact (not_lt_of_ge (Nat.cast_nonneg _)) un
    · rintro he
      rw [he] at vp
      simp [eval,point,affine] at vp
      have hx : v.1.val≤n := by omega
      exact (not_lt_of_ge (by exact_mod_cast hx : (v.1.val:ℝ)≤n)) (by linarith)
  · rintro ⟨nonzero,nonend⟩
    obtain ⟨i,j,k,ij,ik,jk,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩:=choose_three ((through_graph ..).mp h)
    constructor
    · by_contra! fail
      have e (s : Corner) (l : Fin (n+1)) (eq : sample a b c s=l.val) : sample a b c s=0 := by
        have t:=fail ((0:Fin (n+1)),s)
        change 0≤((0:Fin (n+1)).val:ℝ)-sample a b c s at t
        simp only [Fin.val_zero,Nat.cast_zero,zero_sub] at t
        have hp : (0:ℝ)≤l.val := by positivity
        linarith
      exact nonzero (three_determine_constant a b c 0 _ _ _ ij ik jk (e i x hx) (e j y hy) (e k z hz))
    · by_contra! fail
      have e (s : Corner) (l : Fin (n+1)) (eq : sample a b c s=l.val) : sample a b c s=n := by
        have t:=fail (Fin.last n,s)
        change ((Fin.last n).val:ℝ)-sample a b c s≤0 at t
        have le : (l.val:ℝ)≤n := by exact_mod_cast (show l.val≤n by omega)
        simp only [Fin.val_last] at t
        linarith
      exact nonend (three_determine_constant a b c n _ _ _ ij ik jk (e i x hx) (e j y hy) (e k z hz))

end Conjectures.CubePlanes

/-! # The two internal planes parallel to the cube row

Projection to the unit square sends such a plane to a line through
two corners. Exactly the two diagonals leave vertices on both sides.
-/

namespace Conjectures.CubePlanes

theorem cy_bounds (i : Corner) : 0≤cy i ∧ cy i≤1 := by fin_cases i <;> norm_num [cy]
theorem cz_values (i : Corner) : cz i=0 ∨ cz i=1 := by fin_cases i <;> norm_num [cz]

private theorem slant_types (i j : Corner) (ne : i≠j) (a b : ℝ)
    (e : cy i=a+b*cz i) (f : cy j=a+b*cz j) :
    (a=0 ∧ b=0) ∨ (a=1 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b= -1) := by
  fin_cases i <;> fin_cases j <;> norm_num [cy,cz] at * <;> grind

theorem level_impossible (n : ℕ) (a : ℝ) : ¬Cuts n (.level a) := by
  rintro ⟨⟨u,_,_,hu,_,_,_⟩,⟨v,hv⟩,⟨w,hw⟩⟩
  change cz u.2-a=0 at hu
  change cz v.2-a<0 at hv
  change 0<cz w.2-a at hw
  rcases cz_values u.2 with h|h <;> rcases cz_values v.2 with g|g <;>
    rcases cz_values w.2 with e|e <;> linarith

theorem only_diagonals (n : ℕ) {a b : ℝ} (h : Cuts n (.slant a b)) :
    (a=0 ∧ b=1) ∨ (a=1 ∧ b= -1) := by
  obtain ⟨⟨u,v,w,hu,hv,hw,hn⟩,⟨p,hp⟩,⟨q,hq⟩⟩:=h
  have eu : cy u.2=a+b*cz u.2 := sub_eq_zero.mp hu
  have ev : cy v.2=a+b*cz v.2 := sub_eq_zero.mp hv
  have ew : cy w.2=a+b*cz w.2 := sub_eq_zero.mp hw
  have types : (a=0 ∧ b=0) ∨ (a=1 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b= -1) := by
    by_cases uv : u.2=v.2
    · by_cases uw : u.2=w.2
      · simp [noncollinear,point,← uv,← uw] at hn
      · exact slant_types _ _ uw a b eu ew
    · exact slant_types _ _ uv a b eu ev
  change cy p.2-(a+b*cz p.2)<0 at hp
  change 0<cy q.2-(a+b*cz q.2) at hq
  rcases types with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|rest
  · have := (cy_bounds p.2).1; linarith
  · have := (cy_bounds q.2).2; linarith
  · exact rest

theorem rising_cut (n : ℕ) (hn : 0<n) : Cuts n (.slant 0 1) := by
  let u : Vertex n := (0,0)
  let v : Vertex n := (Fin.last n,0)
  let w : Vertex n := (0,3)
  refine ⟨⟨u,v,w,?_,?_,?_,?_⟩,⟨(0,2),?_⟩,⟨(0,1),?_⟩⟩ <;>
    norm_num [u,v,w,point,eval,cy,cz,noncollinear,hn.ne']

theorem falling_cut (n : ℕ) (hn : 0<n) : Cuts n (.slant 1 (-1)) := by
  let u : Vertex n := (0,1)
  let v : Vertex n := (Fin.last n,1)
  let w : Vertex n := (0,2)
  refine ⟨⟨u,v,w,?_,?_,?_,?_⟩,⟨(0,0),?_⟩,⟨(0,3),?_⟩⟩ <;>
    norm_num [u,v,w,point,eval,cy,cz,noncollinear,hn.ne']

end Conjectures.CubePlanes

/-! # Scott Shannon’s internal planes through the vertices of a row of cubes

Two boundary graphs do not cut the row. Replacing them by the two
diagonal planes parallel to the row gives a bijection between the
integer graph charts and the actual internal cutting planes.
-/

namespace Conjectures.CubePlanes
open scoped Classical
noncomputable section

def lowEnd (n : ℕ) : Graphs n := ⟨liftTriple (0,0,0),lift_enough _⟩
def highEnd (n : ℕ) : Graphs n :=
  ⟨liftTriple (Fin.last n,Fin.last n,Fin.last n),lift_enough _⟩

theorem end_ne (n : ℕ) (hn : 0<n) : lowEnd n≠highEnd n := by
  intro h
  have eq:=congrArg (fun t : Graphs n => t.val.1) h
  change (0:ℤ)=(n:ℤ) at eq
  omega

theorem low_graph (n : ℕ) : graphPlane (lowEnd n).val=.graph 0 0 0 := by simp [lowEnd,liftTriple,graphPlane]
theorem high_graph (n : ℕ) : graphPlane (highEnd n).val=.graph n n n := by simp [highEnd,liftTriple,graphPlane]

def cutPlane (n : ℕ) (g : Graphs n) : Plane :=
  if g=lowEnd n then .slant 0 1 else if g=highEnd n then .slant 1 (-1) else graphPlane g.val

theorem cutPlane_valid (n : ℕ) (hn : 0<n) (g : Graphs n) : Cuts n (cutPlane n g) := by
  classical
  unfold cutPlane
  split_ifs with lo hi
  · exact rising_cut n hn
  · exact falling_cut n hn
  · have h:=integral_through n g
    refine ⟨h,(graph_splits h).mpr ⟨?_,?_⟩⟩
    · intro eq
      exact lo (Subtype.ext (graphPlane_inj (eq.trans (low_graph n).symm)))
    · intro eq
      exact hi (Subtype.ext (graphPlane_inj (eq.trans (high_graph n).symm)))

theorem cutPlane_inj (n : ℕ) : Function.Injective (cutPlane n) := by
  classical
  intro u v h
  unfold cutPlane at h
  split_ifs at h with a b c d e f
  all_goals first
    | solve_by_elim [Eq.symm,Eq.trans]
    | exact Subtype.ext (graphPlane_inj h)
    | simp [graphPlane] at h

def realized (n : ℕ) (hn : 0<n) (g : Graphs n) : {p : Plane // Cuts n p} :=
  ⟨cutPlane n g,cutPlane_valid n hn g⟩

theorem realized_surj (n : ℕ) (hn : 0<n) : Function.Surjective (realized n hn) := by
  classical
  rintro ⟨p,h⟩
  cases p with
  | graph a b c =>
    obtain ⟨g,eq⟩:=through_integral n a b c h.1
    obtain ⟨lo,hi⟩:=(graph_splits h.1).mp h.2
    have l : g≠lowEnd n := by rintro rfl; exact lo (eq.symm.trans (low_graph n))
    have r : g≠highEnd n := by rintro rfl; exact hi (eq.symm.trans (high_graph n))
    exact ⟨g,Subtype.ext (by simpa [realized,cutPlane,l,r] using eq)⟩
  | slant a b =>
    rcases only_diagonals n h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨lowEnd n,Subtype.ext (by simp [realized,cutPlane])⟩
    · exact ⟨highEnd n,Subtype.ext (by simp [realized,cutPlane,(end_ne n hn).symm])⟩
  | level a => exact False.elim (level_impossible n a h)

theorem shannon (n : ℕ) (hn : 0<n) :
    Nat.card (RealCuts n)=(n+1)*(2*(n+1)^2-1) := by
  rw [real_count,← Nat.card_congr (Equiv.ofBijective (realized n hn)
    ⟨fun _ _ h => cutPlane_inj n (congrArg Subtype.val h),realized_surj n hn⟩)]
  exact graph_count n

def linearValue (a b c : ℝ) (q : Point) := a*q.1+b*q.2.1+c*q.2.2

def Cutting (n : ℕ) (P : Set Point) : Prop := ∃ a b c d : ℝ,
  (a≠0 ∨ b≠0 ∨ c≠0) ∧ P={q | linearValue a b c q=d} ∧
  (∃ u v w : Vertex n,point u∈P ∧ point v∈P ∧ point w∈P ∧
    noncollinear (point u) (point v) (point w)) ∧
  (∃ u v : Vertex n,linearValue a b c (point u)<d ∧ d<linearValue a b c (point v))

theorem scaled_normal (a b c d : ℝ) (hn : a≠0 ∨ b≠0 ∨ c≠0) :
    ∃ (p : Plane) (k : ℝ), k≠0 ∧ ∀ q : Point,
      k*eval p q=linearValue a b c q-d := by
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b
      have hc : c≠0 := by simpa using hn
      refine ⟨.level (d/c),c,hc,?_⟩
      rintro ⟨x,y,z⟩; simp only [eval,linearValue]; field_simp; ring
    · refine ⟨.slant (d/b) (-c/b),b,hb,?_⟩
      rintro ⟨x,y,z⟩; simp only [eval,linearValue]; field_simp; ring
  · refine ⟨.graph (d/a) ((d-b)/a) ((d-c)/a),a,ha,?_⟩
    rintro ⟨x,y,z⟩; simp only [eval,linearValue,affine]; field_simp; ring

theorem linear_rep (p : Plane) : ∃ a b c d : ℝ, (a≠0 ∨ b≠0 ∨ c≠0) ∧
    ∀ q : Point,eval p q=linearValue a b c q-d := by
  cases p with
  | graph A B C =>
    refine ⟨1,A-B,A-C,A,by norm_num,?_⟩
    rintro ⟨x,y,z⟩; simp only [eval,linearValue,affine]; ring
  | slant A B =>
    refine ⟨0,1,-B,A,by norm_num,?_⟩
    rintro ⟨x,y,z⟩; simp only [eval,linearValue]; ring
  | level A =>
    refine ⟨0,0,1,A,by norm_num,?_⟩
    rintro ⟨x,y,z⟩; simp only [eval,linearValue]; ring

theorem cutting_iff (n : ℕ) (P : Set Point) :
    Cutting n P ↔ ∃ p,Cuts n p ∧ P=carrier p := by
  constructor
  · rintro ⟨a,b,c,d,hn,hP,⟨u,v,w,hu,hv,hw,nc⟩,⟨l,r,hl,hr⟩⟩
    obtain ⟨p,k,hk,eq⟩:=scaled_normal a b c d hn
    have ex : P=carrier p := by
      ext q; rw [hP]
      change linearValue a b c q=d ↔ eval p q=0
      rw [← sub_eq_zero,← eq,mul_eq_zero]
      simp [hk]
    rw [ex] at hu hv hw
    refine ⟨p,⟨⟨u,v,w,hu,hv,hw,nc⟩,?_⟩,ex⟩
    have lh : k*eval p (point l)<0 := by rw [eq]; linarith
    have rh : 0<k*eval p (point r) := by rw [eq]; linarith
    rcases lt_or_gt_of_ne hk with neg|pos
    · exact ⟨⟨r,neg_of_mul_pos_right rh neg.le⟩,⟨l,pos_of_mul_neg_right lh neg.le⟩⟩
    · exact ⟨⟨l,neg_of_mul_neg_right lh pos.le⟩,⟨r,pos_of_mul_pos_right rh pos.le⟩⟩
  · rintro ⟨p,⟨⟨u,v,w,hu,hv,hw,nc⟩,⟨l,hl⟩,⟨r,hr⟩⟩,rfl⟩
    obtain ⟨a,b,c,d,hn,eq⟩:=linear_rep p
    refine ⟨a,b,c,d,hn,?_,⟨u,v,w,hu,hv,hw,nc⟩,l,r,?_,?_⟩
    · ext q; change eval p q=0 ↔ _; rw [eq,sub_eq_zero]; rfl
    · rw [eq] at hl; linarith
    · rw [eq] at hr; linarith

theorem shannon_planes (n : ℕ) (hn : 0<n) :
    Nat.card {P : Set Point // Cutting n P}=(n+1)*(2*(n+1)^2-1) := by
  have e : {P : Set Point // Cutting n P} ≃ RealCuts n :=
    Equiv.subtypeEquivProp (funext fun P => propext (cutting_iff n P))
  exact (Nat.card_congr e).trans (shannon n hn)

end
end Conjectures.CubePlanes

theorem OMA.solution : type_of% @OMA.S_oeis_a347753.main :=
  Conjectures.CubePlanes.shannon_planes
