import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Hull certificates and point deletions in maximum counterexamples

At the 33-point threshold two configurations may be needed. One carries the
six angular hexagons at three consecutive hull vertices. The other carries
hexagons that survive the specified deletions. Both lie in the same maximum
configuration, so a heptagon in their union suffices.

For the octagon case one configuration retains five certified actual hull
vertices whenever it has five, including a consecutive triple. From nine
onward it retains certificates at every hull vertex, together with single-deletion
repairs at as many hull edges as the remaining capacity permits. Strong induction supplies
each earlier sharp threshold from seven onward on every selected subset.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3
open Finset
open scoped Classical

/-- The triangular heptagon case, with hexagons surviving two noncorner deletions. -/
def H1 : Prop :=
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let OrderedPair (r:Point) (U V:Finset Point) : Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → 0≤ det r x y
  let Triangle (M:Finset Point) (p q r:Point):Prop := Edge M p q ∧ Edge M q r ∧ Edge M r p
  let ProperCorners (A U:Finset Point):Prop:=(U∩A).Nonempty ∧ ¬A⊆U
  let TwoRepairs (T:Finset Point) (p q r:Point):Prop :=
    ∀Z⊆T,Z.card=2 → p∉Z → q∉Z → r∉Z →
      ∃U⊆T\Z,U.card=6 ∧ Poly U ∧ ProperCorners ({p,q,r}:Finset Point) U
  let Radial (k:Nat) (T:Finset Point) (a:Point):Prop :=
    ∃U V:Finset Point,Rooted k T a U ∧ Rooted k T a V ∧ OrderedPair a U V
  ∀T U:Finset Point,∀a b c:Point,GP (T∪U) → T.card=33 → U.card=33 →
  Triangle (T∪U) a b c → a∈U → b∈U → c∈U → Radial 7 T a → Radial 7 T b → Radial 7 T c → TwoRepairs U a b c →
  ∃V⊆T∪U,V.card=7 ∧ Poly V

/-- The remaining heptagon case, with single-deletion hexagons at two adjacent edges. -/
def H2 : Prop :=
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let OrderedPair (r:Point) (U V:Finset Point) : Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → 0≤ det r x y
  let Exclusive (k:Nat) (p q:Point) (U:Finset Point):Prop :=
    U.card+1=k ∧ Poly U ∧ ((p∈U ∧ q∉U) ∨ (q∈U ∧ p∉U))
  let Repairs (k:Nat) (T:Finset Point) (p q:Point):Prop :=
    ∀z∈T,z≠p → z≠q → ∃U⊆T.erase z,Exclusive k p q U
  let Radial (k:Nat) (T:Finset Point) (a:Point):Prop :=
    ∃U V:Finset Point,Rooted k T a U ∧ Rooted k T a V ∧ OrderedPair a U V
  ∀T U:Finset Point,∀a b c:Point,GP (T∪U) → T.card=33 → U.card=33 →
  8≤(T∩U).card → Ears (T∪U) a b c → a∈U → b∈U → c∈U → (∃z∈U,det c a z< 0) →
  Radial 7 T a → Radial 7 T b → Radial 7 T c → Repairs 7 U a b → Repairs 7 U b c →
  ∃V⊆T∪U,V.card=7 ∧ Poly V

/-- The octagon case with five certified true hull vertices whenever five are present. -/
def H3 : Prop :=
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  let OrderedPair (r:Point) (U V:Finset Point) : Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → 0≤ det r x y
  let Radial (k:Nat) (T:Finset Point) (a:Point):Prop :=
    ∃U V:Finset Point,Rooted k T a U ∧ Rooted k T a V ∧ OrderedPair a U V
  let Earlier (k:Nat) (T:Finset Point):Prop :=
    ∀ j:Nat,7≤ j → j< k → ∀ W⊆T,W.card=2^(j-2)+1 → ∃ V⊆W,V.card=j ∧ Poly V
  ∀T:Finset Point,GP T → T.card=65 → Earlier 8 T →
  (∃A⊆vertices T,A.card=min 5 (vertices T).card ∧ (∀r∈A,Radial 8 T r) ∧ ∃a∈A,∃b∈A,∃c∈A,Ears T a b c) →
  ∃V⊆T,V.card=8 ∧ Poly V

/-- Higher thresholds with angular certificates and deletion repairs on the actual hull. -/
def H4 : Prop :=
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  let OrderedPair (r:Point) (U V:Finset Point) : Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → 0≤ det r x y
  let Exclusive (k:Nat) (p q:Point) (U:Finset Point):Prop :=
    U.card+1=k ∧ Poly U ∧ ((p∈U ∧ q∉U) ∨ (q∈U ∧ p∉U))
  let Repairs (k:Nat) (T:Finset Point) (p q:Point):Prop :=
    ∀z∈T,z≠p → z≠q → ∃U⊆T.erase z,Exclusive k p q U
  let EdgeQuota (k:Nat) (T:Finset Point):Prop :=
    ∃A⊆vertices T,A.card=min (vertices T).card
      ((2^(k-2)+1-(vertices T).card*(2*k-3))/(k^2/4)) ∧ ∀p∈A,∀q:Point,Edge T p q → Repairs k T p q
  let Radial (k:Nat) (T:Finset Point) (a:Point):Prop :=
    ∃U V:Finset Point,Rooted k T a U ∧ Rooted k T a V ∧ OrderedPair a U V
  let Earlier (k:Nat) (T:Finset Point):Prop :=
    ∀ j:Nat,7≤ j → j< k → ∀ W⊆T,W.card=2^(j-2)+1 → ∃ V⊆W,V.card=j ∧ Poly V
  ∀k:Nat,9≤ k → ∀T:Finset Point,GP T → T.card=2^(k-2)+1 → Earlier k T →
  (∀r∈vertices T,Radial k T r) → EdgeQuota k T → ∃V⊆T,V.card=k ∧ Poly V

section

private theorem cycle_single {α:Type} {p q r a b:α} {B U:Finset α}
    (P:p∈B → q∉U) (Q:q∈B → r∉U) (R:r∈B → p∉U) (sub:B⊆U)
    (am:a∈B) (bm:b∈B) (a3:a=p ∨ a=q ∨ a=r) (b3:b=p ∨ b=q ∨ b=r) : a=b := by
  rcases a3 with rfl|rfl|rfl <;> rcases b3 with rfl|rfl|rfl <;>
    first | rfl | exact False.elim (P am (sub bm)) | exact False.elim (P bm (sub am)) |
      exact False.elim (Q am (sub bm)) | exact False.elim (Q bm (sub am)) |
      exact False.elim (R am (sub bm)) | exact False.elim (R bm (sub am))

private theorem cross_path_continuous (a r z v:ℚ×ℚ) :
    Continuous (fun t:ℚ=>(a.1*(z.2-r.2)-a.2*(z.1-r.1))*
      (a.1*((z.2+t*v.2)-r.2)-a.2*((z.1+t*v.1)-r.1))) := by fun_prop

private theorem transfer_four {a b c d x y z w:ℚ} (ax:0< a*x) (by_:0< b*y) (cz:0< c*z) (dw:0< d*w)
    (old:0≤ x*y*z*w) : 0≤ a*b*c*d := by
  by_contra! bad
  have falseSign:=mul_nonpos_of_nonpos_of_nonneg bad.le old
  have opposite:=mul_pos (mul_pos (mul_pos ax by_) cz) dw
  rw [show (a*x)*(b*y)*(c*z)*(d*w)=(a*b*c*d)*(x*y*z*w) by ring] at opposite
  exact opposite.not_ge falseSign

private theorem paired_products (a b c u v w d : ℚ) :
    (a*u)*(b*v)*(c*w)*d^2=(a*b*c*d)*(u*v*w*d) := by ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3200 in
private theorem thirty {α:Type} [Fintype α] [DecidableEq α] {X:Finset α} {F:Finset (Finset α)}
    (subsets:∀U∈F,U⊆X) (rank:∀U∈F,U.card≤ 5) (none:∀Z⊆X,Z.card≤ 2 → ∃U∈F,Disjoint U Z) :
    ∃G⊆F,(∀Z⊆X,Z.card≤ 2 → ∃U∈G,Disjoint U Z) ∧ (G.biUnion id).card≤ 30 := by
  classical
  let Rank:=α ≃ Fin (Fintype.card α)

  let partition {B P:Finset α} (sub:B⊆P):
      α ≃ (↥B ⊕ (↥(P\B) ⊕ ↥(univ\P))):= {
    toFun x:=if a:x∈B then .inl ⟨x,a⟩ else if b:x∈P then .inr (.inl ⟨x,mem_sdiff.mpr ⟨b,a⟩⟩)
      else .inr (.inr ⟨x,mem_sdiff.mpr ⟨mem_univ _,b⟩⟩)
    invFun := fun v=>match v with
      | .inl x=>x.val | .inr (.inl x)=>x.val | .inr (.inr x)=>x.val
    left_inv x:=by
      by_cases bx:x∈B
      · simp [bx]
      by_cases px:x∈P <;> simp [bx,px]
    right_inv v:=by
      rcases v with ⟨x,a⟩|(⟨x,b⟩|⟨x,c⟩)
      · simp [a]
      · simp [(mem_sdiff.mp b).1,(mem_sdiff.mp b).2]
      · have px: x∉P:=(mem_sdiff.mp c).2
        have bx:x∉B:=fun h=>px (sub h)
        simp [px,bx]
  }

  have perm_between {B J P:Finset α} (b:B⊆P) (j:J⊆P) (same:B.card=J.card) :
      ∃σ:Equiv.Perm α,(∀x∈J,σ x∈B) ∧ ∀x∈P\J,σ x∈P\B := by
    let a:↥J≃↥B:=equivOfCardEq same.symm
    let c:↥(P\J)≃↥(P\B):=equivOfCardEq (by rw [card_sdiff_of_subset j,card_sdiff_of_subset b,same])
    let middle:=Equiv.sumCongr a (Equiv.sumCongr c (Equiv.refl (↥(univ\P))))
    let σ:Equiv.Perm α:=(partition j).trans (middle.trans (partition b).symm)
    refine ⟨σ,?_,?_⟩
    · intro x hx
      simp [σ,partition,middle,hx]
    · intro x hx
      have px:=(mem_sdiff.mp hx).1
      have jx:=(mem_sdiff.mp hx).2
      simp [σ,partition,middle,px,jx]

  let First (P B:Finset α) (π:Rank):Prop:=∀x∈B,∀y∈P\B,π x<π y

  let event (P B:Finset α):Finset (Rank):=by
    classical
    exact univ.filter (First P B)

  have in_event {P B:Finset α}{π:Rank}:π∈event P B ↔ First P B π := by
    classical
    simp [event]

  have unique_pair {P B J:Finset α} (b:B⊆P) (j:J⊆P) (ct:B.card=J.card)
      {π:Rank} (left:First P B π) (right:First P J π) : B=J := by
    by_contra ne
    obtain ⟨x,xb,xj⟩:=not_subset.mp (show ¬B⊆J from fun h=>ne (eq_of_subset_of_card_le h ct.ge))
    obtain ⟨y,yj,yb⟩:=not_subset.mp (show ¬J⊆B from fun h=>ne (eq_of_subset_of_card_le h ct.le).symm)
    exact (left x xb y (mem_sdiff.mpr ⟨j yj,yb⟩)).asymm (right y yj x (mem_sdiff.mpr ⟨b xb,xj⟩))

  have pair_exists (P:Finset α) (n:2≤ P.card) (π:Rank) :
      ∃B∈P.powersetCard 2,First P B π := by
    classical
    obtain ⟨a,am,first⟩:=P.exists_min_image π (card_pos.mp (by omega))
    have more: (P.erase a).Nonempty:=by apply card_pos.mp;rw [card_erase_of_mem am];omega
    obtain ⟨b,bm,second⟩:=(P.erase a).exists_min_image π more
    have ba:=(mem_erase.mp bm).1
    have bp:=(mem_erase.mp bm).2
    refine ⟨{a,b},mem_powersetCard.mpr ⟨insert_subset am (singleton_subset_iff.mpr bp),card_pair ba.symm⟩,?_⟩
    intro x hx y hy
    obtain ⟨yp,yn⟩:=mem_sdiff.mp hy
    have ya:y≠a:=fun e=>yn (e ▸ mem_insert_self ..)
    have yb:y≠b:=fun e=>yn (e ▸ mem_insert_of_mem (mem_singleton_self _))
    rcases mem_insert.mp hx with rfl|x1
    · exact lt_of_le_of_ne (first y yp) (π.injective.ne ya.symm)
    · rw [mem_singleton.mp x1]
      exact lt_of_le_of_ne (second y (mem_erase.mpr ⟨ya,yp⟩)) (π.injective.ne yb.symm)

  have event_le {P B J:Finset α} (bp:B⊆P)(jp:J⊆P)(card:B.card=J.card) :
      (event P B).card≤(event P J).card := by
    classical
    obtain ⟨σ,mb,mc⟩:=perm_between bp jp card
    let f:=fun π:Rank=>σ.trans π
    have inj:Function.Injective f:=by
      intro l r e
      apply Equiv.ext
      intro x
      have eq:=Equiv.congr_fun e (σ.symm x)
      simpa [f] using eq
    have sub:(event P B).image f⊆event P J:=by
      rintro _ m
      obtain ⟨π,pm,rfl⟩:=mem_image.mp m
      exact in_event.mpr (fun x xj y yc=>(in_event.mp pm) _ (mb x xj) _ (mc y yc))
    exact (card_image_of_injective _ inj).symm.le.trans (card_le_card sub)

  have count_event {P B:Finset α} (inP:B⊆P) (two:B.card=2) :
      (event P B).card*P.card.choose 2=Fintype.card (Rank) := by
    classical
    let F:=P.powersetCard 2
    have n:2≤ P.card:=two ▸ card_le_card inP
    have dis:(F:Set (Finset α)).PairwiseDisjoint (event P):=by
      intro E e F' f ne
      apply disjoint_left.mpr
      intro π l r
      exact ne (unique_pair (mem_powersetCard.mp e).1 (mem_powersetCard.mp f).1
        ((mem_powersetCard.mp e).2.trans (mem_powersetCard.mp f).2.symm) (in_event.mp l) (in_event.mp r))
    have union:F.biUnion (event P)=univ:=by
      apply eq_univ_of_forall
      intro π
      obtain ⟨J,jm,ok⟩:=pair_exists P n π
      exact mem_biUnion.mpr ⟨J,jm,in_event.mpr ok⟩
    have size (E:Finset α) (em:E∈F):(event P E).card=(event P B).card:=by
      have sub:=(mem_powersetCard.mp em).1
      have ct:=(mem_powersetCard.mp em).2.trans two.symm
      exact le_antisymm (event_le sub inP ct) (event_le inP sub ct.symm)
    have count:=card_biUnion dis
    rw [union,card_univ,sum_congr rfl size,sum_const,nsmul_eq_mul] at count
    rw [show F.card=P.card.choose 2 from card_powersetCard ..] at count
    rw [Nat.mul_comm]
    exact_mod_cast count.symm

  let Crossed (E:Finset (Finset α)) (C:Finset α→ Finset α) : Prop :=
    (∀e∈E,e.card=2) ∧ (∀e∈E,Disjoint e (C e)) ∧ ∀e∈E,∀f∈E,e≠f → ∃x∈f,x∈C e

  let ub (d:Nat):Nat:=(range (d+1)).sup (fun c=>(d+1-c)*(c+2).choose 2)

  let opportunities (e:Finset α) (C:Finset α→ Finset α) :Finset (Rank):=event (e∪C e) e

  let miss_order (E:Finset (Finset α)) (C:Finset α→ Finset α):Prop:=
    ∃π:Rank,∀e∈E,π∉opportunities e C

  have rank_pos:0< Fintype.card (Rank):=
    Fintype.card_pos_iff.mpr ⟨Fintype.equivFin α⟩

  have disjoint_events {E:Finset (Finset α)} {C} (h:Crossed E C) :
      (E:Set (Finset α)).PairwiseDisjoint (fun e=>opportunities e C):=by
    intro e em f fm ne
    apply disjoint_left.mpr
    intro π pe pf
    obtain ⟨x,xf,xc⟩:=h.2.2 e em f fm ne
    obtain ⟨y,ye,yc⟩:=h.2.2 f fm e em ne.symm
    have nx:x∉e:=fun m=>(disjoint_left.mp (h.2.1 e em)) m xc
    have ny:y∉f:=fun m=>(disjoint_left.mp (h.2.1 f fm)) m yc
    exact ((in_event.mp pe) y ye x (mem_sdiff.mpr ⟨mem_union_right _ xc,nx⟩)).asymm
      ((in_event.mp pf) x xf y (mem_sdiff.mpr ⟨mem_union_right _ yc,ny⟩))

  have per_event {E:Finset (Finset α)} {C} {d:Nat} (h:Crossed E C) (bound:∀e∈E,(C e).card≤ d)
      {e:Finset α} (em:e∈E) : (d+1-(C e).card)*Fintype.card (Rank)≤ ub d*(opportunities e C).card := by
    have count:=count_event (P:=e∪C e) (B:=e) subset_union_left (h.1 e em)
    rw [card_union_of_disjoint (h.2.1 e em),h.1 e em,Nat.add_comm 2] at count
    have le:(d+1-(C e).card)*((C e).card+2).choose 2≤ ub d:=Finset.le_sup (f:=fun c=>(d+1-c)*(c+2).choose 2)
      (mem_range.mpr (Nat.lt_succ_of_le (bound e em)))
    rw [←count]
    simpa only [opportunities,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_right (event (e∪C e) e).card le

  have packing {E:Finset (Finset α)} {C} {d:Nat} (h:Crossed E C) (bound:∀e∈E,(C e).card≤ d) :
      (∑e∈E,(d+1-(C e).card))≤ ub d ∧ (miss_order E C → (∑e∈E,(d+1-(C e).card))< ub d) := by
    classical
    let G:=E.biUnion (fun e=>opportunities e C)
    have total: (∑e∈E,(d+1-(C e).card))*Fintype.card (Rank)≤ ub d*G.card:=by
      rw [sum_mul,show G.card=∑e∈E,(opportunities e C).card from card_biUnion (disjoint_events h),mul_sum]
      exact sum_le_sum (fun _ em=>per_event h bound em)
    have cap:G.card≤ Fintype.card (Rank):=card_le_univ _
    have pos:=rank_pos
    constructor
    · exact Nat.le_of_mul_le_mul_right (total.trans (Nat.mul_le_mul_left _ cap)) pos
    · rintro ⟨π,missing⟩
      have nx:π∉G:=by rintro m;obtain ⟨e,em,ins⟩:=mem_biUnion.mp m;exact missing e em ins
      have strict:G.card< Fintype.card (Rank):=by
        rw [←card_univ]
        apply card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun eq=>nx (eq ▸ mem_univ _)⟩
      have lower:(d+1-0)*(0+2).choose 2≤ ub d:=Finset.le_sup (f:=fun c=>(d+1-c)*(c+2).choose 2)
        (mem_range.mpr (Nat.zero_lt_succ d))
      have up:0< ub d:=by simpa using Nat.lt_of_lt_of_le (show 0<(d+1-0)*(0+2).choose 2 by simp) lower
      have below:=total.trans_lt (Nat.mul_lt_mul_of_pos_left strict up)
      exact (Nat.mul_lt_mul_right pos).mp below

  have ordered_rank (f:α→ Nat) (inject:Function.Injective f) :
      ∃π:Rank,∀x y,π x<π y ↔ f x< f y := by
    let S:=univ.image f
    have card:S.card=Fintype.card α:=by simp only [S,card_image_of_injective _ inject,card_univ]
    let b:α≃↥S:=Equiv.ofBijective (fun x=>⟨f x,mem_image_of_mem _ (mem_univ _)⟩) ⟨by
      intro i j eq
      exact inject (congrArg Subtype.val eq),by
      rintro ⟨z,zm⟩
      obtain ⟨i,_,rfl⟩:=mem_image.mp zm
      exact ⟨i,rfl⟩⟩
    let a:=S.orderIsoOfFin card
    refine ⟨b.trans a.symm.toEquiv,?_⟩
    intro x y
    exact a.symm.lt_iff_lt

  have pair_choices {x y z:α} {f:Finset α} (n:f.card=2) (sf:f⊆{x,y,z}) :
      f={x,y} ∨ f={x,z} ∨ f={y,z} := by
    obtain ⟨a,b,ab,rfl⟩:=card_eq_two.mp n
    have aa:=sf (mem_insert_self ..)
    have bb:=sf (mem_insert_of_mem (mem_singleton_self _))
    simp only [mem_insert,mem_singleton] at aa bb
    rcases aa with rfl|rfl|rfl <;> rcases bb with eq|eq|eq <;> subst_vars <;> simp_all [pair_comm]

  have missed_by_path {E:Finset (Finset α)} {C} (h:Crossed E C) {x y z:α}
      (xy:x≠y) (xz:x≠z) (yz:y≠z) (first:({x,y}:Finset α)∈E) (second:({y,z}:Finset α)∈E)
      (gap:({x,z}:Finset α)∉E) : miss_order E C := by
    classical
    let v:=fun a:α=>if a=x then 0 else if a=z then 1 else if a=y then 2 else 3+(Fintype.equivFin α a).val
    have inj:Function.Injective v:=by
      intro a b eq
      dsimp [v] at eq
      split_ifs at eq <;> first | grind | (apply (Fintype.equivFin α).injective;apply Fin.ext;omega)
    obtain ⟨π,ord⟩:=ordered_rank v inj
    have vx:v x=0:=by simp [v]
    have vz:v z=1:=by simp [v,xz.symm]
    have vy:v y=2:=by simp [v,xy.symm,yz]
    have edges:({x,y}:Finset α)≠{y,z}:=by
      intro eq
      have bad:x∈({y,z}:Finset α):=eq ▸ mem_insert_self ..
      simp [xy,xz] at bad
    refine ⟨π,?_⟩
    intro e em event_
    have before {a b:α} (am:a∈e) (bc:b∈C e):v a< v b:=(ord a b).mp ((in_event.mp event_) a am b
      (mem_sdiff.mpr ⟨mem_union_right _ bc,fun bm=>(disjoint_left.mp (h.2.1 e em)) bm bc⟩))
    by_cases eq:e={x,y}
    · subst e
      obtain ⟨a,m,inside⟩:=h.2.2 _ first _ second edges
      rcases mem_insert.mp m with rfl|aZ
      · exact (disjoint_left.mp (h.2.1 _ first)) (mem_insert_of_mem (mem_singleton_self _)) inside
      · rw [mem_singleton.mp aZ] at inside
        have wrong:=before (mem_insert_of_mem (mem_singleton_self _)) inside
        omega
    by_cases eq':e={y,z}
    · subst e
      obtain ⟨a,m,inside⟩:=h.2.2 _ second _ first edges.symm
      rcases mem_insert.mp m with rfl|aY
      · have wrong:=before (mem_insert_self ..) inside
        omega
      · rw [mem_singleton.mp aY] at inside
        exact (disjoint_left.mp (h.2.1 _ second)) (mem_insert_self ..) inside
    have outside:¬e⊆({x,y,z}:Finset α):=by
      intro incl
      rcases pair_choices (h.1 e em) incl with q|q|q
      · exact eq q
      · exact gap (q ▸ em)
      · exact eq' q
    obtain ⟨u,ue,out⟩:=not_subset.mp outside
    have vlarge:3≤ v u:=by
      have ux:u≠x:=fun eq=>out (eq ▸ mem_insert_self ..)
      have uy:u≠y:=fun eq=>out (eq ▸ mem_insert_of_mem (mem_insert_self ..))
      have uz:u≠z:=fun eq=>out (eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      simp [v,ux,uy,uz]
    obtain ⟨a,part,inside⟩:=h.2.2 e em _ first eq
    have wrong:=before ue inside
    rcases mem_insert.mp part with rfl|rest
    · omega
    · rw [mem_singleton.mp rest] at wrong
      omega

  let vertices (E:Finset (Finset α)):Finset α:=E.biUnion id

  let Split (E:Finset (Finset α)):Prop:=
    ∃H K:Finset (Finset α),H.Nonempty ∧ K.Nonempty ∧ H∪K=E ∧ Disjoint (vertices H) (vertices K)

  let Star (E:Finset (Finset α)):Prop:=∃v:α,∀e∈E,v∈e

  let score (E:Finset (Finset α)) (C:Finset α→ Finset α) (d:Nat):Nat:=
    (vertices E).card+∑e∈E,(d-(C e).card)

  have other {e:Finset α} (two:e.card=2) {x:α} (m:x∈e) : ∃y:α,x≠y ∧ e={x,y}:=by
    obtain ⟨a,b,ab,rfl⟩:=card_eq_two.mp two
    rcases mem_insert.mp m with rfl|xb
    · exact ⟨b,ab,rfl⟩
    · rw [mem_singleton.mp xb]
      exact ⟨a,ab.symm,pair_comm _ _⟩

  have vertex_mono {E F:Finset (Finset α)} (sub:E⊆F):vertices E⊆vertices F:=by
    intro x hx
    obtain ⟨e,em,xm⟩:=mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨e,sub em,xm⟩

  have cross_touch {E J:Finset (Finset α)} (connected:¬Split E) (je:J⊆E) (ne:J.Nonempty)
      (away:(E\J).Nonempty) : ∃f∈E\J,∃x∈f,x∈vertices J := by
    by_contra! none
    apply connected
    refine ⟨J,E\J,ne,away,?_,?_⟩
    · ext f
      simp only [mem_union,mem_sdiff]
      grind
    · apply disjoint_left.mpr
      intro x xj xr
      obtain ⟨f,fm,xf⟩:=mem_biUnion.mp xr
      exact none f fm x xf xj

  have connected_count {E:Finset (Finset α)} (non:E.Nonempty) (connected:¬Split E) (pairs:∀e∈E,e.card=2) :
      (vertices E).card≤ E.card+1 := by
    classical
    let F:=E.powerset.filter (fun J=>J.Nonempty ∧ (vertices J).card≤ J.card+1)
    have mem {J:Finset (Finset α)} : J∈F ↔ J⊆E ∧ J.Nonempty ∧ (vertices J).card≤ J.card+1:=by
      simp only [F,mem_filter,mem_powerset]
    obtain ⟨e,em⟩:=non
    have start:({e}:Finset (Finset α))∈F:=mem.mpr ⟨singleton_subset_iff.mpr em,singleton_nonempty _,by simp [vertices,pairs e em]⟩
    obtain ⟨J,jm,big⟩:=F.exists_max_image Finset.card ⟨_,start⟩
    obtain ⟨je,ne,size⟩:=mem.mp jm
    by_cases eq:J=E
    · exact eq ▸ size
    · obtain ⟨f,fe,fj⟩:=not_subset.mp (show ¬E⊆J from fun sub=>eq (Subset.antisymm je sub))
      obtain ⟨z,zm,x,xz,xj⟩:=cross_touch connected je ne (show (E\J).Nonempty from ⟨f,mem_sdiff.mpr ⟨fe,fj⟩⟩)
      obtain ⟨ze,nz⟩:=mem_sdiff.mp zm
      have overlap:=card_pos.mpr (show (z∩vertices J).Nonempty from ⟨x,mem_inter.mpr ⟨xz,xj⟩⟩)
      have cover:=card_union_add_card_inter z (vertices J)
      have extra:insert z J∈F:=by
        apply mem.mpr
        refine ⟨insert_subset ze je,insert_nonempty ..,?_⟩
        simp only [vertices,biUnion_insert,id_eq,card_insert_of_notMem nz]
        change (z∪vertices J).card≤_
        have :=pairs z ze
        omega
      have too:=big _ extra
      rw [card_insert_of_notMem nz] at too
      omega

  have neighborhood {E:Finset (Finset α)} {C:Finset α→ Finset α} (h:Crossed E C)
      (connected:¬Split E) (notStar:¬Star E) (all:¬miss_order E C) {x:α} (xm:x∈vertices E):
      2≤(E.filter (fun e=>x∈e)).card := by
    classical
    obtain ⟨e,em,xe⟩:=mem_biUnion.mp xm
    change x∈e at xe
    by_contra! tiny
    have uniq:=card_le_one.mp (show (E.filter (fun f=>x∈f)).card≤ 1 by omega)
    have eq {f:Finset α} (fm:f∈E) (xf:x∈f):f=e:=uniq _ (mem_filter.mpr ⟨fm,xf⟩) _ (mem_filter.mpr ⟨em,xe⟩)
    have away:(E\{e}).Nonempty:=by
      by_contra non
      apply notStar
      refine ⟨x,fun f fm=>?_⟩
      by_cases equal:f=e
      · exact equal ▸ xe
      · exact False.elim (non ⟨f,mem_sdiff.mpr ⟨fm,fun m=>equal (mem_singleton.mp m)⟩⟩)
    obtain ⟨f,fm,v,vf,ve⟩:=cross_touch connected (singleton_subset_iff.mpr em) (singleton_nonempty e) away
    have fe:=(mem_sdiff.mp fm).1
    have ne:f≠e:=fun z=>(mem_sdiff.mp fm).2 (mem_singleton.mpr z)
    have inside:v∈e:=by simpa [vertices] using ve
    obtain ⟨y,xy,es⟩:=other (h.1 e em) xe
    have vy:v=y:=by
      rw [es] at inside
      rcases mem_insert.mp inside with vx|hit
      · exact False.elim (ne (eq fe (vx ▸ vf)))
      · exact mem_singleton.mp hit
    obtain ⟨z,yz,fs⟩:=other (h.1 f fe) (show y∈f from vy ▸ vf)
    have xz:x≠z:=by
      intro same
      apply ne
      apply eq fe
      rw [fs,same]
      exact mem_insert_of_mem (mem_singleton_self _)
    have missing:({x,z}:Finset α)∉E:=by
      intro edge
      have equal:=eq edge (mem_insert_self ..)
      have memy:y∈({x,z}:Finset α):=equal ▸ (es ▸ mem_insert_of_mem (mem_singleton_self y))
      simp [xy.symm,yz] at memy
    exact all (missed_by_path h xy xz yz (es ▸ em) (fs ▸ fe) missing)

  have local_sum {E:Finset (Finset α)} {C:Finset α→ Finset α} {d:Nat} (cap:∀e∈E,(C e).card≤ d):
      (∑e∈E,(d+1-(C e).card))=E.card+∑e∈E,(d-(C e).card) := by
    calc
      _=∑e∈E,(1+(d-(C e).card)):=sum_congr rfl (fun e em=>by have :=cap e em;omega)
      _=_:=by simp [sum_add_distrib]

  have connected_bound {E:Finset (Finset α)} {C:Finset α→ Finset α} {d:Nat} (h:Crossed E C)
      (non:E.Nonempty) (connected:¬Split E) (notStar:¬Star E) (cap:∀e∈E,(C e).card≤ d) : score E C d≤ ub d:=by
    classical
    have sparse:=connected_count non connected h.1
    have weights:=packing h cap
    have total:=local_sum cap
    unfold score
    by_cases lost:miss_order E C
    · have strict:=weights.2 lost
      omega
    · have separate (e:Finset α) (em:e∈E) : (vertices E).bipartiteBelow (fun x:α=>fun f:Finset α=>x∈f) e=e := by
        ext x
        simp only [bipartiteBelow,mem_filter]
        exact ⟨And.right,fun m=>⟨mem_biUnion.mpr ⟨e,em,m⟩,m⟩⟩
      have hand:=Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x:α=>fun f:Finset α=>x∈f) (s:=vertices E) (t:=E)
      have low:∑x∈vertices E,2≤∑x∈vertices E,(E.bipartiteAbove (fun x:α=>fun f:Finset α=>x∈f) x).card:=
        sum_le_sum (fun x xm=>neighborhood h connected notStar lost xm)
      rw [sum_const,nsmul_eq_mul,hand,sum_congr rfl (fun e em=>congrArg Finset.card (separate e em)),
        sum_congr rfl h.1,sum_const,nsmul_eq_mul] at low
      have finiteCount:(vertices E).card*2≤ E.card*2:=by exact_mod_cast low
      omega

  have star_product (m s:Nat) : 4*(m*s)≤(m+s)^2:=by
    have val:(4:ℤ)*((m:ℤ)*(s:ℤ))≤((m:ℤ)+(s:ℤ))^2:=by nlinarith [sq_nonneg ((m:ℤ)-(s:ℤ))]
    exact_mod_cast val

  have star_bound {E:Finset (Finset α)} {C:Finset α→ Finset α} {d:Nat} (h:Crossed E C)
      (non:E.Nonempty) (star:Star E) (cap:∀e∈E,(C e).card≤ d) : score E C d≤ 1+(d+2)^2/4:=by
    classical
    obtain ⟨x,all⟩:=star
    let leaf:=fun e:↥E=>Classical.choose (other (h.1 e.val e.property) (all _ e.property))
    have form (e:↥E):x≠leaf e ∧ e.val={x,leaf e}:=Classical.choose_spec (other (h.1 e.val e.property) (all _ e.property))
    have inj:Function.Injective leaf:=by
      intro e f eq
      apply Subtype.ext
      rw [(form e).2,(form f).2,eq]
    let L:Finset α:=univ.image leaf
    have same:L.card=E.card:=by simp [L,card_image_of_injective _ inj]
    have covered:vertices E⊆insert x L:=by
      intro v m
      obtain ⟨e,em,vm⟩:=mem_biUnion.mp m
      change v∈e at vm
      have description:e={x,leaf ⟨e,em⟩}:=(form ⟨e,em⟩).2
      rw [description] at vm
      rcases mem_insert.mp vm with rfl|ve
      · exact mem_insert_self ..
      · exact mem_insert_of_mem (mem_image.mpr ⟨⟨e,em⟩,mem_univ _,(mem_singleton.mp ve).symm⟩)
    have total: (vertices E).card≤ E.card+1:=(card_le_card covered).trans ((card_insert_le x L).trans (by omega))
    have count (e:Finset α) (em:e∈E): E.card-1≤(C e).card:=by
      let k:↥E:=⟨e,em⟩
      have sub:L.erase (leaf k)⊆C e:=by
        intro v vm
        have gone:=mem_erase.mp vm
        obtain ⟨f,_,rfl⟩:=mem_image.mp gone.2
        have diff:e≠f.val:=fun equal=>gone.1 (congrArg leaf (Subtype.ext equal.symm))
        obtain ⟨a,on,hit⟩:=h.2.2 e em f.val f.property diff
        rw [(form f).2] at on
        rcases mem_insert.mp on with rfl|on
        · exact False.elim ((disjoint_left.mp (h.2.1 e em)) (all e em) hit)
        · exact (mem_singleton.mp on) ▸ hit
      have val:=card_le_card sub
      rwa [card_erase_of_mem (mem_image_of_mem leaf (mem_univ k)),same] at val
    obtain ⟨e,em⟩:=non
    have bound:=cap e em;have c:=count e em
    have positive:=card_pos.mpr (show E.Nonempty from ⟨e,em⟩)
    have sum: (∑e∈E,(d-(C e).card))≤ E.card*(d+1-E.card):=by
      have w: (∑e∈E,(d-(C e).card))≤∑_e∈E,(d+1-E.card):=sum_le_sum (fun i im=>by have :=count i im;omega)
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using w
    have sq:=star_product E.card (d+1-E.card+1)
    rw [show E.card+(d+1-E.card+1)=d+2 by omega,Nat.mul_add E.card _ 1,Nat.mul_one] at sq
    unfold score
    omega

  let need (K:Finset (Finset α)):Nat:=by
    classical
    exact if Star K then 1 else 2

  let localC (H:Finset (Finset α)) (C:Finset α→ Finset α) (e:Finset α):Finset α:=C e∩vertices H

  have restricted {E H:Finset (Finset α)} {C} (h:Crossed E C) (sub:H⊆E) :
      Crossed H (localC H C) := by
    refine ⟨fun e em=>h.1 e (sub em),fun e em=>(h.2.1 e (sub em)).mono_right inter_subset_left,?_⟩
    intro e em f fm ne
    obtain ⟨x,xf,xc⟩:=h.2.2 e (sub em) f (sub fm) ne
    exact ⟨x,xf,mem_inter.mpr ⟨xc,mem_biUnion.mpr ⟨f,fm,xf⟩⟩⟩

  have separate_edges {H K:Finset (Finset α)} (h:∀e∈H,e.card=2)
      (dis:Disjoint (vertices H) (vertices K)):Disjoint H K:=by
    apply disjoint_left.mpr
    intro e he ke
    obtain ⟨x,xm⟩:=card_pos.mp (show 0< e.card by rw [h e he];decide)
    exact disjoint_left.mp dis (mem_biUnion.mpr ⟨e,he,xm⟩) (mem_biUnion.mpr ⟨e,ke,xm⟩)

  have cost_touches {E K:Finset (Finset α)} {C} (h:Crossed E C) (sub:K⊆E)
      (non:K.Nonempty) {e:Finset α} (em:e∈E) (outside:e∉K) :
      need K≤(C e∩vertices K).card := by
    classical
    let cover:=C e∩vertices K
    change need K≤ cover.card
    have meets (f:Finset α) (fm:f∈K) : ∃x∈f,x∈cover:=by
      obtain ⟨x,xf,xc⟩:=h.2.2 e em f (sub fm) (fun eq=>outside (eq ▸ fm))
      exact ⟨x,xf,mem_inter.mpr ⟨xc,mem_biUnion.mpr ⟨f,fm,xf⟩⟩⟩
    obtain ⟨f,fm⟩:=non
    obtain ⟨v,_,inside⟩:=meets f fm
    have pos:=card_pos.mpr (show cover.Nonempty from ⟨v,inside⟩)
    by_cases star:Star K
    · simp only [need,if_pos star]
      omega
    · simp only [need,if_neg star]
      by_contra! small
      have unique:=card_le_one.mp (show cover.card≤ 1 from by omega)
      apply star
      refine ⟨v,?_⟩
      intro Y ym
      obtain ⟨y,ye,yc⟩:=meets Y ym
      exact unique _ yc _ inside ▸ ye

  have component_cost {E H K:Finset (Finset α)} {C} (h:Crossed E C) (hs:H⊆E) (ks:K⊆E)
      (kn:K.Nonempty) (dis:Disjoint (vertices H) (vertices K)) (e:Finset α) (em:e∈H) :
      (localC H C e).card+need K≤(C e).card := by
    have ed:=separate_edges (fun t tm=>h.1 t (hs tm)) dis
    have away:e∉K:=fun km=>disjoint_left.mp ed em km
    have req:=cost_touches h ks kn (hs em) away
    have dj:Disjoint (C e∩vertices H) (C e∩vertices K):=dis.mono inter_subset_right inter_subset_right
    have sub:(C e∩vertices H)∪(C e∩vertices K)⊆C e:=union_subset inter_subset_left inter_subset_left
    have cards:=card_le_card sub
    rw [card_union_of_disjoint dj] at cards
    change (C e∩vertices H).card+need K≤_
    omega

  let limit:Nat→ Nat:=fun
    | 0=>2 | 1=>4 | 2=>6 | 3=>12 | 4=>20 | 5=>30 | _=>0

  let price (star:Bool):Nat:=if star then 1 else 2

  let available (star:Bool)(d:Nat):Nat:=if star then 1+(d+2)^2/4 else limit d

  have table:∀d:Fin 6,ub d.val≤ limit d.val ∧ 1+(d.val+2)^2/4≤ limit d.val ∧
      ∀p q:Bool,price p≤ d.val → price q≤ d.val →
      available p (d.val-price q)+available q (d.val-price p)≤ limit d.val:=by decide +kernel

  have small_graph {d:Nat} (small:d≤ 5) {E:Finset (Finset α)} {C}
      (h:Crossed E C) (cap:∀e∈E,(C e).card≤ d) : score E C d≤ limit d := by
    classical
    induction d using Nat.strong_induction_on generalizing E C with
    | h d ih =>
      have tab:=table ⟨d,by omega⟩
      change ub d≤ limit d ∧ _ at tab
      rcases E.eq_empty_or_nonempty with rfl|non
      · simp [score,vertices]
      by_cases star:Star E
      · exact (star_bound h non star cap).trans tab.2.1
      by_cases cut:Split E
      · obtain ⟨H,K,hn,kn,cover,dis⟩:=cut
        have he:H⊆E:=cover ▸ subset_union_left
        have ke:K⊆E:=cover ▸ subset_union_right
        have ch:=component_cost h he ke kn dis
        have ck:=component_cost h ke he hn dis.symm
        have chb (u:Finset α)(um:u∈H):(localC H C u).card≤ d-need K:=by
          have :=ch u um;have :=cap u (he um);omega
        have ckb (u:Finset α)(um:u∈K):(localC K C u).card≤ d-need H:=by
          have :=ck u um;have :=cap u (ke um);omega
        have p:need H≤ d:=by obtain ⟨u,um⟩:=kn;have :=ck u um;have :=cap u (ke um);omega
        have q:need K≤ d:=by obtain ⟨u,um⟩:=hn;have :=ch u um;have :=cap u (he um);omega
        have pos (J:Finset (Finset α)):0< need J:=by unfold need;split <;> decide
        let PH:=decide (Star H);let PK:=decide (Star K)
        have hp:price PH=need H:=by by_cases hh:Star H <;> simp [price,PH,need,hh]
        have kp:price PK=need K:=by by_cases kk:Star K <;> simp [price,PK,need,kk]
        have first:score H (localC H C) (d-need K)≤ available PH (d-need K):=by
          by_cases hh:Star H
          · simp only [available,PH,decide_eq_true hh,if_true]
            exact star_bound (restricted h he) hn hh chb
          · simp only [available,PH,decide_eq_false hh,Bool.false_eq_true,if_false]
            apply ih (d-need K) (by have :=pos K;omega) (by omega) (restricted h he) chb
        have last:score K (localC K C) (d-need H)≤ available PK (d-need H):=by
          by_cases kk:Star K
          · simp only [available,PK,decide_eq_true kk,if_true]
            exact star_bound (restricted h ke) kn kk ckb
          · simp only [available,PK,decide_eq_false kk,Bool.false_eq_true,if_false]
            apply ih (d-need H) (by have :=pos H;omega) (by omega) (restricted h ke) ckb
        have sumH:(∑e∈H,(d-(C e).card))≤∑e∈H,(d-need K-(localC H C e).card):=
          sum_le_sum (fun e em=>by have :=ch e em;have :=cap e (he em);omega)
        have sumK:(∑e∈K,(d-(C e).card))≤∑e∈K,(d-need H-(localC K C e).card):=
          sum_le_sum (fun e em=>by have :=ck e em;have :=cap e (ke em);omega)
        have splitScore:score E C d≤ score H (localC H C) (d-need K)+score K (localC K C) (d-need H):=by
          have dj:=separate_edges (fun e em=>h.1 e (he em)) dis
          unfold score
          rw [←cover,sum_union dj,show vertices (H∪K)=vertices H∪vertices K by simp only [vertices,union_biUnion],
            card_union_of_disjoint dis]
          omega
        have num:=tab.2.2 PH PK (hp ▸ p) (kp ▸ q)
        rw [hp,kp] at num
        exact splitScore.trans ((Nat.add_le_add first last).trans num)
      · exact (connected_bound h non cut star cap).trans tab.1

  let NoTwo (X:Finset α) (F:Finset (Finset α)):Prop:=
    ∀Z⊆X,Z.card≤ 2 → ∃U∈F,Disjoint U Z

  have thirty {X:Finset α} {F:Finset (Finset α)} (subsets:∀U∈F,U⊆X) (rank:∀U∈F,U.card≤ 5)
      (none:NoTwo X F) : ∃G⊆F,NoTwo X G ∧ (G.biUnion id).card≤ 30 := by
    classical
    by_cases small:X.card≤ 30
    · refine ⟨F,Subset.rfl,none,(card_le_card ?_).trans small⟩
      rintro v vm
      obtain ⟨u,um,vu⟩:=mem_biUnion.mp vm
      exact subsets u um vu
    let choices:=F.powerset.filter (NoTwo X)
    have inC {G:Finset (Finset α)}:G∈choices ↔ G⊆F ∧ NoTwo X G:=by simp only [choices,mem_filter,mem_powerset]
    obtain ⟨G,gm,least⟩:=choices.exists_min_image Finset.card ⟨F,inC.mpr ⟨Subset.rfl,none⟩⟩
    obtain ⟨gf,held⟩:=inC.mp gm
    have property (e:↥G):∃P:Finset α,P.card=2 ∧ Disjoint e.val P ∧ ∀u∈G,u≠e.val → ∃x∈P,x∈u:=by
      have loses:¬NoTwo X (G.erase e.val):=by
        intro good
        have bad:=least _ (inC.mpr ⟨(erase_subset _ _).trans gf,good⟩)
        exact (card_erase_lt_of_mem e.property).not_ge bad
      unfold NoTwo at loses
      push Not at loses
      obtain ⟨Z,zs,cz,meets⟩:=loses
      obtain ⟨V,vm,sep⟩:=held Z zs cz
      have equal:V=e.val:=by
        by_contra ne
        exact meets V (mem_erase.mpr ⟨ne,vm⟩) sep
      have ed:Disjoint e.val Z:=equal ▸ sep
      have incl:Z⊆X\e.val:=fun x xm=>mem_sdiff.mpr ⟨zs xm,fun em=>disjoint_left.mp ed em xm⟩
      have enough:2≤(X\e.val).card:=by
        rw [card_sdiff_of_subset (subsets _ (gf e.property))]
        have :=rank _ (gf e.property)
        omega
      obtain ⟨P,zp,px,sz⟩:=exists_subsuperset_card_eq incl cz enough
      refine ⟨P,sz,disjoint_left.mpr (fun x em pm=>(mem_sdiff.mp (px pm)).2 em),?_⟩
      intro u ug ne
      by_contra! miss
      apply meets u (mem_erase.mpr ⟨ne,ug⟩)
      exact disjoint_left.mpr (fun x xm xz=>miss x (zp xz) xm)
    let priv:=fun e:↥G=>Classical.choose (property e)
    have ev (e:↥G) : (priv e).card=2 ∧ Disjoint e.val (priv e) ∧ ∀u∈G,u≠e.val → ∃x∈priv e,x∈u:=
      Classical.choose_spec (property e)
    have inject:Function.Injective priv:=by
      intro e f same
      by_contra ne
      obtain ⟨x,xp,xf⟩:=(ev e).2.2 f.val f.property (fun eq=>ne (Subtype.ext eq.symm))
      exact disjoint_left.mp (ev f).2.1 xf (same ▸ xp)
    let E:Finset (Finset α):=univ.image priv
    let pre (e:Finset α):Finset α:=if h:e∈E then (Classical.choose (mem_image.mp h)).val else ∅
    have inverse (u:↥G):pre (priv u)=u.val:=by
      have h:priv u∈E:=mem_image_of_mem _ (mem_univ _)
      simp only [pre,dif_pos h]
      exact congrArg Subtype.val (inject (Classical.choose_spec (mem_image.mp h)).2)
    let Covered:=vertices E
    let C:=fun e:Finset α=>pre e∩Covered
    have crossing:Crossed E C:=by
      refine ⟨?_,?_,?_⟩
      · intro f fm
        obtain ⟨i,_,rfl⟩:=mem_image.mp fm
        exact (ev i).1
      · intro e em
        obtain ⟨i,_,rfl⟩:=mem_image.mp em
        change Disjoint _ (pre (priv i)∩Covered)
        rw [inverse]
        exact (ev i).2.1.symm.mono_right inter_subset_left
      · intro e em f fm neq
        obtain ⟨i,_,rfl⟩:=mem_image.mp em
        obtain ⟨j,_,rfl⟩:=mem_image.mp fm
        obtain ⟨x,xp,xi⟩:=(ev j).2.2 i.val i.property (fun eq=>neq (congrArg priv (Subtype.ext eq)))
        refine ⟨x,xp,mem_inter.mpr ⟨?_,mem_biUnion.mpr ⟨priv j,mem_image_of_mem _ (mem_univ _),xp⟩⟩⟩
        exact inverse i ▸ xi
    have preBound (e:Finset α) (em:e∈E):(pre e).card≤ 5:=by
      obtain ⟨i,_,rfl⟩:=mem_image.mp em
      exact inverse i ▸ rank _ (gf i.property)
    have localBound (e:Finset α) (em:e∈E):(C e).card≤ 5:=(card_le_card (show C e⊆pre e from inter_subset_left)).trans (preBound e em)
    have result:=small_graph (d:=5) (by decide) crossing localBound
    change Covered.card+∑e∈E,(5-(C e).card)≤ 30 at result
    let rest:=E.biUnion (fun e=>pre e\Covered)
    have rc:rest.card≤∑e∈E,(5-(C e).card):=by
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro e em
      have eq:=card_sdiff_add_card_inter (pre e) Covered
      have lim:=preBound e em
      change (pre e\Covered).card≤ 5-(pre e∩Covered).card
      omega
    have cover:G.biUnion id⊆Covered∪rest:=by
      rintro x xm
      obtain ⟨u,um,xu⟩:=mem_biUnion.mp xm
      by_cases xc:x∈Covered
      · exact mem_union_left _ xc
      · let i:↥G:=⟨u,um⟩
        have old:x∈pre (priv i):=inverse i ▸ xu
        exact mem_union_right _ (mem_biUnion.mpr ⟨priv i,mem_image_of_mem _ (mem_univ _),mem_sdiff.mpr ⟨old,xc⟩⟩)
    have total:=(card_le_card cover).trans (card_union_le Covered rest)
    exact ⟨G,gf,held,by omega⟩
  exact thirty subsets rank none

private theorem budget {k:Nat} (h:7≤ k) : 3*(2*k-3)≤ 2^(k-2)+1 := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have inc:2^(t+1-2)=2*2^(t-2):=by rw [show t+1-2=t-2+1 by omega,pow_succ,Nat.mul_comm]
    omega

private theorem support :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  ∀ {k : Nat} {S : Finset Point} {r : Point} (_v : Witness k S r), ∃W⊆S,r∈W ∧ W.card≤ 2*k-3 ∧ ∀T:Finset Point,W⊆T → T⊆S → Witness k T r := by
  classical
  intro Point det quad Poly along cross norm2 Exposes angle Rooted Apart Witness k S r v
  classical
  obtain ⟨n,exp,U,V,u,w,sep⟩:=v
  have cp:=card_union_add_card_inter U V
  have nz:=card_pos.mpr (show (U∩V).Nonempty from ⟨r,mem_inter.mpr ⟨u.2.2.1,w.2.2.1⟩⟩)
  have m:=u.2.1
  have j:=w.2.1
  refine ⟨U∪V,union_subset u.1 w.1,mem_union_left _ u.2.2.1,by omega,?_⟩
  intro T inT sub
  have uu:U⊆T:=(subset_union_left (s₂:=V)).trans inT
  have vv:V⊆T:=(subset_union_right (s₁:=U)).trans inT
  exact ⟨n,⟨exp.1,uu u.2.2.1,fun z hz nz=>exp.2.2 z (sub hz) nz⟩,U,V,⟨uu,u.2⟩,⟨vv,w.2⟩,sep⟩


private theorem keep_edge :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  ∀ {S T : Finset Point} {a b : Point} (_edge : Edge S a b) (_sub : T⊆S) (_aT : a∈T) (_bT : b∈T), Edge T a b := by
  classical
  intro Point det Edge S T a b edge sub aT bT
  exact ⟨aT,bT,edge.2.2.1,fun z hz=>edge.2.2.2 z (sub hz)⟩


private theorem extract :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  ∀ {k : Nat} (_ks : 7≤ k) {S : Finset Point} (_many : 2^(k-2)+1≤ S.card) {a b c : Point} (_hull : Ears S a b c) (_fa : Witness k S a) (_fb : Witness k S b) (_fc : Witness k S c), ∃ T⊆S,T.card=2^(k-2)+1 ∧ Ears T a b c ∧ Witness k T a ∧ Witness k T b ∧ Witness k T c := by
  classical
  intro Point det quad Poly Edge Ears along cross norm2 Exposes angle Rooted Apart Witness k ks S many a b c hull fa fb fc
  have support : ∀ {k : Nat} {S : Finset Point} {r : Point} (_v : Witness k S r), ∃W⊆S,r∈W ∧ W.card≤ 2*k-3 ∧ ∀T:Finset Point,W⊆T → T⊆S → Witness k T r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.support
  have keep_edge : ∀ {S T : Finset Point} {a b : Point} (_edge : Edge S a b) (_sub : T⊆S) (_aT : a∈T) (_bT : b∈T), Edge T a b := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.keep_edge
  classical
  obtain ⟨A,aS,aa,ca,pa⟩:=support fa
  obtain ⟨B,bS,bb,cb,pb⟩:=support fb
  obtain ⟨C,cS,cc,ce,pc⟩:=support fc
  let W:=A∪B∪C
  have ws:W⊆S:=union_subset (union_subset aS bS) cS
  have wa:A⊆W:=(subset_union_left (s₂:=B)).trans subset_union_left
  have wb:B⊆W:=(subset_union_right (s₁:=A)).trans subset_union_left
  have wc:C⊆W:=subset_union_right
  have num:W.card≤ 2^(k-2)+1:=by
    have p:=card_union_le A B
    have q:=card_union_le (A∪B) C
    have h:=budget ks
    dsimp [W]
    omega
  obtain ⟨T,wt,ts,sz⟩:=exists_subsuperset_card_eq ws num many
  have aT:=wt (wa aa)
  have bT:=wt (wb bb)
  have cT:=wt (wc cc)
  exact ⟨T,ts,sz,⟨hull.1,keep_edge hull.2.1 ts aT bT,keep_edge hull.2.2 ts bT cT⟩,
    pa T (wa.trans wt) ts,pb T (wb.trans wt) ts,pc T (wc.trans wt) ts⟩


private theorem det_flip :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  ∀ (a b c : Point), det b a c = -det a b c := by
  classical
  intro Point det a b c
  unfold det;ring


private theorem det_rotate :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  ∀ (a b c : Point), det c a b = det a b c := by
  classical
  intro Point det a b c
  unfold det;ring


private theorem finite_bound {β:Type*} (S:Finset β) (f:β→ℚ) :
    ∃M:ℚ,0< M ∧ ∀i∈S,|f i|< M := by
  classical
  let v:=∑ i∈S,|f i|
  have vn:0≤ v:=Finset.sum_nonneg (fun i _=>abs_nonneg (f i))
  refine ⟨v+1,by linarith,?_⟩
  intro i hi
  have le:|f i|≤ v:=Finset.single_le_sum (fun j _=>abs_nonneg (f j)) hi
  linarith

private theorem positive_norm :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  ∀ {n r z : Point} (_pos : 0< along n r z), 0< norm2 n := by
  classical
  intro Point along norm2 n r z pos
  change 0< n.1^2+n.2^2
  by_contra! ne
  have x:n.1=0:=by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn,sq_nonneg n.2]
  have y:n.2=0:=by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn,sq_nonneg n.1]
  simp [along,x,y] at pos


private theorem perturb_exposes :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  ∀ {S : Finset Point} {r : Point} (_hr : r∈S) (_other : ∃z∈S,z≠r) (n t : Point) (_weak : ∀z∈S,0≤ along n r z) (_face : ∀z∈S,z≠r → along n r z=0 → 0< along t r z), ∃m,Exposes m S r := by
  classical
  intro Point along norm2 Exposes S r hr other n t weak face
  have positive_norm : ∀ {n r z : Point} (_pos : 0< along n r z), 0< norm2 n := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.positive_norm
  obtain ⟨M,_,big⟩:=finite_bound S (fun z=>along t r z/along n r z)
  let m:Point:=(M*n.1+t.1,M*n.2+t.2)
  have all (z:Point) (hz:z∈S) (nz:z≠r) : 0< along m r z := by
    have eq:along m r z=M*along n r z+along t r z:=by dsimp [m,along];ring
    rw [eq]
    rcases eq_or_lt_of_le (weak z hz) with toZero|pos
    · rw [←toZero, mul_zero, zero_add]
      exact face z hz nz toZero.symm
    · have val: -(along t r z/along n r z)< M := (neg_le_abs _).trans_lt (big z hz)
      have mul: -along t r z< M*along n r z := (div_lt_iff₀ pos).mp (by simpa only [neg_div] using val)
      linarith
  obtain ⟨z,hz,nz⟩:=other
  exact ⟨m,positive_norm (all z hz nz),hr,all⟩


private theorem edge_exposes :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  ∀ {S : Finset Point} {a b : Point} (_edge : Edge S a b), (∃n,Exposes n S a) ∧ (∃n,Exposes n S b) := by
  classical
  intro Point det Edge along norm2 Exposes S a b edge
  have perturb_exposes : ∀ {S : Finset Point} {r : Point} (_hr : r∈S) (_other : ∃z∈S,z≠r) (n t : Point) (_weak : ∀z∈S,0≤ along n r z) (_face : ∀z∈S,z≠r → along n r z=0 → 0< along t r z), ∃m,Exposes m S r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.perturb_exposes
  rcases edge with ⟨ha,hb,ab,above⟩
  let n:Point:=(-(b.2-a.2),b.1-a.1)
  let t:Point:=(b.1-a.1,b.2-a.2)
  have na (z:Point):along n a z=det a b z:=by dsimp [n,along,det];ring
  have nb (z:Point):along n b z=det a b z:=by dsimp [n,along,det];ring
  have common (z:Point) (hz:z∈S) : 0≤ det a b z := by
    rcases eq_or_ne z a with rfl|ne
    · simp [det]
    rcases eq_or_ne z b with rfl|ne'
    · simp [det,mul_comm]
    exact (above z hz ne ne').le
  have pos:0<(b.1-a.1)^2+(b.2-a.2)^2:=by
    by_cases x:b.1-a.1=0
    · have y:b.2-a.2≠0:=fun z=>ab (Prod.ext (sub_eq_zero.mp x).symm (sub_eq_zero.mp z).symm)
      positivity
    · positivity
  constructor
  · apply perturb_exposes ha ⟨b,hb,ab.symm⟩ n t (fun z hz=>(na z) ▸ common z hz)
    intro z hz notA zero
    have zb:z=b:=by
      by_contra ne
      have p:=above z hz notA ne
      rw [na] at zero
      linarith
    subst z
    dsimp [along,t]
    nlinarith
  · apply perturb_exposes hb ⟨a,ha,ab⟩ n (-t.1,-t.2) (fun z hz=>(nb z) ▸ common z hz)
    intro z hz notB zero
    have za:z=a:=by
      by_contra ne
      have p:=above z hz ne notB
      rw [nb] at zero
      linarith
    subst z
    dsimp [along,t]
    nlinarith


private theorem consecutive :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  ∀ {S : Finset Point} (_sz : 3≤ S.card) (_gp : GP S) (_distinct : Set.InjOn Prod.fst (S:Set Point)), ∃a b c:Point,Ears S a b c := by
  classical
  intro Point det GP Edge Ears S sz gp distinct
  have det_flip : ∀ (a b c : Point), det b a c = -det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_flip
  classical
  obtain ⟨r,hr,left⟩:=S.exists_min_image Prod.fst (card_pos.mp (by omega))
  let R:=S.erase r
  have n:R.Nonempty:=by apply card_pos.mp;dsimp [R];rw [card_erase_of_mem hr];omega
  have dx (z:Point) (hz:z∈R):0< z.1-r.1:=by
    have m:=mem_erase.mp hz
    exact sub_pos.mpr (lt_of_le_of_ne (left z m.2) (fun e=>m.1 (distinct hr m.2 e).symm))
  let ray:=fun z:Point => (z.2-r.2)/(z.1-r.1)
  obtain ⟨b,hb,lo⟩:=R.exists_min_image ray n
  obtain ⟨a,ha,hi⟩:=R.exists_max_image ray n
  have low (z:Point) (hz:z∈R) (neq:z≠b):0< det r b z:=by
    have atb:=(mem_erase.mp hb);have atz:=(mem_erase.mp hz)
    have h:=(div_le_div_iff₀ (dx b hb) (dx z hz)).mp (lo z hz)
    have nz:=gp r hr b atb.2 z atz.2 atb.1.symm atz.1.symm neq.symm
    apply lt_of_le_of_ne _ nz.symm
    dsimp [det]
    linarith
  have high (z:Point) (hz:z∈R) (neq:z≠a):0< det a r z:=by
    have ata:=mem_erase.mp ha
    have atz:=mem_erase.mp hz
    have h:=(div_le_div_iff₀ (dx z hz) (dx a ha)).mp (hi z hz)
    have nz:=gp a ata.2 r hr z atz.2 ata.1 neq.symm atz.1.symm
    apply lt_of_le_of_ne _ nz.symm
    rw [det_flip]
    dsimp [det]
    linarith
  have ab:a≠b:=by
    intro eq
    subst b
    have sub:R⊆{a}:=by
      intro z hz
      by_contra no
      have ne:z≠a:=by simpa using no
      have l:=low z hz ne
      have u:=high z hz ne
      rw [det_flip] at u
      linarith
    have bound:=card_le_card sub
    simp only [card_singleton] at bound
    dsimp [R] at bound
    rw [card_erase_of_mem hr] at bound
    omega
  exact ⟨a,r,b,ab,⟨(mem_erase.mp ha).2,hr,(mem_erase.mp ha).1,
    fun z hz nz na=>high z (mem_erase.mpr ⟨na,hz⟩) nz⟩,
    ⟨hr,(mem_erase.mp hb).2,(mem_erase.mp hb).1.symm,
    fun z hz na nb=>low z (mem_erase.mpr ⟨na,hz⟩) nb⟩⟩


private theorem det_swap12 :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  ∀ (p q r : Point), det q p r = -det p q r := by
  classical
  intro Point det p q r
  unfold det
  ring


private theorem det_swap23 :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  ∀ (p q r : Point), det p r q = -det p q r := by
  classical
  intro Point det p q r
  unfold det
  ring


private theorem quad_swap12 :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  ∀ (p q r s : Point), quad q p r s = quad p q r s := by
  classical
  intro Point det quad p q r s
  have det_swap12 : ∀ (p q r : Point), det q p r = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_swap12
  unfold quad
  rw [det_swap12 p q r, det_swap12 p q s]
  ring


private theorem quad_swap23 :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  ∀ (p q r s : Point), quad p r q s = quad p q r s := by
  classical
  intro Point det quad p q r s
  have det_swap12 : ∀ (p q r : Point), det q p r = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_swap12
  have det_swap23 : ∀ (p q r : Point), det p r q = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_swap23
  unfold quad
  rw [det_swap23 p q r, det_swap12 q r s]
  ring


private theorem quad_swap34 :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  ∀ (p q r s : Point), quad p q s r = quad p q r s := by
  classical
  intro Point det quad p q r s
  have det_swap23 : ∀ (p q r : Point), det p r q = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_swap23
  unfold quad
  rw [det_swap23 p r s, det_swap23 q r s]
  ring


private theorem faces_insert :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Faces (p : Point) (S : Finset Point) : Prop :=
    ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, 0 ≤ quad p q r s
  let Pairs (p q : Point) (S : Finset Point) : Prop :=
    ∀ r ∈ S, ∀ s ∈ S, 0 ≤ quad p q r s
  ∀ (p q : Point) (S : Finset Point), Faces p (insert q S) ↔ Faces p S ∧ Pairs p q S := by
  classical
  intro Point det quad Faces Pairs p q S
  have quad_swap23 : ∀ (p q r s : Point), quad p r q s = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.quad_swap23
  have quad_swap34 : ∀ (p q r s : Point), quad p q s r = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.quad_swap34
  constructor
  · intro h
    exact ⟨fun _ ha _ hb _ hc => h _ (Finset.mem_insert_of_mem ha)
        _ (Finset.mem_insert_of_mem hb) _ (Finset.mem_insert_of_mem hc),
      fun _ ha _ hb => h _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem ha)
        _ (Finset.mem_insert_of_mem hb)⟩
  · rintro ⟨three, two⟩ a ha b hb c hc
    rcases Finset.mem_insert.mp ha with ea | haS
    · subst a
      rcases Finset.mem_insert.mp hb with eb | hbS
      · subst b
        simp [quad, det, mul_comm]
      rcases Finset.mem_insert.mp hc with ec | hcS
      · subst c
        simp [quad, det, mul_comm]
      exact two _ hbS _ hcS
    rcases Finset.mem_insert.mp hb with eb | hbS
    · subst b
      rcases Finset.mem_insert.mp hc with ec | hcS
      · subst c
        simp [quad, det, mul_comm]
      rw [quad_swap23 p q a c]
      exact two _ haS _ hcS
    rcases Finset.mem_insert.mp hc with ec | hcS
    · subst c
      rw [quad_swap34 p a q b, quad_swap23 p q a b]
      exact two _ haS _ hbS
    exact three _ haS _ hbS _ hcS


private theorem poly_insert :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let Faces (p : Point) (S : Finset Point) : Prop :=
    ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, 0 ≤ quad p q r s
  ∀ (p : Point) (S : Finset Point), Poly (insert p S) ↔ Poly S ∧ Faces p S := by
  classical
  intro Point det quad Poly Faces p S
  let Pairs (p q : Point) (S : Finset Point) : Prop :=
    ∀ r ∈ S, ∀ s ∈ S, 0 ≤ quad p q r s
  have quad_swap12 : ∀ (p q r s : Point), quad q p r s = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.quad_swap12
  have quad_swap23 : ∀ (p q r s : Point), quad p r q s = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.quad_swap23
  have quad_swap34 : ∀ (p q r s : Point), quad p q s r = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.quad_swap34
  have faces_insert : ∀ (p q : Point) (S : Finset Point), Faces p (insert q S) ↔ Faces p S ∧ Pairs p q S := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.faces_insert
  constructor
  · intro h
    exact ⟨fun _ ha _ hb _ hc _ hd => h _ (Finset.mem_insert_of_mem ha)
        _ (Finset.mem_insert_of_mem hb) _ (Finset.mem_insert_of_mem hc)
        _ (Finset.mem_insert_of_mem hd),
      fun _ ha _ hb _ hc => h _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem ha)
        _ (Finset.mem_insert_of_mem hb) _ (Finset.mem_insert_of_mem hc)⟩
  · rintro ⟨four, three⟩ a ha b hb c hc d hd
    have face : Faces p (insert p S) := (faces_insert p p S).mpr
      ⟨three, fun r _ s _ => by simp [quad, det]⟩
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact face _ hb _ hc _ hd
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · rw [quad_swap12 b a c d]
      exact face _ ha _ hc _ hd
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · rw [quad_swap23 a c b d, quad_swap12 c a b d]
      exact face _ ha _ hb _ hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · rw [quad_swap34 a b d c, quad_swap23 a d b c, quad_swap12 d a b c]
      exact face _ ha _ hb _ hc
    exact four _ ha' _ hb' _ hc' _ hd'


private theorem gp_insert :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  ∀ {S : Finset Point} {q : Point} (_gp : GP S) (_new_ : ∀a∈S,∀b∈S,a≠b → det a b q≠0), GP (insert q S) := by
  classical
  intro Point det GP S q gp new_
  have det_flip : ∀ (a b c : Point), det b a c = -det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_flip
  have det_rotate : ∀ (a b c : Point), det c a b = det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_rotate
  intro a ha b hb c hc ab ac bc
  rcases mem_insert.mp ha with rfl|ao
  · have bo: b∈S:=(mem_insert.mp hb).resolve_left ab.symm
    have co: c∈S:=(mem_insert.mp hc).resolve_left ac.symm
    rw [det_rotate]
    exact new_ b bo c co bc
  rcases mem_insert.mp hb with rfl|bo
  · have co: c∈S:=(mem_insert.mp hc).resolve_left bc.symm
    rw [det_flip,det_rotate]
    exact neg_ne_zero.mpr (new_ a ao c co ac)
  rcases mem_insert.mp hc with rfl|co
  · exact new_ a ao b bo ab
  · exact gp a ao b bo c co ab ac bc


private theorem realize_split :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Near (S:Finset Point) (r n:Point) (t:ℚ) (q:Point) : Prop :=
    q∉S ∧ GP (insert q S) ∧
    (∀a∈S,∀b∈S,a≠b → a≠r → b≠r → 0< det a b r*det a b q) ∧
    (∀z∈S,z≠r → (0< det r z q ↔ t< angle n r z)) ∧
    (∀z∈S,z≠r → det r z q≠0)
  ∀ {S : Finset Point} {r n : Point} (_gp : GP S) (_exp : Exposes n S r) {t : ℚ} (_off : ∀z∈S,z≠r → angle n r z≠t), ∃q,Near S r n t q := by
  classical
  intro Point det GP along cross norm2 Exposes angle Near S r n gp exp t off
  have det_flip : ∀ (a b c : Point), det b a c = -det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_flip
  have gp_insert : ∀ {S : Finset Point} {q : Point} (_gp : GP S) (_new_ : ∀a∈S,∀b∈S,a≠b → det a b q≠0), GP (insert q S) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.gp_insert
  let d:Point:=(-n.1+t*n.2,-n.2-t*n.1)
  let err:=fun p:Point×Point=>(p.2.1-p.1.1)*d.2-(p.2.2-p.1.2)*d.1
  obtain ⟨M,mp,big⟩:=finite_bound (S×ˢS) (fun p=>err p/det p.1 p.2 r)
  let δ:ℚ:=1/(M+1)
  let q:Point:=(r.1+δ*d.1,r.2+δ*d.2)
  have mp':0< M+1:=by linarith
  have dp:0<δ:=one_div_pos.mpr mp'
  have outside:along n r q< 0:=by
    have eq:along n r q= -(δ*norm2 n):=by dsimp [along,q,d,norm2];ring
    rw [eq]
    exact neg_lt_zero.mpr (mul_pos dp exp.1)
  have fresh:q∉S:=by
    intro h
    by_cases eq:q=r
    · rw [eq] at outside
      simp [along] at outside
    · exact (exp.2.2 q h eq).not_gt outside
  have fixed (a:Point) (ha:a∈S) (b:Point) (hb:b∈S) (ab:a≠b) (ar:a≠r) (br:b≠r) :
      0< det a b r*det a b q := by
    let D:=det a b r
    let E:=err (a,b)
    have dn:D≠0:=gp a ha b hb r exp.2.1 ab ar br
    have small:|E/D|< M:=big (a,b) (mem_product.mpr ⟨ha,hb⟩)
    have low:= (neg_le_abs (E/D)).trans_lt small
    have bump:0<((M+1)+E/D)/(M+1):=div_pos (by linarith) mp'
    have eq:det a b r*det a b q=D^2*(((M+1)+E/D)/(M+1)):=by
      change D*det a b q=_
      have part:det a b q=D+δ*E:=by dsimp [det,q,D,E,err];ring
      rw [part]
      dsimp [δ]
      field_simp [dn,mp'.ne']
    rw [eq]
    exact mul_pos (sq_pos_of_ne_zero dn) bump
  have turn (z:Point) (hz:z∈S) (zr:z≠r) :
      det r z q=δ*along n r z*(angle n r z-t) := by
    have pos:=exp.2.2 z hz zr
    unfold angle
    field_simp [pos.ne']
    dsimp [det,along,cross,q,d]
    ring
  have newNz (z:Point) (hz:z∈S) (zr:z≠r):det r z q≠0:=by
    rw [turn z hz zr]
    exact mul_ne_zero (mul_pos dp (exp.2.2 z hz zr)).ne' (sub_ne_zero.mpr (off z hz zr))
  have newGP:GP (insert q S):=gp_insert gp (by
    intro a ha b hb ab
    by_cases eq:a=r
    · exact eq ▸ newNz b hb (fun e=>ab (eq.trans e.symm))
    by_cases be:b=r
    · subst b
      rw [det_flip]
      exact neg_ne_zero.mpr (newNz a ha eq)
    · exact fun zero=>(fixed a ha b hb ab eq be).ne' (by rw [zero,mul_zero]))
  refine ⟨q,fresh,newGP,fixed,?_,newNz⟩
  intro z hz zr
  rw [turn z hz zr,mul_pos_iff_of_pos_left (mul_pos dp (exp.2.2 z hz zr)),sub_pos]


private theorem poly_subset :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  ∀ {A B : Finset Point} (_poly : Poly B) (_sub : A⊆B), Poly A := by
  classical
  intro Point det quad Poly A B poly sub
  exact fun a ha b hb c hc d hd=>poly a (sub ha) b (sub hb) c (sub hc) d (sub hd)


private theorem transfer_face :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Faces (p : Point) (S : Finset Point) : Prop :=
    ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, 0 ≤ quad p q r s
  let Near (S:Finset Point) (r n:Point) (t:ℚ) (q:Point) : Prop :=
    q∉S ∧ GP (insert q S) ∧
    (∀a∈S,∀b∈S,a≠b → a≠r → b≠r → 0< det a b r*det a b q) ∧
    (∀z∈S,z≠r → (0< det r z q ↔ t< angle n r z)) ∧
    (∀z∈S,z≠r → det r z q≠0)
  ∀ {S U : Finset Point} {r n q : Point} {t : ℚ} (_gp : GP S) (_sub : U⊆S) (_nr : r∉U) (_near : Near S r n t q) (_upper : Faces q U), Faces r U := by
  classical
  intro Point det quad GP along cross angle Faces Near S U r n q t gp sub nr near upper
  have det_rotate : ∀ (a b c : Point), det c a b = det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_rotate
  intro a ha b hb c hc
  rcases eq_or_ne a b with rfl|ab
  · simp [quad,det,mul_comm]
  rcases eq_or_ne a c with rfl|ac
  · simp [quad,det,mul_comm]
  rcases eq_or_ne b c with rfl|bc
  · simp [quad,det,mul_comm]
  have na:a≠r:=fun h=>nr (h ▸ ha)
  have nb:b≠r:=fun h=>nr (h ▸ hb)
  have nc:c≠r:=fun h=>nr (h ▸ hc)
  have gab:=near.2.2.1 a (sub ha) b (sub hb) ab na nb
  have gac:=near.2.2.1 a (sub ha) c (sub hc) ac na nc
  have gbc:=near.2.2.1 b (sub hb) c (sub hc) bc nb nc
  have nd:=gp a (sub ha) b (sub hb) c (sub hc) ab ac bc
  have both:0< quad r a b c*quad q a b c:=by
    calc
      0 < (det a b r*det a b q)*(det a c r*det a c q)*(det b c r*det b c q)*(det a b c)^2 :=
        mul_pos (mul_pos (mul_pos gab gac) gbc) (sq_pos_of_ne_zero nd)
      _ = _ := by
        unfold quad
        rw [det_rotate a b r,det_rotate a c r,det_rotate b c r,
          det_rotate a b q,det_rotate a c q,det_rotate b c q]
        exact paired_products _ _ _ _ _ _ _
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg bad.le (upper a ha b hb c hc))) both


private theorem forced_uniform :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Near (S:Finset Point) (r n:Point) (t:ℚ) (q:Point) : Prop :=
    q∉S ∧ GP (insert q S) ∧
    (∀a∈S,∀b∈S,a≠b → a≠r → b≠r → 0< det a b r*det a b q) ∧
    (∀z∈S,z≠r → (0< det r z q ↔ t< angle n r z)) ∧
    (∀z∈S,z≠r → det r z q≠0)
  ∀ {S U : Finset Point} {r n q : Point} {t : ℚ} (_near : Near S r n t q) (_sub : U⊆S) (_rU : r∈U) (_poly : Poly (insert q U)) (a : Point) (_ha : a∈U) (_ar : a≠r) (b : Point) (_hb : b∈U) (_br : b≠r), t< angle n r a ↔ t< angle n r b := by
  classical
  intro Point det quad Poly GP along cross angle Near S U r n q t near sub rU poly a ha ar b hb br
  have det_rotate : ∀ (a b c : Point), det c a b = det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_rotate
  have det_swap23 : ∀ (p q r : Point), det p r q = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_swap23
  rcases eq_or_ne a b with rfl|ab
  · rfl
  have test:=poly r (mem_insert_of_mem rU) q (mem_insert_self ..) a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
  have f:=near.2.2.1 a (sub ha) b (sub hb) ab ar br
  have factor : quad r q a b=(det r a q*det r b q)*(det a b r*det a b q) := by
    unfold quad
    rw [det_swap23 r q a,det_swap23 r q b,det_rotate a b r,det_rotate a b q]
    ring
  rw [factor] at test
  have ok:=(mul_nonneg_iff_of_pos_right f).mp test
  rw [←near.2.2.2.1 a (sub ha) ar,←near.2.2.2.1 b (sub hb) br]
  have na:=near.2.2.2.2 a (sub ha) ar
  have nb:=near.2.2.2.2 b (sub hb) br
  rcases lt_or_gt_of_ne na with an|ap <;> rcases lt_or_gt_of_ne nb with bn|bp
  · simp [an.not_gt,bn.not_gt]
  · exact False.elim ((mul_neg_of_neg_of_pos an bp).not_ge ok)
  · exact False.elim ((mul_neg_of_pos_of_neg ap bn).not_ge ok)
  · simp [ap,bp]


private theorem every_split :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  ∀ {S : Finset Point} {r n : Point} {t : ℚ} {k : Nat} (_maximal : Largest k S) (_expose : Exposes n S r) (_off : ∀z∈S,z≠r → angle n r z≠t), ∃U:Finset Point, Rooted k S r U ∧ ∀a∈U,a≠r → ∀b∈U,b≠r → (t< angle n r a ↔ t< angle n r b) := by
  classical
  intro Point det quad Poly GP Avoid Largest along cross norm2 Exposes angle Rooted S r n t k maximal expose off
  let Faces (p : Point) (S : Finset Point) : Prop :=
    ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, 0 ≤ quad p q r s
  let Near (S:Finset Point) (r n:Point) (t:ℚ) (q:Point) : Prop :=
    q∉S ∧ GP (insert q S) ∧
    (∀a∈S,∀b∈S,a≠b → a≠r → b≠r → 0< det a b r*det a b q) ∧
    (∀z∈S,z≠r → (0< det r z q ↔ t< angle n r z)) ∧
    (∀z∈S,z≠r → det r z q≠0)
  have poly_insert : ∀ (p : Point) (S : Finset Point), Poly (insert p S) ↔ Poly S ∧ Faces p S := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.poly_insert
  have realize_split : ∀ {S : Finset Point} {r n : Point} (_gp : GP S) (_exp : Exposes n S r) {t : ℚ} (_off : ∀z∈S,z≠r → angle n r z≠t), ∃q,Near S r n t q := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.realize_split
  have poly_subset : ∀ {A B : Finset Point} (_poly : Poly B) (_sub : A⊆B), Poly A := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.poly_subset
  have transfer_face : ∀ {S U : Finset Point} {r n q : Point} {t : ℚ} (_gp : GP S) (_sub : U⊆S) (_nr : r∉U) (_near : Near S r n t q) (_upper : Faces q U), Faces r U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.transfer_face
  have forced_uniform : ∀ {S U : Finset Point} {r n q : Point} {t : ℚ} (_near : Near S r n t q) (_sub : U⊆S) (_rU : r∈U) (_poly : Poly (insert q U)) (a : Point) (_ha : a∈U) (_ar : a≠r) (b : Point) (_hb : b∈U) (_br : b≠r), t< angle n r a ↔ t< angle n r b := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.forced_uniform
  classical
  obtain ⟨q,near⟩:=realize_split maximal.1 expose off
  have fails:¬Avoid k (insert q S):=by
    intro yes
    have bound:=maximal.2.2 (insert q S) near.2.1 yes
    rw [card_insert_of_notMem near.1] at bound
    omega
  unfold Avoid at fails
  push Not at fails
  obtain ⟨T,ts,card,poly⟩:=fails
  have member:q∈T:=by
    by_contra absent
    apply maximal.2.1 T _ card poly
    intro x hx
    exact (mem_insert.mp (ts hx)).resolve_left (fun e=>absent (e ▸ hx))
  let U:=T.erase q
  have sub:U⊆S:=fun x hx=>(mem_insert.mp (ts (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
  have re:insert q U=T:=insert_erase member
  have c:U.card+1=k:=by
    dsimp [U]
    have h:=card_erase_add_one member
    omega
  have pin:Poly (insert q U):=re ▸ poly
  have old:=poly_subset poly (erase_subset q T)
  have rU:r∈U:=by
    by_contra absent
    apply maximal.2.1 (insert r U) (insert_subset expose.2.1 sub) (by rw [card_insert_of_notMem absent,c])
    exact (poly_insert r U).mpr ⟨old,transfer_face maximal.1 sub absent near
      ((poly_insert q U).mp pin).2⟩
  exact ⟨U,⟨sub,c,rU,old⟩,forced_uniform near sub rU pin⟩


private theorem angular_cut :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  ∀ {l u : ℚ} (_lt : l< u) (S : Finset Point) (r n : Point), ∃t:ℚ,l< t ∧ t< u ∧ ∀z∈S,z≠r → angle n r z≠t := by
  classical
  intro Point along cross angle l u lt S r n
  classical
  obtain ⟨t,within,off⟩:=(Set.Ioo_infinite lt).exists_notMem_finset (S.image (angle n r))
  refine ⟨t,within.1,within.2,?_⟩
  intro z hz _ eq
  exact off (mem_image.mpr ⟨z,hz,eq⟩)


private theorem rooted_has_other :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  ∀ {k : Nat} (_ks : 3≤ k) {r : Point} {S U : Finset Point} (_u : Rooted k S r U), (U.erase r).Nonempty := by
  classical
  intro Point det quad Poly Rooted k ks r S U u
  apply card_pos.mp
  rw [card_erase_of_mem u.2.2.1]
  have :=u.2.1
  omega


private theorem low_at :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let angular_low (r n:Point) (U:Finset Point) : ℚ :=
    if ne:(U.erase r).Nonempty then (U.erase r).inf' ne (angle n r) else 0
  ∀ (r n : Point) (U : Finset Point) (_ne : (U.erase r).Nonempty), ∃x∈U,x≠r ∧ angle n r x=angular_low r n U := by
  classical
  intro Point along cross angle angular_low r n U ne
  obtain ⟨x,xu,eq⟩:=(U.erase r).exists_mem_eq_inf' ne (angle n r)
  have m:=mem_erase.mp xu
  exact ⟨x,m.2,m.1,by simpa [angular_low,ne] using eq.symm⟩


private theorem high_at :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let angular_high (r n:Point) (U:Finset Point) : ℚ :=
    if ne:(U.erase r).Nonempty then (U.erase r).sup' ne (angle n r) else 0
  ∀ (r n : Point) (U : Finset Point) (_ne : (U.erase r).Nonempty), ∃x∈U,x≠r ∧ angle n r x=angular_high r n U := by
  classical
  intro Point along cross angle angular_high r n U ne
  obtain ⟨x,xu,eq⟩:=(U.erase r).exists_mem_eq_sup' ne (angle n r)
  have m:=mem_erase.mp xu
  exact ⟨x,m.2,m.1,by simpa [angular_high,ne] using eq.symm⟩


private theorem witness_at_exposed :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  ∀ {k : Nat} (_ks : 3≤ k) {S : Finset Point} (_m : Largest k S) {n r : Point} (_exp : Exposes n S r), Witness k S r := by
  classical
  intro Point det quad Poly GP Avoid Largest along cross norm2 Exposes angle Rooted Apart Witness k ks S m n r exp
  let angular_low (r n:Point) (U:Finset Point) : ℚ :=
    if ne:(U.erase r).Nonempty then (U.erase r).inf' ne (angle n r) else 0
  let angular_high (r n:Point) (U:Finset Point) : ℚ :=
    if ne:(U.erase r).Nonempty then (U.erase r).sup' ne (angle n r) else 0
  have every_split : ∀ {S : Finset Point} {r n : Point} {t : ℚ} {k : Nat} (_maximal : Largest k S) (_expose : Exposes n S r) (_off : ∀z∈S,z≠r → angle n r z≠t), ∃U:Finset Point, Rooted k S r U ∧ ∀a∈U,a≠r → ∀b∈U,b≠r → (t< angle n r a ↔ t< angle n r b) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.every_split
  have angular_cut : ∀ {l u : ℚ} (_lt : l< u) (S : Finset Point) (r n : Point), ∃t:ℚ,l< t ∧ t< u ∧ ∀z∈S,z≠r → angle n r z≠t := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.angular_cut
  have rooted_has_other : ∀ {k : Nat} (_ks : 3≤ k) {r : Point} {S U : Finset Point} (_u : Rooted k S r U), (U.erase r).Nonempty := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.rooted_has_other
  have low_at : ∀ (r n : Point) (U : Finset Point) (_ne : (U.erase r).Nonempty), ∃x∈U,x≠r ∧ angle n r x=angular_low r n U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.low_at
  have high_at : ∀ (r n : Point) (U : Finset Point) (_ne : (U.erase r).Nonempty), ∃x∈U,x≠r ∧ angle n r x=angular_high r n U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.high_at
  classical
  let family:=S.powerset.filter (Rooted k S r)
  have mem {W:Finset Point}:W∈family ↔ Rooted k S r W:=by
    constructor
    · intro hw;exact (mem_filter.mp hw).2
    · intro hw;exact mem_filter.mpr ⟨mem_powerset.mpr hw.1,hw⟩
  obtain ⟨t,_,_,off⟩:=angular_cut (l:=0) (u:=1) (by decide) S r n
  obtain ⟨X,rx,_⟩:=every_split m exp off
  have nonempty:family.Nonempty:=⟨X,mem.mpr rx⟩
  obtain ⟨V,vm,lower⟩:=family.exists_max_image (angular_low r n) nonempty
  obtain ⟨U,um,upper⟩:=family.exists_min_image (angular_high r n) nonempty
  have ur:=mem.mp um
  have vr:=mem.mp vm
  refine ⟨n,exp,U,V,ur,vr,?_⟩
  have gap:angular_high r n U≤ angular_low r n V:=by
    by_contra! apart
    obtain ⟨cut,lowCut,cutHigh,clear⟩:=angular_cut apart S r n
    obtain ⟨W,w,flat⟩:=every_split m exp clear
    obtain ⟨i,iw,ir,small⟩:=low_at r n W (rooted_has_other ks w)
    obtain ⟨j,jw,jr,big⟩:=high_at r n W (rooted_has_other ks w)
    have below:angle n r i< cut:=small ▸ (lower W (mem.mpr w)).trans_lt lowCut
    have above:cut< angle n r j:=big ▸ cutHigh.trans_le (upper W (mem.mpr w))
    exact below.not_gt ((flat i iw ir j jw jr).mpr above)
  intro x xu xr y yv yr
  have xx:x∈U.erase r:=mem_erase.mpr ⟨xr,xu⟩
  have yy:y∈V.erase r:=mem_erase.mpr ⟨yr,yv⟩
  have first:angle n r x≤ angular_high r n U:=by
    simp only [angular_high,dif_pos (rooted_has_other ks ur)]
    exact le_sup' _ xx
  have last:angular_low r n V≤ angle n r y:=by
    simp only [angular_low,dif_pos (rooted_has_other ks vr)]
    exact inf'_le _ yy
  exact first.trans (gap.trans last)


private theorem shear_inj :
  let Point:=ℚ×ℚ
  let shear (tangent : ℚ) (p:Point):Point := (p.1+tangent*p.2,p.2)
  ∀ (tangent : ℚ), Function.Injective (shear tangent) := by
  classical
  intro Point shear tangent a b eq
  have x:=congrArg Prod.fst eq
  have y:=congrArg Prod.snd eq
  dsimp [shear] at x y
  exact Prod.ext (by rw [y] at x;linarith) y


private theorem shear_det :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let shear (tangent : ℚ) (p:Point):Point := (p.1+tangent*p.2,p.2)
  ∀ (tangent : ℚ) (a b c : Point), det (shear tangent a) (shear tangent b) (shear tangent c)=det a b c := by
  classical
  intro Point det shear tangent a b c
  unfold det shear;dsimp;ring


private theorem shear_gp :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let shear (tangent : ℚ) (p:Point):Point := (p.1+tangent*p.2,p.2)
  ∀ {S : Finset Point} (tangent : ℚ) (_gp : GP S), GP (S.image (shear tangent)) := by
  classical
  intro Point det GP shear S tangent gp
  have shear_det : ∀ (tangent : ℚ) (a b c : Point), det (shear tangent a) (shear tangent b) (shear tangent c)=det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.shear_det
  intro a ha b hb c hc ab ac bc
  obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
  obtain ⟨j,hj,rfl⟩:=mem_image.mp hb
  obtain ⟨l,hl,rfl⟩:=mem_image.mp hc
  rw [shear_det]
  exact gp i hi j hj l hl (fun e=>ab (congrArg _ e)) (fun e=>ac (congrArg _ e)) (fun e=>bc (congrArg _ e))


private theorem choose_shear :
  let Point:=ℚ×ℚ
  let shear (tangent : ℚ) (p:Point):Point := (p.1+tangent*p.2,p.2)
  ∀ (S : Finset Point), ∃tangent:ℚ,Set.InjOn Prod.fst ((S.image (shear tangent)):Set Point) := by
  classical
  intro Point shear S
  classical
  let bad:=fun z:Point×Point => (z.2.1-z.1.1)/(z.1.2-z.2.2)
  obtain ⟨t,_,fresh⟩:=(Set.Ioo_infinite (show (0:ℚ)< 1 by decide)).exists_notMem_finset ((S×ˢS).image bad)
  refine ⟨t,?_⟩
  intro a ha b hb same
  obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
  obtain ⟨j,hj,rfl⟩:=mem_image.mp hb
  apply congrArg
  change i.1+t*i.2=j.1+t*j.2 at same
  by_cases y:i.2=j.2
  · exact Prod.ext (by rw [y] at same;linarith) y
  · exfalso
    apply fresh
    refine mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr y)).mpr
    nlinarith [same]


private theorem pull_edge :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let shear (tangent : ℚ) (p:Point):Point := (p.1+tangent*p.2,p.2)
  ∀ {S : Finset Point} {a b : Point} {tangent : ℚ} (_ha : a∈S) (_hb : b∈S) (_e : Edge (S.image (shear tangent)) (shear tangent a) (shear tangent b)), Edge S a b := by
  classical
  intro Point det Edge shear S a b tangent ha hb e
  have shear_inj : ∀ (tangent : ℚ), Function.Injective (shear tangent) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.shear_inj
  have shear_det : ∀ (tangent : ℚ) (a b c : Point), det (shear tangent a) (shear tangent b) (shear tangent c)=det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.shear_det
  refine ⟨ha,hb,fun z=>e.2.2.1 (congrArg _ z),?_⟩
  intro z hz za zb
  simpa only [shear_det] using e.2.2.2 (shear tangent z) (mem_image_of_mem _ hz)
    ((shear_inj tangent).ne za) ((shear_inj tangent).ne zb)


private theorem consecutive_general :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  ∀ {S : Finset Point} (_n : 3≤ S.card) (_gp : GP S), ∃a b c:Point,Ears S a b c := by
  classical
  intro Point det GP Edge Ears S n gp
  let shear (tangent : ℚ) (p:Point):Point := (p.1+tangent*p.2,p.2)
  have consecutive : ∀ {S : Finset Point} (_sz : 3≤ S.card) (_gp : GP S) (_distinct : Set.InjOn Prod.fst (S:Set Point)), ∃a b c:Point,Ears S a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.consecutive
  have shear_inj : ∀ (tangent : ℚ), Function.Injective (shear tangent) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.shear_inj
  have shear_gp : ∀ {S : Finset Point} (tangent : ℚ) (_gp : GP S), GP (S.image (shear tangent)) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.shear_gp
  have choose_shear : ∀ (S : Finset Point), ∃tangent:ℚ,Set.InjOn Prod.fst ((S.image (shear tangent)):Set Point) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.choose_shear
  have pull_edge : ∀ {S : Finset Point} {a b : Point} {tangent : ℚ} (_ha : a∈S) (_hb : b∈S) (_e : Edge (S.image (shear tangent)) (shear tangent a) (shear tangent b)), Edge S a b := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.pull_edge
  obtain ⟨t,distinct⟩:=choose_shear S
  have size:(S.image (shear t)).card=S.card:=card_image_of_injective _ (shear_inj t)
  obtain ⟨a,b,c,non,ab,bc⟩:=consecutive (size ▸ n) (shear_gp t gp) distinct
  obtain ⟨i,hi,rfl⟩:=mem_image.mp ab.1
  obtain ⟨j,hj,rfl⟩:=mem_image.mp bc.1
  obtain ⟨l,hl,rfl⟩:=mem_image.mp bc.2.1
  exact ⟨i,j,l,fun eq=>non (congrArg _ eq),pull_edge hi hj ab,pull_edge hj hl bc⟩


private theorem transitive_cup_cap {α : Type*} [LinearOrder α] (C : α → α → α → Prop)
    (hT1 : ∀ ⦃a b c d : α⦄, a < b → b < c → c < d →
      C a b c → C b c d → C a b d ∧ C a c d)
    (hT2 : ∀ ⦃a b c d : α⦄, a < b → b < c → c < d →
      ¬ C a b c → ¬ C b c d → ¬ C a b d ∧ ¬ C a c d) :
    ∀ (s : ℕ) (a b : ℕ), a + b = s → 2 ≤ a → 2 ≤ b →
      ∀ S : Finset α, Nat.choose (a + b - 4) (a - 2) < S.card →
        (∃ A ⊆ S, A.card = a ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → C x y z) ∨
        (∃ B ⊆ S, B.card = b ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x < y → y < z → ¬ C x y z) := by
  intro s
  induction s with
  | zero => intro a b h ha _; omega
  | succ s ih =>
    intro a b hab ha hb S hS
    by_cases ha2 : a = 2
    · subst ha2
      have h1 : 1 < S.card := by
        simpa [show 2 + b - 4 = b - 2 by omega] using hS
      obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ S.card by omega)
      left
      refine ⟨A, hAS, hAcard, fun x hx y hy z hz hxy hyz => ?_⟩
      exfalso
      have hsub : ({x, y, z} : Finset α) ⊆ A := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have h3 : ({x, y, z} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hyz.ne]
        simp [hxy.ne, (hxy.trans hyz).ne]
      have := Finset.card_le_card hsub; omega
    · by_cases hb2 : b = 2
      · subst hb2
        have h1 : 1 < S.card := by
          have : Nat.choose (a + 2 - 4) (a - 2) = 1 := by
            rw [show a + 2 - 4 = a - 2 by omega, Nat.choose_self]
          omega
        obtain ⟨B, hBS, hBcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ S.card by omega)
        right
        refine ⟨B, hBS, hBcard, fun x hx y hy z hz hxy hyz => ?_⟩
        exfalso
        have hsub : ({x, y, z} : Finset α) ⊆ B := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have h3 : ({x, y, z} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hyz.ne]
          simp [hxy.ne, (hxy.trans hyz).ne]
        have := Finset.card_le_card hsub; omega
      · 
        have ha3 : 3 ≤ a := by omega
        have hb3 : 3 ≤ b := by omega
        let E := S.filter fun m =>
          ∃ A ⊆ S, A.card = a - 1 ∧ m ∈ A ∧ (∀ x ∈ A, x ≤ m) ∧
            ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → C x y z
        by_cases hE : Nat.choose (a + (b - 1) - 4) (a - 2) < E.card
        · rcases ih a (b - 1) (by omega) ha (by omega) E hE with ⟨A, hAE, hAc, hAC⟩ | ⟨B, hBE, hBc, hBC⟩
          · exact Or.inl ⟨A, hAE.trans (Finset.filter_subset _ _), hAc, hAC⟩
          · have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
            let y₁ := B.min' hBne
            have hy₁B : y₁ ∈ B := Finset.min'_mem B hBne
            have hy₁E : y₁ ∈ E := hBE hy₁B
            obtain ⟨_, A, hAS, hAc, hy₁A, hy₁max, hAC⟩ := Finset.mem_filter.mp hy₁E
            
            have hA'ne : (A.erase y₁).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hy₁A]; omega
            let u := (A.erase y₁).max' hA'ne
            have huA' : u ∈ A.erase y₁ := Finset.max'_mem _ hA'ne
            have huA : u ∈ A := Finset.mem_of_mem_erase huA'
            have hu_lt : u < y₁ := lt_of_le_of_ne (hy₁max u huA) (Finset.ne_of_mem_erase huA')
            
            have hB'ne : (B.erase y₁).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hy₁B]; omega
            let y₂ := (B.erase y₁).min' hB'ne
            have hy₂B' : y₂ ∈ B.erase y₁ := Finset.min'_mem _ hB'ne
            have hy₂B : y₂ ∈ B := Finset.mem_of_mem_erase hy₂B'
            have hy₁_lt_y₂ : y₁ < y₂ :=
              lt_of_le_of_ne (Finset.min'_le B y₂ hy₂B) (Ne.symm (Finset.ne_of_mem_erase hy₂B'))
            by_cases hC : C u y₁ y₂
            · 
              left
              have hy₂_notA : y₂ ∉ A := fun hm => (lt_irrefl y₁) (lt_of_lt_of_le hy₁_lt_y₂ (hy₁max y₂ hm))
              refine ⟨insert y₂ A, Finset.insert_subset (Finset.filter_subset _ _ (hBE hy₂B)) hAS,
                by rw [Finset.card_insert_of_notMem hy₂_notA, hAc]; omega, ?_⟩
              intro x hx y hy z hz hxy hyz
              rcases Finset.mem_insert.mp hz with rfl | hzA
              · rcases Finset.mem_insert.mp hy with rfl | hyA
                · exact (lt_irrefl y₂ hyz).elim
                · rcases Finset.mem_insert.mp hx with rfl | hxA
                  · exact (lt_irrefl y₂ (hxy.trans hyz)).elim
                  · 
                    by_cases hy_eq : y = y₁
                    · subst hy_eq
                      by_cases hx_eq : x = u
                      · rwa [hx_eq]
                      · have hxu : x < u := lt_of_le_of_ne
                          (Finset.le_max' _ x (Finset.mem_erase.mpr ⟨hxy.ne, hxA⟩)) hx_eq
                        exact (hT1 hxu hu_lt hy₁_lt_y₂ (hAC x hxA u huA y₁ hy₁A hxu hu_lt) hC).2
                    · have hy_lt : y < y₁ := lt_of_le_of_ne (hy₁max y hyA) hy_eq
                      have hyu : y ≤ u := Finset.le_max' _ y (Finset.mem_erase.mpr ⟨hy_eq, hyA⟩)
                      have hCy : C y y₁ y₂ := by
                        rcases lt_or_eq_of_le hyu with hlt | rfl
                        · exact (hT1 hlt hu_lt hy₁_lt_y₂ (hAC y hyA u huA y₁ hy₁A hlt hu_lt) hC).2
                        · exact hC
                      exact (hT1 hxy hy_lt hy₁_lt_y₂ (hAC x hxA y hyA y₁ hy₁A hxy hy_lt) hCy).1
              · rcases Finset.mem_insert.mp hy with rfl | hyA
                · exact (not_lt_of_ge (hy₁max z hzA) (hy₁_lt_y₂.trans hyz)).elim
                · rcases Finset.mem_insert.mp hx with rfl | hxA
                  · exact (not_lt_of_ge (hy₁max z hzA) (hy₁_lt_y₂.trans (hxy.trans hyz))).elim
                  · exact hAC x hxA y hyA z hzA hxy hyz
            · 
              right
              have hu_notB : u ∉ B := fun hm => (lt_irrefl u) (lt_of_lt_of_le hu_lt (Finset.min'_le B u hm))
              refine ⟨insert u B, Finset.insert_subset (hAS huA) (hBE.trans (Finset.filter_subset _ _)),
                by rw [Finset.card_insert_of_notMem hu_notB, hBc]; omega, ?_⟩
              intro x hx y hy z hz hxy hyz
              rcases Finset.mem_insert.mp hx with rfl | hxB
              · rcases Finset.mem_insert.mp hy with rfl | hyB
                · exact (lt_irrefl u hxy).elim
                · rcases Finset.mem_insert.mp hz with rfl | hzB
                  · exact (lt_irrefl u (hxy.trans hyz)).elim
                  · by_cases hy_eq : y = y₁
                    · subst hy_eq
                      by_cases hz_eq : z = y₂
                      · rwa [hz_eq]
                      · have hy₂z : y₂ < z := lt_of_le_of_ne
                          (Finset.min'_le _ z (Finset.mem_erase.mpr ⟨hyz.ne.symm, hzB⟩)) (Ne.symm hz_eq)
                        exact (hT2 hu_lt hy₁_lt_y₂ hy₂z hC (hBC y₁ hy₁B y₂ hy₂B z hzB hy₁_lt_y₂ hy₂z)).1
                    · have hy₁_lt_y : y₁ < y :=
                        lt_of_le_of_ne (Finset.min'_le B y hyB) (Ne.symm hy_eq)
                      have hy₂_le_y : y₂ ≤ y :=
                        Finset.min'_le _ y (Finset.mem_erase.mpr ⟨hy_eq, hyB⟩)
                      have hCy : ¬ C u y₁ y := by
                        rcases lt_or_eq_of_le hy₂_le_y with hlt | rfl
                        · exact (hT2 hu_lt hy₁_lt_y₂ hlt hC (hBC y₁ hy₁B y₂ hy₂B y hyB hy₁_lt_y₂ hlt)).1
                        · exact hC
                      exact (hT2 hu_lt hy₁_lt_y hyz hCy (hBC y₁ hy₁B y hyB z hzB hy₁_lt_y hyz)).2
              · rcases Finset.mem_insert.mp hy with rfl | hyB
                · exact (not_lt_of_ge (Finset.min'_le B x hxB) (hxy.trans hu_lt)).elim
                · rcases Finset.mem_insert.mp hz with rfl | hzB
                  · exact (not_lt_of_ge (Finset.min'_le B x hxB) ((hxy.trans hyz).trans hu_lt)).elim
                  · exact hBC x hxB y hyB z hzB hxy hyz
        · 
          push Not at hE
          have hpascal : Nat.choose (a + b - 4) (a - 2) =
              Nat.choose (a + (b - 1) - 4) (a - 2) + Nat.choose ((a - 1) + b - 4) ((a - 1) - 2) := by
            have h1 : a + b - 4 = (a + b - 5) + 1 := by omega
            have h2 : a - 2 = (a - 3) + 1 := by omega
            have h3 : a + (b - 1) - 4 = a + b - 5 := by omega
            have h4 : (a - 1) + b - 4 = a + b - 5 := by omega
            have h5 : (a - 1) - 2 = a - 3 := by omega
            rw [h1, h2, h3, h4, h5, Nat.choose_succ_succ, add_comm]
          have hSE_card : Nat.choose ((a - 1) + b - 4) ((a - 1) - 2) < (S \ E).card := by
            have hsub : E ⊆ S := Finset.filter_subset _ _
            have hdiff := Finset.card_sdiff_add_card_eq_card hsub
            omega
          rcases ih (a - 1) b (by omega) (by omega) hb (S \ E) hSE_card with
            ⟨A, hASE, hAc, hAC⟩ | ⟨B, hBSE, hBc, hBC⟩
          · 
            have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
            let m := A.max' hAne
            have hmA : m ∈ A := Finset.max'_mem A hAne
            have hmSE : m ∈ S \ E := hASE hmA
            have hmE : m ∈ E := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hmSE).1,
              A, hASE.trans Finset.sdiff_subset, hAc, hmA, fun x hx => Finset.le_max' A x hx, hAC⟩
            exact ((Finset.mem_sdiff.mp hmSE).2 hmE).elim
          · exact Or.inr ⟨B, hBSE.trans Finset.sdiff_subset, hBc, hBC⟩

private theorem rationalTurns :
  let rationalDet (x y : ℚ → ℚ) (a b c : ℚ) : ℚ :=
    (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)
  ∀ (x y : ℚ → ℚ) {a b c d : ℚ} (_hab : x a < x b) (_hbc : x b < x c) (_hcd : x c < x d), (0 < rationalDet x y a b c → 0 < rationalDet x y b c d →
      0 < rationalDet x y a b d ∧ 0 < rationalDet x y a c d) ∧
    (¬ 0 < rationalDet x y a b c → ¬ 0 < rationalDet x y b c d →
      ¬ 0 < rationalDet x y a b d ∧ ¬ 0 < rationalDet x y a c d) := by
  classical
  intro rationalDet x y a b c d hab hbc hcd
  have id₁ : (x c - x b) * rationalDet x y a b d =
      (x d - x b) * rationalDet x y a b c + (x b - x a) * rationalDet x y b c d := by
    unfold rationalDet
    ring
  have id₂ : (x c - x b) * rationalDet x y a c d =
      (x d - x c) * rationalDet x y a b c + (x c - x a) * rationalDet x y b c d := by
    unfold rationalDet
    ring
  have hba := sub_pos.mpr hab
  have hcb := sub_pos.mpr hbc
  have hdc := sub_pos.mpr hcd
  have hdb := sub_pos.mpr (hbc.trans hcd)
  have hca := sub_pos.mpr (hab.trans hbc)
  constructor
  · intro hp hq
    constructor
    · apply (mul_pos_iff_of_pos_left hcb).mp
      rw [id₁]
      exact add_pos (mul_pos hdb hp) (mul_pos hba hq)
    · apply (mul_pos_iff_of_pos_left hcb).mp
      rw [id₂]
      exact add_pos (mul_pos hdc hp) (mul_pos hca hq)
  · intro hp hq
    have nonpos₁ : (x c - x b) * rationalDet x y a b d ≤ 0 := by
      rw [id₁]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hdb.le (le_of_not_gt hp))
        (mul_nonpos_of_nonneg_of_nonpos hba.le (le_of_not_gt hq))
    have nonpos₂ : (x c - x b) * rationalDet x y a c d ≤ 0 := by
      rw [id₂]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hdc.le (le_of_not_gt hp))
        (mul_nonpos_of_nonneg_of_nonpos hca.le (le_of_not_gt hq))
    exact ⟨fun h => (not_lt_of_ge nonpos₁) (mul_pos hcb h),
      fun h => (not_lt_of_ge nonpos₂) (mul_pos hcb h)⟩


private theorem sorted_three {α : Type*} [LinearOrder α] (R : α → α → α → Prop)
    (s12 : ∀ a b c, R b a c → R a b c) (s23 : ∀ a b c, R a c b → R a b c)
    (ord : ∀ a b c, a ≤ b → b ≤ c → R a b c) (a b c : α) : R a b c := by
  have first (i j k : α) (ij : i ≤ j) : R i j k := by
    rcases le_total j k with jk | kj
    · exact ord _ _ _ ij jk
    apply s23
    rcases le_total i k with ik | ki
    · exact ord _ _ _ ik kj
    exact s12 _ _ _ (ord _ _ _ ki ij)
  rcases le_total a b with ab | ba
  · exact first _ _ _ ab
  exact s12 _ _ _ (first _ _ _ ba)

private theorem sorted_four {α : Type*} [LinearOrder α] (R : α → α → α → α → Prop)
    (s12 : ∀ a b c d, R b a c d → R a b c d) (s23 : ∀ a b c d, R a c b d → R a b c d)
    (s34 : ∀ a b c d, R a b d c → R a b c d)
    (ord : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → R a b c d) (a b c d : α) : R a b c d := by
  have first (i j k l : α) (ij : i ≤ j) (jk : j ≤ k) : R i j k l := by
    rcases le_total k l with kl | lk
    · exact ord _ _ _ _ ij jk kl
    apply s34
    rcases le_total j l with jl | lj
    · exact ord _ _ _ _ ij jl lk
    apply s23
    rcases le_total i l with il | li
    · exact ord _ _ _ _ il lj jk
    exact s12 _ _ _ _ (ord _ _ _ _ li ij jk)
  exact sorted_three (fun i j k => R i j k d) (fun i j k => s12 i j k d)
    (fun i j k => s23 i j k d) (fun i j k => first i j k d) a b c

private theorem homogeneous_poly :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  ∀ (p : ℚ→ Point) (A : Finset ℚ) (side : Bool) (_all : ∀i∈A,∀j∈A,∀l∈A,i< j → j< l → if side then 0≤ det (p i) (p j) (p l) else det (p i) (p j) (p l)≤ 0), Poly (A.image p) := by
  classical
  intro Point det quad Poly p A side all
  have quad_swap12 : ∀ (p q r s : Point), quad q p r s = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.quad_swap12
  have quad_swap23 : ∀ (p q r s : Point), quad p r q s = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.quad_swap23
  have quad_swap34 : ∀ (p q r s : Point), quad p q s r = quad p q r s := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.quad_swap34
  classical
  let Q:=fun a b c d : ↥A => 0≤ quad (p a) (p b) (p c) (p d)
  have ordered (a b c d:↥A) (ab:a≤ b) (bc:b≤ c) (cd:c≤ d) : Q a b c d:=by
    rcases eq_or_lt_of_le ab with rfl|ab
    · simp [Q,quad,det,mul_comm]
    rcases eq_or_lt_of_le bc with rfl|bc
    · simp [Q,quad,det,mul_comm]
    rcases eq_or_lt_of_le cd with rfl|cd
    · simp [Q,quad,det,mul_comm]
    have x:=all a a.2 b b.2 c c.2 ab bc
    have y:=all a a.2 b b.2 d d.2 ab (bc.trans cd)
    have z:=all a a.2 c c.2 d d.2 (ab.trans bc) cd
    have t:=all b b.2 c c.2 d d.2 bc cd
    dsimp [Q,quad]
    cases side
    · simp only [Bool.false_eq_true,if_false] at x y z t
      rw [mul_assoc (_ * _) _ _]
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos x y) (mul_nonneg_of_nonpos_of_nonpos z t)
    · simp only [if_true] at x y z t
      exact mul_nonneg (mul_nonneg (mul_nonneg x y) z) t
  have total:=sorted_four Q
    (fun a b c d e=> by simpa only [Q,quad_swap12 (p a) (p b)] using e)
    (fun a b c d e=> by simpa only [Q,quad_swap23 (p a) (p b) (p c)] using e)
    (fun a b c d e=> by simpa only [Q,quad_swap34 (p a) (p b) (p c) (p d)] using e)
    ordered
  intro a ha b hb c hc d hd
  obtain ⟨i,im,rfl⟩:=mem_image.mp ha
  obtain ⟨j,jm,rfl⟩:=mem_image.mp hb
  obtain ⟨k,km,rfl⟩:=mem_image.mp hc
  obtain ⟨l,lm,rfl⟩:=mem_image.mp hd
  exact total ⟨i,im⟩ ⟨j,jm⟩ ⟨k,km⟩ ⟨l,lm⟩


private theorem crude_bound :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  ∀ {k : Nat} (_ks : 2≤ k) (S : Finset Point) (_avoids : Avoid k S), S.card≤(k+k-4).choose (k-2) := by
  classical
  intro Point det quad Poly Avoid k ks S avoids
  let shear (tangent : ℚ) (p:Point):Point := (p.1+tangent*p.2,p.2)
  let rationalDet (x y : ℚ → ℚ) (a b c : ℚ) : ℚ :=
    (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)
  have shear_inj : ∀ (tangent : ℚ), Function.Injective (shear tangent) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.shear_inj
  have shear_det : ∀ (tangent : ℚ) (a b c : Point), det (shear tangent a) (shear tangent b) (shear tangent c)=det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.shear_det
  have choose_shear : ∀ (S : Finset Point), ∃tangent:ℚ,Set.InjOn Prod.fst ((S.image (shear tangent)):Set Point) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.choose_shear
  have rationalTurns : ∀ (x y : ℚ → ℚ) {a b c d : ℚ} (_hab : x a < x b) (_hbc : x b < x c) (_hcd : x c < x d), (0 < rationalDet x y a b c → 0 < rationalDet x y b c d →
      0 < rationalDet x y a b d ∧ 0 < rationalDet x y a c d) ∧
    (¬ 0 < rationalDet x y a b c → ¬ 0 < rationalDet x y b c d →
      ¬ 0 < rationalDet x y a b d ∧ ¬ 0 < rationalDet x y a c d) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.rationalTurns
  have homogeneous_poly : ∀ (p : ℚ→ Point) (A : Finset ℚ) (side : Bool) (_all : ∀i∈A,∀j∈A,∀l∈A,i< j → j< l → if side then 0≤ det (p i) (p j) (p l) else det (p i) (p j) (p l)≤ 0), Poly (A.image p) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.homogeneous_poly
  classical
  obtain ⟨t,distinct⟩:=choose_shear S
  let xx:=fun p:Point=>(shear t p).1
  let I:=S.image xx
  have xs:Set.InjOn xx (S:Set Point):=fun _ ha _ hb eq=>shear_inj t
    (distinct (mem_image_of_mem (shear t) ha) (mem_image_of_mem (shear t) hb) eq)
  have count:I.card=S.card:=card_image_of_injOn xs
  let pt:=fun z:ℚ=>if hz:z∈I then Classical.choose (mem_image.mp hz) else (0,0)
  have loc (z:ℚ) (hz:z∈I):pt z∈S ∧ xx (pt z)=z:=by
    rw [show pt z=Classical.choose (mem_image.mp hz) by simp only [pt,dif_pos hz]]
    exact Classical.choose_spec (mem_image.mp hz)
  let yy:=fun u:ℚ=>(shear t (pt u)).2
  let C:=fun a b c:ℚ=>0< rationalDet id yy a b c
  have atP (z:ℚ) (hz:z∈I) : shear t (pt z)=(z,yy z):=Prod.ext (loc z hz).2 rfl
  have cmap (a b c:ℚ) (ha:a∈I) (hb:b∈I) (hc:c∈I) : C a b c ↔ 0< det (pt a) (pt b) (pt c) := by
    change 0< det (a,yy a) (b,yy b) (c,yy c) ↔ _
    rw [←atP a ha,←atP b hb,←atP c hc,shear_det]
  by_contra! excess
  have sz: (k+k-4).choose (k-2)< I.card:=by rw [count];exact excess
  have forbid (T:Finset ℚ) (sub:T⊆I) (size:T.card=k) (side:Bool) (co:
      ∀i∈T,∀j∈T,∀l∈T,i< j → j< l → if side then 0≤ det (pt i) (pt j) (pt l) else det (pt i) (pt j) (pt l)≤ 0) : False := by
    have inj:Set.InjOn pt (T:Set ℚ):=by
      intro i hi j hj eq
      rw [←(loc i (sub hi)).2,←(loc j (sub hj)).2,eq]
    exact avoids (T.image pt) (by intro z hz;obtain ⟨i,hi,rfl⟩:=mem_image.mp hz;exact (loc i (sub hi)).1)
      ((card_image_of_injOn inj).trans size) (homogeneous_poly pt T side co)
  rcases transitive_cup_cap C (fun ⦃a b c d⦄ ab bc cd=>(rationalTurns id yy ab bc cd).1)
    (fun ⦃a b c d⦄ ab bc cd=>(rationalTurns id yy ab bc cd).2)
    (k+k) k k rfl ks ks I sz with ⟨A,sA,ca,pa⟩|⟨B,sB,cb,pb⟩
  · exact forbid A sA ca true (fun i hi j hj l hl ij jl=>
      ((cmap i j l (sA hi) (sA hj) (sA hl)).mp (pa i hi j hj l hl ij jl)).le)
  · exact forbid B sB cb false (fun i hi j hj l hl ij jl=>le_of_not_gt (fun pos=>
      pb i hi j hj l hl ij jl ((cmap i j l (sB hi) (sB hj) (sB hl)).mpr pos)))


private theorem maximum_exists :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  ∀ {k : Nat} (_ks : 2≤ k) {S : Finset Point} (_gp : GP S) (_avoid : Avoid k S), ∃M:Finset Point,Largest k M ∧ S.card≤ M.card := by
  classical
  intro Point det quad Poly GP Avoid Largest k ks S gp avoid
  have crude_bound : ∀ {k : Nat} (_ks : 2≤ k) (S : Finset Point) (_avoids : Avoid k S), S.card≤(k+k-4).choose (k-2) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.crude_bound
  classical
  let nums:=(range ((k+k-4).choose (k-2)+1)).filter (fun n=>∃T:Finset Point,GP T ∧ Avoid k T ∧ T.card=n)
  have listed (T:Finset Point) (g:GP T) (a:Avoid k T) : T.card∈nums:=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (crude_bound ks T a)),⟨T,g,a,rfl⟩⟩
  have ne:nums.Nonempty:=⟨_,listed S gp avoid⟩
  let n:=nums.max' ne
  obtain ⟨M,mG,mA,sz⟩ := (mem_filter.mp (max'_mem nums ne)).2
  refine ⟨M,⟨mG,mA,?_⟩,?_⟩
  · intro T tG tA
    rw [sz]
    exact le_max' nums _ (listed T tG tA)
  · rw [sz]
    exact le_max' nums _ (listed S gp avoid)


private theorem difference :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let form (n:Point):RPoint→ₗ[ℝ] ℝ :=
    (n.1:ℝ) • LinearMap.fst ℝ ℝ ℝ+(n.2:ℝ) • LinearMap.snd ℝ ℝ ℝ
  ∀ (n r z : Point), form n (coords z)-form n (coords r)=(along n r z:ℝ) := by
  classical
  intro Point along RPoint coords form n r z
  change (n.1:ℝ)*(z.1:ℝ)+(n.2:ℝ)*(z.2:ℝ)-((n.1:ℝ)*(r.1:ℝ)+(n.2:ℝ)*(r.2:ℝ)) =
    ((n.1*(z.1-r.1)+n.2*(z.2-r.2):ℚ):ℝ)
  push_cast
  ring


private theorem physically_extreme :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  ∀ {S : Finset Point} {n r : Point} (_h : Exposes n S r), IsHull S r := by
  classical
  intro Point along norm2 Exposes RPoint coords IsHull S n r h
  let form (n:Point):RPoint→ₗ[ℝ] ℝ :=
    (n.1:ℝ) • LinearMap.fst ℝ ℝ ℝ+(n.2:ℝ) • LinearMap.snd ℝ ℝ ℝ
  have difference : ∀ (n r z : Point), form n (coords z)-form n (coords r)=(along n r z:ℝ) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.difference
  let H: Set RPoint:=(form n) ⁻¹' Set.Ioi (form n (coords r))
  have cv:Convex ℝ H:=(convex_Ioi _).linear_preimage _
  have sub:coords '' ((S.erase r):Set Point) ⊆ H := by
    rintro p ⟨z,hz,rfl⟩
    have m:=mem_erase.mp hz
    change form n (coords r)< form n (coords z)
    rw [←sub_pos,difference]
    exact_mod_cast h.2.2 z m.2 m.1
  intro inside
  exact (lt_irrefl _) (show form n (coords r)< form n (coords r) from convexHull_min sub cv inside)


open Set in
private theorem mem_vertices :
  let Point:=ℚ×ℚ
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  ∀ {S : Finset Point} {p : Point}, p∈vertices S ↔ p∈S ∧ IsHull S p := by
  classical
  intro Point RPoint coords IsHull vertices S p
  classical
  exact mem_filter


open Set in
private theorem coord_inj :
  let Point:=ℚ×ℚ
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  Function.Injective coords := by
  classical
  intro Point RPoint coords a b h
  have x:=congrArg Prod.fst h;have y:=congrArg Prod.snd h
  apply Prod.ext
  · exact_mod_cast (show (a.1:ℝ)=b.1 from x)
  · exact_mod_cast (show (a.2:ℝ)=b.2 from y)


open Set in
private theorem finite_carrier :
  let Point:=ℚ×ℚ
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let carrier (S:Finset Point):Set RPoint:=coords '' (S:Set Point)
  ∀ (S : Finset Point), (carrier S).Finite := by
  classical
  intro Point RPoint coords carrier S
  exact S.finite_toSet.image coords


open Set in
private theorem vertices_hull :
  let Point:=ℚ×ℚ
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  let carrier (S:Finset Point):Set RPoint:=coords '' (S:Set Point)
  let hull (S:Finset Point):Set RPoint:=convexHull ℝ (carrier S)
  ∀ (S : Finset Point), hull (vertices S)=hull S := by
  classical
  intro Point RPoint coords IsHull vertices carrier hull S
  have mem_vertices : ∀ {S : Finset Point} {p : Point}, p∈vertices S ↔ p∈S ∧ IsHull S p := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_vertices
  have coord_inj : Function.Injective coords := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.coord_inj
  have finite_carrier : ∀ (S : Finset Point), (carrier S).Finite := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.finite_carrier
  classical
  have sub:carrier (vertices S) ⊆ carrier S:=by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,(mem_vertices.mp hp).1,rfl⟩
  have extSub:(hull S).extremePoints ℝ ⊆ carrier (vertices S) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩:=extremePoints_convexHull_subset hz
    refine ⟨p,mem_vertices.mpr ⟨hp,?_⟩,rfl⟩
    have notIn:=((convex_convexHull ℝ (carrier S)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hz).2
    intro inside
    apply notIn
    apply (convexHull_mono (s:=carrier (S.erase p)) _ inside)
    rintro _ ⟨v,hv,rfl⟩
    have mem:=mem_erase.mp hv
    exact ⟨subset_convexHull ℝ (carrier S) ⟨v,mem.2,rfl⟩,
      fun e=>mem.1 (coord_inj (Set.mem_singleton_iff.mp e))⟩
  have compact:= (finite_carrier S).isCompact_convexHull ℝ
  have km:=closure_convexHull_extremePoints compact (convex_convexHull ℝ (carrier S))
  apply Set.Subset.antisymm (convexHull_mono sub)
  change convexHull ℝ (carrier S)⊆hull (vertices S)
  rw [←km]
  exact closure_minimal (convexHull_mono extSub) ((finite_carrier (vertices S)).isClosed_convexHull ℝ)


open Set in
private theorem separate_real :
  let Point:=ℚ×ℚ
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let measure (v:RPoint) (r z:Point) : ℝ :=
    v.1*((z.1:ℝ)-r.1)+v.2*((z.2:ℝ)-r.2)
  ∀ {S : Finset Point} {r : Point} (_hr : IsHull S r), ∃v:RPoint,∀z∈S,z≠r → 0< measure v r z := by
  classical
  intro Point RPoint coords IsHull measure S r hr
  let carrier (S:Finset Point):Set RPoint:=coords '' (S:Set Point)
  have finite_carrier : ∀ (S : Finset Point), (carrier S).Finite := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.finite_carrier
  have finite_:=finite_carrier (S.erase r)
  obtain ⟨f,u,below,above⟩:=geometric_hahn_banach_point_closed (convex_convexHull ℝ (carrier (S.erase r)))
    (finite_.isClosed_convexHull ℝ) hr
  let v:RPoint:=(f (1,0),f (0,1))
  have linear (p:RPoint):f p=v.1*p.1+v.2*p.2:=by
    have coord:p=p.1 • ((1,0):RPoint)+p.2 • ((0,1):RPoint):=by ext <;> simp
    calc
      f p=f (p.1 • ((1,0):RPoint)+p.2 • ((0,1):RPoint)):=congrArg f coord
      _=v.1*p.1+v.2*p.2:=by
        rw [map_add,map_smul,map_smul]
        change p.1*f (1,0)+p.2*f (0,1)=f (1,0)*p.1+f (0,1)*p.2
        ring
  refine ⟨v,?_⟩
  intro z hz zr
  have zIn:=subset_convexHull ℝ (carrier (S.erase r)) (show coords z∈carrier (S.erase r) from
    ⟨z,mem_erase.mpr ⟨zr,hz⟩,rfl⟩)
  have le : f (coords r)< f (coords z):=below.trans (above _ zIn)
  rw [linear,linear] at le
  dsimp [coords] at le
  dsimp [measure]
  linarith


open Set in
private theorem exposed_iff_extreme :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  ∀ {S : Finset Point} {r : Point} (_rm : r∈S) (_other : ∃z∈S,z≠r), (∃n:Point,Exposes n S r) ↔ IsHull S r := by
  classical
  intro Point along norm2 Exposes RPoint coords IsHull S r rm other
  let measure (v:RPoint) (r z:Point) : ℝ :=
    v.1*((z.1:ℝ)-r.1)+v.2*((z.2:ℝ)-r.2)
  have physically_extreme : ∀ {S : Finset Point} {n r : Point} (_h : Exposes n S r), IsHull S r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.physically_extreme
  have separate_real : ∀ {S : Finset Point} {r : Point} (_hr : IsHull S r), ∃v:RPoint,∀z∈S,z≠r → 0< measure v r z := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.separate_real
  classical
  constructor
  · rintro ⟨n,e⟩;exact physically_extreme e
  · intro hr
    obtain ⟨v,pv⟩:=separate_real hr
    let O:=⋂ z∈S.erase r, {u:RPoint | 0< measure u r z}
    have op:IsOpen O:=isOpen_biInter_finset (fun z _=>isOpen_lt continuous_const
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)))
    have memO (u:RPoint):u∈O ↔ ∀z∈S.erase r,0< measure u r z:=by simp [O]
    have dr:DenseRange coords:=(Rat.denseRange_cast : DenseRange (fun z:ℚ=>(z:ℝ))).prodMap
      (Rat.denseRange_cast : DenseRange (fun z:ℚ=>(z:ℝ)))
    have vv:v∈O := (memO v).mpr (fun z hz=>pv z (mem_erase.mp hz).2 (mem_erase.mp hz).1)
    obtain ⟨n,nn⟩:=dr.exists_mem_open op ⟨v,vv⟩
    have good (z:Point)(hz:z∈S)(ne:z≠r):0< along n r z:=by
      have raw:=((memO _).mp nn) z (mem_erase.mpr ⟨ne,hz⟩)
      dsimp [measure,coords] at raw
      unfold along
      exact_mod_cast raw
    obtain ⟨z,hz,zr⟩:=other
    have val:=good z hz zr
    have norm:0< norm2 n:=by
      unfold norm2
      by_contra! bad
      have nx:n.1=0:=by by_contra ne;nlinarith [sq_pos_of_ne_zero ne,sq_nonneg n.2]
      have ny:n.2=0:=by by_contra ne;nlinarith [sq_pos_of_ne_zero ne,sq_nonneg n.1]
      simp [along,nx,ny] at val
    exact ⟨n,norm,rm,good⟩


private theorem balance :
  let Mixed (a b c:ℚ):Prop :=
    ¬(0< a ∧ 0< b ∧ 0< c) ∧ ¬(a< 0 ∧ b< 0 ∧ c< 0)
  ∀ {a b c x y z : ℚ} (_hx : 0< x) (_hy : 0< y) (_hz : 0< z) (_eq : a*x+b*y+c*z=0), Mixed a b c := by
  classical
  intro Mixed a b c x y z hx hy hz eq
  constructor
  · rintro ⟨i,j,k⟩
    exact (add_pos (add_pos (mul_pos i hx) (mul_pos j hy)) (mul_pos k hz)).ne' eq
  · rintro ⟨i,j,k⟩
    exact (add_neg (add_neg (mul_neg_of_neg_of_pos i hx) (mul_neg_of_neg_of_pos j hy))
      (mul_neg_of_neg_of_pos k hz)).ne eq


private theorem even_sides :
  let Mixed (a b c:ℚ):Prop :=
    ¬(0< a ∧ 0< b ∧ 0< c) ∧ ¬(a< 0 ∧ b< 0 ∧ c< 0)
  ∀ (a b c d : ℚ) (_one : Mixed b c d) (_two : Mixed a c d) (_three : Mixed a b d) (_four : Mixed a b c), 0≤ a*b*c*d := by
  classical
  intro Mixed a b c d one two three four
  rw [mul_assoc (a*b) c d]
  rcases lt_trichotomy a 0 with an|rfl|ap <;>
    rcases lt_trichotomy b 0 with bn|rfl|bp <;>
    rcases lt_trichotomy c 0 with cn|rfl|cp <;>
    rcases lt_trichotomy d 0 with dn|rfl|dp
  all_goals first
    | positivity
    | exact False.elim (one.1 ⟨by assumption,by assumption,by assumption⟩)
    | exact False.elim (one.2 ⟨by assumption,by assumption,by assumption⟩)
    | exact False.elim (two.1 ⟨by assumption,by assumption,by assumption⟩)
    | exact False.elim (two.2 ⟨by assumption,by assumption,by assumption⟩)
    | exact False.elim (three.1 ⟨by assumption,by assumption,by assumption⟩)
    | exact False.elim (three.2 ⟨by assumption,by assumption,by assumption⟩)
    | exact False.elim (four.1 ⟨by assumption,by assumption,by assumption⟩)
    | exact False.elim (four.2 ⟨by assumption,by assumption,by assumption⟩)
    | apply mul_nonneg <;> first
        | exact (mul_pos (by assumption) (by assumption)).le
        | exact (mul_pos_of_neg_of_neg (by assumption) (by assumption)).le
    | apply mul_nonneg_of_nonpos_of_nonpos <;> first
        | exact (mul_neg_of_neg_of_pos (by assumption) (by assumption)).le
        | exact (mul_neg_of_pos_of_neg (by assumption) (by assumption)).le
    | simp


private theorem dependence :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  ∀ (a b c d n r : Point), det b c d*along n r a + (-det a c d)*along n r b +
      det a b d*along n r c + (-det a b c)*along n r d = 0 := by
  classical
  intro Point det along a b c d n r
  unfold det along
  ring


private theorem along_same :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  ∀ (n p : Point), along n p p=0 := by
  classical
  intro Point along n p
  simp [along]


private theorem vertices_polygon :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  ∀ (S : Finset Point) (_many : 2≤ S.card), Poly (vertices S) := by
  classical
  intro Point det quad Poly RPoint coords IsHull vertices S many
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let Mixed (a b c:ℚ):Prop :=
    ¬(0< a ∧ 0< b ∧ 0< c) ∧ ¬(a< 0 ∧ b< 0 ∧ c< 0)
  have mem_vertices : ∀ {S : Finset Point} {p : Point}, p∈vertices S ↔ p∈S ∧ IsHull S p := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_vertices
  have exposed_iff_extreme : ∀ {S : Finset Point} {r : Point} (_rm : r∈S) (_other : ∃z∈S,z≠r), (∃n:Point,Exposes n S r) ↔ IsHull S r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.exposed_iff_extreme
  have balance : ∀ {a b c x y z : ℚ} (_hx : 0< x) (_hy : 0< y) (_hz : 0< z) (_eq : a*x+b*y+c*z=0), Mixed a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.balance
  have even_sides : ∀ (a b c d : ℚ) (_one : Mixed b c d) (_two : Mixed a c d) (_three : Mixed a b d) (_four : Mixed a b c), 0≤ a*b*c*d := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.even_sides
  have dependence : ∀ (a b c d n r : Point), det b c d*along n r a + (-det a c d)*along n r b +
      det a b d*along n r c + (-det a b c)*along n r d = 0 := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.dependence
  have along_same : ∀ (n p : Point), along n p p=0 := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.along_same
  intro a ha b hb c hc d hd
  rcases eq_or_ne a b with rfl|ab
  · simp [quad,det,mul_comm]
  rcases eq_or_ne a c with rfl|ac
  · simp [quad,det,mul_comm]
  rcases eq_or_ne a d with rfl|ad
  · simp [quad,det,mul_comm]
  rcases eq_or_ne b c with rfl|bc
  · simp [quad,det,mul_comm]
  rcases eq_or_ne b d with rfl|bd
  · simp [quad,det,mul_comm]
  rcases eq_or_ne c d with rfl|cd
  · simp [quad,det,mul_comm]
  have ex {r:Point} (rm:r∈vertices S): ∃n,Exposes n S r :=
    (exposed_iff_extreme (mem_vertices.mp rm).1 (exists_mem_ne (s:=S) (by omega) r)).mpr (mem_vertices.mp rm).2
  have aa:=(mem_vertices.mp ha).1
  have bb:=(mem_vertices.mp hb).1
  have cc:=(mem_vertices.mp hc).1
  have dd:=(mem_vertices.mp hd).1
  obtain ⟨na,ea⟩:=ex ha
  obtain ⟨nb,eb⟩:=ex hb
  obtain ⟨nc,ec⟩:=ex hc
  obtain ⟨nd,ed⟩:=ex hd
  have m1:=balance (ea.2.2 b bb ab.symm) (ea.2.2 c cc ac.symm) (ea.2.2 d dd ad.symm)
    (by simpa only [along_same,mul_zero,zero_add,add_zero] using dependence a b c d na a)
  have m2:=balance (eb.2.2 a aa ab) (eb.2.2 c cc bc.symm) (eb.2.2 d dd bd.symm)
    (by simpa only [along_same,mul_zero,zero_add,add_zero] using dependence a b c d nb b)
  have m3:=balance (ec.2.2 a aa ac) (ec.2.2 b bb bc) (ec.2.2 d dd cd.symm)
    (by simpa only [along_same,mul_zero,zero_add,add_zero] using dependence a b c d nc c)
  have m4:=balance (ed.2.2 a aa ad) (ed.2.2 b bb bd) (ed.2.2 c cc cd)
    (by simpa only [along_same,mul_zero,zero_add,add_zero] using dependence a b c d nd d)
  have ok:=even_sides (det b c d) (-det a c d) (det a b d) (-det a b c) m1 m2 m3 m4
  calc
    0≤(det b c d)*(-det a c d)*(det a b d)*(-det a b c):=ok
    _=quad a b c d:=by unfold quad;ring


private theorem vertices_bound :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  ∀ {k : Nat} {S : Finset Point} (_many : 2≤ S.card) (_avoid : Avoid k S), (vertices S).card≤ k-1 := by
  classical
  intro Point det quad Poly Avoid RPoint coords IsHull vertices k S many avoid
  have mem_vertices : ∀ {S : Finset Point} {p : Point}, p∈vertices S ↔ p∈S ∧ IsHull S p := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_vertices
  have vertices_polygon : ∀ (S : Finset Point) (_many : 2≤ S.card), Poly (vertices S) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.vertices_polygon
  by_contra! large
  obtain ⟨T,tm,sz⟩:=exists_subset_card_eq (show k≤(vertices S).card by omega)
  apply avoid T (fun p hp=>(mem_vertices.mp (tm hp)).1) sz
  exact fun a ha b hb c hc d hd=>vertices_polygon S many a (tm ha) b (tm hb) c (tm hc) d (tm hd)


private theorem core_support :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  ∀ {k : Nat} {S : Finset Point} {r : Point} (_v : Witness k S r), ∃W⊆S,r∈W ∧ W.card≤ 2*k-3 ∧ ∀T:Finset Point,W⊆T → T⊆S → Witness k T r := by
  classical
  intro Point det quad Poly along cross norm2 Exposes angle Rooted Apart Witness k S r v
  classical
  obtain ⟨n,exp,U,V,u,w,sep⟩:=v
  have cp:=card_union_add_card_inter U V
  have nz:=card_pos.mpr (show (U∩V).Nonempty from ⟨r,mem_inter.mpr ⟨u.2.2.1,w.2.2.1⟩⟩)
  have m:=u.2.1;have j:=w.2.1
  refine ⟨U∪V,union_subset u.1 w.1,mem_union_left _ u.2.2.1,by omega,?_⟩
  intro T inT sub
  have uu:U⊆T:=(subset_union_left (s₂:=V)).trans inT
  have vv:V⊆T:=(subset_union_right (s₁:=U)).trans inT
  exact ⟨n,⟨exp.1,uu u.2.2.1,fun z hz nz=>exp.2.2 z (sub hz) nz⟩,U,V,⟨uu,u.2⟩,⟨vv,w.2⟩,sep⟩


private theorem preserve_vertex :
  let Point:=ℚ×ℚ
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  ∀ {T S : Finset Point} (_sub : T⊆S) {r : Point} (_rt : r∈T) (_hs : IsHull S r), r∈vertices T := by
  classical
  intro Point RPoint coords IsHull vertices T S sub r rt hs
  have mem_vertices : ∀ {S : Finset Point} {p : Point}, p∈vertices S ↔ p∈S ∧ IsHull S p := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_vertices
  apply mem_vertices.mpr
  refine ⟨rt,fun h=>hs ((convexHull_mono ?_) h)⟩
  rintro _ ⟨p,x,rfl⟩
  have pair:=mem_erase.mp x
  exact ⟨p,mem_erase.mpr ⟨pair.1,sub pair.2⟩,rfl⟩


private theorem selected_anchors :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  let Keeps (k:Nat) (S T A:Finset Point):Prop :=
    A⊆vertices T ∧ (∀r∈A,Witness k T r) ∧
    (∀a∈A,∀b∈A,Edge S a b → Edge T a b)
  ∀ {k N : Nat} {S A : Finset Point} (_ks : 3≤ k) (_maximal : Largest k S) (_large : 2≤ S.card) (_budget : A.card*(2*k-3)≤ N) (_many : N≤ S.card) (_anchors : A⊆vertices S), ∃T⊆S,T.card=N ∧ GP T ∧ Avoid k T ∧ Keeps k S T A := by
  classical
  intro Point det quad Poly GP Avoid Largest Edge along cross norm2 Exposes angle Rooted Apart Witness RPoint coords IsHull vertices Keeps k N S A ks maximal large budget many anchors
  have witness_at_exposed : ∀ {k : Nat} (_ks : 3≤ k) {S : Finset Point} (_m : Largest k S) {n r : Point} (_exp : Exposes n S r), Witness k S r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.witness_at_exposed
  have mem_vertices : ∀ {S : Finset Point} {p : Point}, p∈vertices S ↔ p∈S ∧ IsHull S p := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_vertices
  have exposed_iff_extreme : ∀ {S : Finset Point} {r : Point} (_rm : r∈S) (_other : ∃z∈S,z≠r), (∃n:Point,Exposes n S r) ↔ IsHull S r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.exposed_iff_extreme
  have core_support : ∀ {k : Nat} {S : Finset Point} {r : Point} (_v : Witness k S r), ∃W⊆S,r∈W ∧ W.card≤ 2*k-3 ∧ ∀T:Finset Point,W⊆T → T⊆S → Witness k T r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.core_support
  have preserve_vertex : ∀ {T S : Finset Point} (_sub : T⊆S) {r : Point} (_rt : r∈T) (_hs : IsHull S r), r∈vertices T := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.preserve_vertex
  classical
  have cert (r:Point) (hr:r∈A) : ∃W⊆S,r∈W ∧ W.card≤ 2*k-3 ∧
      ∀T:Finset Point,W⊆T → T⊆S → Witness k T r := by
    obtain ⟨member,extreme⟩:=mem_vertices.mp (anchors hr)
    obtain ⟨n,exposes⟩:=(exposed_iff_extreme member (exists_mem_ne (s:=S) (by omega) r)).mpr extreme
    exact core_support (witness_at_exposed ks maximal exposes)
  let C (r:Point):Finset Point:=if h:r∈A then Classical.choose (cert r h) else ∅
  have old (r:Point) (hr:r∈A) : C r⊆S ∧ r∈C r ∧ (C r).card≤ 2*k-3 ∧
      ∀T:Finset Point,C r⊆T → T⊆S → Witness k T r:=by
    simp only [C,dif_pos hr]
    exact Classical.choose_spec (cert r hr)
  let W:=A.biUnion C
  have sub:W⊆S:=by
    intro z hz
    obtain ⟨r,hr,here⟩:=mem_biUnion.mp hz
    exact (old r hr).1 here
  have within:W.card≤ N:=(card_biUnion_le_card_mul A C (2*k-3) (fun r hr=>(old r hr).2.2.1)).trans budget
  obtain ⟨T,wt,ts,ct⟩:=exists_subsuperset_card_eq sub within many
  have core {r:Point} (hr:r∈A) : C r⊆T:=fun z hz=>wt (mem_biUnion.mpr ⟨r,hr,hz⟩)
  have roots:A⊆T:=fun r hr=>core hr ((old r hr).2.1)
  refine ⟨T,ts,ct,fun x hx y hy z hz=>maximal.1 x (ts hx) y (ts hy) z (ts hz),
    fun U us=>maximal.2.1 U (us.trans ts),?_,?_,?_⟩
  · intro r hr
    exact preserve_vertex ts (roots hr) (mem_vertices.mp (anchors hr)).2
  · intro r hr
    exact (old r hr).2.2.2 T (core hr) ts
  · intro a ha b hb edge
    exact ⟨roots ha,roots hb,edge.2.2.1,fun z hz=>edge.2.2.2 z (ts hz)⟩


private theorem hull_mono :
  let Point:=ℚ×ℚ
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let carrier (S:Finset Point):Set RPoint:=coords '' (S:Set Point)
  let hull (S:Finset Point):Set RPoint:=convexHull ℝ (carrier S)
  ∀ {S T : Finset Point} (_sub : S⊆T), hull S⊆hull T := by
  classical
  intro Point RPoint coords carrier hull S T sub
  exact convexHull_mono (by rintro _ ⟨z,hz,rfl⟩;exact ⟨z,sub hz,rfl⟩)


private theorem retains_hull :
  let Point:=ℚ×ℚ
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  let carrier (S:Finset Point):Set RPoint:=coords '' (S:Set Point)
  let hull (S:Finset Point):Set RPoint:=convexHull ℝ (carrier S)
  ∀ {S T : Finset Point} (_sub : T⊆S) (_kept : vertices S⊆T), hull T=hull S ∧ vertices T=vertices S := by
  classical
  intro Point RPoint coords IsHull vertices carrier hull S T sub kept
  have mem_vertices : ∀ {S : Finset Point} {p : Point}, p∈vertices S ↔ p∈S ∧ IsHull S p := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_vertices
  have vertices_hull : ∀ (S : Finset Point), hull (vertices S)=hull S := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.vertices_hull
  have preserve_vertex : ∀ {T S : Finset Point} (_sub : T⊆S) {r : Point} (_rt : r∈T) (_hs : IsHull S r), r∈vertices T := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.preserve_vertex
  have hull_mono : ∀ {S T : Finset Point} (_sub : S⊆T), hull S⊆hull T := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.hull_mono
  classical
  have state:hull T=hull S:=Set.Subset.antisymm (hull_mono sub)
    (by rw [←vertices_hull S];exact hull_mono kept)
  refine ⟨state,Subset.antisymm ?_ ?_⟩
  · intro r rt
    by_contra no
    have v:=(mem_vertices.mp rt)
    have cover:vertices S⊆T.erase r:=by
      intro p hp
      exact mem_erase.mpr ⟨fun eq=>no (eq ▸ hp),kept hp⟩
    apply v.2
    apply hull_mono cover
    rw [vertices_hull]
    exact subset_convexHull ℝ (carrier S) ⟨r,sub v.1,rfl⟩
  · intro r old
    exact preserve_vertex sub (kept old) (mem_vertices.mp old).2


private theorem double_budget {a b n:Nat} (base:a≤ n+1) (step:b+1≤ 2*a) : b≤ n*2+1:=by omega

private theorem tail_capacity (m:Nat) : (m+8)*(2*m+15) ≤ 2^(m+7)+1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have double:(m+1+8)*(2*(m+1)+15)+1≤ 2*((m+8)*(2*m+15)):=by nlinarith
    rw [show m+1+7=(m+7)+1 by omega,pow_succ]
    exact double_budget ih double

private theorem all_budget {k:Nat} (ks:9≤ k) : (k-1)*(2*k-3)≤ 2^(k-2)+1:=by
  have h:=tail_capacity (k-9)
  rwa [show k-9+8=k-1 by omega,show 2*(k-9)+15=2*k-3 by omega,show k-9+7=k-2 by omega] at h

private theorem eight_chosen :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  let Keeps (k:Nat) (S T A:Finset Point):Prop :=
    A⊆vertices T ∧ (∀r∈A,Witness k T r) ∧
    (∀a∈A,∀b∈A,Edge S a b → Edge T a b)
  ∀ {S A : Finset Point} (_maximal : Largest 8 S) (_many : 65≤ S.card) (_anchors : A⊆vertices S) (_count : A.card≤ 5), ∃T⊆S,T.card=65 ∧ GP T ∧ Avoid 8 T ∧ Keeps 8 S T A := by
  classical
  intro Point det quad Poly GP Avoid Largest Edge along cross norm2 Exposes angle Rooted Apart Witness RPoint coords IsHull vertices Keeps S A maximal many anchors count
  have selected_anchors : ∀ {k N : Nat} {S A : Finset Point} (_ks : 3≤ k) (_maximal : Largest k S) (_large : 2≤ S.card) (_budget : A.card*(2*k-3)≤ N) (_many : N≤ S.card) (_anchors : A⊆vertices S), ∃T⊆S,T.card=N ∧ GP T ∧ Avoid k T ∧ Keeps k S T A := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.selected_anchors
  apply selected_anchors (by decide) maximal (by omega) _ many anchors
  change A.card*13≤ 65
  omega


private theorem intrinsic_eight_maximum :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  let EightReady (T:Finset Point):Prop :=
    ∃A⊆vertices T,A.card=min 5 (vertices T).card ∧ (∀r∈A,Witness 8 T r) ∧
      ∃a∈A,∃b∈A,∃c∈A,Ears T a b c
  ∀ {S : Finset Point} (_largest : Largest 8 S) (_big : 65≤ S.card), ∃T⊆S,T.card=65 ∧ GP T ∧ Avoid 8 T ∧ EightReady T := by
  classical
  intro Point det quad Poly GP Avoid Largest Edge Ears along cross norm2 Exposes angle Rooted Apart Witness RPoint coords IsHull vertices EightReady S largest big
  let carrier (S:Finset Point):Set RPoint:=coords '' (S:Set Point)
  let hull (S:Finset Point):Set RPoint:=convexHull ℝ (carrier S)
  let Keeps (k:Nat) (S T A:Finset Point):Prop :=
    A⊆vertices T ∧ (∀r∈A,Witness k T r) ∧
    (∀a∈A,∀b∈A,Edge S a b → Edge T a b)
  have edge_exposes : ∀ {S : Finset Point} {a b : Point} (_edge : Edge S a b), (∃n,Exposes n S a) ∧ (∃n,Exposes n S b) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.edge_exposes
  have consecutive_general : ∀ {S : Finset Point} (_n : 3≤ S.card) (_gp : GP S), ∃a b c:Point,Ears S a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.consecutive_general
  have physically_extreme : ∀ {S : Finset Point} {n r : Point} (_h : Exposes n S r), IsHull S r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.physically_extreme
  have mem_vertices : ∀ {S : Finset Point} {p : Point}, p∈vertices S ↔ p∈S ∧ IsHull S p := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_vertices
  have retains_hull : ∀ {S T : Finset Point} (_sub : T⊆S) (_kept : vertices S⊆T), hull T=hull S ∧ vertices T=vertices S := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.retains_hull
  have eight_chosen : ∀ {S A : Finset Point} (_maximal : Largest 8 S) (_many : 65≤ S.card) (_anchors : A⊆vertices S) (_count : A.card≤ 5), ∃T⊆S,T.card=65 ∧ GP T ∧ Avoid 8 T ∧ Keeps 8 S T A := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.eight_chosen
  classical
  obtain ⟨a,b,c,ears⟩:=consecutive_general (by omega) largest.1
  obtain ⟨⟨na,ea⟩,⟨nb,eb⟩⟩:=edge_exposes ears.2.1
  obtain ⟨nc,ec⟩:=(edge_exposes ears.2.2).2
  let R:Finset Point:={a,b,c}
  have rv:R⊆vertices S:=by
    intro x hx
    simp only [R,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact mem_vertices.mpr ⟨ea.2.1,physically_extreme ea⟩
    · exact mem_vertices.mpr ⟨eb.2.1,physically_extreme eb⟩
    · exact mem_vertices.mpr ⟨ec.2.1,physically_extreme ec⟩
  have small:R.card≤ 5:=by
    dsimp [R]
    have u:=card_insert_le a ({b,c}:Finset Point)
    have v:=card_insert_le b ({c}:Finset Point)
    simp only [card_singleton] at v
    omega
  obtain ⟨A,ra,av,ct⟩:=exists_subsuperset_card_eq rv (le_min small (card_le_card rv)) (min_le_right 5 _)
  have fit:A.card≤ 5:=ct ▸ min_le_left _ _
  obtain ⟨T,ts,size,tg,ta,keep⟩:=eight_chosen largest big av fit
  have equal:A.card=min 5 (vertices T).card:=by
    rcases le_total 5 (vertices S).card with lots|few
    · rw [min_eq_left lots] at ct
      have enough:=card_le_card keep.1
      rw [ct] at enough
      rw [ct,min_eq_left enough]
    · rw [min_eq_right few] at ct
      have all:A=vertices S:=eq_of_subset_of_card_le av ct.ge
      have same:vertices T=vertices S:=(retains_hull ts (by
        intro v hv
        exact (mem_vertices.mp (keep.1 (all ▸ hv))).1)).2
      rw [same,min_eq_right few,ct]
  have ar:a∈A:=ra (by simp [R])
  have br:b∈A:=ra (by simp [R])
  have cr:c∈A:=ra (by simp [R])
  exact ⟨T,ts,size,tg,ta,A,keep.1,equal,keep.2.1,
    a,ar,b,br,c,cr,ears.1,keep.2.2 a ar b br ears.2.1,keep.2.2 b br c cr ears.2.2⟩


private theorem angle_iff_sign :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  ∀ {n r x y : Point} (_normal : 0< norm2 n) (_hx : 0< along n r x) (_hy : 0< along n r y), angle n r x≤ angle n r y ↔ 0≤ det r x y := by
  classical
  intro Point det along cross norm2 angle n r x y normal hx hy
  unfold angle
  rw [div_le_div_iff₀ hx hy,←sub_nonneg]
  have identity:
      cross n r y*along n r x-cross n r x*along n r y=norm2 n*det r x y := by
    unfold cross along norm2 det
    ring
  rw [identity,mul_nonneg_iff_of_pos_left normal]


private theorem witness_iff_sign :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let OrderedPair (r:Point) (U V:Finset Point) : Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → 0≤ det r x y
  ∀ {k : Nat} {S : Finset Point} {r : Point} (_rm : r∈S) (_other : ∃z∈S,z≠r), Witness k S r ↔ IsHull S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ OrderedPair r U V := by
  classical
  intro Point det quad Poly along cross norm2 Exposes angle Rooted Apart Witness RPoint coords IsHull OrderedPair k S r rm other
  have physically_extreme : ∀ {S : Finset Point} {n r : Point} (_h : Exposes n S r), IsHull S r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.physically_extreme
  have exposed_iff_extreme : ∀ {S : Finset Point} {r : Point} (_rm : r∈S) (_other : ∃z∈S,z≠r), (∃n:Point,Exposes n S r) ↔ IsHull S r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.exposed_iff_extreme
  have angle_iff_sign : ∀ {n r x y : Point} (_normal : 0< norm2 n) (_hx : 0< along n r x) (_hy : 0< along n r y), angle n r x≤ angle n r y ↔ 0≤ det r x y := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.angle_iff_sign
  constructor
  · rintro ⟨n,ex,U,V,u,v,sep⟩
    refine ⟨physically_extreme ex,U,V,u,v,?_⟩
    intro x hx xr y hy yr
    exact (angle_iff_sign ex.1 (ex.2.2 x (u.1 hx) xr) (ex.2.2 y (v.1 hy) yr)).mp (sep x hx xr y hy yr)
  · rintro ⟨trueHull,U,V,u,v,gap⟩
    obtain ⟨n,ex⟩:=(exposed_iff_extreme rm other).mpr trueHull
    refine ⟨n,ex,U,V,u,v,?_⟩
    intro x hx xr y hy yr
    exact (angle_iff_sign ex.1 (ex.2.2 x (u.1 hx) xr) (ex.2.2 y (v.1 hy) yr)).mpr (gap x hx xr y hy yr)


private theorem grow_witness :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  ∀ {k : Nat} {C T : Finset Point} {r : Point} (_sub : C⊆T) (_old : Witness k C r) (_extreme : IsHull T r) (_large : 2≤ T.card), Witness k T r := by
  classical
  intro Point det quad Poly along cross norm2 Exposes angle Rooted Apart Witness RPoint coords IsHull k C T r sub old extreme large
  let OrderedPair (r:Point) (U V:Finset Point) : Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → 0≤ det r x y
  have angle_iff_sign : ∀ {n r x y : Point} (_normal : 0< norm2 n) (_hx : 0< along n r x) (_hy : 0< along n r y), angle n r x≤ angle n r y ↔ 0≤ det r x y := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.angle_iff_sign
  have witness_iff_sign : ∀ {k : Nat} {S : Finset Point} {r : Point} (_rm : r∈S) (_other : ∃z∈S,z≠r), Witness k S r ↔ IsHull S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ OrderedPair r U V := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.witness_iff_sign
  obtain ⟨n,ex,U,V,u,v,sep⟩:=old
  apply (witness_iff_sign (sub ex.2.1) (exists_mem_ne (s:=T) (by omega) r)).mpr
  refine ⟨extreme,U,V,⟨u.1.trans sub,u.2⟩,⟨v.1.trans sub,v.2⟩,?_⟩
  intro x hx xr y hy yr
  exact (angle_iff_sign ex.1 (ex.2.2 x (u.1 hx) xr) (ex.2.2 y (v.1 hy) yr)).mp (sep x hx xr y hy yr)


private theorem selected_with_reserved :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  let Keeps (k:Nat) (S T A:Finset Point):Prop :=
    A⊆vertices T ∧ (∀r∈A,Witness k T r) ∧
    (∀a∈A,∀b∈A,Edge S a b → Edge T a b)
  ∀ {k N : Nat} {S A B : Finset Point} (_ks : 3≤ k) (_maximal : Largest k S) (_n : 2≤ N) (_many : N≤ S.card) (_anchors : A⊆vertices S) (_reserve : B⊆S) (_room : B.card+A.card*(2*k-3)≤ N), ∃T⊆S,T.card=N ∧ GP T ∧ Avoid k T ∧ B⊆T ∧ Keeps k S T A := by
  classical
  intro Point det quad Poly GP Avoid Largest Edge along cross norm2 Exposes angle Rooted Apart Witness RPoint coords IsHull vertices Keeps k N S A B ks maximal n many anchors reserve room
  have mem_vertices : ∀ {S : Finset Point} {p : Point}, p∈vertices S ↔ p∈S ∧ IsHull S p := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_vertices
  have preserve_vertex : ∀ {T S : Finset Point} (_sub : T⊆S) {r : Point} (_rt : r∈T) (_hs : IsHull S r), r∈vertices T := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.preserve_vertex
  have selected_anchors : ∀ {k N : Nat} {S A : Finset Point} (_ks : 3≤ k) (_maximal : Largest k S) (_large : 2≤ S.card) (_budget : A.card*(2*k-3)≤ N) (_many : N≤ S.card) (_anchors : A⊆vertices S), ∃T⊆S,T.card=N ∧ GP T ∧ Avoid k T ∧ Keeps k S T A := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.selected_anchors
  have grow_witness : ∀ {k : Nat} {C T : Finset Point} {r : Point} (_sub : C⊆T) (_old : Witness k C r) (_extreme : IsHull T r) (_large : 2≤ T.card), Witness k T r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.grow_witness
  classical
  let base:=A.card*(2*k-3)
  have cap:base≤ S.card:=by dsimp [base];omega
  obtain ⟨C,cs,ct,_,_,keep⟩:=selected_anchors ks maximal (n.trans many) (le_rfl (a:=base)) cap anchors
  have lim:(B∪C).card≤ N:=(card_union_le B C).trans (by simpa only [ct,base] using room)
  obtain ⟨T,core,ts,sz⟩:=exists_subsuperset_card_eq (union_subset reserve cs) lim many
  have cT:C⊆T:=subset_union_right.trans core
  have roots:A⊆T:=fun r hr=>cT (mem_vertices.mp (keep.1 hr)).1
  have gr:A⊆vertices T:=fun r hr=>preserve_vertex ts (roots hr) (mem_vertices.mp (anchors hr)).2
  refine ⟨T,ts,sz,fun x hx y hy z hz=>maximal.1 x (ts hx) y (ts hy) z (ts hz),
    fun U uT=>maximal.2.1 U (uT.trans ts),subset_union_left.trans core,gr,?_,?_⟩
  · intro r hr
    exact grow_witness cT (keep.2.1 r hr) (mem_vertices.mp (gr hr)).2 (sz ▸ n)
  · intro a ha b hb edge
    exact ⟨roots ha,roots hb,edge.2.2.1,fun z hz=>edge.2.2.2 z (ts hz)⟩


private theorem shared_polygon_after_replacement :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Near (S:Finset Point) (r n:Point) (t:ℚ) (q:Point) : Prop :=
    q∉S ∧ GP (insert q S) ∧
    (∀a∈S,∀b∈S,a≠b → a≠r → b≠r → 0< det a b r*det a b q) ∧
    (∀z∈S,z≠r → (0< det r z q ↔ t< angle n r z)) ∧
    (∀z∈S,z≠r → det r z q≠0)
  let UniformRay (n r:Point) (t:ℚ) (U:Finset Point) : Prop :=
    ∀a∈U,a≠r → ∀b∈U,b≠r → (t< angle n r a ↔ t< angle n r b)
  ∀ {k : Nat} {M : Finset Point} {drop p q p' n₁ n₂ : Point} {t₁ t₂ : ℚ} (_maximal : Largest k M) (_member : drop∈M) (_pOld : p∈M.erase drop) (_qOld : q∈M.erase drop) (_near : Near (M.erase drop) p n₁ t₁ p') (_safe : Avoid k (insert p' (M.erase drop))) (_qExposed : Exposes n₂ (insert p' (M.erase drop)) q) (_generic : ∀z∈insert p' (M.erase drop),z≠q → angle n₂ q z≠t₂) (_sameSide : (t₂< angle n₂ q p') ↔ t₂< angle n₂ q p) (_freed : ∀T:Finset Point,Rooted k (M.erase drop) q T → ¬UniformRay n₂ q t₂ T), ∃U⊆M.erase drop,U.card+2=k ∧ p∈U ∧ q∈U ∧ Poly U ∧ UniformRay n₁ p t₁ U ∧ UniformRay n₂ q t₂ U := by
  classical
  intro Point det quad Poly GP Avoid Largest along cross norm2 Exposes angle Rooted Near UniformRay k M drop p q p' n₁ n₂ t₁ t₂ maximal member pOld qOld near safe qExposed generic sameSide freed
  let Faces (p : Point) (S : Finset Point) : Prop :=
    ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, 0 ≤ quad p q r s
  have poly_insert : ∀ (p : Point) (S : Finset Point), Poly (insert p S) ↔ Poly S ∧ Faces p S := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.poly_insert
  have poly_subset : ∀ {A B : Finset Point} (_poly : Poly B) (_sub : A⊆B), Poly A := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.poly_subset
  have transfer_face : ∀ {S U : Finset Point} {r n q : Point} {t : ℚ} (_gp : GP S) (_sub : U⊆S) (_nr : r∉U) (_near : Near S r n t q) (_upper : Faces q U), Faces r U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.transfer_face
  have forced_uniform : ∀ {S U : Finset Point} {r n q : Point} {t : ℚ} (_near : Near S r n t q) (_sub : U⊆S) (_rU : r∈U) (_poly : Poly (insert q U)) (a : Point) (_ha : a∈U) (_ar : a≠r) (b : Point) (_hb : b∈U) (_br : b≠r), t< angle n r a ↔ t< angle n r b := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.forced_uniform
  have every_split : ∀ {S : Finset Point} {r n : Point} {t : ℚ} {k : Nat} (_maximal : Largest k S) (_expose : Exposes n S r) (_off : ∀z∈S,z≠r → angle n r z≠t), ∃U:Finset Point, Rooted k S r U ∧ ∀a∈U,a≠r → ∀b∈U,b≠r → (t< angle n r a ↔ t< angle n r b) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.every_split
  classical
  let S:=M.erase drop
  let N:=insert p' S
  have sz:N.card=M.card:=by dsimp [N,S];rw [card_insert_of_notMem near.1,card_erase_add_one member]
  have next:Largest k N:=⟨near.2.1,safe,fun T gp av=>sz ▸ maximal.2.2 T gp av⟩
  obtain ⟨W,root,cut⟩:=every_split next qExposed generic
  have wsub:W⊆N:=root.1
  have pnew:p'∈W:=by
    by_contra absent
    have old:W⊆S:=fun z hz=>(mem_insert.mp (wsub hz)).resolve_left (fun e=>absent (e ▸ hz))
    exact freed W ⟨old,root.2⟩ cut
  let U:=W.erase p'
  have replace:insert p' U=W:=insert_erase pnew
  have orig:U⊆S:=fun z hz=>(mem_insert.mp (wsub (mem_of_mem_erase hz))).resolve_left (mem_erase.mp hz).1
  have small:U.card+2=k:=by
    have c:=card_erase_add_one pnew
    have w:=root.2.1
    dsimp [U]
    omega
  have oldGP:GP S:=fun a ha b hb c hc=>maximal.1 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  have wpoly:Poly (insert p' U):=replace ▸ root.2.2.2
  have up:Poly U:=poly_subset root.2.2.2 (erase_subset p' W)
  have qne:q≠p':=fun e=>near.1 (e ▸ qOld)
  have qU:q∈U:=mem_erase.mpr ⟨qne,root.2.2.1⟩
  have atP:p∈U:=by
    by_contra missing
    have pS:p∈S:=pOld
    have candidate:Rooted k S q (insert p U):=⟨insert_subset pS orig,
      by rw [card_insert_of_notMem missing];omega,mem_insert_of_mem qU,
      (poly_insert p U).mpr ⟨up,transfer_face oldGP orig missing near ((poly_insert p' U).mp wpoly).2⟩⟩
    apply freed _ candidate
    intro a ha aq b hb bq
    rcases mem_insert.mp ha with rfl|am <;> rcases mem_insert.mp hb with rfl|bm
    · exact Iff.rfl
    · exact sameSide.symm.trans (cut p' pnew qne.symm b (mem_of_mem_erase bm) bq)
    · exact (cut a (mem_of_mem_erase am) aq p' pnew qne.symm).trans sameSide
    · exact cut a (mem_of_mem_erase am) aq b (mem_of_mem_erase bm) bq
  exact ⟨U,orig,small,atP,qU,up,forced_uniform near orig atP wpoly,
    fun a ha aq b hb bq=>cut a (mem_of_mem_erase ha) aq b (mem_of_mem_erase hb) bq⟩


private theorem mix_line :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let mix (s:ℚ) (p q:Point):Point:=((1-s)*p.1+s*q.1,(1-s)*p.2+s*q.2)
  ∀ (s : ℚ) (a b p q : Point), det a b (mix s p q)=(1-s)*det a b p+s*det a b q := by
  classical
  intro Point det mix s a b p q
  unfold det mix;dsimp;ring


private theorem mix_along :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let mix (s:ℚ) (p q:Point):Point:=((1-s)*p.1+s*q.1,(1-s)*p.2+s*q.2)
  ∀ (s : ℚ) (n r p q : Point), along n r (mix s p q)=(1-s)*along n r p+s*along n r q := by
  classical
  intro Point along mix s n r p q
  unfold along mix;dsimp;ring


private theorem mix_cross :
  let Point:=ℚ×ℚ
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let mix (s:ℚ) (p q:Point):Point:=((1-s)*p.1+s*q.1,(1-s)*p.2+s*q.2)
  ∀ (s : ℚ) (n r p q : Point), cross n r (mix s p q)=(1-s)*cross n r p+s*cross n r q := by
  classical
  intro Point cross mix s n r p q
  unfold cross mix;dsimp;ring


private theorem fresh_general :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  ∀ {S : Finset Point} {q : Point} (_gp : GP S) (_new_ : ∀a∈S,∀b∈S,a≠b → det a b q≠0), GP (insert q S) := by
  classical
  intro Point det GP S q gp new_
  have det_flip : ∀ (a b c : Point), det b a c = -det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_flip
  have det_rotate : ∀ (a b c : Point), det c a b = det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_rotate
  intro a ha b hb c hc ab ac bc
  rcases mem_insert.mp ha with rfl|ao
  · have bo: b∈S:=(mem_insert.mp hb).resolve_left ab.symm
    have co: c∈S:=(mem_insert.mp hc).resolve_left ac.symm
    rw [det_rotate]
    exact new_ b bo c co bc
  rcases mem_insert.mp hb with rfl|bo
  · have co: c∈S:=(mem_insert.mp hc).resolve_left bc.symm
    rw [det_flip,det_rotate]
    exact neg_ne_zero.mpr (new_ a ao c co ac)
  rcases mem_insert.mp hc with rfl|co
  · exact new_ a ao b bo ab
  · exact gp a ao b bo c co ab ac bc


private theorem shrink_near :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Near (S:Finset Point) (r n:Point) (t:ℚ) (q:Point) : Prop :=
    q∉S ∧ GP (insert q S) ∧
    (∀a∈S,∀b∈S,a≠b → a≠r → b≠r → 0< det a b r*det a b q) ∧
    (∀z∈S,z≠r → (0< det r z q ↔ t< angle n r z)) ∧
    (∀z∈S,z≠r → det r z q≠0)
  let mix (s:ℚ) (p q:Point):Point:=((1-s)*p.1+s*q.1,(1-s)*p.2+s*q.2)
  ∀ {S : Finset Point} {r n q : Point} {t s : ℚ} (_old : GP S) (_rm : r∈S) (_near : Near S r n t q) (_pos : 0< s) (_one : s≤ 1), Near S r n t (mix s r q) := by
  classical
  intro Point det GP along cross angle Near mix S r n q t s old rm near pos one
  have det_flip : ∀ (a b c : Point), det b a c = -det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_flip
  have mix_line : ∀ (s : ℚ) (a b p q : Point), det a b (mix s p q)=(1-s)*det a b p+s*det a b q := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mix_line
  have fresh_general : ∀ {S : Finset Point} {q : Point} (_gp : GP S) (_new_ : ∀a∈S,∀b∈S,a≠b → det a b q≠0), GP (insert q S) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.fresh_general
  let z:=mix s r q
  have through (a:Point):det r a z=s*det r a q:=by rw [show z=mix s r q from rfl,mix_line];simp [det,mul_comm]
  have atR:z≠r:=by
    intro eq
    have equal:q=r:=by
      have u:=congrArg Prod.fst eq
      have v:=congrArg Prod.snd eq
      change (1-s)*r.1+s*q.1=r.1 at u
      change (1-s)*r.2+s*q.2=r.2 at v
      apply Prod.ext
      · apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (show s*(q.1-r.1)=0 by linarith)).resolve_left pos.ne'
      · apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (show s*(q.2-r.2)=0 by linarith)).resolve_left pos.ne'
    exact near.1 (equal ▸ rm)
  have nz (a:Point)(am:a∈S)(ar:a≠r):det r a z≠0:=by
    rw [through]
    exact mul_ne_zero pos.ne' (near.2.2.2.2 a am ar)
  have notMem:z∉S:=fun m => (nz z m atR) (by simp [det,mul_comm])
  have fixed (a:Point)(am:a∈S)(b:Point)(bm:b∈S)(ab:a≠b)(ar:a≠r)(br:b≠r):0< det a b r*det a b z:=by
    have first:0≤(1-s)*(det a b r)^2:=mul_nonneg (by linarith) (sq_nonneg _)
    have second:=mul_pos pos (near.2.2.1 a am b bm ab ar br)
    change 0< det a b r*det a b (mix s r q)
    rw [mix_line]
    calc
      0 < (1-s)*(det a b r)^2+s*(det a b r*det a b q):=add_pos_of_nonneg_of_pos first second
      _ = _:=by ring
  have newGP:GP (insert z S):=fresh_general old (by
    intro a ha b hb ab
    rcases eq_or_ne a r with rfl|ar
    · exact nz b hb ab.symm
    rcases eq_or_ne b r with rfl|br
    · rw [det_flip]
      exact neg_ne_zero.mpr (nz a ha ar)
    · exact fun e=>(fixed a ha b hb ab ar br).ne' (by rw [e,mul_zero]))
  refine ⟨notMem,newGP,fixed,?_,nz⟩
  intro p pm pr
  change 0< det r p z ↔ _
  rw [through,mul_pos_iff_of_pos_left pos,near.2.2.2.1 p pm pr]


private theorem positive_near_zero (a b:ℚ) (pos:0< a) :
    ∃e:ℚ,0< e ∧ ∀s:ℚ,0< s → s≤ e → 0<(1-s)*a+s*b := by
  by_cases ord:a≤ b
  · refine ⟨1,by decide,?_⟩
    intro s sp _
    have :=mul_nonneg sp.le (sub_nonneg.mpr ord)
    linarith
  · have den:0< a-b:=sub_pos.mpr (lt_of_not_ge ord)
    refine ⟨a/(2*(a-b)),div_pos pos (mul_pos (by decide) den),?_⟩
    intro s _ su
    have bound:=(le_div_iff₀ (mul_pos (by decide : (0:ℚ)< 2) den)).mp su
    nlinarith

private theorem safe_if_free :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Near (S:Finset Point) (r n:Point) (t:ℚ) (q:Point) : Prop :=
    q∉S ∧ GP (insert q S) ∧
    (∀a∈S,∀b∈S,a≠b → a≠r → b≠r → 0< det a b r*det a b q) ∧
    (∀z∈S,z≠r → (0< det r z q ↔ t< angle n r z)) ∧
    (∀z∈S,z≠r → det r z q≠0)
  let UniformRay (n r:Point) (t:ℚ) (U:Finset Point) : Prop :=
    ∀a∈U,a≠r → ∀b∈U,b≠r → (t< angle n r a ↔ t< angle n r b)
  ∀ {S : Finset Point} {r n q : Point} {t : ℚ} {k : Nat} (_gp : GP S) (_safe : Avoid k S) (_rm : r∈S) (_near : Near S r n t q) (_free : ∀U:Finset Point,Rooted k S r U → ¬UniformRay n r t U), Avoid k (insert q S) := by
  classical
  intro Point det quad Poly GP Avoid along cross angle Rooted Near UniformRay S r n q t k gp safe rm near free
  let Faces (p : Point) (S : Finset Point) : Prop :=
    ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, 0 ≤ quad p q r s
  have poly_insert : ∀ (p : Point) (S : Finset Point), Poly (insert p S) ↔ Poly S ∧ Faces p S := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.poly_insert
  have poly_subset : ∀ {A B : Finset Point} (_poly : Poly B) (_sub : A⊆B), Poly A := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.poly_subset
  have transfer_face : ∀ {S U : Finset Point} {r n q : Point} {t : ℚ} (_gp : GP S) (_sub : U⊆S) (_nr : r∉U) (_near : Near S r n t q) (_upper : Faces q U), Faces r U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.transfer_face
  have forced_uniform : ∀ {S U : Finset Point} {r n q : Point} {t : ℚ} (_near : Near S r n t q) (_sub : U⊆S) (_rU : r∈U) (_poly : Poly (insert q U)) (a : Point) (_ha : a∈U) (_ar : a≠r) (b : Point) (_hb : b∈U) (_br : b≠r), t< angle n r a ↔ t< angle n r b := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.forced_uniform
  intro T ts size shape
  have qm:q∈T:=by
    by_contra missing
    exact safe T (fun a ha=>(mem_insert.mp (ts ha)).resolve_left (fun e=>missing (e ▸ ha))) size shape
  let U:=T.erase q
  have old:U⊆S:=fun z hz=>(mem_insert.mp (ts (mem_of_mem_erase hz))).resolve_left (mem_erase.mp hz).1
  have count:U.card+1=k:=(card_erase_add_one qm).trans size
  have re:insert q U=T:=insert_erase qm
  have lifted:Poly (insert q U):=re ▸ shape
  have poly:Poly U:=poly_subset shape (erase_subset q T)
  have on:r∈U:=by
    by_contra miss
    apply safe (insert r U) (insert_subset rm old) (by rw [card_insert_of_notMem miss,count])
    exact (poly_insert r U).mpr ⟨poly,transfer_face gp old miss near ((poly_insert q U).mp lifted).2⟩
  exact free U ⟨old,count,on,poly⟩ (forced_uniform near old on lifted)


private theorem ray_pos :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let rayValue (n r:Point)(t:ℚ)(z:Point):ℚ:=cross n r z-t*along n r z
  ∀ {n r z : Point} {t : ℚ} (_pos : 0< along n r z), t< angle n r z ↔ 0< rayValue n r t z := by
  classical
  intro Point along cross angle rayValue n r z t pos
  unfold angle rayValue
  rw [lt_div_iff₀ pos,sub_pos]


private theorem ray_nonzero :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let rayValue (n r:Point)(t:ℚ)(z:Point):ℚ:=cross n r z-t*along n r z
  ∀ {n r z : Point} {t : ℚ} (_pos : 0< along n r z) (_generic : angle n r z≠t), rayValue n r t z≠0 := by
  classical
  intro Point along cross angle rayValue n r z t pos generic zero
  apply generic
  unfold angle
  apply (div_eq_iff pos.ne').mpr
  exact sub_eq_zero.mp zero


private theorem two_freed_hull_directions :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let UniformRay (n r:Point) (t:ℚ) (U:Finset Point) : Prop :=
    ∀a∈U,a≠r → ∀b∈U,b≠r → (t< angle n r a ↔ t< angle n r b)
  ∀ {k : Nat} {M : Finset Point} {drop p q n₁ n₂ : Point} {t₁ t₂ : ℚ} (_maximal : Largest k M) (_member : drop∈M) (_distinct : p≠q) (_pHull : Exposes n₁ (M.erase drop) p) (_qHull : Exposes n₂ (M.erase drop) q) (_firstGeneric : ∀z∈M.erase drop,z≠p → angle n₁ p z≠t₁) (_secondGeneric : ∀z∈M.erase drop,z≠q → angle n₂ q z≠t₂) (_firstFree : ∀U:Finset Point,Rooted k (M.erase drop) p U → ¬UniformRay n₁ p t₁ U) (_secondFree : ∀U:Finset Point,Rooted k (M.erase drop) q U → ¬UniformRay n₂ q t₂ U), ∃U⊆M.erase drop,U.card+2=k ∧ p∈U ∧ q∈U ∧ Poly U ∧ UniformRay n₁ p t₁ U ∧ UniformRay n₂ q t₂ U := by
  classical
  intro Point det quad Poly GP Avoid Largest along cross norm2 Exposes angle Rooted UniformRay k M drop p q n₁ n₂ t₁ t₂ maximal member distinct pHull qHull firstGeneric secondGeneric firstFree secondFree
  let Near (S:Finset Point) (r n:Point) (t:ℚ) (q:Point) : Prop :=
    q∉S ∧ GP (insert q S) ∧
    (∀a∈S,∀b∈S,a≠b → a≠r → b≠r → 0< det a b r*det a b q) ∧
    (∀z∈S,z≠r → (0< det r z q ↔ t< angle n r z)) ∧
    (∀z∈S,z≠r → det r z q≠0)
  let mix (s:ℚ) (p q:Point):Point:=((1-s)*p.1+s*q.1,(1-s)*p.2+s*q.2)
  let rayValue (n r:Point)(t:ℚ)(z:Point):ℚ:=cross n r z-t*along n r z
  have realize_split : ∀ {S : Finset Point} {r n : Point} (_gp : GP S) (_exp : Exposes n S r) {t : ℚ} (_off : ∀z∈S,z≠r → angle n r z≠t), ∃q,Near S r n t q := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.realize_split
  have shared_polygon_after_replacement : ∀ {k : Nat} {M : Finset Point} {drop p q p' n₁ n₂ : Point} {t₁ t₂ : ℚ} (_maximal : Largest k M) (_member : drop∈M) (_pOld : p∈M.erase drop) (_qOld : q∈M.erase drop) (_near : Near (M.erase drop) p n₁ t₁ p') (_safe : Avoid k (insert p' (M.erase drop))) (_qExposed : Exposes n₂ (insert p' (M.erase drop)) q) (_generic : ∀z∈insert p' (M.erase drop),z≠q → angle n₂ q z≠t₂) (_sameSide : (t₂< angle n₂ q p') ↔ t₂< angle n₂ q p) (_freed : ∀T:Finset Point,Rooted k (M.erase drop) q T → ¬UniformRay n₂ q t₂ T), ∃U⊆M.erase drop,U.card+2=k ∧ p∈U ∧ q∈U ∧ Poly U ∧ UniformRay n₁ p t₁ U ∧ UniformRay n₂ q t₂ U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.shared_polygon_after_replacement
  have mix_along : ∀ (s : ℚ) (n r p q : Point), along n r (mix s p q)=(1-s)*along n r p+s*along n r q := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mix_along
  have mix_cross : ∀ (s : ℚ) (n r p q : Point), cross n r (mix s p q)=(1-s)*cross n r p+s*cross n r q := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mix_cross
  have shrink_near : ∀ {S : Finset Point} {r n q : Point} {t s : ℚ} (_old : GP S) (_rm : r∈S) (_near : Near S r n t q) (_pos : 0< s) (_one : s≤ 1), Near S r n t (mix s r q) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.shrink_near
  have safe_if_free : ∀ {S : Finset Point} {r n q : Point} {t : ℚ} {k : Nat} (_gp : GP S) (_safe : Avoid k S) (_rm : r∈S) (_near : Near S r n t q) (_free : ∀U:Finset Point,Rooted k S r U → ¬UniformRay n r t U), Avoid k (insert q S) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.safe_if_free
  have ray_pos : ∀ {n r z : Point} {t : ℚ} (_pos : 0< along n r z), t< angle n r z ↔ 0< rayValue n r t z := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.ray_pos
  have ray_nonzero : ∀ {n r z : Point} {t : ℚ} (_pos : 0< along n r z) (_generic : angle n r z≠t), rayValue n r t z≠0 := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.ray_nonzero
  let S:=M.erase drop
  have gp:GP S:=fun a ha b hb c hc=>maximal.1 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  have safe:Avoid k S:=fun U us=>maximal.2.1 U (us.trans (erase_subset _ _))
  obtain ⟨x,first⟩:=realize_split gp pHull firstGeneric
  let D:=rayValue n₂ q t₂
  have base:0< along n₂ q p:=qHull.2.2 p pHull.2.1 distinct
  have non:D p≠0:=ray_nonzero base (secondGeneric p pHull.2.1 distinct)
  obtain ⟨ea,pa,keepNormal⟩:=positive_near_zero (along n₂ q p) (along n₂ q x) base
  obtain ⟨eb,pb,keepRay⟩:=positive_near_zero ((D p)^2) (D p*D x) (sq_pos_of_ne_zero non)
  let amount:=min 1 (min ea eb)
  have eps:0< amount:=lt_min (by decide) (lt_min pa pb)
  let x':=mix amount p x
  have slot:=shrink_near gp pHull.2.1 first eps (min_le_left _ _)
  have an:0< along n₂ q x':=by
    rw [show x'=mix amount p x from rfl,mix_along]
    exact keepNormal amount eps ((min_le_right 1 _).trans (min_le_left _ _))
  have same:0< D p*D x':=by
    have res:=keepRay amount eps ((min_le_right 1 _).trans (min_le_right _ _))
    have aff:D x'=(1-amount)*D p+amount*D x:=by
      dsimp only [D,x',rayValue]
      rw [mix_along,mix_cross]
      ring
    rw [aff]
    nlinarith only [res]
  have extra:angle n₂ q x'≠t₂:=by
    intro eq
    have zero:D x'=0:=by
      change cross n₂ q x'-t₂*along n₂ q x'=0
      exact sub_eq_zero.mpr ((div_eq_iff an.ne').mp eq)
    rw [zero,mul_zero] at same
    exact (lt_irrefl _) same
  have sameSide:(t₂< angle n₂ q x') ↔ t₂< angle n₂ q p:=by
    rw [ray_pos an,ray_pos base]
    rcases mul_pos_iff.mp same with pair|pair
    · exact iff_of_true pair.2 pair.1
    · exact iff_of_false pair.2.not_gt pair.1.not_gt
  have qe:Exposes n₂ (insert x' S) q:=⟨qHull.1,mem_insert_of_mem qHull.2.1,by
    intro z hz zq
    rcases mem_insert.mp hz with rfl|old
    · exact an
    · exact qHull.2.2 z old zq⟩
  have off:∀z∈insert x' S,z≠q → angle n₂ q z≠t₂:=by
    intro z hz zq
    rcases mem_insert.mp hz with rfl|old
    · exact extra
    · exact secondGeneric z old zq
  exact shared_polygon_after_replacement maximal member pHull.2.1 qHull.2.1 slot
    (safe_if_free gp safe pHull.2.1 slot firstFree) qe off sameSide secondFree


private theorem after_deletion :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let UniformRay (n r:Point) (t:ℚ) (U:Finset Point) : Prop :=
    ∀a∈U,a≠r → ∀b∈U,b≠r → (t< angle n r a ↔ t< angle n r b)
  let ExchangePolygon (k:Nat) (p q n₁ n₂:Point) (t₁ t₂:ℚ) (U:Finset Point) : Prop :=
    Poly U ∧ ((U.card+1=k ∧ p∈U ∧ UniformRay n₁ p t₁ U) ∨
      (U.card+1=k ∧ q∈U ∧ UniformRay n₂ q t₂ U) ∨
      (U.card+2=k ∧ p∈U ∧ q∈U ∧ UniformRay n₁ p t₁ U ∧ UniformRay n₂ q t₂ U))
  ∀ {k : Nat} {M : Finset Point} {drop p q n₁ n₂ : Point} {t₁ t₂ : ℚ} (_maximal : Largest k M) (_member : drop∈M) (_distinct : p≠q) (_pHull : Exposes n₁ (M.erase drop) p) (_qHull : Exposes n₂ (M.erase drop) q) (_firstGeneric : ∀z∈M.erase drop,z≠p → angle n₁ p z≠t₁) (_secondGeneric : ∀z∈M.erase drop,z≠q → angle n₂ q z≠t₂), ∃U⊆M.erase drop,ExchangePolygon k p q n₁ n₂ t₁ t₂ U := by
  classical
  intro Point det quad Poly GP Avoid Largest along cross norm2 Exposes angle UniformRay ExchangePolygon k M drop p q n₁ n₂ t₁ t₂ maximal member distinct pHull qHull firstGeneric secondGeneric
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  have two_freed_hull_directions : ∀ {k : Nat} {M : Finset Point} {drop p q n₁ n₂ : Point} {t₁ t₂ : ℚ} (_maximal : Largest k M) (_member : drop∈M) (_distinct : p≠q) (_pHull : Exposes n₁ (M.erase drop) p) (_qHull : Exposes n₂ (M.erase drop) q) (_firstGeneric : ∀z∈M.erase drop,z≠p → angle n₁ p z≠t₁) (_secondGeneric : ∀z∈M.erase drop,z≠q → angle n₂ q z≠t₂) (_firstFree : ∀U:Finset Point,Rooted k (M.erase drop) p U → ¬UniformRay n₁ p t₁ U) (_secondFree : ∀U:Finset Point,Rooted k (M.erase drop) q U → ¬UniformRay n₂ q t₂ U), ∃U⊆M.erase drop,U.card+2=k ∧ p∈U ∧ q∈U ∧ Poly U ∧ UniformRay n₁ p t₁ U ∧ UniformRay n₂ q t₂ U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.two_freed_hull_directions
  classical
  by_cases one:∃U,Rooted k (M.erase drop) p U ∧ UniformRay n₁ p t₁ U
  · obtain ⟨U,r,flat⟩:=one
    exact ⟨U,r.1,r.2.2.2,Or.inl ⟨r.2.1,r.2.2.1,flat⟩⟩
  by_cases two:∃U,Rooted k (M.erase drop) q U ∧ UniformRay n₂ q t₂ U
  · obtain ⟨U,r,flat⟩:=two
    exact ⟨U,r.1,r.2.2.2,Or.inr (Or.inl ⟨r.2.1,r.2.2.1,flat⟩)⟩
  obtain ⟨U,old,ct,pm,qm,poly,v,w⟩:=two_freed_hull_directions maximal member distinct pHull qHull
    firstGeneric secondGeneric (fun U u flat=>one ⟨U,u,flat⟩) (fun U u flat=>two ⟨U,u,flat⟩)
  exact ⟨U,old,poly,Or.inr (Or.inr ⟨ct,pm,qm,v,w⟩)⟩


private theorem angle_lt_of_area :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  ∀ {n r x y : Point} (_p : 0< norm2 n) (_u : 0< along n r x) (_v : 0< along n r y) (_side : 0< det r x y), angle n r x< angle n r y := by
  classical
  intro Point det along cross norm2 angle n r x y p u v side
  have det_swap23 : ∀ (p q r : Point), det p r q = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_swap23
  have angle_iff_sign : ∀ {n r x y : Point} (_normal : 0< norm2 n) (_hx : 0< along n r x) (_hy : 0< along n r y), angle n r x≤ angle n r y ↔ 0≤ det r x y := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.angle_iff_sign
  have one:=(angle_iff_sign p u v).mpr side.le
  apply lt_of_le_of_ne one
  intro eq
  have reverse:=(angle_iff_sign p v u).mp eq.symm.le
  rw [det_swap23] at reverse
  linarith


private theorem isolate_min :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  ∀ {S : Finset Point} {p q n : Point} (_below : ∀x∈S,x≠p → x≠q → angle n p q< angle n p x), ∃t:ℚ,angle n p q< t ∧ (∀x∈S,x≠p → x≠q → t< angle n p x) ∧
      ∀x∈S,x≠p → angle n p x≠t := by
  classical
  intro Point along cross angle S p q n below
  classical
  let E:=(S.erase p).erase q
  have mem {x:Point} (hx:x∈S) (xp:x≠p) (xq:x≠q):x∈E:=mem_erase.mpr ⟨xq,mem_erase.mpr ⟨xp,hx⟩⟩
  have mid:∃t:ℚ,angle n p q< t ∧ ∀x∈S,x≠p → x≠q → t< angle n p x := by
    rcases E.eq_empty_or_nonempty with empty|ne
    · refine ⟨angle n p q+1,by linarith,?_⟩
      intro x hx xp xq
      have m:=mem hx xp xq
      rw [empty] at m
      exact False.elim (notMem_empty _ m)
    · obtain ⟨a,am,least⟩:=E.exists_min_image (angle n p) ne
      have a0:=mem_erase.mp am;have a1:=mem_erase.mp a0.2
      obtain ⟨t,qt,ta⟩:=exists_between (below a a1.2 a1.1 a0.1)
      exact ⟨t,qt,fun x hx xp xq=>ta.trans_le (least x (mem hx xp xq))⟩
  obtain ⟨t,qt,rest⟩:=mid
  refine ⟨t,qt,rest,?_⟩
  intro x hx xp
  rcases eq_or_ne x q with rfl|xq
  · exact qt.ne
  · exact (rest x hx xp xq).ne'


private theorem isolate_max :
  let Point:=ℚ×ℚ
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  ∀ {S : Finset Point} {p q n : Point} (_above : ∀x∈S,x≠p → x≠q → angle n p x< angle n p q), ∃t:ℚ,t< angle n p q ∧ (∀x∈S,x≠p → x≠q → angle n p x< t) ∧
      ∀x∈S,x≠p → angle n p x≠t := by
  classical
  intro Point along cross angle S p q n above
  classical
  let E:=(S.erase p).erase q
  have mem {x:Point} (hx:x∈S) (xp:x≠p) (xq:x≠q):x∈E:=mem_erase.mpr ⟨xq,mem_erase.mpr ⟨xp,hx⟩⟩
  have mid:∃t:ℚ,t< angle n p q ∧ ∀x∈S,x≠p → x≠q → angle n p x< t := by
    rcases E.eq_empty_or_nonempty with empty|ne
    · refine ⟨angle n p q-1,by linarith,?_⟩
      intro x hx xp xq
      have m:=mem hx xp xq
      rw [empty] at m
      exact False.elim (notMem_empty _ m)
    · obtain ⟨a,am,most⟩:=E.exists_max_image (angle n p) ne
      have a0:=mem_erase.mp am;have a1:=mem_erase.mp a0.2
      obtain ⟨t,at_,tq⟩:=exists_between (above a a1.2 a1.1 a0.1)
      exact ⟨t,tq,fun x hx xp xq=>(most x (mem hx xp xq)).trans_lt at_⟩
  obtain ⟨t,tq,rest⟩:=mid
  refine ⟨t,tq,rest,?_⟩
  intro x hx xp
  rcases eq_or_ne x q with rfl|xq
  · exact tq.ne'
  · exact (rest x hx xp xq).ne


private theorem third :
  let Point:=ℚ×ℚ
  ∀ {U : Finset Point} {p q : Point} (_large : 3≤ U.card), ∃x∈U,x≠p ∧ x≠q := by
  classical
  intro Point U p q large
  classical
  by_contra! absent
  have incl:U⊆{p,q}:=by
    intro x hx
    rcases eq_or_ne x p with rfl|xp
    · exact mem_insert_self ..
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (absent x hx xp)))
  have size:=card_le_card incl
  have two:=card_insert_le p ({q}:Finset Point)
  simp only [card_singleton] at two
  omega


private theorem exclusive_after_deletion :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Exclusive (k:Nat) (p q:Point) (U:Finset Point):Prop :=
    U.card+1=k ∧ Poly U ∧ ((p∈U ∧ q∉U) ∨ (q∈U ∧ p∉U))
  ∀ {k : Nat} (_ks : 5≤ k) {M : Finset Point} {z p q : Point} (_m : Largest k M) (_edge : Edge M p q) (_zm : z∈M) (_pz : p≠z) (_qz : q≠z), ∃U⊆M.erase z,Exclusive k p q U := by
  classical
  intro Point det quad Poly GP Avoid Largest Edge Exclusive k ks M z p q m edge zm pz qz
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let UniformRay (n r:Point) (t:ℚ) (U:Finset Point) : Prop :=
    ∀a∈U,a≠r → ∀b∈U,b≠r → (t< angle n r a ↔ t< angle n r b)
  let ExchangePolygon (k:Nat) (p q n₁ n₂:Point) (t₁ t₂:ℚ) (U:Finset Point) : Prop :=
    Poly U ∧ ((U.card+1=k ∧ p∈U ∧ UniformRay n₁ p t₁ U) ∨
      (U.card+1=k ∧ q∈U ∧ UniformRay n₂ q t₂ U) ∨
      (U.card+2=k ∧ p∈U ∧ q∈U ∧ UniformRay n₁ p t₁ U ∧ UniformRay n₂ q t₂ U))
  have det_rotate : ∀ (a b c : Point), det c a b = det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_rotate
  have edge_exposes : ∀ {S : Finset Point} {a b : Point} (_edge : Edge S a b), (∃n,Exposes n S a) ∧ (∃n,Exposes n S b) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.edge_exposes
  have after_deletion : ∀ {k : Nat} {M : Finset Point} {drop p q n₁ n₂ : Point} {t₁ t₂ : ℚ} (_maximal : Largest k M) (_member : drop∈M) (_distinct : p≠q) (_pHull : Exposes n₁ (M.erase drop) p) (_qHull : Exposes n₂ (M.erase drop) q) (_firstGeneric : ∀z∈M.erase drop,z≠p → angle n₁ p z≠t₁) (_secondGeneric : ∀z∈M.erase drop,z≠q → angle n₂ q z≠t₂), ∃U⊆M.erase drop,ExchangePolygon k p q n₁ n₂ t₁ t₂ U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.after_deletion
  have angle_lt_of_area : ∀ {n r x y : Point} (_p : 0< norm2 n) (_u : 0< along n r x) (_v : 0< along n r y) (_side : 0< det r x y), angle n r x< angle n r y := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.angle_lt_of_area
  have isolate_min : ∀ {S : Finset Point} {p q n : Point} (_below : ∀x∈S,x≠p → x≠q → angle n p q< angle n p x), ∃t:ℚ,angle n p q< t ∧ (∀x∈S,x≠p → x≠q → t< angle n p x) ∧
      ∀x∈S,x≠p → angle n p x≠t := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.isolate_min
  have isolate_max : ∀ {S : Finset Point} {p q n : Point} (_above : ∀x∈S,x≠p → x≠q → angle n p x< angle n p q), ∃t:ℚ,t< angle n p q ∧ (∀x∈S,x≠p → x≠q → angle n p x< t) ∧
      ∀x∈S,x≠p → angle n p x≠t := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.isolate_max
  have third : ∀ {U : Finset Point} {p q : Point} (_large : 3≤ U.card), ∃x∈U,x≠p ∧ x≠q := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.third
  classical
  let S:=M.erase z
  have e:Edge S p q:=⟨mem_erase.mpr ⟨pz,edge.1⟩,mem_erase.mpr ⟨qz,edge.2.1⟩,edge.2.2.1,
    fun x hx=>edge.2.2.2 x (mem_of_mem_erase hx)⟩
  obtain ⟨⟨n,ep⟩,⟨v,eq⟩⟩:=edge_exposes e
  have pq:=e.2.2.1
  obtain ⟨a,qa,left,pg⟩:=isolate_min (S:=S) (n:=n) (p:=p) (q:=q) (by
    intro x hx xp xq
    exact angle_lt_of_area ep.1 (ep.2.2 q e.2.1 pq.symm) (ep.2.2 x hx xp) (e.2.2.2 x hx xp xq))
  obtain ⟨b,bp,right,qg⟩:=isolate_max (S:=S) (n:=v) (p:=q) (q:=p) (by
    intro x hx xq xp
    apply angle_lt_of_area eq.1 (eq.2.2 x hx xq) (eq.2.2 p e.1 pq)
    rw [←det_rotate q x p]
    exact e.2.2.2 x hx xp xq)
  have first {U:Finset Point} (sub:U⊆S) (big:3≤ U.card) (flat:UniformRay n p a U) : q∉U:=by
    intro qm
    obtain ⟨x,hx,xp,xq⟩:=third (p:=p) (q:=q) big
    exact qa.not_gt ((flat q qm pq.symm x hx xp).mpr (left x (sub hx) xp xq))
  have second {U:Finset Point} (sub:U⊆S) (big:3≤ U.card) (flat:UniformRay v q b U) : p∉U:=by
    intro pm
    obtain ⟨x,hx,xq,xp⟩:=third (p:=q) (q:=p) big
    exact (right x (sub hx) xq xp).not_gt ((flat p pm pq x hx xq).mp bp)
  obtain ⟨U,sub,poly,one|two|both⟩:=after_deletion m zm pq ep eq pg qg
  · exact ⟨U,sub,one.1,poly,Or.inl ⟨one.2.1,first sub (by omega) one.2.2⟩⟩
  · exact ⟨U,sub,two.1,poly,Or.inr ⟨two.2.1,second sub (by omega) two.2.2⟩⟩
  · exact False.elim (first sub (by omega) both.2.2.2.1 both.2.2.1)


private theorem product_bound (m s:Nat):4*(m*s)≤(m+s)^2 := by
  have h: (4:ℤ)*((m:ℤ)*(s:ℤ))≤((m:ℤ)+(s:ℤ))^2:=by nlinarith [sq_nonneg ((m:ℤ)-(s:ℤ))]
  exact_mod_cast h

private theorem bounded_union :
  let Point:=ℚ×ℚ
  let NoCommon (X:Finset Point) (F:Finset (Finset Point)):Prop:=∀v∈X,∃E∈F,v∉E
  ∀ {X : Finset Point} {F : Finset (Finset Point)} {d : Nat} (_non : X.Nonempty) (_sizes : ∀E∈F,E.card≤ d) (_none : NoCommon X F), ∃G⊆F,NoCommon X G ∧ (G.biUnion id).card≤(d+2)^2/4 := by
  classical
  intro Point NoCommon X F d non sizes none
  classical
  let candidates:=F.powerset.filter (NoCommon X)
  have contains {C:Finset (Finset Point)} : C∈candidates ↔ C⊆F ∧ NoCommon X C:=by
    simp only [candidates,mem_filter,mem_powerset]
  have active:candidates.Nonempty:=⟨F,contains.mpr ⟨Subset.rfl,none⟩⟩
  obtain ⟨G,gm,least⟩:=candidates.exists_min_image Finset.card active
  obtain ⟨gf,hG⟩:=contains.mp gm
  have gn:G.Nonempty:=by
    obtain ⟨x,xm⟩:=non
    obtain ⟨E,em,_⟩:=hG x xm
    exact ⟨E,em⟩
  have privatePoint (E:↥G):∃x∈X,x∉E.val ∧ ∀U∈G,U≠E.val → x∈U:=by
    have fails:¬NoCommon X (G.erase E.val):=by
      intro no
      have lower:=least _ (contains.mpr ⟨(erase_subset _ _).trans gf,no⟩)
      exact (card_erase_lt_of_mem E.property).not_ge lower
    unfold NoCommon at fails
    push Not at fails
    obtain ⟨x,xm,common⟩:=fails
    have onOthers (U:Finset Point) (um:U∈G) (ne:U≠E.val):x∈U:=common U (mem_erase.mpr ⟨ne,um⟩)
    obtain ⟨V,vm,miss⟩:=hG x xm
    have equal:V=E.val:=by by_contra ne;exact miss (onOthers V vm ne)
    exact ⟨x,xm,equal ▸ miss,onOthers⟩
  let w:=fun E:↥G=>Classical.choose (privatePoint E)
  have info (E:↥G):w E∈X ∧ w E∉E.val ∧ ∀U∈G,U≠E.val → w E∈U:=
    Classical.choose_spec (privatePoint E)
  have inj:Function.Injective w:=by
    intro E T same
    by_contra ne
    have distinct:T.val≠E.val:=fun h=>ne (Subtype.ext h.symm)
    have inside:=(info E).2.2 T.val T.property distinct
    exact (info T).2.1 (same ▸ inside)
  let C:Finset Point:=univ.image w
  have cardinal:C.card=G.card:=by
    rw [show C=(univ:Finset ↥G).image w from rfl,card_image_of_injective _ inj]
    simp only [card_univ,Fintype.card_coe]
  have old {E:Finset Point} (em:E∈G) :
      (C.erase (w ⟨E,em⟩))⊆E∩C := by
    intro x xm
    have xC:=(mem_erase.mp xm).2
    refine mem_inter.mpr ⟨?_,xC⟩
    obtain ⟨T,_,eq⟩:=mem_image.mp xC
    have diff:E≠T.val:=by
      intro e
      have id:T=⟨E,em⟩:=Subtype.ext e.symm
      apply (mem_erase.mp xm).1
      exact eq.symm.trans (congrArg w id)
    exact eq ▸ (info T).2.2 E em diff
  have lower {E:Finset Point} (em:E∈G): G.card-1≤(E∩C).card:=by
    have h:=card_le_card (old em)
    rwa [card_erase_of_mem (mem_image_of_mem w (mem_univ (⟨E,em⟩:↥G))),cardinal] at h
  have upper:G.card≤ d+1:=by
    obtain ⟨E,em⟩:=gn
    have bound:=(lower em).trans ((card_le_card (show E∩C⊆E from inter_subset_left)).trans (sizes E (gf em)))
    omega
  have pieces (E:Finset Point)(em:E∈G):(E\C).card≤ d+1-G.card:=by
    have cov:=card_sdiff_add_card_inter E C
    have minimum:=lower em
    have lim:=sizes E (gf em)
    have positive:=card_pos.mpr gn
    omega
  let rest:=G.biUnion (fun E=>E\C)
  have rc:rest.card≤ G.card*(d+1-G.card):=card_biUnion_le_card_mul G _ _ pieces
  have all:G.biUnion id⊆C∪rest:=by
    rintro x xm
    obtain ⟨E,em,xe⟩:=mem_biUnion.mp xm
    by_cases xc:x∈C
    · exact mem_union_left _ xc
    · exact mem_union_right _ (mem_biUnion.mpr ⟨E,em,mem_sdiff.mpr ⟨xe,xc⟩⟩)
  have union:= (card_le_card all).trans (card_union_le C rest)
  have raw:(G.biUnion id).card≤ G.card*(d+1-G.card+1):=by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have z:=product_bound G.card (d+1-G.card+1)
  rw [show G.card+(d+1-G.card+1)=d+2 by omega] at z
  exact ⟨G,gf,hG,by omega⟩


private theorem exterior :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let Exclusive (k:Nat) (p q:Point) (U:Finset Point):Prop :=
    U.card+1=k ∧ Poly U ∧ ((p∈U ∧ q∉U) ∨ (q∈U ∧ p∉U))
  ∀ {k : Nat} {p q : Point} {U : Finset Point} (_excl : Exclusive k p q U), (U\{p,q}).card=k-2 := by
  classical
  intro Point det quad Poly Exclusive k p q U excl
  classical
  rcases excl with ⟨ct,_,⟨pm,qn⟩|⟨qm,pn⟩⟩
  · have eq:U\{p,q}=U.erase p:=by
      ext z
      simp only [mem_sdiff,mem_insert,mem_singleton,mem_erase]
      grind
    rw [eq,card_erase_of_mem pm]
    omega
  · have eq:U\{p,q}=U.erase q:=by
      ext z
      simp only [mem_sdiff,mem_insert,mem_singleton,mem_erase]
      grind
    rw [eq,card_erase_of_mem qm]
    omega


private theorem compressed_edge_support :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Exclusive (k:Nat) (p q:Point) (U:Finset Point):Prop :=
    U.card+1=k ∧ Poly U ∧ ((p∈U ∧ q∉U) ∨ (q∈U ∧ p∉U))
  let Repairs (k:Nat) (T:Finset Point) (p q:Point):Prop :=
    ∀z∈T,z≠p → z≠q → ∃U⊆T.erase z,Exclusive k p q U
  ∀ {k : Nat} (_ks : 5≤ k) {M : Finset Point} (_largest : Largest k M) (_big : 3≤ M.card) {p q : Point} (_edge : Edge M p q), ∃W⊆M,p∈W ∧ q∈W ∧ W.card≤ 2+k^2/4 ∧
      ∀T:Finset Point,W⊆T → T⊆M → Repairs k T p q := by
  classical
  intro Point det quad Poly GP Avoid Largest Edge Exclusive Repairs k ks M largest big p q edge
  let NoCommon (X:Finset Point) (F:Finset (Finset Point)):Prop:=∀v∈X,∃E∈F,v∉E
  have exclusive_after_deletion : ∀ {k : Nat} (_ks : 5≤ k) {M : Finset Point} {z p q : Point} (_m : Largest k M) (_edge : Edge M p q) (_zm : z∈M) (_pz : p≠z) (_qz : q≠z), ∃U⊆M.erase z,Exclusive k p q U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.exclusive_after_deletion
  have bounded_union : ∀ {X : Finset Point} {F : Finset (Finset Point)} {d : Nat} (_non : X.Nonempty) (_sizes : ∀E∈F,E.card≤ d) (_none : NoCommon X F), ∃G⊆F,NoCommon X G ∧ (G.biUnion id).card≤(d+2)^2/4 := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.bounded_union
  have exterior : ∀ {k : Nat} {p q : Point} {U : Finset Point} (_excl : Exclusive k p q U), (U\{p,q}).card=k-2 := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.exterior
  classical
  let P:Finset Point:={p,q}
  let X:=M\P
  have endpoints:P⊆M:=insert_subset edge.1 (singleton_subset_iff.mpr edge.2.1)
  have pair:P.card=2:=card_pair edge.2.2.1
  obtain ⟨z,zm,zp⟩:=exists_mem_notMem_of_card_lt_card (show P.card< M.card by omega)
  have xn:X.Nonempty:=⟨z,mem_sdiff.mpr ⟨zm,zp⟩⟩
  let R:=M.powerset.filter (Exclusive k p q)
  let F:=R.image (fun U=>U\P)
  have chosen {U:Finset Point}:U∈R ↔ U⊆M ∧ Exclusive k p q U:=by
    simp only [R,mem_filter,mem_powerset]
  have fe {V:Finset Point}(vm:V∈F):∃U⊆M,Exclusive k p q U ∧ U\P=V:=by
    obtain ⟨U,am,eq⟩:=mem_image.mp vm
    exact ⟨U,(chosen.mp am).1,(chosen.mp am).2,eq⟩
  have sizes (V:Finset Point) (vm:V∈F):V.card≤ k-2:=by
    obtain ⟨U,_,ue,rfl⟩:=fe vm
    exact (exterior ue).le
  have none:NoCommon X F:=by
    intro v vx
    obtain ⟨vm,vp⟩:=mem_sdiff.mp vx
    have pn:p≠v:=fun e=>vp (e ▸ mem_insert_self ..)
    have qn:q≠v:=fun e=>vp (e ▸ mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨U,us,ue⟩:=exclusive_after_deletion ks largest edge vm pn qn
    have old:U⊆M:=us.trans (erase_subset v M)
    exact ⟨U\P,mem_image.mpr ⟨U,chosen.mpr ⟨old,ue⟩,rfl⟩,
      fun m=>(mem_erase.mp (us (mem_sdiff.mp m).1)).1 rfl⟩
  obtain ⟨G,gF,missing,ct⟩:=bounded_union xn sizes none
  let W:=P∪G.biUnion id
  have wm:W⊆M:=by
    intro v vm
    rcases mem_union.mp vm with ep|other
    · exact endpoints ep
    · obtain ⟨V,vg,vV⟩:=mem_biUnion.mp other
      obtain ⟨U,uM,_,rfl⟩:=fe (gF vg)
      exact uM (mem_sdiff.mp vV).1
  have size:W.card≤ 2+k^2/4:=by
    rw [show k-2+2=k by omega] at ct
    have bound:=card_union_le P (G.biUnion id)
    dsimp [W]
    omega
  refine ⟨W,wm,mem_union_left _ (mem_insert_self ..),mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)),size,?_⟩
  intro T wt tm v vm vp vq
  have vx:v∈X:=mem_sdiff.mpr ⟨tm vm,by simp [P,vp,vq]⟩
  obtain ⟨V,vg,miss⟩:=missing v vx
  obtain ⟨U,um,ue,eq⟩:=fe (gF vg)
  refine ⟨U,?_,ue⟩
  intro a au
  have inW:a∈W:=by
    by_cases ap:a∈P
    · exact mem_union_left _ ap
    · exact mem_union_right _ (mem_biUnion.mpr ⟨V,vg,eq ▸ mem_sdiff.mpr ⟨au,ap⟩⟩)
  refine mem_erase.mpr ⟨?_,wt inW⟩
  rintro rfl
  exact miss (eq ▸ mem_sdiff.mpr ⟨au,(mem_sdiff.mp vx).2⟩)


private theorem same_successor :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  ∀ {S : Finset Point} {a b c : Point} (_one : Edge S a b) (_two : Edge S a c), b=c := by
  classical
  intro Point det Edge S a b c one two
  have det_swap23 : ∀ (p q r : Point), det p r q = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_swap23
  by_contra different
  have pos:=one.2.2.2 c two.2.1 two.2.2.1.symm (fun eq=>different eq.symm)
  have neg:=two.2.2.2 b one.2.1 one.2.2.1.symm different
  rw [det_swap23 a b c] at neg
  linarith


private theorem hull_successor :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  ∀ {M : Finset Point} (_gp : GP M) (_big : 2≤ M.card) {r : Point} (_rv : r∈vertices M), ∃q∈vertices M,Edge M r q := by
  classical
  intro Point det GP Edge RPoint coords IsHull vertices M gp big r rv
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  have edge_exposes : ∀ {S : Finset Point} {a b : Point} (_edge : Edge S a b), (∃n,Exposes n S a) ∧ (∃n,Exposes n S b) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.edge_exposes
  have physically_extreme : ∀ {S : Finset Point} {n r : Point} (_h : Exposes n S r), IsHull S r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.physically_extreme
  have mem_vertices : ∀ {S : Finset Point} {p : Point}, p∈vertices S ↔ p∈S ∧ IsHull S p := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_vertices
  have exposed_iff_extreme : ∀ {S : Finset Point} {r : Point} (_rm : r∈S) (_other : ∃z∈S,z≠r), (∃n:Point,Exposes n S r) ↔ IsHull S r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.exposed_iff_extreme
  have angle_iff_sign : ∀ {n r x y : Point} (_normal : 0< norm2 n) (_hx : 0< along n r x) (_hy : 0< along n r y), angle n r x≤ angle n r y ↔ 0≤ det r x y := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.angle_iff_sign
  classical
  obtain ⟨rm,true_⟩:=mem_vertices.mp rv
  obtain ⟨z,zm,zr⟩:=exists_mem_ne (s:=M) big r
  obtain ⟨n,exp⟩:=(exposed_iff_extreme rm ⟨z,zm,zr⟩).mpr true_
  obtain ⟨q,qm,bottom⟩:=(M.erase r).exists_min_image (angle n r) ⟨z,mem_erase.mpr ⟨zr,zm⟩⟩
  obtain ⟨qr,qM⟩:=mem_erase.mp qm
  have edge:Edge M r q:=by
    refine ⟨rm,qM,qr.symm,?_⟩
    intro x xm xr xq
    exact lt_of_le_of_ne ((angle_iff_sign exp.1 (exp.2.2 q qM qr) (exp.2.2 x xm xr)).mp
      (bottom x (mem_erase.mpr ⟨xr,xm⟩))) (gp r rm q qM x xm qr.symm xr.symm xq.symm).symm
  obtain ⟨_,eq⟩:=(edge_exposes edge).2
  exact ⟨q,mem_vertices.mpr ⟨qM,physically_extreme eq⟩,edge⟩


private theorem trimmed_edge :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  let Exclusive (k:Nat) (p q:Point) (U:Finset Point):Prop :=
    U.card+1=k ∧ Poly U ∧ ((p∈U ∧ q∉U) ∨ (q∈U ∧ p∉U))
  let Repairs (k:Nat) (T:Finset Point) (p q:Point):Prop :=
    ∀z∈T,z≠p → z≠q → ∃U⊆T.erase z,Exclusive k p q U
  ∀ {k : Nat} (_ks : 5≤ k) {M : Finset Point} (_large : Largest k M) (_many : 3≤ M.card) {r : Point} (_here : r∈vertices M), ∃B⊆M,B.card≤ k^2/4 ∧ ∀T:Finset Point,vertices M⊆T → B⊆T → T⊆M →
      ∀q:Point,Edge T r q → Repairs k T r q := by
  classical
  intro Point det quad Poly GP Avoid Largest Edge RPoint coords IsHull vertices Exclusive Repairs k ks M large many r here
  have compressed_edge_support : ∀ {k : Nat} (_ks : 5≤ k) {M : Finset Point} (_largest : Largest k M) (_big : 3≤ M.card) {p q : Point} (_edge : Edge M p q), ∃W⊆M,p∈W ∧ q∈W ∧ W.card≤ 2+k^2/4 ∧
      ∀T:Finset Point,W⊆T → T⊆M → Repairs k T p q := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.compressed_edge_support
  have same_successor : ∀ {S : Finset Point} {a b c : Point} (_one : Edge S a b) (_two : Edge S a c), b=c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.same_successor
  have hull_successor : ∀ {M : Finset Point} (_gp : GP M) (_big : 2≤ M.card) {r : Point} (_rv : r∈vertices M), ∃q∈vertices M,Edge M r q := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.hull_successor
  classical
  obtain ⟨q,qv,edge⟩:=hull_successor large.1 (by omega) here
  obtain ⟨W,wm,rw_,qw,sz,holds⟩:=compressed_edge_support ks large many edge
  let ends:Finset Point:={r,q}
  have two:ends.card=2:=by simp [ends,edge.2.2.1]
  have v:ends⊆vertices M:=insert_subset here (singleton_subset_iff.mpr qv)
  have w:ends⊆W:=insert_subset rw_ (singleton_subset_iff.mpr qw)
  have cost:(W\ends).card≤ k^2/4:=by rw [card_sdiff_of_subset w,two];omega
  refine ⟨W\ends,sdiff_subset.trans wm,cost,?_⟩
  intro T vt bt tm y old
  have all:W⊆T:=by
    intro x xm
    by_cases ends_:x∈ends
    · exact vt (v ends_)
    · exact bt (mem_sdiff.mpr ⟨xm,ends_⟩)
  have now:Edge T r q:=⟨vt here,vt qv,edge.2.2.1,fun z zm=>edge.2.2.2 z (tm zm)⟩
  exact (same_successor old now).symm ▸ holds T all tm


private theorem all_hull_edge_quota :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  let Exclusive (k:Nat) (p q:Point) (U:Finset Point):Prop :=
    U.card+1=k ∧ Poly U ∧ ((p∈U ∧ q∉U) ∨ (q∈U ∧ p∉U))
  let Repairs (k:Nat) (T:Finset Point) (p q:Point):Prop :=
    ∀z∈T,z≠p → z≠q → ∃U⊆T.erase z,Exclusive k p q U
  let EdgeQuota (k:Nat) (T:Finset Point):Prop :=
    ∃A⊆vertices T,A.card=min (vertices T).card
      ((2^(k-2)+1-(vertices T).card*(2*k-3))/(k^2/4)) ∧ ∀p∈A,∀q:Point,Edge T p q → Repairs k T p q
  ∀ {k : Nat} (_ks : 9≤ k) {M : Finset Point} (_largest : Largest k M) (_big : 2^(k-2)+1≤ M.card), ∃T⊆M,T.card=2^(k-2)+1 ∧ GP T ∧ Avoid k T ∧ vertices T=vertices M ∧
      (∀r∈vertices T,Witness k T r) ∧ EdgeQuota k T := by
  classical
  intro Point det quad Poly GP Avoid Largest Edge along cross norm2 Exposes angle Rooted Apart Witness RPoint coords IsHull vertices Exclusive Repairs EdgeQuota k ks M largest big
  let carrier (S:Finset Point):Set RPoint:=coords '' (S:Set Point)
  let hull (S:Finset Point):Set RPoint:=convexHull ℝ (carrier S)
  let Keeps (k:Nat) (S T A:Finset Point):Prop :=
    A⊆vertices T ∧ (∀r∈A,Witness k T r) ∧
    (∀a∈A,∀b∈A,Edge S a b → Edge T a b)
  have mem_vertices : ∀ {S : Finset Point} {p : Point}, p∈vertices S ↔ p∈S ∧ IsHull S p := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_vertices
  have vertices_bound : ∀ {k : Nat} {S : Finset Point} (_many : 2≤ S.card) (_avoid : Avoid k S), (vertices S).card≤ k-1 := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.vertices_bound
  have retains_hull : ∀ {S T : Finset Point} (_sub : T⊆S) (_kept : vertices S⊆T), hull T=hull S ∧ vertices T=vertices S := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.retains_hull
  have selected_with_reserved : ∀ {k N : Nat} {S A B : Finset Point} (_ks : 3≤ k) (_maximal : Largest k S) (_n : 2≤ N) (_many : N≤ S.card) (_anchors : A⊆vertices S) (_reserve : B⊆S) (_room : B.card+A.card*(2*k-3)≤ N), ∃T⊆S,T.card=N ∧ GP T ∧ Avoid k T ∧ B⊆T ∧ Keeps k S T A := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.selected_with_reserved
  have trimmed_edge : ∀ {k : Nat} (_ks : 5≤ k) {M : Finset Point} (_large : Largest k M) (_many : 3≤ M.card) {r : Point} (_here : r∈vertices M), ∃B⊆M,B.card≤ k^2/4 ∧ ∀T:Finset Point,vertices M⊆T → B⊆T → T⊆M →
      ∀q:Point,Edge T r q → Repairs k T r q := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.trimmed_edge
  classical
  let X:=vertices M
  let N:=2^(k-2)+1
  let price:=k^2/4
  let core:=X.card*(2*k-3)
  let m:=min X.card ((N-core)/price)
  have top:=budget (show 7≤ k by omega)
  have n3:3≤ N:=by dsimp [N];omega
  have room:core≤ N:=(Nat.mul_le_mul_right (2*k-3) (vertices_bound (by omega) largest.2.1)).trans (all_budget ks)
  obtain ⟨A,ax,ct⟩:=exists_subset_card_eq (min_le_left X.card ((N-core)/price))
  have count:A.card=m:=ct
  have fits:m*price≤ N-core:=(Nat.mul_le_mul_right price (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have result (r:Point)(ra:r∈A) : ∃B⊆M,B.card≤ price ∧ ∀T:Finset Point,X⊆T → B⊆T → T⊆M →
      ∀q:Point,Edge T r q → Repairs k T r q := trimmed_edge (by omega) largest (by omega) (ax ra)
  let C:=fun r:Point=>if h:r∈A then Classical.choose (result r h) else ∅
  have hold (r:Point) (rm:r∈A) : C r⊆M ∧ (C r).card≤ price ∧ ∀T:Finset Point,X⊆T → C r⊆T → T⊆M →
      ∀q:Point,Edge T r q → Repairs k T r q := by
    simp only [C,dif_pos rm]
    exact Classical.choose_spec (result r rm)
  let R:=A.biUnion C
  have subset_:R⊆M:=by
    rintro x xm
    obtain ⟨r,ra,in_⟩:=mem_biUnion.mp xm
    exact (hold r ra).1 in_
  have size:R.card≤ m*price:=count ▸ card_biUnion_le_card_mul A C price (fun r rm=>(hold r rm).2.1)
  obtain ⟨T,tm,sz,tg,ta,rt,keep⟩:=selected_with_reserved (A:=X) (N:=N) (B:=R) (by omega) largest
    (by omega) big Subset.rfl subset_ (show R.card+core≤ N by omega)
  have xt:X⊆T:=fun p pm=>(mem_vertices.mp (keep.1 pm)).1
  have both:vertices T=X:=(retains_hull tm xt).2
  have good:∀r∈vertices T,Witness k T r:=fun r rm=>keep.2.1 r (both ▸ rm)
  refine ⟨T,tm,sz,tg,ta,both,good,A,?_,?_,?_⟩
  · rwa [both]
  · rwa [both]
  · intro p pm q edge
    exact (hold p pm).2.2 T xt (fun x xm=>rt (mem_biUnion.mpr ⟨p,pm,xm⟩)) tm q edge


open Filter Set in
open scoped Topology in
private theorem at_zero :
  let Point:=ℚ×ℚ
  let Tag:=Point×Bool
  let label_shift (D:Point→ Point) (i:Tag):Point:=if i.2 then D i.1 else (0,0)
  let place (D:Point→ Point) (t:ℚ) (i:Tag):Point :=
    (i.1.1+t*(label_shift D i).1,i.1.2+t*(label_shift D i).2)
  ∀ (D : Point→ Point) (i : Tag), place D 0 i=i.1 := by
  classical
  intro Point Tag label_shift place D i
  simp [place]


open Filter Set in
open scoped Topology in
private theorem at_false :
  let Point:=ℚ×ℚ
  let Tag:=Point×Bool
  let label_shift (D:Point→ Point) (i:Tag):Point:=if i.2 then D i.1 else (0,0)
  let place (D:Point→ Point) (t:ℚ) (i:Tag):Point :=
    (i.1.1+t*(label_shift D i).1,i.1.2+t*(label_shift D i).2)
  ∀ (D : Point→ Point) (t : ℚ) (p : Point), place D t (p,false)=p := by
  classical
  intro Point Tag label_shift place D t p
  simp [place,label_shift]


open Filter Set in
open scoped Topology in
private theorem base_mem :
  let Point:=ℚ×ℚ
  let Tag:=Point×Bool
  let labels (S A:Finset Point):Finset Tag:=(S×ˢ{false})∪(A×ˢ{true})
  ∀ {S A : Finset Point} (_sub : A⊆S) {i : Tag} (_mem : i∈labels S A), i.1∈S := by
  classical
  intro Point Tag labels S A sub i mem
  exact (mem_union.mp mem).elim (fun m=>(mem_product.mp m).1) (fun m=>sub (mem_product.mp m).1)


open Filter Set in
open scoped Topology in
private theorem true_mem :
  let Point:=ℚ×ℚ
  let Tag:=Point×Bool
  let labels (S A:Finset Point):Finset Tag:=(S×ˢ{false})∪(A×ˢ{true})
  ∀ {S A : Finset Point} {p : Point} (_mem : (p,true)∈labels S A), p∈A := by
  classical
  intro Point Tag labels S A p mem
  rcases mem_union.mp mem with old|new_
  · have :=(mem_product.mp old).2
    simp at this
  · exact (mem_product.mp new_).1


open Filter Set in
open scoped Topology in
private theorem duplicate_line :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let Tag:=Point×Bool
  let label_shift (D:Point→ Point) (i:Tag):Point:=if i.2 then D i.1 else (0,0)
  let place (D:Point→ Point) (t:ℚ) (i:Tag):Point :=
    (i.1.1+t*(label_shift D i).1,i.1.2+t*(label_shift D i).2)
  ∀ (D : Point→ Point) (t : ℚ) (p : Point) (i : Tag), det (place D t (p,false)) (place D t (p,true)) (place D t i)=t*cross (D p) p (place D t i) := by
  classical
  intro Point det cross Tag label_shift place D t p i
  have at_false : ∀ (D : Point→ Point) (t : ℚ) (p : Point), place D t (p,false)=p := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.at_false
  rw [at_false]
  unfold place det cross
  simp only [label_shift,if_true]
  ring


open Filter Set in
open scoped Topology in
private theorem stable_exists :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let Tag:=Point×Bool
  let labels (S A:Finset Point):Finset Tag:=(S×ˢ{false})∪(A×ˢ{true})
  let label_shift (D:Point→ Point) (i:Tag):Point:=if i.2 then D i.1 else (0,0)
  let place (D:Point→ Point) (t:ℚ) (i:Tag):Point :=
    (i.1.1+t*(label_shift D i).1,i.1.2+t*(label_shift D i).2)
  let Stable (S A:Finset Point) (D:Point→ Point) (t:ℚ) : Prop :=
    0< t ∧ (∀i∈labels S A,∀j∈labels S A,∀k∈labels S A,i.1≠j.1 → i.1≠k.1 → j.1≠k.1 →
      0< det i.1 j.1 k.1*det (place D t i) (place D t j) (place D t k)) ∧
    ∀p∈A,∀i∈labels S A,i.1≠p →
      0< cross (D p) p i.1*det (place D t (p,false)) (place D t (p,true)) (place D t i)
  ∀ (S A : Finset Point) (_old : GP S) (_sub : A⊆S) (D : Point→ Point) (_generic : ∀p∈A,∀z∈S,z≠p → cross (D p) p z≠0), ∃t:ℚ,Stable S A D t := by
  classical
  intro Point det GP cross Tag labels label_shift place Stable S A old sub D generic
  have at_zero : ∀ (D : Point→ Point) (i : Tag), place D 0 i=i.1 := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.at_zero
  have base_mem : ∀ {S A : Finset Point} (_sub : A⊆S) {i : Tag} (_mem : i∈labels S A), i.1∈S := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.base_mem
  have duplicate_line : ∀ (D : Point→ Point) (t : ℚ) (p : Point) (i : Tag), det (place D t (p,false)) (place D t (p,true)) (place D t i)=t*cross (D p) p (place D t i) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.duplicate_line
  classical
  let F:=labels S A
  have triples (i j k:↥F) : ∀ᶠ t:ℚ in 𝓝 0,i.val.1≠j.val.1 → i.val.1≠k.val.1 → j.val.1≠k.val.1 →
      0< det i.val.1 j.val.1 k.val.1*det (place D t i) (place D t j) (place D t k) := by
    by_cases a:i.val.1=j.val.1
    · exact Eventually.of_forall (fun _ n=>False.elim (n a))
    by_cases b:i.val.1=k.val.1
    · exact Eventually.of_forall (fun _ _ n=>False.elim (n b))
    by_cases c:j.val.1=k.val.1
    · exact Eventually.of_forall (fun _ _ _ n=>False.elim (n c))
    have base:=old _ (base_mem sub i.property) _ (base_mem sub j.property) _ (base_mem sub k.property) a b c
    have continuous:Continuous (fun t:ℚ=>det i.val.1 j.val.1 k.val.1*det (place D t i) (place D t j) (place D t k)):=by
      dsimp [det,place]
      fun_prop
    have pos:0< det i.val.1 j.val.1 k.val.1*det (place D 0 i) (place D 0 j) (place D 0 k):=by
      simp only [at_zero]
      nlinarith only [sq_pos_of_ne_zero base]
    have event:∀ᶠ t:ℚ in 𝓝 0,0< det i.val.1 j.val.1 k.val.1*det (place D t i) (place D t j) (place D t k):=
      (isOpen_lt continuous_const continuous).mem_nhds pos
    exact event.mono (fun _ h _ _ _=>h)
  have pairs (p:↥A)(i:↥F):∀ᶠt:ℚ in 𝓝 0,i.val.1≠p.val →
      0< cross (D p) p i.val.1*cross (D p) p (place D t i) := by
    by_cases eq:i.val.1=p.val
    · exact Eventually.of_forall (fun _ n=>False.elim (n eq))
    have base:=generic p p.property _ (base_mem sub i.property) eq
    have continuous:Continuous (fun t:ℚ=>cross (D p) p i.val.1*cross (D p) p (place D t i)):=by
      exact cross_path_continuous (D p) p i.val.1 (label_shift D i)
    have pos:0< cross (D p) p i.val.1*cross (D p) p (place D 0 i):=by
      rw [at_zero]
      nlinarith only [sq_pos_of_ne_zero base]
    have event:∀ᶠt:ℚ in 𝓝 0,0< cross (D p) p i.val.1*cross (D p) p (place D t i):=
      (isOpen_lt continuous_const continuous).mem_nhds pos
    exact event.mono (fun _ h _=>h)
  have X:=eventually_all.mpr (fun i:↥F=>eventually_all.mpr (fun j:↥F=>eventually_all.mpr (triples i j)))
  have Y:=eventually_all.mpr (fun p:↥A=>eventually_all.mpr (pairs p))
  obtain ⟨a,b,bounds,within⟩:=(X.and Y).exists_Ioo_subset
  obtain ⟨t,positive,tb⟩:=exists_between bounds.2
  obtain ⟨first,last⟩:=within ⟨bounds.1.trans positive,tb⟩
  refine ⟨t,positive,fun i im j jm k km=>first ⟨i,im⟩ ⟨j,jm⟩ ⟨k,km⟩,?_⟩
  intro p pm i im eq
  have strict:=mul_pos positive (last ⟨p,pm⟩ ⟨i,im⟩ eq)
  rw [duplicate_line]
  linarith only [strict]


open Filter Set in
open scoped Topology in
private theorem different_labels :
  let Point:=ℚ×ℚ
  let Tag:=Point×Bool
  ∀ {i j : Tag} (_eq : i.1=j.1) (_ij : i≠j), (i=(i.1,false) ∧ j=(i.1,true)) ∨ (i=(i.1,true) ∧ j=(i.1,false)) := by
  classical
  intro Point Tag i j eq ij
  obtain ⟨p,s⟩:=i;obtain ⟨q,t⟩:=j
  change p=q at eq
  subst q
  cases s <;> cases t <;> simp_all


open Filter Set in
open scoped Topology in
private theorem outside_same :
  let Point:=ℚ×ℚ
  let Tag:=Point×Bool
  ∀ {i : Tag} {p : Point} (_one : i≠(p,false)) (_two : i≠(p,true)), i.1≠p := by
  classical
  intro Point Tag i p one two
  obtain ⟨q,b⟩:=i
  cases b <;> intro eq <;> cases eq <;> contradiction


open Filter Set in
open scoped Topology in
private theorem root_pair_nonzero :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let Tag:=Point×Bool
  let labels (S A:Finset Point):Finset Tag:=(S×ˢ{false})∪(A×ˢ{true})
  let label_shift (D:Point→ Point) (i:Tag):Point:=if i.2 then D i.1 else (0,0)
  let place (D:Point→ Point) (t:ℚ) (i:Tag):Point :=
    (i.1.1+t*(label_shift D i).1,i.1.2+t*(label_shift D i).2)
  let Stable (S A:Finset Point) (D:Point→ Point) (t:ℚ) : Prop :=
    0< t ∧ (∀i∈labels S A,∀j∈labels S A,∀k∈labels S A,i.1≠j.1 → i.1≠k.1 → j.1≠k.1 →
      0< det i.1 j.1 k.1*det (place D t i) (place D t j) (place D t k)) ∧
    ∀p∈A,∀i∈labels S A,i.1≠p →
      0< cross (D p) p i.1*det (place D t (p,false)) (place D t (p,true)) (place D t i)
  ∀ {S A : Finset Point} {D : Point→ Point} {t : ℚ} (_h : Stable S A D t) {i j k : Tag} (_im : i∈labels S A) (_jm : j∈labels S A) (_km : k∈labels S A) (_ij : i≠j) (_ik : i≠k) (_jk : j≠k) (_same : i.1=j.1), det (place D t i) (place D t j) (place D t k)≠0 := by
  classical
  intro Point det cross Tag labels label_shift place Stable S A D t h i j k im jm km ij ik jk same
  have det_swap12 : ∀ (p q r : Point), det q p r = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_swap12
  have true_mem : ∀ {S A : Finset Point} {p : Point} (_mem : (p,true)∈labels S A), p∈A := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.true_mem
  have different_labels : ∀ {i j : Tag} (_eq : i.1=j.1) (_ij : i≠j), (i=(i.1,false) ∧ j=(i.1,true)) ∨ (i=(i.1,true) ∧ j=(i.1,false)) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.different_labels
  have outside_same : ∀ {i : Tag} {p : Point} (_one : i≠(p,false)) (_two : i≠(p,true)), i.1≠p := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.outside_same
  rcases different_labels same ij with ⟨old,new_⟩|⟨new_,old⟩
  · have off:=outside_same (show k≠(i.1,false) from old ▸ ik.symm) (show k≠(i.1,true) from new_ ▸ jk.symm)
    have z:=h.2.2 i.1 (true_mem (new_ ▸ jm)) k km off
    rw [←old,←new_] at z
    exact fun e=>z.ne' (by rw [e,mul_zero])
  · have off:=outside_same (show k≠(i.1,false) from old ▸ jk.symm) (show k≠(i.1,true) from new_ ▸ ik.symm)
    have z:=h.2.2 i.1 (true_mem (new_ ▸ im)) k km off
    rw [←old,←new_] at z
    rw [det_swap12]
    exact neg_ne_zero.mpr (fun e=>z.ne' (by rw [e,mul_zero]))


open Filter Set in
open scoped Topology in
private theorem general_labels :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let Tag:=Point×Bool
  let labels (S A:Finset Point):Finset Tag:=(S×ˢ{false})∪(A×ˢ{true})
  let label_shift (D:Point→ Point) (i:Tag):Point:=if i.2 then D i.1 else (0,0)
  let place (D:Point→ Point) (t:ℚ) (i:Tag):Point :=
    (i.1.1+t*(label_shift D i).1,i.1.2+t*(label_shift D i).2)
  let Stable (S A:Finset Point) (D:Point→ Point) (t:ℚ) : Prop :=
    0< t ∧ (∀i∈labels S A,∀j∈labels S A,∀k∈labels S A,i.1≠j.1 → i.1≠k.1 → j.1≠k.1 →
      0< det i.1 j.1 k.1*det (place D t i) (place D t j) (place D t k)) ∧
    ∀p∈A,∀i∈labels S A,i.1≠p →
      0< cross (D p) p i.1*det (place D t (p,false)) (place D t (p,true)) (place D t i)
  ∀ {S A : Finset Point} {D : Point→ Point} {t : ℚ} (_h : Stable S A D t) {i j k : Tag} (_im : i∈labels S A) (_jm : j∈labels S A) (_km : k∈labels S A) (_ij : i≠j) (_ik : i≠k) (_jk : j≠k), det (place D t i) (place D t j) (place D t k)≠0 := by
  classical
  intro Point det cross Tag labels label_shift place Stable S A D t h i j k im jm km ij ik jk
  have det_rotate : ∀ (a b c : Point), det c a b = det a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_rotate
  have det_swap23 : ∀ (p q r : Point), det p r q = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_swap23
  have root_pair_nonzero : ∀ {S A : Finset Point} {D : Point→ Point} {t : ℚ} (_h : Stable S A D t) {i j k : Tag} (_im : i∈labels S A) (_jm : j∈labels S A) (_km : k∈labels S A) (_ij : i≠j) (_ik : i≠k) (_jk : j≠k) (_same : i.1=j.1), det (place D t i) (place D t j) (place D t k)≠0 := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.root_pair_nonzero
  by_cases same:i.1=j.1
  · exact root_pair_nonzero h im jm km ij ik jk same
  by_cases same':i.1=k.1
  · rw [det_swap23]
    exact neg_ne_zero.mpr (root_pair_nonzero h im km jm ik ij jk.symm same')
  by_cases same'':j.1=k.1
  · rw [det_rotate (place D t j) (place D t k) (place D t i)]
    exact root_pair_nonzero h jm km im jk ij.symm ik.symm same''
  have z:=h.2.1 i im j jm k km same same' same''
  exact fun eq=>z.ne' (by rw [eq,mul_zero])


open Filter Set in
open scoped Topology in
private theorem realized :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let Tag:=Point×Bool
  let labels (S A:Finset Point):Finset Tag:=(S×ˢ{false})∪(A×ˢ{true})
  let label_shift (D:Point→ Point) (i:Tag):Point:=if i.2 then D i.1 else (0,0)
  let place (D:Point→ Point) (t:ℚ) (i:Tag):Point :=
    (i.1.1+t*(label_shift D i).1,i.1.2+t*(label_shift D i).2)
  let Stable (S A:Finset Point) (D:Point→ Point) (t:ℚ) : Prop :=
    0< t ∧ (∀i∈labels S A,∀j∈labels S A,∀k∈labels S A,i.1≠j.1 → i.1≠k.1 → j.1≠k.1 →
      0< det i.1 j.1 k.1*det (place D t i) (place D t j) (place D t k)) ∧
    ∀p∈A,∀i∈labels S A,i.1≠p →
      0< cross (D p) p i.1*det (place D t (p,false)) (place D t (p,true)) (place D t i)
  ∀ {S A : Finset Point} {D : Point→ Point} {t : ℚ} (_h : Stable S A D t) (_n : 3≤ S.card), Set.InjOn (place D t) (labels S A) ∧ GP ((labels S A).image (place D t)) := by
  classical
  intro Point det GP cross Tag labels label_shift place Stable S A D t h n
  have general_labels : ∀ {S A : Finset Point} {D : Point→ Point} {t : ℚ} (_h : Stable S A D t) {i j k : Tag} (_im : i∈labels S A) (_jm : j∈labels S A) (_km : k∈labels S A) (_ij : i≠j) (_ik : i≠k) (_jk : j≠k), det (place D t i) (place D t j) (place D t k)≠0 := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.general_labels
  classical
  constructor
  · intro i im j jm eq
    by_contra diff
    have bound:({i.1,j.1}:Finset Point).card< S.card:=by
      have z:=card_insert_le i.1 ({j.1}:Finset Point)
      simp only [Finset.card_singleton] at z
      omega
    obtain ⟨p,pm,notOld⟩:=exists_mem_notMem_of_card_lt_card bound
    let k:Tag:=(p,false)
    have km:k∈labels S A:=mem_union_left _ (mem_product.mpr ⟨pm,mem_singleton_self _⟩)
    have ik:i≠k:=fun e=>notOld ((congrArg Prod.fst e) ▸ mem_insert_self ..)
    have jk:j≠k:=fun e=>notOld ((congrArg Prod.fst e) ▸ mem_insert_of_mem (mem_singleton_self _))
    have non:=general_labels h im jm km diff ik jk
    apply non
    rw [eq]
    simp [det]
  · rintro a ha b hb c hc ab ac bc
    obtain ⟨i,im,rfl⟩:=mem_image.mp ha
    obtain ⟨j,jm,rfl⟩:=mem_image.mp hb
    obtain ⟨k,km,rfl⟩:=mem_image.mp hc
    exact general_labels h im jm km (fun e=>ab (congrArg _ e)) (fun e=>ac (congrArg _ e)) (fun e=>bc (congrArg _ e))


private theorem mem_origin :
  let Point:=ℚ×ℚ
  let Tag:=Point×Bool
  let origins (b:Bool) (U:Finset Tag):Finset Point:=(U.filter (fun i=>i.2=b)).image Prod.fst
  ∀ {b : Bool} {U : Finset Tag} {p : Point}, p∈origins b U ↔ (p,b)∈U := by
  classical
  intro Point Tag origins b U p
  constructor
  · intro m
    obtain ⟨⟨a,z⟩,am,d⟩:=mem_image.mp m
    have y:=mem_filter.mp am
    change a=p at d
    subst a
    
    exact (show (p,z)=(p,b) from Prod.ext rfl y.2) ▸ y.1
  · intro m
    exact mem_image.mpr ⟨(p,b),mem_filter.mpr ⟨m,rfl⟩,rfl⟩


private theorem mem_double :
  let Point:=ℚ×ℚ
  let Tag:=Point×Bool
  let origins (b:Bool) (U:Finset Tag):Finset Point:=(U.filter (fun i=>i.2=b)).image Prod.fst
  let doubled (U:Finset Tag):Finset Point:=origins false U ∩ origins true U
  ∀ {U : Finset Tag} {p : Point}, p∈doubled U ↔ (p,false)∈U ∧ (p,true)∈U := by
  classical
  intro Point Tag origins doubled U p
  have mem_origin : ∀ {b : Bool} {U : Finset Tag} {p : Point}, p∈origins b U ↔ (p,b)∈U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_origin
  simp only [doubled,mem_inter,mem_origin]


private theorem union_roots :
  let Point:=ℚ×ℚ
  let Tag:=Point×Bool
  let origins (b:Bool) (U:Finset Tag):Finset Point:=(U.filter (fun i=>i.2=b)).image Prod.fst
  let roots (U:Finset Tag):Finset Point:=U.image Prod.fst
  ∀ (U : Finset Tag), origins false U ∪ origins true U=roots U := by
  classical
  intro Point Tag origins roots U
  have mem_origin : ∀ {b : Bool} {U : Finset Tag} {p : Point}, p∈origins b U ↔ (p,b)∈U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_origin
  ext p
  constructor
  · intro m
    rcases mem_union.mp m with a|a
    · exact mem_image.mpr ⟨(p,false),mem_origin.mp a,rfl⟩
    · exact mem_image.mpr ⟨(p,true),mem_origin.mp a,rfl⟩
  · intro m
    obtain ⟨⟨a,b⟩,am,eq⟩:=mem_image.mp m
    change a=p at eq
    subst a
    cases b
    · exact mem_union_left _ (mem_origin.mpr am)
    · exact mem_union_right _ (mem_origin.mpr am)


private theorem root_count :
  let Point:=ℚ×ℚ
  let Tag:=Point×Bool
  let origins (b:Bool) (U:Finset Tag):Finset Point:=(U.filter (fun i=>i.2=b)).image Prod.fst
  let roots (U:Finset Tag):Finset Point:=U.image Prod.fst
  let doubled (U:Finset Tag):Finset Point:=origins false U ∩ origins true U
  ∀ (U : Finset Tag), (roots U).card+(doubled U).card=U.card := by
  classical
  intro Point Tag origins roots doubled U
  have union_roots : ∀ (U : Finset Tag), origins false U ∪ origins true U=roots U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.union_roots
  classical
  let B:=fun b:Bool=>U.filter (fun i=>i.2=b)
  have c (b:Bool):(origins b U).card=(B b).card:=by
    apply card_image_of_injOn
    intro i hi j hj equal
    exact Prod.ext equal ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have un:(B false)∪(B true)=U:=by
    ext i
    constructor
    · intro m;exact (mem_union.mp m).elim (fun t=>(mem_filter.mp t).1) (fun t=>(mem_filter.mp t).1)
    · intro m
      cases hit:i.2
      · exact mem_union_left _ (mem_filter.mpr ⟨m,hit⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨m,hit⟩)
  have dis:Disjoint (B false) (B true):=disjoint_left.mpr (fun _ left right=>
    Bool.noConfusion (((mem_filter.mp left).2).symm.trans (mem_filter.mp right).2))
  have both:=card_union_add_card_inter (origins false U) (origins true U)
  rw [union_roots,c,c,←card_union_of_disjoint dis,un] at both
  exact both


private theorem roots_in :
  let Point:=ℚ×ℚ
  let Tag:=Point×Bool
  let labels (S A:Finset Point):Finset Tag:=(S×ˢ{false})∪(A×ˢ{true})
  let roots (U:Finset Tag):Finset Point:=U.image Prod.fst
  ∀ {S A : Finset Point} {U : Finset Tag} (_u : U⊆labels S A) (_sub : A⊆S), roots U⊆S := by
  classical
  intro Point Tag labels roots S A U u sub _ hi
  obtain ⟨i,im,rfl⟩:=mem_image.mp hi
  exact (mem_union.mp (u im)).elim (fun x=>(mem_product.mp x).1) (fun x=>sub (mem_product.mp x).1)


private theorem doubled_in :
  let Point:=ℚ×ℚ
  let Tag:=Point×Bool
  let labels (S A:Finset Point):Finset Tag:=(S×ˢ{false})∪(A×ˢ{true})
  let origins (b:Bool) (U:Finset Tag):Finset Point:=(U.filter (fun i=>i.2=b)).image Prod.fst
  let doubled (U:Finset Tag):Finset Point:=origins false U ∩ origins true U
  ∀ {S A : Finset Point} {U : Finset Tag} (_u : U⊆labels S A), doubled U⊆A := by
  classical
  intro Point Tag labels origins doubled S A U u
  have mem_double : ∀ {U : Finset Tag} {p : Point}, p∈doubled U ↔ (p,false)∈U ∧ (p,true)∈U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_double
  intro p m
  have t:=u (mem_double.mp m).2
  rcases mem_union.mp t with s|s
  · have :=(mem_product.mp s).2
    simp at this
  · exact (mem_product.mp s).1


private theorem double_is_root :
  let Point:=ℚ×ℚ
  let Tag:=Point×Bool
  let origins (b:Bool) (U:Finset Tag):Finset Point:=(U.filter (fun i=>i.2=b)).image Prod.fst
  let roots (U:Finset Tag):Finset Point:=U.image Prod.fst
  let doubled (U:Finset Tag):Finset Point:=origins false U ∩ origins true U
  ∀ {U : Finset Tag}, doubled U⊆roots U := by
  classical
  intro Point Tag origins roots doubled U
  have mem_double : ∀ {U : Finset Tag} {p : Point}, p∈doubled U ↔ (p,false)∈U ∧ (p,true)∈U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_double
  exact fun p m=>mem_image.mpr ⟨(p,false),(mem_double.mp m).1,rfl⟩


private theorem roots_polygon :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let Tag:=Point×Bool
  let labels (S A:Finset Point):Finset Tag:=(S×ˢ{false})∪(A×ˢ{true})
  let label_shift (D:Point→ Point) (i:Tag):Point:=if i.2 then D i.1 else (0,0)
  let place (D:Point→ Point) (t:ℚ) (i:Tag):Point :=
    (i.1.1+t*(label_shift D i).1,i.1.2+t*(label_shift D i).2)
  let Stable (S A:Finset Point) (D:Point→ Point) (t:ℚ) : Prop :=
    0< t ∧ (∀i∈labels S A,∀j∈labels S A,∀k∈labels S A,i.1≠j.1 → i.1≠k.1 → j.1≠k.1 →
      0< det i.1 j.1 k.1*det (place D t i) (place D t j) (place D t k)) ∧
    ∀p∈A,∀i∈labels S A,i.1≠p →
      0< cross (D p) p i.1*det (place D t (p,false)) (place D t (p,true)) (place D t i)
  let roots (U:Finset Tag):Finset Point:=U.image Prod.fst
  ∀ {S A : Finset Point} {D : Point→ Point} {t : ℚ} (_h : Stable S A D t) {U : Finset Tag} (_sub : U⊆labels S A) (_poly : Poly (U.image (place D t))), Poly (roots U) := by
  classical
  intro Point det quad Poly cross Tag labels label_shift place Stable roots S A D t h U sub poly a ha b hb c hc d hd
  rcases eq_or_ne a b with rfl|ab
  · simp [quad,det,mul_comm]
  rcases eq_or_ne a c with rfl|ac
  · simp [quad,det,mul_comm]
  rcases eq_or_ne a d with rfl|ad
  · simp [quad,det,mul_comm]
  rcases eq_or_ne b c with rfl|bc
  · simp [quad,det,mul_comm]
  rcases eq_or_ne b d with rfl|bd
  · simp [quad,det,mul_comm]
  rcases eq_or_ne c d with rfl|cd
  · simp [quad,det,mul_comm]
  obtain ⟨i,iu,rfl⟩:=mem_image.mp ha
  obtain ⟨j,ju,rfl⟩:=mem_image.mp hb
  obtain ⟨k,ku,rfl⟩:=mem_image.mp hc
  obtain ⟨l,lu,rfl⟩:=mem_image.mp hd
  have a:=h.2.1 i (sub iu) j (sub ju) k (sub ku) ab ac bc
  have b:=h.2.1 i (sub iu) j (sub ju) l (sub lu) ab ad bd
  have c:=h.2.1 i (sub iu) k (sub ku) l (sub lu) ac ad cd
  have d:=h.2.1 j (sub ju) k (sub ku) l (sub lu) bc bd cd
  have ground:=poly _ (mem_image_of_mem _ iu) _ (mem_image_of_mem _ ju) _ (mem_image_of_mem _ ku) _ (mem_image_of_mem _ lu)
  exact transfer_four a b c d ground


private theorem matching :
  ∀ {a x y : ℚ} (_h : 0< a*x) (_j : 0< a*y), 0< x*y := by
  classical
  intro a x y h j
  rcases mul_pos_iff.mp h with i|i <;> rcases mul_pos_iff.mp j with k|k
  · exact mul_pos i.2 k.2
  · exact False.elim (i.1.asymm k.1)
  · exact False.elim (k.1.asymm i.1)
  · exact mul_pos_of_neg_of_neg i.2 k.2


private theorem signs :
  ∀ {x y u v : ℚ} (_xu : 0< x*u) (_yv : 0< y*v) (_same : 0≤ u*v), 0< x ↔ 0< y := by
  classical
  intro x y u v xu yv same
  have un:u≠0:=fun z=>xu.ne' (by rw [z,mul_zero])
  have vn:v≠0:=fun z=>yv.ne' (by rw [z,mul_zero])
  have positive:=lt_of_le_of_ne same (mul_ne_zero un vn).symm
  rcases mul_pos_iff.mp positive with a|a
  · exact iff_of_true ((mul_pos_iff_of_pos_right a.1).mp xu) ((mul_pos_iff_of_pos_right a.2).mp yv)
  · have xx:x< 0:=((mul_pos_iff.mp xu).resolve_left (fun z=>z.2.asymm a.1)).1
    have yy:y< 0:=((mul_pos_iff.mp yv).resolve_left (fun z=>z.2.asymm a.2)).1
    exact iff_of_false xx.not_gt yy.not_gt


private theorem uniform_at_double :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let Tag:=Point×Bool
  let labels (S A:Finset Point):Finset Tag:=(S×ˢ{false})∪(A×ˢ{true})
  let label_shift (D:Point→ Point) (i:Tag):Point:=if i.2 then D i.1 else (0,0)
  let place (D:Point→ Point) (t:ℚ) (i:Tag):Point :=
    (i.1.1+t*(label_shift D i).1,i.1.2+t*(label_shift D i).2)
  let Stable (S A:Finset Point) (D:Point→ Point) (t:ℚ) : Prop :=
    0< t ∧ (∀i∈labels S A,∀j∈labels S A,∀k∈labels S A,i.1≠j.1 → i.1≠k.1 → j.1≠k.1 →
      0< det i.1 j.1 k.1*det (place D t i) (place D t j) (place D t k)) ∧
    ∀p∈A,∀i∈labels S A,i.1≠p →
      0< cross (D p) p i.1*det (place D t (p,false)) (place D t (p,true)) (place D t i)
  let origins (b:Bool) (U:Finset Tag):Finset Point:=(U.filter (fun i=>i.2=b)).image Prod.fst
  let roots (U:Finset Tag):Finset Point:=U.image Prod.fst
  let doubled (U:Finset Tag):Finset Point:=origins false U ∩ origins true U
  let OneSide (d p:Point) (U:Finset Point):Prop:=
    ∀x∈U,x≠p → ∀y∈U,y≠p → (0< cross d p x ↔ 0< cross d p y)
  ∀ {S A : Finset Point} {D : Point→ Point} {t : ℚ} (_h : Stable S A D t) {U : Finset Tag} (_sub : U⊆labels S A) (_poly : Poly (U.image (place D t))) {p : Point} (_dup : p∈doubled U), OneSide (D p) p (roots U) := by
  classical
  intro Point det quad Poly cross Tag labels label_shift place Stable origins roots doubled OneSide S A D t h U sub poly p dup
  have mem_double : ∀ {U : Finset Tag} {p : Point}, p∈doubled U ↔ (p,false)∈U ∧ (p,true)∈U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.mem_double
  have doubled_in : ∀ {S A : Finset Point} {U : Finset Tag} (_u : U⊆labels S A), doubled U⊆A := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.doubled_in
  have matching : ∀ {a x y : ℚ} (_h : 0< a*x) (_j : 0< a*y), 0< x*y := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.matching
  have signs : ∀ {x y u v : ℚ} (_xu : 0< x*u) (_yv : 0< y*v) (_same : 0≤ u*v), 0< x ↔ 0< y := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.signs
  intro x hx xp y hy yp
  rcases eq_or_ne x y with rfl|xy
  · rfl
  have ap:=doubled_in sub dup
  have endpoints:=mem_double.mp dup
  obtain ⟨i,im,rfl⟩:=mem_image.mp hx
  obtain ⟨j,jm,rfl⟩:=mem_image.mp hy
  let f:=place D t
  have a:=h.2.1 (p,false) (sub endpoints.1) i (sub im) j (sub jm) xp.symm yp.symm xy
  have b:=h.2.1 (p,true) (sub endpoints.2) i (sub im) j (sub jm) xp.symm yp.symm xy
  have coherent:0< det (f (p,false)) (f i) (f j)*det (f (p,true)) (f i) (f j):=matching a b
  have check:=poly (f (p,false)) (mem_image_of_mem _ endpoints.1) (f (p,true)) (mem_image_of_mem _ endpoints.2)
    (f i) (mem_image_of_mem _ im) (f j) (mem_image_of_mem _ jm)
  have aligned:0≤ det (f (p,false)) (f (p,true)) (f i)*det (f (p,false)) (f (p,true)) (f j):=by
    apply (mul_nonneg_iff_of_pos_right coherent).mp
    simpa only [quad,mul_assoc] using check
  exact signs (h.2.2 p ap i (sub im) xp) (h.2.2 p ap j (sub jm) yp) aligned


private theorem label_count :
  let Point:=ℚ×ℚ
  let Tag:=Point×Bool
  let labels (S A:Finset Point):Finset Tag:=(S×ˢ{false})∪(A×ˢ{true})
  ∀ (S A : Finset Point), (labels S A).card=S.card+A.card := by
  classical
  intro Point Tag labels S A
  have sep:Disjoint (S×ˢ({false}:Finset Bool)) (A×ˢ({true}:Finset Bool)):=by
    apply disjoint_left.mpr
    intro i a b
    have z: i.2=false:=mem_singleton.mp (mem_product.mp a).2
    have w: i.2=true:=mem_singleton.mp (mem_product.mp b).2
    exact Bool.noConfusion (z.symm.trans w)
  simp only [labels,card_union_of_disjoint sep,card_product,card_product,card_singleton,card_singleton,Nat.mul_one,Nat.mul_one]


private theorem surplus :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let OneSide (d p:Point) (U:Finset Point):Prop:=
    ∀x∈U,x≠p → ∀y∈U,y≠p → (0< cross d p x ↔ 0< cross d p y)
  ∀ {k : Nat} {M Z A : Finset Point} (_large : Largest k M) (_old : Z⊆M) (_n : 3≤(M\Z).card) (_which : A⊆M\Z) (_count : A.card=Z.card+1) (D : Point→ Point) (_generic : ∀p∈A,∀z∈M\Z,z≠p → cross (D p) p z≠0), ∃ U⊆M\Z, ∃B⊆A,B⊆U ∧ 0< B.card ∧ U.card+B.card=k ∧ Poly U ∧
      ∀p∈B,OneSide (D p) p U := by
  classical
  intro Point det quad Poly GP Avoid Largest cross OneSide k M Z A large old n which count D generic
  let Tag:=Point×Bool
  let labels (S A:Finset Point):Finset Tag:=(S×ˢ{false})∪(A×ˢ{true})
  let label_shift (D:Point→ Point) (i:Tag):Point:=if i.2 then D i.1 else (0,0)
  let place (D:Point→ Point) (t:ℚ) (i:Tag):Point :=
    (i.1.1+t*(label_shift D i).1,i.1.2+t*(label_shift D i).2)
  let Stable (S A:Finset Point) (D:Point→ Point) (t:ℚ) : Prop :=
    0< t ∧ (∀i∈labels S A,∀j∈labels S A,∀k∈labels S A,i.1≠j.1 → i.1≠k.1 → j.1≠k.1 →
      0< det i.1 j.1 k.1*det (place D t i) (place D t j) (place D t k)) ∧
    ∀p∈A,∀i∈labels S A,i.1≠p →
      0< cross (D p) p i.1*det (place D t (p,false)) (place D t (p,true)) (place D t i)
  let origins (b:Bool) (U:Finset Tag):Finset Point:=(U.filter (fun i=>i.2=b)).image Prod.fst
  let roots (U:Finset Tag):Finset Point:=U.image Prod.fst
  let doubled (U:Finset Tag):Finset Point:=origins false U ∩ origins true U
  have stable_exists : ∀ (S A : Finset Point) (_old : GP S) (_sub : A⊆S) (D : Point→ Point) (_generic : ∀p∈A,∀z∈S,z≠p → cross (D p) p z≠0), ∃t:ℚ,Stable S A D t := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.stable_exists
  have realized : ∀ {S A : Finset Point} {D : Point→ Point} {t : ℚ} (_h : Stable S A D t) (_n : 3≤ S.card), Set.InjOn (place D t) (labels S A) ∧ GP ((labels S A).image (place D t)) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.realized
  have root_count : ∀ (U : Finset Tag), (roots U).card+(doubled U).card=U.card := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.root_count
  have roots_in : ∀ {S A : Finset Point} {U : Finset Tag} (_u : U⊆labels S A) (_sub : A⊆S), roots U⊆S := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.roots_in
  have doubled_in : ∀ {S A : Finset Point} {U : Finset Tag} (_u : U⊆labels S A), doubled U⊆A := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.doubled_in
  have double_is_root : ∀ {U : Finset Tag}, doubled U⊆roots U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.double_is_root
  have roots_polygon : ∀ {S A : Finset Point} {D : Point→ Point} {t : ℚ} (_h : Stable S A D t) {U : Finset Tag} (_sub : U⊆labels S A) (_poly : Poly (U.image (place D t))), Poly (roots U) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.roots_polygon
  have uniform_at_double : ∀ {S A : Finset Point} {D : Point→ Point} {t : ℚ} (_h : Stable S A D t) {U : Finset Tag} (_sub : U⊆labels S A) (_poly : Poly (U.image (place D t))) {p : Point} (_dup : p∈doubled U), OneSide (D p) p (roots U) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.uniform_at_double
  have label_count : ∀ (S A : Finset Point), (labels S A).card=S.card+A.card := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.label_count
  classical
  let S:=M\Z
  let L:=labels S A
  have S0:S⊆M:=sdiff_subset
  have gp:GP S:=fun a ha b hb c hc=>large.1 a (S0 ha) b (S0 hb) c (S0 hc)
  obtain ⟨t,st⟩:=stable_exists S A gp which D generic
  let f:=place D t
  obtain ⟨inj,simple⟩:=realized st n
  have size:(L.image f).card=M.card+1:=by
    rw [card_image_of_injOn inj,label_count,count]
    have :=card_sdiff_add_card_eq_card old
    dsimp [S]
    omega
  have fails:¬Avoid k (L.image f):=fun av=>by
    have lim:=large.2.2 (L.image f) simple av
    omega
  unfold Avoid at fails
  push Not at fails
  obtain ⟨W,sub,wc,poly⟩:=fails
  let T:=L.filter (fun i=>f i∈W)
  have tL:T⊆L:=filter_subset ..
  have eq:T.image f=W:=by
    ext z
    constructor
    · rintro mem
      obtain ⟨i,im,rfl⟩:=mem_image.mp mem
      exact (mem_filter.mp im).2
    · intro mem
      obtain ⟨i,im,rfl⟩:=mem_image.mp (sub mem)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨im,mem⟩)
  have rootOld:=roots_in tL which
  have shape:Poly (T.image f):=eq ▸ poly
  have Tcount:T.card=k:=by rw [←(card_image_of_injOn (inj.mono tL)),eq,wc]
  have add:=(root_count T).trans Tcount
  have small:Poly (roots T):=roots_polygon st tL shape
  have non:0<(doubled T).card:=by
    by_contra! z
    exact large.2.1 _ (rootOld.trans S0) (by omega) small
  exact ⟨roots T,rootOld,doubled T,doubled_in tL,double_is_root,non,add,small,fun _ m=>uniform_at_double st tL shape m⟩


private theorem edge_direction :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  ∀ {S : Finset Point} {p q : Point} (_e : Edge S p q), ∃d:Point,cross d p q< 0 ∧ (∀z∈S,z≠p → z≠q → 0< cross d p z) ∧
      ∀z∈S,z≠p → cross d p z≠0 := by
  classical
  intro Point det Edge cross S p q e
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  have edge_exposes : ∀ {S : Finset Point} {a b : Point} (_edge : Edge S a b), (∃n,Exposes n S a) ∧ (∃n,Exposes n S b) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.edge_exposes
  have angle_lt_of_area : ∀ {n r x y : Point} (_p : 0< norm2 n) (_u : 0< along n r x) (_v : 0< along n r y) (_side : 0< det r x y), angle n r x< angle n r y := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.angle_lt_of_area
  have isolate_min : ∀ {S : Finset Point} {p q n : Point} (_below : ∀x∈S,x≠p → x≠q → angle n p q< angle n p x), ∃t:ℚ,angle n p q< t ∧ (∀x∈S,x≠p → x≠q → t< angle n p x) ∧
      ∀x∈S,x≠p → angle n p x≠t := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.isolate_min
  obtain ⟨n,ex⟩:=(edge_exposes e).1
  have pq:=e.2.2.1
  obtain ⟨t,below,other,_⟩:=isolate_min (S:=S) (n:=n) (p:=p) (q:=q) (by
    intro x hx xp xq
    exact angle_lt_of_area ex.1 (ex.2.2 q e.2.1 pq.symm) (ex.2.2 x hx xp) (e.2.2.2 x hx xp xq))
  let d:Point:=(n.1-t*n.2,n.2+t*n.1)
  have formula (z:Point) : cross d p z=cross n p z-t*along n p z:=by dsimp [d,cross,along];ring
  have neg:cross d p q< 0:=by
    rw [formula,sub_neg]
    exact (div_lt_iff₀ (ex.2.2 q e.2.1 pq.symm)).mp below
  have pos {z:Point} (zm:z∈S) (zp:z≠p) (zq:z≠q):0< cross d p z:=by
    rw [formula,sub_pos]
    exact (lt_div_iff₀ (ex.2.2 z zm zp)).mp (other z zm zp zq)
  refine ⟨d,neg,fun _ zm zp zq=>pos zm zp zq,?_⟩
  intro z zm zp
  rcases eq_or_ne z q with rfl|zq
  · exact neg.ne
  · exact (pos zm zp zq).ne'


private theorem separated_anchor :
  let Point:=ℚ×ℚ
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let OneSide (d p:Point) (U:Finset Point):Prop:=
    ∀x∈U,x≠p → ∀y∈U,y≠p → (0< cross d p x ↔ 0< cross d p y)
  ∀ {S U : Finset Point} {d p q : Point} (_sub : U⊆S) (_card : 3≤ U.card) (_pq : p≠q) (_one : OneSide d p U) (_opposite : cross d p q< 0) (_others : ∀x∈S,x≠p → x≠q → 0< cross d p x), q∉U := by
  classical
  intro Point cross OneSide S U d p q sub card pq one opposite others
  have third : ∀ {U : Finset Point} {p q : Point} (_large : 3≤ U.card), ∃x∈U,x≠p ∧ x≠q := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.third
  intro qU
  obtain ⟨x,xu,xp,xq⟩:=third (p:=p) (q:=q) card
  exact opposite.not_gt ((one q qU pq.symm x xu xp).mpr (others x (sub xu) xp xq))


private theorem triangular_two_deletions :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Triangle (M:Finset Point) (p q r:Point):Prop := Edge M p q ∧ Edge M q r ∧ Edge M r p
  let ProperCorners (A U:Finset Point):Prop:=(U∩A).Nonempty ∧ ¬A⊆U
  ∀ {k : Nat} (_ks : 6≤ k) {M Z : Finset Point} (_largest : Largest k M) {p q r : Point} (_triangle : Triangle M p q r) (_sub : Z⊆M) (_two : Z.card=2) (_pz : p∉Z) (_qz : q∉Z) (_rz : r∉Z), ∃U⊆M\Z,U.card+1=k ∧ Poly U ∧ ProperCorners ({p,q,r}:Finset Point) U := by
  classical
  intro Point det quad Poly GP Avoid Largest Edge Triangle ProperCorners k ks M Z largest p q r triangle sub two pz qz rz
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let OneSide (d p:Point) (U:Finset Point):Prop:=
    ∀x∈U,x≠p → ∀y∈U,y≠p → (0< cross d p x ↔ 0< cross d p y)
  have surplus : ∀ {k : Nat} {M Z A : Finset Point} (_large : Largest k M) (_old : Z⊆M) (_n : 3≤(M\Z).card) (_which : A⊆M\Z) (_count : A.card=Z.card+1) (D : Point→ Point) (_generic : ∀p∈A,∀z∈M\Z,z≠p → cross (D p) p z≠0), ∃ U⊆M\Z, ∃B⊆A,B⊆U ∧ 0< B.card ∧ U.card+B.card=k ∧ Poly U ∧
      ∀p∈B,OneSide (D p) p U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.surplus
  have edge_direction : ∀ {S : Finset Point} {p q : Point} (_e : Edge S p q), ∃d:Point,cross d p q< 0 ∧ (∀z∈S,z≠p → z≠q → 0< cross d p z) ∧
      ∀z∈S,z≠p → cross d p z≠0 := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.edge_direction
  have separated_anchor : ∀ {S U : Finset Point} {d p q : Point} (_sub : U⊆S) (_card : 3≤ U.card) (_pq : p≠q) (_one : OneSide d p U) (_opposite : cross d p q< 0) (_others : ∀x∈S,x≠p → x≠q → 0< cross d p x), q∉U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.separated_anchor
  classical
  let S:=M\Z
  let A:Finset Point:={p,q,r}
  obtain ⟨oldP,oldQ,oldR⟩:=triangle
  have pq:=oldP.2.2.1;have qr:=oldQ.2.2.1;have rp:=oldR.2.2.1
  have pm:p∈S:=mem_sdiff.mpr ⟨oldP.1,pz⟩
  have qm:q∈S:=mem_sdiff.mpr ⟨oldQ.1,qz⟩
  have rm:r∈S:=mem_sdiff.mpr ⟨oldR.1,rz⟩
  have S0:S⊆M:=sdiff_subset
  have eP:Edge S p q:=⟨pm,qm,pq,fun x hx=>oldP.2.2.2 x (S0 hx)⟩
  have eQ:Edge S q r:=⟨qm,rm,qr,fun x hx=>oldQ.2.2.2 x (S0 hx)⟩
  have eR:Edge S r p:=⟨rm,pm,rp,fun x hx=>oldR.2.2.2 x (S0 hx)⟩
  obtain ⟨x,xq,xo,xg⟩:=edge_direction eP
  obtain ⟨y,yr,yo,yg⟩:=edge_direction eQ
  obtain ⟨z,zp,zo,zg⟩:=edge_direction eR
  let D:=fun a:Point=>if a=p then x else if a=q then y else z
  have dp:D p=x:=by simp [D]
  have dq:D q=y:=by simp [D,pq.symm]
  have dr:D r=z:=by simp [D,rp,qr.symm]
  have where_ {a:Point} (am:a∈A) : a=p ∨ a=q ∨ a=r:=by simpa [A] using am
  have parent:A⊆S:=insert_subset pm (insert_subset qm (singleton_subset_iff.mpr rm))
  have count:A.card=3:=by simp [A,pq,qr,rp.symm]
  have enough:3≤ S.card:=count ▸ card_le_card parent
  have general:∀a∈A,∀b∈S,b≠a → cross (D a) a b≠0:=by
    intro a am
    rcases where_ am with rfl|rfl|rfl
    · simpa only [dp] using xg
    · simpa only [dq] using yg
    · simpa only [dr] using zg
  obtain ⟨U,us,B,ba,bu,pos,hit,poly,flat⟩:=surplus largest sub enough parent (by omega) D general
  have bsz: B.card≤ 3:=count ▸ card_le_card ba
  have big:3≤ U.card:=by omega
  have P:p∈B → q∉U:=fun m=>separated_anchor us big pq (dp ▸ flat p m) xq xo
  have Q:q∈B → r∉U:=fun m=>separated_anchor us big qr (dq ▸ flat q m) yr yo
  have R:r∈B → p∉U:=fun m=>separated_anchor us big rp (dr ▸ flat r m) zp zo
  have one:B.card≤ 1:=by
    apply card_le_one.mpr
    intro a am b bm
    exact cycle_single P Q R bu am bm (where_ (ba am)) (where_ (ba bm))
  obtain ⟨b,bm⟩:=card_pos.mp pos
  refine ⟨U,us,by omega,poly,⟨b,mem_inter.mpr ⟨bu bm,ba bm⟩⟩,?_⟩
  intro all
  rcases where_ (ba bm) with rfl|rfl|rfl
  · exact P bm (all (by simp))
  · exact Q bm (all (by simp))
  · exact R bm (all (by simp))


private theorem heptagon_triangle_selection :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Triangle (M:Finset Point) (p q r:Point):Prop := Edge M p q ∧ Edge M q r ∧ Edge M r p
  let ProperCorners (A U:Finset Point):Prop:=(U∩A).Nonempty ∧ ¬A⊆U
  let TwoRepairs (T:Finset Point) (p q r:Point):Prop :=
    ∀Z⊆T,Z.card=2 → p∉Z → q∉Z → r∉Z →
      ∃U⊆T\Z,U.card=6 ∧ Poly U ∧ ProperCorners ({p,q,r}:Finset Point) U
  ∀ {M : Finset Point} (_largest : Largest 7 M) (_many : 33≤ M.card) {p q r : Point} (_tri : Triangle M p q r), ∃T⊆M,T.card=33 ∧ GP T ∧ Avoid 7 T ∧ Triangle T p q r ∧ TwoRepairs T p q r := by
  classical
  intro Point det quad Poly GP Avoid Largest Edge Triangle ProperCorners TwoRepairs M largest many p q r tri
  have triangular_two_deletions : ∀ {k : Nat} (_ks : 6≤ k) {M Z : Finset Point} (_largest : Largest k M) {p q r : Point} (_triangle : Triangle M p q r) (_sub : Z⊆M) (_two : Z.card=2) (_pz : p∉Z) (_qz : q∉Z) (_rz : r∉Z), ∃U⊆M\Z,U.card+1=k ∧ Poly U ∧ ProperCorners ({p,q,r}:Finset Point) U := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.triangular_two_deletions
  classical
  let A:Finset Point:={p,q,r}
  let X:=M\A
  obtain ⟨one,two,three⟩:=tri
  have pq:=one.2.2.1;have qr:=two.2.2.1;have rp:=three.2.2.1
  have am:A⊆M:=insert_subset one.1 (insert_subset two.1 (singleton_subset_iff.mpr three.1))
  have three_:A.card=3:=by simp [A,pq,qr,rp.symm]
  have corners:Triangle M p q r:=⟨one,two,three⟩
  let up:=fun U:Finset Point=>(univ:Finset ↥X).filter (fun a=>a.val∈U)
  let down:=fun B:Finset ↥X=>B.map (Function.Embedding.subtype (·∈X))
  have lift {U:Finset Point} (us:U⊆M):down (up U)=U\A:=by
    ext v
    constructor
    · intro vm
      obtain ⟨i,im,rfl⟩:=mem_map.mp vm
      exact mem_sdiff.mpr ⟨(mem_filter.mp im).2,(mem_sdiff.mp i.property).2⟩
    · intro vm
      have part:=mem_sdiff.mp vm
      have vX:v∈X:=mem_sdiff.mpr ⟨us part.1,part.2⟩
      exact mem_map.mpr ⟨⟨v,vX⟩,mem_filter.mpr ⟨mem_univ _,part.1⟩,rfl⟩
  let family:=M.powerset.filter (fun U:Finset Point=>U.card=6 ∧ Poly U ∧ ProperCorners A U)
  have member {U:Finset Point}:U∈family ↔ U⊆M ∧ U.card=6 ∧ Poly U ∧ ProperCorners A U:=by
    simp only [family,mem_filter,mem_powerset]
  let F:=family.image up
  have size (B:Finset ↥X) (m:B∈F):B.card≤ 5:=by
    obtain ⟨U,um,rfl⟩:=mem_image.mp m
    have info:=member.mp um
    have eq:(down (up U)).card=(up U).card:=card_map _
    have hit:=card_pos.mpr info.2.2.2.1
    have sum:=card_sdiff_add_card_inter U A
    rw [lift info.1] at eq
    omega
  have Xsz:2≤(univ:Finset ↥X).card:=by
    simp only [card_univ,Fintype.card_coe,X,card_sdiff_of_subset am,three_]
    omega
  have no:(∀Z⊆(univ:Finset ↥X),Z.card≤ 2 → ∃u∈F,Disjoint u Z):=by
    intro Z zs small
    obtain ⟨V,zv,_,vc⟩:=exists_subsuperset_card_eq zs small Xsz
    let V':=down V
    have subX:V'⊆X:=by
      intro z zm
      obtain ⟨i,_,rfl⟩:=mem_map.mp zm
      exact i.property
    have absent {a:Point}(aA:a∈A):a∉V':=fun m=>(mem_sdiff.mp (subX m)).2 aA
    have count:V'.card=2:=(card_map _).trans vc
    obtain ⟨U,sub,uc,poly,prop⟩:=triangular_two_deletions (by decide) largest corners (subX.trans sdiff_subset)
      count (absent (by simp [A])) (absent (by simp [A])) (absent (by simp [A]))
    have uM:U⊆M:=sub.trans sdiff_subset
    refine ⟨up U,mem_image.mpr ⟨U,member.mpr ⟨uM,by omega,poly,prop⟩,rfl⟩,?_⟩
    apply disjoint_left.mpr
    intro i a b
    have v: i.val∈V':=mem_map_of_mem _ (zv b)
    exact (mem_sdiff.mp (sub (mem_filter.mp a).2)).2 v
  obtain ⟨G,gf,cert,small⟩:=thirty (X:=univ) (fun _ _=>subset_univ _) size no
  let B:=G.biUnion id
  let W:=A∪down B
  have bx:down B⊆X:=by
    intro z m
    obtain ⟨i,_,rfl⟩:=mem_map.mp m
    exact i.property
  have wm:W⊆M:=union_subset am (bx.trans sdiff_subset)
  have bound:W.card≤ 33:=by
    have u:=card_union_le A (down B)
    have bsize:(down B).card=B.card:=card_map _
    change A.card+(down B).card≥ W.card at u
    change B.card≤ 30 at small
    omega
  obtain ⟨T,wt,tm,ct⟩:=exists_subsuperset_card_eq wm bound many
  have root:A⊆T:=subset_union_left.trans wt
  have pT:p∈T:=root (by simp [A]);have qT:q∈T:=root (by simp [A]);have rT:r∈T:=root (by simp [A])
  have inherited {a b:Point} (e:Edge M a b) (at_:a∈T) (bt:b∈T):Edge T a b:=
    ⟨at_,bt,e.2.2.1,fun z zm=>e.2.2.2 z (tm zm)⟩
  refine ⟨T,tm,ct,fun a ha b hb c hc=>largest.1 a (tm ha) b (tm hb) c (tm hc),
    fun U sub=>largest.2.1 U (sub.trans tm),⟨inherited one pT qT,inherited two qT rT,inherited three rT pT⟩,?_⟩
  intro Z zT zc pz qz rz
  have off:Disjoint Z A:=by
    apply disjoint_left.mpr
    intro z zm a
    simp only [A,mem_insert,mem_singleton] at a
    rcases a with rfl|rfl|rfl <;> contradiction
  let Z':=up Z
  have zeq:down Z'=Z:=by rw [show down Z'=down (up Z) from rfl,lift (zT.trans tm),sdiff_eq_self_of_disjoint off]
  have sz:Z'.card≤ 2:=by
    have c:(down Z').card=Z'.card:=card_map _
    rw [zeq,zc] at c
    omega
  obtain ⟨V,vg,sep⟩:=cert Z' (subset_univ _) sz
  obtain ⟨U,um,eq⟩:=mem_image.mp (gf vg)
  have info:=member.mp um
  refine ⟨U,?_,info.2.1,info.2.2⟩
  intro z zu
  by_cases zA:z∈A
  · exact mem_sdiff.mpr ⟨root zA,fun m=>disjoint_left.mp off m zA⟩
  · let i:↥X:=⟨z,mem_sdiff.mpr ⟨info.1 zu,zA⟩⟩
    have iV:i∈V:=eq ▸ mem_filter.mpr ⟨mem_univ _,zu⟩
    have iB:i∈B:=mem_biUnion.mpr ⟨V,vg,iV⟩
    have zB:z∈down B:=mem_map_of_mem _ iB
    exact mem_sdiff.mpr ⟨wt (mem_union_right _ zB),fun m=>disjoint_left.mp sep iV (mem_filter.mpr ⟨mem_univ _,m⟩)⟩


private theorem signed_witness :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  let OrderedPair (r:Point) (U V:Finset Point) : Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → 0≤ det r x y
  let Radial (k:Nat) (T:Finset Point) (a:Point):Prop :=
    ∃U V:Finset Point,Rooted k T a U ∧ Rooted k T a V ∧ OrderedPair a U V
  ∀ {k : Nat} {T : Finset Point} {a : Point} (_w : Witness k T a), Radial k T a := by
  classical
  intro Point det quad Poly along cross norm2 Exposes angle Rooted Apart Witness OrderedPair Radial k T a w
  have angle_iff_sign : ∀ {n r x y : Point} (_normal : 0< norm2 n) (_hx : 0< along n r x) (_hy : 0< along n r y), angle n r x≤ angle n r y ↔ 0≤ det r x y := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.angle_iff_sign
  obtain ⟨n,exp,U,V,u,v,sep⟩:=w
  refine ⟨U,V,u,v,?_⟩
  intro x hx xr y hy yr
  exact (angle_iff_sign exp.1 (exp.2.2 x (u.1 hx) xr) (exp.2.2 y (v.1 hy) yr)).mp (sep x hx xr y hy yr)


private theorem edge_named_heptagon :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  let Exclusive (k:Nat) (p q:Point) (U:Finset Point):Prop :=
    U.card+1=k ∧ Poly U ∧ ((p∈U ∧ q∉U) ∨ (q∈U ∧ p∉U))
  let Repairs (k:Nat) (T:Finset Point) (p q:Point):Prop :=
    ∀z∈T,z≠p → z≠q → ∃U⊆T.erase z,Exclusive k p q U
  ∀ {M B : Finset Point} (_largest : Largest 7 M) (_many : 33≤ M.card) {a b c : Point} (_ears : Ears M a b c) (_reserve : B⊆M) (_small : B.card≤ 6), ∃T⊆M,T.card=33 ∧ B⊆T ∧ Ears T a b c ∧ Repairs 7 T a b ∧ Repairs 7 T b c := by
  classical
  intro Point det quad Poly GP Avoid Largest Edge Ears Exclusive Repairs M B largest many a b c ears reserve small
  have compressed_edge_support : ∀ {k : Nat} (_ks : 5≤ k) {M : Finset Point} (_largest : Largest k M) (_big : 3≤ M.card) {p q : Point} (_edge : Edge M p q), ∃W⊆M,p∈W ∧ q∈W ∧ W.card≤ 2+k^2/4 ∧
      ∀T:Finset Point,W⊆T → T⊆M → Repairs k T p q := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.compressed_edge_support
  classical
  obtain ⟨L,lM,al,bl,cl,left⟩:=compressed_edge_support (by decide) largest (by omega) ears.2.1
  obtain ⟨R,rM,br,cr,rr,right⟩:=compressed_edge_support (by decide) largest (by omega) ears.2.2
  have cp:=card_union_add_card_inter L R
  have nj:=card_pos.mpr (show (L∩R).Nonempty from ⟨b,mem_inter.mpr ⟨bl,br⟩⟩)
  have joint:(L∪R).card≤ 27:=by change L.card≤ 14 at cl;change R.card≤ 14 at rr;omega
  let W:=B∪(L∪R)
  have ws:W⊆M:=union_subset reserve (union_subset lM rM)
  have total:W.card≤ 33:=by have :=card_union_le B (L∪R);dsimp only [W];omega
  obtain ⟨T,wt,tm,ct⟩:=exists_subsuperset_card_eq ws total many
  have lt:L⊆T:=(subset_union_left.trans subset_union_right).trans wt
  have rt:R⊆T:=(subset_union_right.trans subset_union_right).trans wt
  have ea:Edge T a b:=⟨lt al,lt bl,ears.2.1.2.2.1,fun v vm=>ears.2.1.2.2.2 v (tm vm)⟩
  have eb:Edge T b c:=⟨rt br,rt cr,ears.2.2.2.2.1,fun v vm=>ears.2.2.2.2.2 v (tm vm)⟩
  exact ⟨T,tm,ct,subset_union_left.trans wt,⟨ears.1,ea,eb⟩,left T lt tm,right T rt tm⟩


private theorem heptagon_from_views :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let OrderedPair (r:Point) (U V:Finset Point) : Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → 0≤ det r x y
  let Exclusive (k:Nat) (p q:Point) (U:Finset Point):Prop :=
    U.card+1=k ∧ Poly U ∧ ((p∈U ∧ q∉U) ∨ (q∈U ∧ p∉U))
  let Repairs (k:Nat) (T:Finset Point) (p q:Point):Prop :=
    ∀z∈T,z≠p → z≠q → ∃U⊆T.erase z,Exclusive k p q U
  let Triangle (M:Finset Point) (p q r:Point):Prop := Edge M p q ∧ Edge M q r ∧ Edge M r p
  let ProperCorners (A U:Finset Point):Prop:=(U∩A).Nonempty ∧ ¬A⊆U
  let TwoRepairs (T:Finset Point) (p q r:Point):Prop :=
    ∀Z⊆T,Z.card=2 → p∉Z → q∉Z → r∉Z →
      ∃U⊆T\Z,U.card=6 ∧ Poly U ∧ ProperCorners ({p,q,r}:Finset Point) U
  let Radial (k:Nat) (T:Finset Point) (a:Point):Prop :=
    ∃U V:Finset Point,Rooted k T a U ∧ Rooted k T a V ∧ OrderedPair a U V
  let SevenTriangle : Prop := ∀T U:Finset Point,∀a b c:Point,GP (T∪U) → T.card=33 → U.card=33 →
    Triangle (T∪U) a b c → a∈U → b∈U → c∈U → Radial 7 T a → Radial 7 T b → Radial 7 T c → TwoRepairs U a b c →
    ∃V⊆T∪U,V.card=7 ∧ Poly V
  let SevenOutside : Prop := ∀T U:Finset Point,∀a b c:Point,GP (T∪U) → T.card=33 → U.card=33 →
    8≤(T∩U).card → Ears (T∪U) a b c → a∈U → b∈U → c∈U → (∃z∈U,det c a z< 0) →
    Radial 7 T a → Radial 7 T b → Radial 7 T c → Repairs 7 U a b → Repairs 7 U b c →
    ∃V⊆T∪U,V.card=7 ∧ Poly V
  ∀ (_triangle : SevenTriangle) (_outside : SevenOutside) {S : Finset Point} (_gp : GP S) (_big : 33≤ S.card), ∃V⊆S,V.card=7 ∧ Poly V := by
  classical
  intro Point det quad Poly GP Edge Ears Rooted OrderedPair Exclusive Repairs Triangle ProperCorners TwoRepairs Radial SevenTriangle SevenOutside triangle outside S gp big
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  have extract : ∀ {k : Nat} (_ks : 7≤ k) {S : Finset Point} (_many : 2^(k-2)+1≤ S.card) {a b c : Point} (_hull : Ears S a b c) (_fa : Witness k S a) (_fb : Witness k S b) (_fc : Witness k S c), ∃ T⊆S,T.card=2^(k-2)+1 ∧ Ears T a b c ∧ Witness k T a ∧ Witness k T b ∧ Witness k T c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.extract
  have edge_exposes : ∀ {S : Finset Point} {a b : Point} (_edge : Edge S a b), (∃n,Exposes n S a) ∧ (∃n,Exposes n S b) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.edge_exposes
  have witness_at_exposed : ∀ {k : Nat} (_ks : 3≤ k) {S : Finset Point} (_m : Largest k S) {n r : Point} (_exp : Exposes n S r), Witness k S r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.witness_at_exposed
  have consecutive_general : ∀ {S : Finset Point} (_n : 3≤ S.card) (_gp : GP S), ∃a b c:Point,Ears S a b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.consecutive_general
  have maximum_exists : ∀ {k : Nat} (_ks : 2≤ k) {S : Finset Point} (_gp : GP S) (_avoid : Avoid k S), ∃M:Finset Point,Largest k M ∧ S.card≤ M.card := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.maximum_exists
  have heptagon_triangle_selection : ∀ {M : Finset Point} (_largest : Largest 7 M) (_many : 33≤ M.card) {p q r : Point} (_tri : Triangle M p q r), ∃T⊆M,T.card=33 ∧ GP T ∧ Avoid 7 T ∧ Triangle T p q r ∧ TwoRepairs T p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.heptagon_triangle_selection
  have signed_witness : ∀ {k : Nat} {T : Finset Point} {a : Point} (_w : Witness k T a), Radial k T a := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.signed_witness
  have edge_named_heptagon : ∀ {M B : Finset Point} (_largest : Largest 7 M) (_many : 33≤ M.card) {a b c : Point} (_ears : Ears M a b c) (_reserve : B⊆M) (_small : B.card≤ 6), ∃T⊆M,T.card=33 ∧ B⊆T ∧ Ears T a b c ∧ Repairs 7 T a b ∧ Repairs 7 T b c := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.edge_named_heptagon
  classical
  by_contra no
  have av:Avoid 7 S:=fun V sub card poly=>no ⟨V,sub,card,poly⟩
  obtain ⟨M,largest,cm⟩:=maximum_exists (by decide) gp av
  have many:=big.trans cm
  obtain ⟨a,b,c,ears⟩:=consecutive_general (by omega) largest.1
  obtain ⟨⟨_,ea⟩,⟨_,eb⟩⟩:=edge_exposes ears.2.1
  obtain ⟨_,ec⟩:=(edge_exposes ears.2.2).2
  obtain ⟨T,tM,ct,et,wa,wb,wc⟩:=extract (k:=7) (by decide) many ears
    (witness_at_exposed (by decide) largest ea) (witness_at_exposed (by decide) largest eb)
    (witness_at_exposed (by decide) largest ec)
  have t33:T.card=33:=ct
  have earsAcross {U:Finset Point} (us:U⊆M) : Ears (T∪U) a b c :=by
    have sub:T∪U⊆M:=union_subset tM us
    refine ⟨ears.1,?_,?_⟩
    · exact ⟨mem_union_left _ et.2.1.1,mem_union_left _ et.2.1.2.1,ears.2.1.2.2.1,
        fun z zm=>ears.2.1.2.2.2 z (sub zm)⟩
    · exact ⟨mem_union_left _ et.2.2.1,mem_union_left _ et.2.2.2.1,ears.2.2.2.2.1,
        fun z zm=>ears.2.2.2.2.2 z (sub zm)⟩
  have general {U:Finset Point} (um:U⊆M):GP (T∪U):=by
    have sub:=union_subset tM um
    exact fun p hp q hq r hr=>largest.1 p (sub hp) q (sub hq) r (sub hr)
  by_cases last:Edge M c a
  · obtain ⟨U,uM,cu,_,_,utr,rep⟩:=heptagon_triangle_selection largest many ⟨ears.2.1,ears.2.2,last⟩
    have e:=earsAcross uM
    have tail:Edge (T∪U) c a:=⟨e.2.2.2.1,e.2.1.1,last.2.2.1,fun z zm=>last.2.2.2 z ((union_subset tM uM) zm)⟩
    obtain ⟨V,vsub,size,poly⟩:=triangle T U a b c (general uM) t33 cu ⟨e.2.1,e.2.2,tail⟩ utr.1.1 utr.2.1.1 utr.2.2.1
      (signed_witness wa) (signed_witness wb) (signed_witness wc) rep
    exact largest.2.1 V (vsub.trans (union_subset tM uM)) size poly
  · have apart:∃z∈M,z≠c ∧ z≠a ∧ det c a z< 0:=by
      by_contra! inside
      apply last
      refine ⟨ears.2.2.2.1,ears.2.1.1,ears.1.symm,?_⟩
      intro z zm zc za
      exact lt_of_le_of_ne (inside z zm zc za) (largest.1 _ ears.2.2.2.1 _ ears.2.1.1 _ zm
        ears.1.symm zc.symm za.symm).symm
    obtain ⟨z,zm,_,_,side⟩:=apart
    let A:Finset Point:={a,b,c}
    have ac:A.card=3:=by simp [A,ears.1,ears.2.1.2.2.1,ears.2.2.2.2.1]
    have aT:A⊆T:=insert_subset et.2.1.1 (insert_subset et.2.2.1 (singleton_subset_iff.mpr et.2.2.2.1))
    have room:5≤(T\A).card:=by rw [card_sdiff_of_subset aT,t33,ac];decide
    obtain ⟨B,bt,bc⟩:=exists_subset_card_eq room
    have subB:B⊆M:=bt.trans (sdiff_subset.trans tM)
    obtain ⟨U,uM,cu,bU,eu,ab,bc'⟩:=edge_named_heptagon largest many ears (insert_subset zm subB)
      (by have:=card_insert_le z B;omega)
    have aU:A⊆U:=insert_subset eu.2.1.1 (insert_subset eu.2.2.1 (singleton_subset_iff.mpr eu.2.2.2.1))
    have sep:Disjoint B A:=disjoint_left.mpr (fun _ m h=>(mem_sdiff.mp (bt m)).2 h)
    have common:8≤(T∩U).card:=by
      have count:(B∪A).card=8:=by rw [card_union_of_disjoint sep,ac,bc]
      rw [←count]
      exact card_le_card (subset_inter (union_subset (bt.trans sdiff_subset) aT)
        (union_subset (fun v vm=>bU (mem_insert_of_mem vm)) aU))
    obtain ⟨V,vsub,size,poly⟩:=outside T U a b c (general uM) t33 cu common (earsAcross uM) eu.2.1.1 eu.2.2.1 eu.2.2.2.1
      ⟨z,bU (mem_insert_self ..),side⟩ (signed_witness wa) (signed_witness wb) (signed_witness wc) ab bc'
    exact largest.2.1 V (vsub.trans (union_subset tM uM)) size poly


private theorem all_from_paired_hulls :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let RPoint:=ℝ×ℝ
  let coords (p:Point):RPoint := ((p.1:ℝ),(p.2:ℝ))
  let IsHull (S:Finset Point) (r:Point) : Prop :=
    coords r ∉ convexHull ℝ (coords '' ((S.erase r):Set Point))
  let vertices (S:Finset Point):Finset Point:=by
    classical
    exact S.filter (IsHull S)
  let OrderedPair (r:Point) (U V:Finset Point) : Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → 0≤ det r x y
  let Exclusive (k:Nat) (p q:Point) (U:Finset Point):Prop :=
    U.card+1=k ∧ Poly U ∧ ((p∈U ∧ q∉U) ∨ (q∈U ∧ p∉U))
  let Repairs (k:Nat) (T:Finset Point) (p q:Point):Prop :=
    ∀z∈T,z≠p → z≠q → ∃U⊆T.erase z,Exclusive k p q U
  let EdgeQuota (k:Nat) (T:Finset Point):Prop :=
    ∃A⊆vertices T,A.card=min (vertices T).card
      ((2^(k-2)+1-(vertices T).card*(2*k-3))/(k^2/4)) ∧ ∀p∈A,∀q:Point,Edge T p q → Repairs k T p q
  let Triangle (M:Finset Point) (p q r:Point):Prop := Edge M p q ∧ Edge M q r ∧ Edge M r p
  let ProperCorners (A U:Finset Point):Prop:=(U∩A).Nonempty ∧ ¬A⊆U
  let TwoRepairs (T:Finset Point) (p q r:Point):Prop :=
    ∀Z⊆T,Z.card=2 → p∉Z → q∉Z → r∉Z →
      ∃U⊆T\Z,U.card=6 ∧ Poly U ∧ ProperCorners ({p,q,r}:Finset Point) U
  let Radial (k:Nat) (T:Finset Point) (a:Point):Prop :=
    ∃U V:Finset Point,Rooted k T a U ∧ Rooted k T a V ∧ OrderedPair a U V
  let Earlier (k:Nat) (T:Finset Point):Prop :=
    ∀ j:Nat,7≤ j → j< k → ∀ W⊆T,W.card=2^(j-2)+1 → ∃ V⊆W,V.card=j ∧ Poly V
  let SevenTriangle : Prop := ∀T U:Finset Point,∀a b c:Point,GP (T∪U) → T.card=33 → U.card=33 →
    Triangle (T∪U) a b c → a∈U → b∈U → c∈U → Radial 7 T a → Radial 7 T b → Radial 7 T c → TwoRepairs U a b c →
    ∃V⊆T∪U,V.card=7 ∧ Poly V
  let SevenOutside : Prop := ∀T U:Finset Point,∀a b c:Point,GP (T∪U) → T.card=33 → U.card=33 →
    8≤(T∩U).card → Ears (T∪U) a b c → a∈U → b∈U → c∈U → (∃z∈U,det c a z< 0) →
    Radial 7 T a → Radial 7 T b → Radial 7 T c → Repairs 7 U a b → Repairs 7 U b c →
    ∃V⊆T∪U,V.card=7 ∧ Poly V
  let EightCase : Prop := ∀T:Finset Point,GP T → T.card=65 → Earlier 8 T →
    (∃A⊆vertices T,A.card=min 5 (vertices T).card ∧ (∀r∈A,Radial 8 T r) ∧ ∃a∈A,∃b∈A,∃c∈A,Ears T a b c) →
    ∃V⊆T,V.card=8 ∧ Poly V
  let HigherCase : Prop := ∀k:Nat,9≤ k → ∀T:Finset Point,GP T → T.card=2^(k-2)+1 → Earlier k T →
    (∀r∈vertices T,Radial k T r) → EdgeQuota k T → ∃V⊆T,V.card=k ∧ Poly V
  ∀ (_fig : SevenTriangle) (_out : SevenOutside) (_oct : EightCase) (_high : HigherCase) (k : Nat) (_ks : 7≤ k) (S : Finset Point) (_gp : GP S) (_big : 2^(k-2)+1≤ S.card), ∃V⊆S,V.card=k ∧ Poly V := by
  classical
  intro Point det quad Poly GP Edge Ears Rooted RPoint coords IsHull vertices OrderedPair Exclusive Repairs EdgeQuota Triangle ProperCorners TwoRepairs Radial Earlier SevenTriangle SevenOutside EightCase HigherCase fig out oct high k ks S gp big
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let Largest (k:Nat) (S:Finset Point):Prop :=
    GP S ∧ Avoid k S ∧ ∀T:Finset Point,GP T → Avoid k T → T.card≤ S.card
  let along (n r z:Point):ℚ := n.1*(z.1-r.1)+n.2*(z.2-r.2)
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let norm2 (n:Point):ℚ := n.1^2+n.2^2
  let Exposes (n:Point) (S:Finset Point) (r:Point):Prop :=
    0< norm2 n ∧ r∈S ∧ ∀z∈S,z≠r → 0< along n r z
  let angle (n r z:Point):ℚ := cross n r z / along n r z
  let Apart (r n:Point) (U V:Finset Point):Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → angle n r x≤ angle n r y
  let Witness (k:Nat) (S:Finset Point) (r:Point) : Prop :=
    ∃n:Point,Exposes n S r ∧ ∃U V:Finset Point,Rooted k S r U ∧ Rooted k S r V ∧ Apart r n U V
  let EightReady (T:Finset Point):Prop :=
    ∃A⊆vertices T,A.card=min 5 (vertices T).card ∧ (∀r∈A,Witness 8 T r) ∧
      ∃a∈A,∃b∈A,∃c∈A,Ears T a b c
  have maximum_exists : ∀ {k : Nat} (_ks : 2≤ k) {S : Finset Point} (_gp : GP S) (_avoid : Avoid k S), ∃M:Finset Point,Largest k M ∧ S.card≤ M.card := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.maximum_exists
  have intrinsic_eight_maximum : ∀ {S : Finset Point} (_largest : Largest 8 S) (_big : 65≤ S.card), ∃T⊆S,T.card=65 ∧ GP T ∧ Avoid 8 T ∧ EightReady T := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.intrinsic_eight_maximum
  have all_hull_edge_quota : ∀ {k : Nat} (_ks : 9≤ k) {M : Finset Point} (_largest : Largest k M) (_big : 2^(k-2)+1≤ M.card), ∃T⊆M,T.card=2^(k-2)+1 ∧ GP T ∧ Avoid k T ∧ vertices T=vertices M ∧
      (∀r∈vertices T,Witness k T r) ∧ EdgeQuota k T := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.all_hull_edge_quota
  have signed_witness : ∀ {k : Nat} {T : Finset Point} {a : Point} (_w : Witness k T a), Radial k T a := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.signed_witness
  have heptagon_from_views : ∀ (_triangle : SevenTriangle) (_outside : SevenOutside) {S : Finset Point} (_gp : GP S) (_big : 33≤ S.card), ∃V⊆S,V.card=7 ∧ Poly V := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.heptagon_from_views
  classical
  revert S
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S gp big
    rcases eq_or_lt_of_le ks with rfl|up
    · exact heptagon_from_views fig out gp big
    by_contra no
    have av:Avoid k S:=fun V sub card poly=>no ⟨V,sub,card,poly⟩
    obtain ⟨M,largest,cM⟩:=maximum_exists (by omega) gp av
    have prev {T:Finset Point} (tg:GP T): Earlier k T:=by
      intro j small less W wt card
      exact ih j less small W (fun p hp q hq r hr=>tg p (wt hp) q (wt hq) r (wt hr)) card.ge
    rcases eq_or_lt_of_le (show 8≤ k by omega) with rfl|more
    · obtain ⟨T,_,ct,tg,ta,A,subset_,fit,all,a,ha,b,hb,c,hc,ears⟩:=intrinsic_eight_maximum largest (big.trans cM)
      obtain ⟨V,vsub,sz,p⟩:=oct T tg ct (prev tg)
        ⟨A,subset_,fit,fun v vm=>signed_witness (all v vm),a,ha,b,hb,c,hc,ears⟩
      exact ta V vsub sz p
    · obtain ⟨T,_,ct,tg,ta,_,kept,quota⟩:=all_hull_edge_quota more largest (big.trans cM)
      obtain ⟨V,vsub,sz,p⟩:=high k more T tg ct (prev tg) (fun r hr=>signed_witness (kept r hr)) quota
      exact ta V vsub sz p


private theorem pt_det :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let iDet {N : ℕ} (x y : Fin N → ℤ) (i j k : Fin N) : ℤ :=
    (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)
  let pt {N : ℕ} (x y : Fin N → ℤ) (i : Fin N) : Point := ((x i : ℚ),(y i : ℚ))
  ∀ {N : ℕ} (x y : Fin N → ℤ) (i j k : Fin N), det (pt x y i) (pt x y j) (pt x y k) = (iDet x y i j k : ℚ) := by
  classical
  intro Point det iDet pt N x y i j k
  simp [det,pt,iDet]


private theorem gp_image :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let iDet {N : ℕ} (x y : Fin N → ℤ) (i j k : Fin N) : ℤ :=
    (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)
  let pt {N : ℕ} (x y : Fin N → ℤ) (i : Fin N) : Point := ((x i : ℚ),(y i : ℚ))
  ∀ {N : ℕ} (x y : Fin N → ℤ) (_nz : ∀ i j k, i< j → j< k → iDet x y i j k≠0), GP (univ.image (pt x y)) := by
  classical
  intro Point det GP iDet pt N x y nz
  have det_swap12 : ∀ (p q r : Point), det q p r = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_swap12
  have det_swap23 : ∀ (p q r : Point), det p r q = -det p q r := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.det_swap23
  have pt_det : ∀ {N : ℕ} (x y : Fin N → ℤ) (i j k : Fin N), det (pt x y i) (pt x y j) (pt x y k) = (iDet x y i j k : ℚ) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.pt_det
  let P := pt x y
  let R := fun i j k : Fin N => i ≠ j → i ≠ k → j ≠ k → det (P i) (P j) (P k) ≠ 0
  have sorted (i j k : Fin N) (ij : i ≤ j) (jk : j ≤ k) : R i j k := by
    intro neij _ nejk
    rw [show det (P i) (P j) (P k) = ↑(iDet x y i j k) from pt_det ..]
    exact_mod_cast nz _ _ _ (lt_of_le_of_ne ij neij) (lt_of_le_of_ne jk nejk)
  have all (i j k : Fin N) : R i j k := by
    apply sorted_three R _ _ sorted
    · intro a b c h neab neac nebc he
      exact h neab.symm nebc neac (by rw [det_swap12 (P a) (P b) (P c),he,neg_zero])
    · intro a b c h neab neac nebc he
      exact h neac neab nebc.symm (by rw [det_swap23 (P a) (P b) (P c),he,neg_zero])
  intro p hp q hq r hr pq pr qr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  obtain ⟨k,_,rfl⟩ := mem_image.mp hr
  exact all i j k (fun e=>pq (congrArg P e)) (fun e=>pr (congrArg P e)) (fun e=>qr (congrArg P e))


private theorem agrees :
  ∀ (a b : ℚ) (_na : a ≠ 0) (_nb : b ≠ 0), (decide (0< a) = decide (0< b)) ↔ 0< a*b := by
  classical
  intro a b na nb
  rw [decide_eq_decide,mul_pos_iff]
  constructor
  · intro h
    by_cases z : 0< a
    · exact Or.inl ⟨z,h.mp z⟩
    exact Or.inr ⟨lt_of_le_of_ne (le_of_not_gt z) na, lt_of_le_of_ne
      (le_of_not_gt (fun t => z (h.mpr t))) nb⟩
  · rintro (⟨p,q⟩ | ⟨p,q⟩)
    · exact ⟨fun _ => q,fun _ => p⟩
    exact ⟨fun z => (p.asymm z).elim,fun z => (q.asymm z).elim⟩


private theorem paired_iff_product :
  ∀ (a b c d : ℚ) (_na : a≠0) (_nb : b≠0) (_nc : c≠0) (_nd : d≠0) (_word : decide (0< a)=decide (0< b) ∨ decide (0< c)=decide (0< d)), (decide (0< a)=decide (0< b) ∧ decide (0< c)=decide (0< d)) ↔ 0≤ a*b*c*d := by
  classical
  intro a b c d na nb nc nd word
  have agrees : ∀ (a b : ℚ) (_na : a ≠ 0) (_nb : b ≠ 0), (decide (0< a) = decide (0< b)) ↔ 0< a*b := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.agrees
  rw [agrees a b na nb,agrees c d nc nd] at word ⊢
  rw [show a*b*c*d = (a*b)*(c*d) by ring]
  constructor
  · rintro ⟨p,q⟩
    exact (mul_pos p q).le
  · intro h
    have z := lt_of_le_of_ne h (mul_ne_zero (mul_ne_zero na nb) (mul_ne_zero nc nd)).symm
    rcases word with p | q
    · exact ⟨p,(mul_pos_iff_of_pos_left p).mp z⟩
    exact ⟨(mul_pos_iff_of_pos_right q).mp z,q⟩


private theorem target_from_rational :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  ∀ (_bound : ∀k:Nat,7≤ k → ∀S:Finset Point,GP S → 2^(k-2)+1≤ S.card → ∃V⊆S,V.card=k ∧ Poly V), OMA.R_Erdos107_erdos_107_R1_H1_R1.H3 := by
  classical
  intro Point det quad Poly GP bound
  let Avoid (k:Nat) (S:Finset Point):Prop := ∀T⊆S,T.card=k → ¬Poly T
  let cross (n r z:Point):ℚ := n.1*(z.2-r.2)-n.2*(z.1-r.1)
  let Tag:=Point×Bool
  let labels (S A:Finset Point):Finset Tag:=(S×ˢ{false})∪(A×ˢ{true})
  let label_shift (D:Point→ Point) (i:Tag):Point:=if i.2 then D i.1 else (0,0)
  let place (D:Point→ Point) (t:ℚ) (i:Tag):Point :=
    (i.1.1+t*(label_shift D i).1,i.1.2+t*(label_shift D i).2)
  let Stable (S A:Finset Point) (D:Point→ Point) (t:ℚ) : Prop :=
    0< t ∧ (∀i∈labels S A,∀j∈labels S A,∀k∈labels S A,i.1≠j.1 → i.1≠k.1 → j.1≠k.1 →
      0< det i.1 j.1 k.1*det (place D t i) (place D t j) (place D t k)) ∧
    ∀p∈A,∀i∈labels S A,i.1≠p →
      0< cross (D p) p i.1*det (place D t (p,false)) (place D t (p,true)) (place D t i)
  let iDet {N : ℕ} (x y : Fin N → ℤ) (i j k : Fin N) : ℤ :=
    (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)
  let pt {N : ℕ} (x y : Fin N → ℤ) (i : Fin N) : Point := ((x i : ℚ),(y i : ℚ))
  have realized : ∀ {S A : Finset Point} {D : Point→ Point} {t : ℚ} (_h : Stable S A D t) (_n : 3≤ S.card), Set.InjOn (place D t) (labels S A) ∧ GP ((labels S A).image (place D t)) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.realized
  have pt_det : ∀ {N : ℕ} (x y : Fin N → ℤ) (i j k : Fin N), det (pt x y i) (pt x y j) (pt x y k) = (iDet x y i j k : ℚ) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.pt_det
  have gp_image : ∀ {N : ℕ} (x y : Fin N → ℤ) (_nz : ∀ i j k, i< j → j< k → iDet x y i j k≠0), GP (univ.image (pt x y)) := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.gp_image
  have paired_iff_product : ∀ (a b c d : ℚ) (_na : a≠0) (_nb : b≠0) (_nc : c≠0) (_nd : d≠0) (_word : decide (0< a)=decide (0< b) ∨ decide (0< c)=decide (0< d)), (decide (0< a)=decide (0< b) ∧ decide (0< c)=decide (0< d)) ↔ 0≤ a*b*c*d := @_root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.paired_iff_product
  classical
  intro k ks
  dsimp only
  intro col legal realized _
  obtain ⟨x,y,mono,saved⟩:=realized
  let p:=pt x y
  let S:=univ.image p
  have inj:Function.Injective p:=by
    intro a b h
    apply mono.injective
    have e:=congrArg Prod.fst h
    change (x a:ℚ)=(x b:ℚ) at e
    exact_mod_cast e
  have size:S.card=2^(k-2)+1:=by simp [S,card_image_of_injective _ inj]
  have gp:GP S:=gp_image x y (fun i j l ab bc=>(saved i j l ab bc).1)
  have valid (i j l:Fin (2^(k-2)+1)) (ij:i< j) (jl:j< l) :
      det (p i) (p j) (p l)≠0 ∧ col i j l=decide (0< det (p i) (p j) (p l)) := by
    have f:=saved i j l ij jl
    change iDet x y i j l≠0 ∧ col i j l=decide (0< iDet x y i j l) at f
    change det (pt x y i) (pt x y j) (pt x y l)≠0 ∧ _
    simpa only [p,pt_det,Int.cast_ne_zero,Int.cast_pos] using f
  by_contra no
  have avoid:Avoid k S:=by
    intro V vs ct convex
    let A:=univ.filter (fun i=>p i∈V)
    have point {i}:i∈A ↔ p i∈V:=by simp [A]
    have image:A.image p=V:=by
      ext z
      constructor
      · rintro hz
        obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
        exact point.mp hi
      · intro hz
        obtain ⟨i,_,rfl⟩:=mem_image.mp (vs hz)
        exact mem_image_of_mem _ (point.mpr hz)
    apply no
    refine ⟨A,?_,?_⟩
    · rw [←(card_image_of_injective A inj),image,ct]
    · intro a ha b hb c hc d hd ab bc cd
      obtain ⟨nx,e₁⟩:=valid _ _ _ ab bc
      obtain ⟨ny,e₂⟩:=valid _ _ _ ab (bc.trans cd)
      obtain ⟨nz,e₃⟩:=valid _ _ _ (ab.trans bc) cd
      obtain ⟨nt,e₄⟩:=valid _ _ _ bc cd
      have one : col a b c=col a b d ∨ col a c d=col b c d := by
        rcases legal a b c d ab bc cd with s|s|s
        · exact Or.inl s.1
        · exact Or.inl s.1
        · exact Or.inr s.2
      rw [e₁,e₂,e₃,e₄] at one ⊢
      exact (paired_iff_product _ _ _ _ nx ny nz nt one).mpr
        (convex _ (point.mp ha) _ (point.mp hb) _ (point.mp hc) _ (point.mp hd))
  obtain ⟨V,sub,ct,poly⟩:=bound k ks S gp size.ge
  exact avoid V sub ct poly


end

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1.H3 := by
  intro triangle outside octagon higher
  exact target_from_rational (all_from_paired_hulls triangle outside octagon higher)

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3
