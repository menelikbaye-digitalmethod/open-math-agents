import OMAStatements.S_oeis_a366704
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.BitIndices
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Sphinx tilings of a triangular frame

Craig Knecht asked whether the two residue classes of OEIS A366704 have
counts 144 and 180k+216. The proof cuts each arm into an 80-cell corner and
eight-cell columns. Each crossing tile belongs to its earlier region. Whole
tilings correspond bijectively to local fillings with matching occupied
cells in each sixteen-cell interface. The three congruent arms produce
the cube of a transfer matrix. For inner sides one and two we instead
use three angular sectors.

The three by14 research chats developed this proof together. The prior
desk note by k-irona described a 343-state straight-side calculation and
proposed the cyclic corner trace. The argument below verifies the geometric
correspondence, constructs the two finite matrices from the registered
placements, and certifies both infinite families. Mapika posted an independent
written proof and a recurrence reduction in PR 111552.
-/

section
namespace A366704Cut
open Finset
variable {α : Type*} [DecidableEq α]

def occupied (s : Finset (Finset α)) := s.biUnion id

def Separate (s : Finset (Finset α)) : Prop :=
  ∀ t∈s, ∀ u∈s, t≠u → Disjoint t u

instance (s : Finset (Finset α)) : Decidable (Separate s) := by
  unfold Separate
  infer_instance

def solutions (T : Finset (Finset α)) (B : Finset α) : Finset (Finset (Finset α)) :=
  T.powerset.filter fun s => occupied s=B ∧ Separate s

abbrev Cover (T : Finset (Finset α)) (B : Finset α) := ↥(solutions T B)

theorem mem_solutions {s T : Finset (Finset α)} {B : Finset α} :
    s∈solutions T B ↔ s⊆T ∧ occupied s=B ∧ Separate s := by simp [solutions]

theorem mem_occ {p : α} {s : Finset (Finset α)} : p∈occupied s ↔ ∃ t∈s, p∈t := by
  simp [occupied]

theorem occ_mono {s T : Finset (Finset α)} (h : s⊆T) : occupied s⊆occupied T := by
  intro p hp
  obtain ⟨i,hi,hp⟩ := mem_occ.mp hp
  exact mem_occ.mpr ⟨i,h hi,hp⟩

omit [DecidableEq α] in
theorem sep_mono {s T : Finset (Finset α)} (h : s⊆T) (hs : Separate T) : Separate s :=
  fun _ ht _ hu ne => hs _ (h ht) _ (h hu) ne

theorem occ_union (s t : Finset (Finset α)) : occupied (s∪t)=occupied s∪occupied t := by
  ext p
  simp only [mem_occ,mem_union]
  aesop

theorem sep_union {s t : Finset (Finset α)} (hs : Separate s) (ht : Separate t)
    (h : Disjoint (occupied s) (occupied t)) : Separate (s∪t) := by
  have cross (i) (hi : i∈s) (j) (hj : j∈t) : Disjoint i j := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Finset.disjoint_left.mp h (mem_occ.mpr ⟨i,hi,hp⟩) (mem_occ.mpr ⟨j,hj,hq⟩)
  intro i hi j hj ne
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact hs _ hi _ hj ne
  · exact cross _ hi _ hj
  · exact (cross _ hj _ hi).symm
  · exact ht _ hi _ hj ne

/- The part of a family whose tiles touch L owns every crossing tile. -/
def near (s : Finset (Finset α)) (L : Finset α) := s.filter (fun t => ¬ Disjoint t L)
def far (s : Finset (Finset α)) (L : Finset α) := s.filter (fun t => Disjoint t L)

theorem partition (s : Finset (Finset α)) (L : Finset α) : near s L ∪ far s L=s := by
  ext t
  simp only [near,far,mem_union,mem_filter]
  tauto

theorem owned_disjoint (s : Finset (Finset α)) (L : Finset α) (hs : Separate s) :
    Disjoint (occupied (near s L)) (occupied (far s L)) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨i,hi,hip⟩ := mem_occ.mp hp
  obtain ⟨j,hj,hjp⟩ := mem_occ.mp hq
  obtain ⟨his,hiL⟩ := mem_filter.mp hi
  obtain ⟨hjs,hjL⟩ := mem_filter.mp hj
  have ne : i≠j := by rintro rfl; exact hiL hjL
  exact Finset.disjoint_left.mp (hs _ his _ hjs ne) hip hjp

theorem far_disjoint (s : Finset (Finset α)) (L : Finset α) : Disjoint (occupied (far s L)) L := by
  apply Finset.disjoint_left.mpr
  intro p hp hL
  obtain ⟨t,ht,hp⟩ := mem_occ.mp hp
  exact Finset.disjoint_left.mp (mem_filter.mp ht).2 hp hL

/- U records exactly the cells on the right already occupied by crossing tiles. -/
abbrev Parts (T : Finset (Finset α)) (L R : Finset α) :=
  Σ U : ↥R.powerset, Cover (near T L) (L∪U.val) × Cover (far T L) (R\U.val)

def split {T : Finset (Finset α)} {L R : Finset α} (s : Cover T (L∪R)) : Parts T L R := by
  classical
  have hT := (mem_solutions.mp s.property).1
  have hocc := (mem_solutions.mp s.property).2.1
  have hsep := (mem_solutions.mp s.property).2.2
  let A := near s.val L
  let B := far s.val L
  let U := occupied A ∩ R
  have exhaust : occupied A∪occupied B=L∪R := by
    rw [← occ_union,show A∪B=s.val from partition _ _,hocc]
  have hfree : Disjoint (occupied A) (occupied B) := owned_disjoint _ _ hsep
  have hL : Disjoint (occupied B) L := far_disjoint _ _
  have left_eq : occupied A=L∪U := by
    ext p
    have cover := Finset.ext_iff.mp exhaust p
    simp only [U,mem_union,mem_inter] at *
    have avoid : p∈occupied B → p∈L → False := fun a b => Finset.disjoint_left.mp hL a b
    tauto
  have right_eq : occupied B=R\U := by
    ext p
    have cover := Finset.ext_iff.mp exhaust p
    simp only [U,mem_union,mem_inter,mem_sdiff] at *
    have avoid : p∈occupied B → p∈L → False := fun a b => Finset.disjoint_left.mp hL a b
    have sep : p∈occupied A → p∈occupied B → False := fun a b => Finset.disjoint_left.mp hfree a b
    tauto
  refine ⟨⟨U,mem_powerset.mpr inter_subset_right⟩,⟨A,mem_solutions.mpr ⟨?_,left_eq,?_⟩⟩,
    ⟨B,mem_solutions.mpr ⟨?_,right_eq,?_⟩⟩⟩
  · intro i hi
    exact mem_filter.mpr ⟨hT (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  · exact sep_mono (filter_subset _ _) hsep
  · intro i hi
    exact mem_filter.mpr ⟨hT (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  · exact sep_mono (filter_subset _ _) hsep

def glue {T : Finset (Finset α)} {L R : Finset α} (hLR : Disjoint L R) (u : Parts T L R) :
    Cover T (L∪R) := by
  let U := u.1
  let A := u.2.1
  let B := u.2.2
  have hA := (mem_solutions.mp A.property).1
  have eA := (mem_solutions.mp A.property).2.1
  have sA := (mem_solutions.mp A.property).2.2
  have hB := (mem_solutions.mp B.property).1
  have eB := (mem_solutions.mp B.property).2.1
  have sB := (mem_solutions.mp B.property).2.2
  have hu := mem_powerset.mp U.property
  refine ⟨A.val∪B.val,mem_solutions.mpr ⟨union_subset (hA.trans (filter_subset _ _))
    (hB.trans (filter_subset _ _)),?_,sep_union sA sB ?_⟩⟩
  · rw [occ_union,eA,eB]
    ext p
    simp only [mem_union,mem_sdiff]
    have := @hu p
    tauto
  · rw [eA,eB]
    apply Finset.disjoint_left.mpr
    intro p hm hx
    rcases mem_union.mp hm with h|h
    · exact Finset.disjoint_left.mp hLR h (mem_sdiff.mp hx).1
    · exact (mem_sdiff.mp hx).2 h

/- This form avoids dependent proof fields when establishing equality of the partial data. -/
theorem parts_ext {T : Finset (Finset α)} {L R : Finset α} {s t : Parts T L R}
    (hU : s.1.val=t.1.val) (hA : s.2.1.val=t.2.1.val) (hB : s.2.2.val=t.2.2.val) : s=t := by
  rcases s with ⟨⟨u,hu⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  rcases t with ⟨⟨v,hv⟩,⟨c,hc⟩,⟨d,hd⟩⟩
  change u=v at hU
  change a=c at hA
  change b=d at hB
  subst v; subst c; subst d
  rfl

def cutEquiv (T : Finset (Finset α)) (L R : Finset α) (hLR : Disjoint L R) :
    Cover T (L∪R) ≃ Parts T L R where
  toFun := split
  invFun := glue hLR
  left_inv s := Subtype.ext (partition s.val L)
  right_inv := by
    rintro ⟨U,A,B⟩
    obtain ⟨hA,eA,_⟩ := mem_solutions.mp A.property
    obtain ⟨hB,_,_⟩ := mem_solutions.mp B.property
    have a (t) (ht : t∈A.val) : ¬Disjoint t L := (mem_filter.mp (hA ht)).2
    have b (t) (ht : t∈B.val) : Disjoint t L := (mem_filter.mp (hB ht)).2
    have h1 : near (A.val∪B.val) L=A.val := by
      ext t
      simp only [near,mem_filter,mem_union]
      have := a t; have := b t
      tauto
    have h2 : far (A.val∪B.val) L=B.val := by
      ext t
      simp only [far,mem_filter,mem_union]
      have := a t; have := b t
      tauto
    apply parts_ext _ h1 h2
    change occupied (near (A.val∪B.val) L)∩R=U.val
    rw [h1,eA]
    ext p
    simp only [mem_union,mem_inter]
    have hp : p∈L → p∈R → False := fun a b => Finset.disjoint_left.mp hLR a b
    have hsub : p∈U.val → p∈R := fun h => (mem_powerset.mp U.property) h
    tauto

theorem cut_count (T : Finset (Finset α)) (L R : Finset α) (hLR : Disjoint L R) :
    (solutions T (L∪R)).card =
      ∑ U : ↥R.powerset, (solutions (near T L) (L∪U.val)).card *
        (solutions (far T L) (R\U.val)).card := by
  classical
  simpa only [Fintype.card_coe,Fintype.card_sigma,Fintype.card_prod] using
    Fintype.card_congr (cutEquiv T L R hLR)

open OMA.S_oeis_a366704

/- The tile family in the registered OEIS definition. -/
def placements (n : ℕ) := ((frame n).biUnion copiesAt).filter (fun t => t⊆frame n)

theorem official_count (n : ℕ) : a n=(solutions (placements n) (frame n)).card := rfl

theorem frame_cut (n : ℕ) (L : Finset Point) (hL : L⊆frame n) :
    a n = ∑ U : ↥(frame n\L).powerset, (solutions (near (placements n) L) (L∪U.val)).card *
      (solutions (far (placements n) L) ((frame n\L)\U.val)).card := by
  have eqn := cut_count (placements n) L (frame n \ L) Finset.disjoint_sdiff
  rwa [Finset.union_sdiff_of_subset hL,← official_count] at eqn

end A366704Cut
end

section
namespace A366704Transfer
open Finset A366704Cut
variable {α : Type*} [DecidableEq α]

/- Process B with initial reservations I and final reservations O. A chosen
tile must touch B, and no fresh cell may already be reserved. -/
def choices (T : Finset (Finset α)) (B I O : Finset α) :=
  (near T B).powerset.filter (fun S =>
    Separate S ∧ Disjoint I (occupied S) ∧ I∪occupied S=B∪O)

abbrev Step (T : Finset (Finset α)) (B I O : Finset α) := ↥(choices T B I O)

theorem mem_choices {T S : Finset (Finset α)} {B I O : Finset α} :
    S∈choices T B I O ↔ S⊆near T B ∧ Separate S ∧ Disjoint I (occupied S) ∧ I∪occupied S=B∪O := by
  simp [choices]

/- Exact agreement with ordinary exact covers when the new and preoccupied cells
are specified by the endpoints of a transfer. -/
theorem choices_eq {T : Finset (Finset α)} {B I O : Finset α} (hi : I⊆B∪O) :
    choices T B I O=solutions (near T B) ((B∪O)\I) := by
  ext S
  simp only [mem_choices,mem_solutions]
  constructor
  · rintro ⟨s,h,d,e⟩
    refine ⟨s,?_,h⟩
    ext x
    have a := Finset.ext_iff.mp e x
    have b : x∈I → x∈occupied S → False := fun p q => Finset.disjoint_left.mp d p q
    simp only [mem_union,mem_sdiff] at *
    tauto
  · rintro ⟨s,e,h⟩
    exact ⟨s,h,by rw [e]; exact Finset.disjoint_sdiff,by rw [e,union_sdiff_of_subset hi]⟩

abbrev Intermediate (T : Finset (Finset α)) (B D I O : Finset α) :=
  Σ J : ↥(D∪O).powerset, Step T B I J.val × Step T D J.val O

private theorem cut_point {i a e b d o : Prop}
    (h : (i ∨ a ∨ e ↔ b ∨ d ∨ o) ∧ ¬(e ∧ b) ∧ ¬(a ∧ e) ∧
      ¬(i ∧ (a ∨ e)) ∧ ¬(b ∧ (d ∨ o))) :
    (((i ∨ a) ∧ ¬b) → d ∨ o) ∧
    (i ∨ a ↔ b ∨ ((i ∨ a) ∧ ¬b)) ∧
    (¬(((i ∨ a) ∧ ¬b) ∧ e)) ∧ ((((i ∨ a) ∧ ¬b) ∨ e) ↔ d ∨ o) := by
  classical
  obtain ⟨eqn,eb,ae,ia,bd⟩ := h
  have supply (hb : b) : i ∨ a := by
    rcases eqn.mpr (Or.inl hb) with v|v|v
    · exact Or.inl v
    · exact Or.inr v
    · exact False.elim (eb ⟨v,hb⟩)
  have portion (h : (i ∨ a) ∧ ¬b) : d ∨ o :=
    (eqn.mp (Or.imp_right Or.inl h.1)).resolve_left h.2
  refine ⟨portion,?_,?_,?_⟩
  · exact ⟨fun h => (em b).elim Or.inl (fun z => Or.inr ⟨h,z⟩),
      fun h => h.elim supply And.left⟩
  · rintro ⟨⟨v,_⟩,x⟩
    exact v.elim (fun y => ia ⟨y,Or.inr x⟩) (fun y => ae ⟨y,x⟩)
  · constructor
    · rintro (v|v)
      · exact portion v
      · exact (eqn.mp (Or.inr (Or.inr v))).resolve_left (fun z => eb ⟨v,z⟩)
    · intro v
      have nb : ¬b := fun z => bd ⟨z,v⟩
      rcases eqn.mpr (Or.inr v) with x|x|x
      · exact Or.inl ⟨Or.inl x,nb⟩
      · exact Or.inl ⟨Or.inr x,nb⟩
      · exact Or.inr x

set_option maxHeartbeats 1500000 in
theorem cut_claims {T S : Finset (Finset α)} {B D I O : Finset α} (hs : S∈choices T (B∪D) I O)
    (hd : Disjoint B (D∪O)) :
    let A := near S B
    let E := far S B
    let J := (I∪occupied A)\B
    J⊆D∪O ∧ A∈choices T B I J ∧ E∈choices T D J O := by
  dsimp only
  let A := near S B
  let E := far S B
  let J := (I∪occupied A)\B
  obtain ⟨hT,sep,free,all⟩ := mem_choices.mp hs
  have hpart : occupied A∪occupied E=occupied S := (occ_union _ _).symm.trans
    (congrArg occupied (partition _ _))
  have de := far_disjoint S B
  have dAE := owned_disjoint S B sep
  have aS : A⊆S := filter_subset _ _
  have eS : E⊆S := filter_subset _ _
  have facts (x : α) : (x∈I ∨ x∈occupied A ∨ x∈occupied E ↔ x∈B ∨ x∈D ∨ x∈O) ∧
      ¬(x∈occupied E ∧ x∈B) ∧ ¬(x∈occupied A ∧ x∈occupied E) ∧
      ¬(x∈I ∧ (x∈occupied A ∨ x∈occupied E)) ∧ ¬(x∈B ∧ (x∈D ∨ x∈O)) := by
    have eqn := Finset.ext_iff.mp all x
    rw [← hpart] at eqn
    simp only [mem_union,or_assoc] at eqn
    refine ⟨eqn,fun ⟨p,q⟩ => Finset.disjoint_left.mp de p q,
      fun ⟨p,q⟩ => Finset.disjoint_left.mp dAE p q,?_,?_⟩
    · rintro ⟨p,q⟩
      exact Finset.disjoint_left.mp free p (hpart ▸ mem_union.mpr q)
    · rintro ⟨p,q⟩
      exact Finset.disjoint_left.mp hd p (mem_union.mpr q)
  have hJ : J⊆D∪O := by
    intro x h
    apply mem_union.mpr
    exact (cut_point (facts x)).1 ⟨mem_union.mp (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  refine ⟨hJ,mem_choices.mpr ⟨?_,sep_mono aS sep,?_,?_⟩,mem_choices.mpr ⟨?_,sep_mono eS sep,?_,?_⟩⟩
  · intro t ht
    exact mem_filter.mpr ⟨(mem_filter.mp (hT (aS ht))).1,(mem_filter.mp ht).2⟩
  · exact Finset.disjoint_left.mpr (by intro x h h'; exact Finset.disjoint_left.mp free h (occ_mono aS h'))
  · ext x
    simpa only [mem_union,mem_sdiff] using (cut_point (facts x)).2.1
  · intro t ht
    have tB := (mem_filter.mp ht).2
    have tBD := (mem_filter.mp (hT (eS ht))).2
    exact mem_filter.mpr ⟨(mem_filter.mp (hT (eS ht))).1,fun tD => tBD (Finset.disjoint_union_right.mpr ⟨tB,tD⟩)⟩
  · apply Finset.disjoint_left.mpr
    intro x h h'
    exact (cut_point (facts x)).2.2.1 ⟨⟨mem_union.mp (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩,h'⟩
  · ext x
    simpa only [mem_union,mem_sdiff] using (cut_point (facts x)).2.2.2

def split {T : Finset (Finset α)} {B D I O : Finset α} (hd : Disjoint B (D∪O))
    (s : Step T (B∪D) I O) : Intermediate T B D I O :=
  let h := cut_claims s.property hd
  ⟨⟨_,mem_powerset.mpr h.1⟩,⟨_,h.2.1⟩,⟨_,h.2.2⟩⟩

private theorem glue_point {i a e b d o j : Prop}
    (h : (i ∨ a ↔ b ∨ j) ∧ (j ∨ e ↔ d ∨ o) ∧
      ¬(i ∧ a) ∧ ¬(j ∧ e) ∧ ¬(b ∧ (d ∨ o)) ∧ (j → d ∨ o)) :
    ¬(a ∧ e) ∧ ¬(e ∧ b) ∧ ¬(i ∧ (a ∨ e)) ∧
      (i ∨ a ∨ e ↔ (b ∨ d) ∨ o) ∧ ((i ∨ a) ∧ ¬b ↔ j) := by
  obtain ⟨left, right, ia, je, bd, jd⟩ := h
  have eb : ¬(e ∧ b) := fun ⟨x,y⟩ => bd ⟨y,right.mp (Or.inr x)⟩
  have fresh : ∀ {p : Prop}, (p → i ∨ a) → ¬(p ∧ e) := by
    rintro p hp ⟨x,y⟩
    rcases left.mp (hp x) with z|z
    · exact eb ⟨y,z⟩
    · exact je ⟨z,y⟩
  refine ⟨fresh Or.inr,eb,?_,?_,?_⟩
  · rintro ⟨x,y|y⟩
    · exact ia ⟨x,y⟩
    · exact fresh Or.inl ⟨x,y⟩
  · rw [← or_assoc, left, or_assoc, right, or_assoc]
  · constructor
    · rintro ⟨h,hb⟩
      exact (left.mp h).resolve_left hb
    · intro z
      exact ⟨left.mpr (Or.inr z),fun x => bd ⟨x,jd z⟩⟩

set_option maxHeartbeats 1500000 in
theorem join_claims {T A E : Finset (Finset α)} {B D I O J : Finset α}
    (hd : Disjoint B (D∪O)) (hj : J⊆D∪O)
    (ha : A∈choices T B I J) (he : E∈choices T D J O) :
    A∪E∈choices T (B∪D) I O ∧ near (A∪E) B=A ∧ far (A∪E) B=E ∧ (I∪occupied A)\B=J := by
  obtain ⟨a,sa,da,ea⟩ := mem_choices.mp ha
  obtain ⟨e,se,de,ee⟩ := mem_choices.mp he
  have facts (x : α) : (x∈I ∨ x∈occupied A ↔ x∈B ∨ x∈J) ∧
      (x∈J ∨ x∈occupied E ↔ x∈D ∨ x∈O) ∧
      ¬(x∈I ∧ x∈occupied A) ∧ ¬(x∈J ∧ x∈occupied E) ∧
      ¬(x∈B ∧ (x∈D ∨ x∈O)) ∧ (x∈J → x∈D ∨ x∈O) := by
    exact ⟨by simpa only [mem_union] using Finset.ext_iff.mp ea x,
      by simpa only [mem_union] using Finset.ext_iff.mp ee x,
      fun ⟨h,k⟩ => Finset.disjoint_left.mp da h k,fun ⟨h,k⟩ => Finset.disjoint_left.mp de h k,
      fun ⟨h,k⟩ => Finset.disjoint_left.mp hd h (mem_union.mpr k), fun h => mem_union.mp (hj h)⟩
  have nonoverlap : Disjoint (occupied A) (occupied E) := by
    apply Finset.disjoint_left.mpr
    intro x h h'; exact (glue_point (facts x)).1 ⟨h,h'⟩
  have et (t) (ht : t∈E) : Disjoint t B := by
    apply Finset.disjoint_left.mpr
    intro x h h'
    have hx : x∈occupied E := mem_occ.mpr ⟨t,ht,h⟩
    exact (glue_point (facts x)).2.1 ⟨hx,h'⟩
  have at_ (t) (ht : t∈A) : ¬Disjoint t B := (mem_filter.mp (a ht)).2
  refine ⟨mem_choices.mpr ⟨?_,sep_union sa se nonoverlap,?_,?_⟩,?_,?_,?_⟩
  · intro t ht
    rcases mem_union.mp ht with ht|ht
    · obtain ⟨ht,hit⟩ := mem_filter.mp (a ht)
      exact mem_filter.mpr ⟨ht,fun miss => hit (Finset.disjoint_union_right.mp miss).1⟩
    · obtain ⟨ht,hit⟩ := mem_filter.mp (e ht)
      exact mem_filter.mpr ⟨ht,fun miss => hit (Finset.disjoint_union_right.mp miss).2⟩
  · rw [occ_union]
    apply Finset.disjoint_left.mpr
    intro x h h'; exact (glue_point (facts x)).2.2.1 ⟨h,mem_union.mp h'⟩
  · rw [occ_union]
    ext x; simpa only [mem_union] using (glue_point (facts x)).2.2.2.1
  · ext t
    simp only [near,mem_filter,mem_union]
    exact ⟨fun ⟨h,hit⟩ => h.elim id (fun hE => False.elim (hit (et t hE))),
      fun h => ⟨Or.inl h,at_ t h⟩⟩
  · ext t
    simp only [far,mem_filter,mem_union]
    exact ⟨fun ⟨h,miss⟩ => h.elim (fun hA => False.elim (at_ t hA miss)) id,
      fun h => ⟨Or.inr h,et t h⟩⟩
  · ext x; simpa only [mem_sdiff,mem_union] using (glue_point (facts x)).2.2.2.2

def join {T : Finset (Finset α)} {B D I O : Finset α} (hd : Disjoint B (D∪O))
    (v : Intermediate T B D I O) : Step T (B∪D) I O :=
  ⟨v.2.1.val∪v.2.2.val,(join_claims hd (mem_powerset.mp v.1.property) v.2.1.property v.2.2.property).1⟩

def equivalence (T : Finset (Finset α)) (B D I O : Finset α) (hd : Disjoint B (D∪O)) :
    Step T (B∪D) I O ≃ Intermediate T B D I O where
  toFun := split hd
  invFun := join hd
  left_inv s := Subtype.ext (partition s.val B)
  right_inv v := by
    rcases v with ⟨⟨J,hJ⟩,⟨A,ha⟩,⟨E,he⟩⟩
    obtain ⟨_,ea,ee,ej⟩ := join_claims hd (mem_powerset.mp hJ) ha he
    have ext_ (x y : Intermediate T B D I O) (j : x.1.val=y.1.val)
        (a : x.2.1.val=y.2.1.val) (e : x.2.2.val=y.2.2.val) : x=y := by
      rcases x with ⟨⟨u,hu⟩,⟨s,hs⟩,⟨t,ht⟩⟩
      rcases y with ⟨⟨u',hu'⟩,⟨s',hs'⟩,⟨t',ht'⟩⟩
      change u=u' at j; change s=s' at a; change t=t' at e
      subst u'; subst s'; subst t'; rfl
    apply ext_ _ _ _ ea ee
    change (I∪occupied (near (A∪E) B))\B=J
    rwa [ea]

theorem compose_count (T : Finset (Finset α)) (B D I O : Finset α) (hd : Disjoint B (D∪O)) :
    (choices T (B∪D) I O).card =
      ∑ J : ↥(D∪O).powerset, (choices T B I J.val).card * (choices T D J.val O).card := by
  classical
  simpa only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe] using
    Fintype.card_congr (equivalence T B D I O hd)

end A366704Transfer
end

section
namespace A366704Embed
open A366704Cut A366704Transfer Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

abbrev lift (f : α ↪ β) := (Finset.mapEmbedding f).toEmbedding

theorem occ_map (f : α ↪ β) (s : Finset (Finset α)) :
    occupied (s.map (lift f)) = (occupied s).map f := by
  ext p
  constructor
  · intro hp
    obtain ⟨_,ht,hp⟩ := mem_occ.mp hp
    obtain ⟨t,h_orig,rfl⟩ := mem_map.mp ht
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    exact mem_map.mpr ⟨q,mem_occ.mpr ⟨t,h_orig,hq⟩,rfl⟩
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    obtain ⟨t,ht,hq⟩ := mem_occ.mp hq
    exact mem_occ.mpr ⟨lift f t,mem_map.mpr ⟨t,ht,rfl⟩,(mem_map' f).mpr hq⟩

theorem sep_map (f : α ↪ β) (s : Finset (Finset α)) :
    Separate (s.map (lift f)) ↔ Separate s := by
  constructor
  · intro h t ht u hu ne
    exact (disjoint_map f).mp (h _ ((mem_map' (lift f)).mpr ht) _ ((mem_map' (lift f)).mpr hu)
      (fun eqn => ne ((lift f).injective eqn)))
  · intro h _ ht _ hu ne
    obtain ⟨t,h_orig,rfl⟩ := mem_map.mp ht
    obtain ⟨u,hu_orig,rfl⟩ := mem_map.mp hu
    exact (disjoint_map f).mpr (h t h_orig u hu_orig (fun e => ne (congrArg _ e)))

theorem near_map (f : α ↪ β) (T : Finset (Finset α)) (B : Finset α) :
    near (T.map (lift f)) (B.map f) = (near T B).map (lift f) := by
  unfold near
  rw [filter_map]
  congr 1
  apply Finset.filter_congr
  intro t _
  exact not_congr (disjoint_map f)

theorem mem_mapped (f : α ↪ β) (T S : Finset (Finset α)) (B I O : Finset α) :
    S.map (lift f)∈choices (T.map (lift f)) (B.map f) (I.map f) (O.map f) ↔
      S∈choices T B I O := by
  simp only [mem_choices,near_map,map_subset_map,sep_map,occ_map,disjoint_map,← map_union,map_inj]

theorem choices_map (f : α ↪ β) (T : Finset (Finset α)) (B I O : Finset α) :
    choices (T.map (lift f)) (B.map f) (I.map f) (O.map f) =
      (choices T B I O).map (lift (lift f)) := by
  ext S
  constructor
  · intro hs
    have h : S⊆T.map (lift f) := (mem_choices.mp hs).1.trans (filter_subset _ _)
    rw [Finset.map_eq_image] at h
    obtain ⟨s,_,eqn⟩ := subset_image_iff.mp h
    rw [← Finset.map_eq_image] at eqn
    subst S
    exact mem_map.mpr ⟨s,(mem_mapped _ _ _ _ _ _).mp hs,rfl⟩
  · intro hs
    obtain ⟨s,h_orig,rfl⟩ := mem_map.mp hs
    exact (mem_mapped _ _ _ _ _ _).mpr h_orig

end A366704Embed
end

section
namespace A366704Bits
open Finset

abbrev bits := Finset.equivBitIndices

@[simp] theorem mem_bits (i m : ℕ) : i∈bits m ↔ m.testBit i=true := by
  simp [bits,Finset.equivBitIndices]

theorem bits_union (a b : ℕ) : bits (a ||| b)=bits a ∪ bits b := by
  ext x
  simp

theorem bits_disjoint (a b : ℕ) : Disjoint (bits a) (bits b) ↔ a &&& b = 0 := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have h' := @h i
    simp only [mem_bits] at h'
    cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all
  · intro e i h₁ h₂
    have v := congrArg (fun m : ℕ => m.testBit i) e
    simp [(mem_bits _ _).mp h₁,(mem_bits _ _).mp h₂] at v

def up (width : ℕ) : ℕ ↪ ℕ where
  toFun j := width+j
  inj' _ _ h := Nat.add_left_cancel h

theorem out_cells (width m : ℕ) :
    (bits (m >>> width)).map (up width) = bits m \ range width := by
  ext x
  simp only [mem_map,mem_bits,Nat.testBit_shiftRight,mem_sdiff,mem_range,not_lt]
  constructor
  · rintro ⟨j,h,rfl⟩
    exact ⟨h,Nat.le_add_right _ _⟩
  · rintro ⟨h,bound⟩
    refine ⟨x-width,?_,?_⟩
    · simpa [Nat.add_sub_of_le bound] using h
    · exact Nat.add_sub_of_le bound

theorem out_disjoint (width m : ℕ) : Disjoint ((bits m).map (up width)) (range width) := by
  apply disjoint_left.mpr
  intro x h lo
  obtain ⟨j,hj,rfl⟩ := mem_map.mp h
  have small := mem_range.mp lo
  change width+j<width at small
  omega

theorem same_output (width m o : ℕ) : (bits o).map (up width)=bits m \ range width ↔
    o=m >>> width := by
  rw [← out_cells, map_inj]
  exact bits.injective.eq_iff

theorem strict_gain (B I t : Finset ℕ) {p : ℕ} (hb : p∈B) (hi : p∉I) (ht : p∈t) :
    (B\(I∪t)).card < (B\I).card := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨sdiff_subset_sdiff (Subset.rfl) subset_union_left,?_⟩
  intro e
  have hp : p∈B\(I∪t) := by rw [e]; exact mem_sdiff.mpr ⟨hb,hi⟩
  exact (mem_sdiff.mp hp).2 (mem_union_right _ ht)

end A366704Bits
end

section
namespace SphinxCycleAlgebra

variable {d : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℕ

theorem affine_power (P G D : Mat d) (hP : P*D=P+G) (hG : G*D=G) (k : ℕ) :
    P*D^k=P+k•G := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,←mul_assoc,ih,add_mul,smul_mul_assoc,hP,hG,add_smul,one_smul]
    abel

theorem trace_cube (P G : Mat d) (k : ℕ) :
    Matrix.trace ((P+k•G)^3) =
      Matrix.trace (P*P*P)
      + k*(Matrix.trace (P*P*G)+Matrix.trace (P*G*P)+Matrix.trace (G*P*P))
      + k^2*(Matrix.trace (P*G*G)+Matrix.trace (G*P*G)+Matrix.trace (G*G*P))
      + k^3*Matrix.trace (G*G*G) := by
  simp only [pow_succ,pow_zero,one_mul,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    Matrix.trace_add,Matrix.trace_smul]
  simp only [nsmul_eq_mul,Nat.cast_id]
  ring

end SphinxCycleAlgebra
end

section
namespace SphinxTracePrune

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev M (ι : Type*) := Matrix ι ι ℕ

/- An upper bound on the support of a seeded transfer remains valid for all powers. -/
theorem support_pow (P D : M ι) (R : ι → ι → Prop)
    (initial : ∀ i j, ¬ R i j → P i j=0)
    (closed : ∀ i a j, R i a → D a j≠0 → R i j) (k : ℕ) :
    ∀ i j, ¬ R i j → (P*D^k) i j=0 := by
  induction k with
  | zero => simpa using initial
  | succ k ih =>
    intro i j h
    rw [pow_succ,←mul_assoc,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases de : D a j=0
    · simp [de]
    · have no : ¬ R i a := fun ha => h (closed i a j ha de)
      simp [ih i a no]

/- Two exact finite identities on a reverse-closed set of entries certify an
affine formula there at every future exponent. Other entries can grow faster. -/
theorem affine_on_cones (P G D : M ι) (live : ι → ι → Prop)
    (back : ∀ i a j, live i j → D a j≠0 → live i a)
    (initial : ∀ i j, live i j → (P*D) i j=P i j+G i j)
    (slope : ∀ i j, live i j → (G*D) i j=G i j) (k : ℕ) :
    ∀ i j, live i j → (P*D^k) i j=P i j+k*G i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro i j hj
    rw [pow_succ,←mul_assoc,Matrix.mul_apply]
    calc
      _ = ∑ a, (P i a+k*G i a)*D a j := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases hd : D a j=0
        · simp [hd]
        · rw [ih i a (back i a j hj hd)]
      _ = (P*D) i j + k*(G*D) i j := by
        simp only [add_mul,Finset.sum_add_distrib,Matrix.mul_apply,Finset.mul_sum,mul_assoc]
      _ = _ := by rw [initial i j hj,slope i j hj]; ring

theorem trace_cube_sum (A : M ι) :
    Matrix.trace (A^3)=∑ i, ∑ j, ∑ k, A i k*A k j*A j i := by
  simp only [pow_succ,pow_zero,one_mul,Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.sum_mul]

/- Entries used in no directed triangle cannot affect the cube trace. -/
theorem trace_congr_on_cycles (A B : M ι) (R : ι → ι → Prop)
    (aSupport : ∀ i j, ¬R i j → A i j=0) (bSupport : ∀ i j, ¬R i j → B i j=0)
    (agrees : ∀ i j k, R i j → R j k → R k i → A i j=B i j) :
    Matrix.trace (A^3)=Matrix.trace (B^3) := by
  rw [trace_cube_sum,trace_cube_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : R i k
  · by_cases h' : R k j
    · by_cases h'' : R j i
      · rw [agrees i k j h h' h'',agrees k j i h' h'' h,agrees j i k h'' h h']
      · simp [aSupport _ _ h'',bSupport _ _ h'']
    · simp [aSupport _ _ h',bSupport _ _ h']
  · simp [aSupport _ _ h,bSupport _ _ h]

end SphinxTracePrune
end

section
namespace SphinxSparse
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Edge (ι : Type*) := ι × ℕ
abbrev Tab (ι : Type*) := ι → List (Edge ι)
abbrev Rel (ι : Type*) := ι → List ι

/- A row may repeat a destination. Its multiplicities add. -/
def tally (xs : List (Edge ι)) (j : ι) : ℕ :=
  (xs.map fun e => if e.1=j then e.2 else 0).sum

def mat (T : Tab ι) : Matrix ι ι ℕ := fun i j => tally (T i) j

def stretch (a : ℕ) (xs : List (Edge ι)) : List (Edge ι) :=
  xs.map fun e => (e.1,a*e.2)

def product (A B : Tab ι) : Tab ι :=
  fun i => (A i).flatMap fun e => stretch e.2 (B e.1)

omit [Fintype ι] in
theorem tally_append (xs ys : List (Edge ι)) (j : ι) :
    tally (xs++ys) j=tally xs j+tally ys j := by simp [tally]

omit [Fintype ι] in
theorem tally_stretch (a : ℕ) (xs : List (Edge ι)) (j : ι) :
    tally (stretch a xs) j=a*tally xs j := by
  induction xs with
  | nil => simp [tally,stretch]
  | cons e xs ih =>
    simp only [stretch,List.map_cons,tally,List.sum_cons] at *
    rw [ih,mul_add]
    split <;> simp_all

private theorem multiply_row (xs : List (Edge ι)) (B : Tab ι) (j : ι) :
    tally (xs.flatMap fun e => stretch e.2 (B e.1)) j = ∑ a, tally xs a * mat B a j := by
  induction xs with
  | nil => simp [tally]
  | cons e xs ih =>
    rw [List.flatMap_cons,tally_append,tally_stretch,ih]
    have head (a : ι) : tally (e::xs) a=(if e.1=a then e.2 else 0)+tally xs a := by simp [tally]
    simp_rw [head,add_mul,Finset.sum_add_distrib]
    simp [ite_mul,mat]

theorem mat_product (A B : Tab ι) : mat (product A B)=mat A*mat B := by
  ext i j
  exact multiply_row (A i) B j

omit [Fintype ι] in
theorem destination_of_ne {xs : List (Edge ι)} {j : ι} (h : tally xs j ≠ 0) :
    ∃ e ∈ xs, e.1=j := by
  by_contra! absent
  apply h
  clear h
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have hh : e.1 ≠ j := absent e (by simp)
    have ht : ∀ e ∈ xs, e.1≠j := fun e he => absent e (by simp [he])
    simp [tally,hh] at ih ⊢
    exact ih (fun a b hab => ht (a,b) hab)

/- The sparse trace costs one diagonal lookup per state. -/
def traceTab (T : Tab ι) : ℕ := ∑ i, tally (T i) i

theorem trace_triple (A B C : Tab ι) :
    Matrix.trace (mat A*mat B*mat C)=traceTab (product (product A B) C) := by
  rw [←mat_product,←mat_product]
  rfl

end SphinxSparse
end

section
namespace SphinxSparse
variable {N : ℕ}
abbrev State (N : ℕ) := Fin N

def checkSupport (P : Tab (State N)) (R : Rel (State N)) : Bool :=
  (List.finRange N).all fun i => (P i).all fun e => decide (e.1∈R i)

def checkForward (D : Tab (State N)) (R : Rel (State N)) : Bool :=
  (List.finRange N).all fun i => (R i).all fun a => (D a).all fun e => decide (e.1∈R i)

def checkBack (D : Tab (State N)) (V : Rel (State N)) : Bool :=
  (List.finRange N).all fun i => (V i).isEmpty ||
    (List.finRange N).all fun a => (D a).all fun e => decide (e.1 ∈ V i → a ∈ V i)

def checkTriangles (R V : Rel (State N)) : Bool :=
  (List.finRange N).all fun i => (R i).all fun j => (R j).all fun k =>
    decide (i ∈ R k → j ∈ V i)

def checkDifference (P D G : Tab (State N)) (V : Rel (State N)) : Bool :=
  (List.finRange N).all fun i => (V i).all fun j =>
    decide (tally (product P D i) j=tally (P i) j+tally (G i) j ∧
      tally (product G D i) j=tally (G i) j)

private theorem supported {P : Tab (State N)} {R : Rel (State N)}
    (h : checkSupport P R=true) (i j : State N) (hn : j∉R i) : mat P i j=0 := by
  simp only [checkSupport,List.all_eq_true,decide_eq_true_eq] at h
  by_contra nz
  obtain ⟨e,he,hej⟩ := destination_of_ne nz
  exact hn (hej ▸ h i (List.mem_finRange i) e he)

/- A sparse finite certificate for the entire three-corner trace. V keeps only
the reverse cones of entries on directed triangles in the support envelope R. -/
theorem all_exponents {P D G : Tab (State N)} {R V : Rel (State N)}
    (hp : checkSupport P R=true) (hg : checkSupport G R=true)
    (hf : checkForward D R=true) (hb : checkBack D V=true)
    (ht : checkTriangles R V=true) (hd : checkDifference P D G V=true) (k : ℕ) :
    Matrix.trace (((mat P)*(mat D)^k)^3)=Matrix.trace ((mat P+k•mat G)^3) := by
  have closed (i a j : State N) (ha : a∈R i) (h : mat D a j≠0) : j∈R i := by
    simp only [checkForward,List.all_eq_true,decide_eq_true_eq] at hf
    obtain ⟨e,he,hej⟩ := destination_of_ne h
    exact hej ▸ hf i (List.mem_finRange i) a ha e he
  have back (i a j : State N) (hj : j∈V i) (h : mat D a j≠0) : a∈V i := by
    simp only [checkBack,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hb
    rcases hb i (List.mem_finRange i) with empty|hback
    · simp only [List.isEmpty_iff] at empty
      simp [empty] at hj
    · obtain ⟨e,he,hej⟩ := destination_of_ne h
      exact hback a (List.mem_finRange a) e he (hej ▸ hj)
  simp only [checkTriangles,List.all_eq_true,decide_eq_true_eq] at ht
  simp only [checkDifference,List.all_eq_true,decide_eq_true_eq] at hd
  have calcP (i j : State N) (h : j∈V i) : (mat P*mat D) i j=mat P i j+mat G i j := by
    rw [←mat_product]
    exact (hd i (List.mem_finRange i) j h).1
  have calcG (i j : State N) (h : j∈V i) : (mat G*mat D) i j=mat G i j := by
    rw [←mat_product]
    exact (hd i (List.mem_finRange i) j h).2
  apply SphinxTracePrune.trace_congr_on_cycles _ _ (fun i j => j∈R i)
  · exact SphinxTracePrune.support_pow _ _ _ (supported hp) closed k
  · intro i j no
    change mat P i j + k • mat G i j = 0
    rw [supported hp i j no, supported hg i j no, smul_zero, add_zero]
  · intro i j l hj hl hi
    have inCone := ht i (List.mem_finRange i) j hj l hl hi
    have ha := SphinxTracePrune.affine_on_cones _ _ _ (fun i j => j∈V i) back calcP calcG k i j inCone
    change _ = mat P i j + k • mat G i j
    simpa only [nsmul_eq_mul, Nat.cast_id] using ha

end SphinxSparse
end

section
namespace SphinxModel

open SphinxSparse



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def masks : Array ℕ := #[0, 1, 4, 5, 6, 7, 12, 14, 15, 16, 17, 24, 25, 28, 29, 30, 31, 48, 49, 56, 57, 60, 61, 62, 63, 192, 193, 196, 197, 204, 206, 207, 224, 225, 228, 229, 230, 231, 236, 238, 239, 240, 241, 248, 249, 252, 253, 254, 255, 259, 262, 263, 275, 279, 283, 286, 287, 307, 311, 315, 318, 319, 451, 454, 455, 483, 486, 487, 499, 503, 507, 510, 511, 1036, 1037, 1048, 1049, 1052, 1053, 1228, 1229, 1244, 1245, 1260, 1261, 1276, 1277, 1307, 1311, 1592, 1593, 1596, 1597, 1851, 1854, 1855, 3086, 3087, 3102, 3103, 3278, 3279, 3310, 3311, 3326, 3327, 3596, 3597, 3608, 3609, 3612, 3613, 3788, 3789, 3820, 3821, 3832, 3833, 3836, 3837, 3855, 3867, 3870, 3871, 4047, 4079, 4091, 4094, 4095, 4144, 4145, 4148, 4156, 4158, 4159, 4208, 4209, 4212, 4220, 4222, 4223, 4403, 4407, 4467, 4471, 6368, 6369, 6372, 6373, 6374, 6375, 6380, 6382, 6383, 6384, 6385, 6396, 6398, 6399, 6627, 6630, 6631, 6643, 6647, 7230, 7231, 7294, 7295, 7404, 7405, 7416, 7417, 7420, 7421, 7675, 7679, 7740, 7741, 7804, 7805, 7999, 8063, 12344, 12345, 12348, 12349, 12603, 12606, 12607, 14384, 14385, 14388, 14389, 14396, 14398, 14399, 14432, 14433, 14436, 14437, 14438, 14439, 14444, 14446, 14447, 14448, 14449, 14460, 14462, 14463, 14643, 14646, 14647, 14691, 14694, 14695, 14707, 14711, 15420, 15421, 15468, 15469, 15480, 15481, 15484, 15485, 15739, 15743, 49376, 49377, 49380, 49381, 49382, 49383, 49388, 49390, 49391, 49392, 49393, 49404, 49406, 49407, 49635, 49638, 49639, 49651, 49655, 50412, 50413, 50424, 50425, 50428, 50429, 50683, 50687, 52462, 52463, 52478, 52479, 52972, 52973, 52984, 52985, 52988, 52989, 53231, 53243, 53246, 53247, 57536, 57537, 57540, 57541, 57542, 57543, 57548, 57550, 57551, 57552, 57553, 57564, 57566, 57567, 57584, 57585, 57592, 57593, 57596, 57597, 57598, 57599, 57795, 57798, 57799, 57811, 57815, 57843, 57847, 57851, 57854, 57855, 58572, 58573, 58584, 58585, 58588, 58589, 58843, 58847, 59128, 59129, 59132, 59133, 59387, 59390, 59391, 60622, 60623, 60638, 60639, 61132, 61133, 61144, 61145, 61148, 61149, 61391, 61403, 61406, 61407, 61680, 61681, 61684, 61692, 61694, 61695, 61939, 61943, 64766, 64767, 65276, 65277, 65535]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def MRows : Array (List (Edge (State 343))) := #[
  [(163, 1), (173, 1), (217, 1), (225, 1), (246, 1), (252, 1), (295, 1), (306, 1), (342, 1)],
  [],
  [(338, 1), (340, 1)],
  [(175, 1), (227, 1), (254, 1), (308, 1), (337, 1)],
  [(170, 1), (222, 1), (249, 1), (303, 1), (330, 1)],
  [(175, 1), (227, 1), (254, 1), (308, 1)],
  [(172, 1), (224, 1), (251, 1), (305, 1)],
  [(24, 1), (44, 1), (45, 1), (90, 1), (91, 1), (109, 1), (110, 1), (181, 1), (183, 1), (184, 1), (190, 1), (191, 1)],
  [(144, 1)],
  [(135, 1)],
  [(1, 1), (2, 1)],
  [(51, 1)],
  [(120, 1)],
  [(49, 1)],
  [(0, 1)],
  [(46, 1), (148, 1), (155, 1), (199, 1), (206, 1), (231, 1), (238, 1), (272, 1), (279, 1)],
  [(339, 1), (341, 1)],
  [(173, 1), (225, 1), (252, 1), (306, 1)],
  [(72, 1), (95, 1), (123, 1), (188, 1), (212, 1), (219, 1)],
  [(167, 1), (179, 1)],
  [(51, 1), (74, 1)],
  [(78, 1)],
  [(24, 1), (97, 1), (107, 1)],
  [(1, 1)],
  [(333, 1)],
  [(138, 1)],
  [(6, 1)],
  [(335, 1)],
  [(140, 1)],
  [(8, 1)],
  [(268, 1), (329, 1)],
  [(163, 1), (217, 1), (246, 1), (295, 1)],
  [(154, 1), (205, 1), (237, 1), (278, 1)],
  [(258, 1), (264, 1), (319, 1), (325, 1)],
  [(12, 1), (13, 1)],
  [(56, 1)],
  [(11, 1)],
  [(156, 1), (207, 1), (239, 1), (280, 1)],
  [(14, 1)],
  [(158, 1), (209, 1), (241, 1), (282, 1)],
  [(286, 1), (287, 1)],
  [(300, 1)],
  [(285, 1)],
  [(288, 1)],
  [(26, 1), (27, 1)],
  [(64, 1)],
  [(124, 1)],
  [(25, 1)],
  [(64, 1), (80, 1)],
  [(82, 1)],
  [(48, 1), (101, 1), (113, 1)],
  [(28, 1)],
  [(29, 1)],
  [(31, 1)],
  [(117, 1), (118, 1)],
  [(128, 1)],
  [(116, 1)],
  [(125, 1)],
  [(65, 1)],
  [(67, 1)],
  [(32, 1)],
  [(86, 1)],
  [(103, 1), (115, 1)],
  [(33, 1)],
  [(119, 1)],
  [(37, 1)],
  [(69, 1)],
  [(41, 1)],
  [(105, 1), (119, 1)],
  [(45, 1)],
  [(48, 1)]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def MIndex : Array ℕ := #[0, 1, 1, 1, 1, 2, 3, 1, 4, 1, 1, 5, 1, 1, 1, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 7, 1, 1, 1, 8, 1, 9, 10, 1, 1, 1, 1, 11, 1, 1, 1, 12, 1, 13, 1, 11, 1, 1, 14, 15, 1, 16, 1, 1, 1, 1, 17, 1, 1, 1, 1, 1, 18, 1, 19, 20, 1, 1, 21, 22, 1, 1, 23, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 24, 1, 1, 1, 25, 1, 1, 1, 26, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 27, 1, 1, 1, 28, 1, 1, 1, 29, 1, 1, 1, 1, 1, 1, 30, 1, 1, 31, 1, 32, 1, 1, 1, 33, 34, 1, 1, 1, 1, 35, 1, 1, 1, 1, 1, 35, 1, 36, 35, 1, 1, 1, 1, 1, 1, 1, 37, 1, 1, 35, 1, 1, 1, 1, 38, 1, 1, 1, 1, 1, 39, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 40, 1, 1, 1, 1, 41, 1, 1, 1, 1, 1, 41, 1, 42, 1, 1, 1, 41, 1, 1, 1, 1, 1, 1, 1, 1, 41, 1, 1, 1, 1, 43, 44, 1, 1, 1, 1, 45, 1, 1, 1, 46, 1, 45, 1, 47, 48, 1, 1, 49, 50, 1, 1, 45, 1, 1, 1, 1, 51, 1, 1, 1, 52, 1, 1, 1, 1, 1, 1, 1, 1, 1, 53, 54, 1, 1, 1, 1, 55, 1, 1, 1, 1, 1, 55, 1, 56, 57, 1, 58, 1, 59, 1, 1, 60, 55, 1, 1, 1, 1, 61, 62, 1, 1, 63, 1, 1, 55, 1, 1, 1, 1, 64, 1, 1, 1, 1, 1, 1, 65, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 55, 1, 1, 66, 1, 67, 1, 68, 1, 69, 1, 1, 70]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def M : Tab (State 343) := fun i => MRows.getD (MIndex.getD i.val 0) []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def URows : Array (List (Edge (State 343))) := #[
  [(64, 2), (128, 3)],
  [],
  [(124, 1)],
  [(48, 3), (101, 2)],
  [(51, 1)],
  [(97, 1)],
  [(181, 1)],
  [(8, 3), (167, 2)],
  [(25, 1)],
  [(0, 2), (138, 1)],
  [(135, 1)],
  [(31, 1)],
  [(8, 2), (167, 1)],
  [(29, 1)],
  [(0, 3), (138, 2)],
  [(69, 1)],
  [(64, 1), (128, 2)],
  [(105, 1)],
  [(41, 1)],
  [(48, 2), (101, 1)],
  [(37, 1), (45, 1), (65, 1), (181, 2)],
  [(246, 1), (342, 1)],
  [(25, 2), (285, 1), (315, 1), (339, 1)],
  [(233, 1), (239, 1), (242, 1), (249, 1), (274, 2), (280, 2), (291, 2), (303, 2), (330, 2)],
  [(333, 1)],
  [(246, 2), (342, 1)],
  [(268, 1)],
  [(237, 1)],
  [(233, 1), (239, 1), (242, 1), (249, 1), (274, 1), (280, 1), (291, 1), (303, 1), (330, 1)]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def UIndex : Array ℕ := #[0, 1, 1, 1, 1, 1, 2, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 1, 6, 1, 1, 1, 1, 1, 1, 1, 6, 1, 1, 7, 1, 1, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 6, 1, 1, 1, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 1, 1, 1, 12, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 13, 1, 1, 1, 1, 1, 1, 1, 14, 1, 1, 1, 1, 1, 1, 15, 1, 1, 16, 1, 17, 1, 1, 1, 18, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 19, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 21, 1, 1, 1, 1, 1, 21, 1, 22, 21, 1, 1, 1, 23, 1, 1, 21, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 24, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 26, 1, 1, 1, 27, 1, 1, 1, 1, 28]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def U : Tab (State 343) := fun i => URows.getD (UIndex.getD i.val 0) []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def KRows : Array (List (Edge (State 343))) := #[
  [(48, 19), (70, 1), (101, 11), (113, 11), (150, 3), (159, 1), (201, 3), (213, 1), (233, 3), (242, 1), (274, 3), (284, 3), (291, 1)],
  [],
  [(29, 1)],
  [(24, 2), (31, 5), (37, 3), (44, 1), (45, 2), (65, 3), (90, 1), (91, 1), (97, 1), (107, 1), (109, 1), (110, 1), (175, 1), (181, 1), (183, 1), (184, 1), (190, 1), (191, 1), (227, 1), (254, 1), (308, 1)],
  [(43, 3), (145, 3), (196, 3), (228, 3), (269, 3), (297, 2)],
  [(333, 1)],
  [(11, 2), (25, 2), (116, 2), (285, 2), (339, 2), (341, 2)],
  [(8, 1), (33, 2), (167, 1), (173, 1), (179, 1), (225, 1), (252, 1), (306, 1)],
  [(11, 5), (25, 5), (116, 5), (268, 3), (285, 8), (315, 3), (329, 3)],
  [(256, 3), (260, 3), (262, 3), (263, 3), (290, 6), (310, 3), (311, 3), (317, 3), (321, 3), (323, 3), (324, 3)],
  [(29, 2)],
  [(11, 3), (25, 3), (116, 3), (268, 3), (285, 6), (315, 3), (329, 3)],
  [(163, 3), (173, 2), (217, 3), (225, 2), (246, 3), (252, 2), (295, 3), (306, 2), (342, 2)],
  [(12, 3), (13, 3), (26, 3), (27, 3), (49, 3), (103, 3), (115, 3), (117, 3), (118, 3), (286, 3), (287, 3)],
  [(11, 1), (25, 1), (116, 1), (285, 1), (339, 1), (341, 1)],
  [(11, 2), (25, 2), (116, 2), (268, 1), (285, 2), (329, 1), (339, 5), (341, 5)],
  [(0, 19), (56, 6), (64, 6), (128, 6), (138, 8), (300, 6)],
  [(333, 3)],
  [(48, 6), (70, 1), (101, 3), (113, 3), (150, 3), (156, 1), (159, 1), (170, 2), (201, 3), (207, 1), (213, 1), (222, 2), (233, 3), (239, 1), (242, 1), (249, 2), (274, 3), (280, 1), (284, 3), (291, 1), (303, 2), (330, 2)],
  [(11, 3), (25, 3), (116, 3), (268, 1), (285, 5), (315, 1), (329, 1), (339, 1), (341, 1)],
  [(154, 1), (205, 1), (237, 1), (278, 1)],
  [(0, 1), (56, 1), (64, 1), (128, 1), (300, 1)],
  [(0, 11), (56, 3), (64, 3), (128, 3), (138, 5), (300, 3)],
  [(333, 2)],
  [(135, 1)],
  [(48, 6), (70, 1), (101, 3), (113, 3), (150, 3), (156, 2), (159, 1), (170, 4), (201, 3), (207, 2), (213, 1), (222, 4), (233, 3), (239, 2), (242, 1), (249, 4), (274, 3), (280, 2), (284, 3), (291, 1), (303, 4), (330, 4)],
  [(124, 1)],
  [(48, 8), (101, 5), (113, 5)],
  [(0, 3), (56, 3), (64, 3), (128, 3), (300, 3)],
  [(69, 1)],
  [(56, 1), (64, 1), (128, 2), (300, 1)],
  [(41, 3)],
  [(56, 2), (64, 2), (128, 4), (300, 2)],
  [(29, 1), (41, 2)],
  [(32, 3)],
  [(31, 3), (37, 3), (45, 1), (65, 1)],
  [(24, 2), (31, 8), (37, 6), (44, 1), (45, 2), (65, 5), (90, 1), (91, 1), (97, 1), (107, 1), (109, 1), (110, 1), (175, 1), (181, 1), (183, 1), (184, 1), (190, 1), (191, 1), (227, 1), (254, 1), (308, 1)],
  [(32, 6)],
  [(12, 2), (13, 2), (26, 2), (27, 2), (49, 2), (103, 2), (115, 2), (117, 2), (118, 2), (286, 2), (287, 2)],
  [(31, 3), (37, 3), (65, 1)],
  [(14, 1), (28, 1), (51, 3), (105, 1), (119, 2), (288, 1)],
  [(24, 2), (44, 1), (45, 5), (65, 1), (90, 1), (91, 1), (97, 1), (107, 1), (109, 1), (110, 1), (175, 1), (181, 1), (183, 1), (184, 1), (190, 1), (191, 1), (227, 1), (254, 1), (308, 1)],
  [(41, 2)]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def KIndex : Array ℕ := #[0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 3, 4, 4, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6, 3, 4, 4, 5, 7, 1, 8, 9, 10, 1, 1, 1, 11, 1, 1, 1, 12, 1, 13, 14, 15, 1, 1, 16, 4, 1, 17, 1, 1, 1, 1, 18, 1, 1, 1, 1, 1, 1, 1, 18, 19, 1, 1, 1, 20, 21, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 14, 14, 1, 1, 1, 1, 1, 14, 1, 1, 1, 22, 1, 4, 1, 5, 1, 14, 1, 14, 14, 1, 1, 22, 1, 4, 3, 4, 4, 23, 1, 1, 1, 1, 24, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 26, 1, 1, 27, 1, 1, 1, 1, 1, 1, 13, 1, 1, 1, 1, 28, 1, 1, 1, 29, 1, 30, 1, 1, 21, 1, 1, 1, 31, 1, 1, 1, 2, 1, 1, 32, 1, 1, 33, 1, 14, 1, 1, 1, 2, 1, 14, 1, 14, 14, 1, 1, 1, 1, 1, 14, 14, 1, 1, 1, 1, 13, 1, 1, 1, 1, 28, 1, 1, 1, 29, 1, 30, 1, 1, 1, 1, 1, 21, 1, 1, 1, 31, 1, 1, 1, 1, 32, 1, 1, 33, 1, 14, 13, 1, 1, 1, 1, 28, 1, 1, 1, 29, 1, 30, 1, 1, 21, 1, 1, 1, 31, 1, 1, 32, 1, 1, 33, 1, 14, 1, 34, 1, 1, 1, 34, 1, 34, 34, 1, 1, 1, 1, 35, 13, 1, 1, 1, 1, 28, 1, 1, 1, 29, 1, 30, 1, 1, 1, 28, 36, 4, 4, 5, 1, 37, 21, 1, 1, 1, 31, 1, 38, 1, 1, 18, 1, 1, 32, 1, 1, 33, 1, 14, 1, 34, 34, 1, 1, 1, 39, 1, 34, 1, 1, 1, 34, 1, 34, 34, 1, 1, 1, 1, 35, 32, 1, 1, 40, 1, 1, 1, 1, 1, 41, 1, 41, 42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def K : Tab (State 343) := fun i => KRows.getD (KIndex.getD i.val 0) []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def D := product (product M M) M

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem D_eq : mat D=(mat M)^3 := by
  simp [D,mat_product,pow_succ]

end SphinxModel
end

section
namespace SphinxDirectedModel

open SphinxSparse SphinxModel



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def CRows : Array (List (Edge (State 343))) := #[
  [(29, 2)],
  [],
  [(48, 27), (70, 1), (101, 16), (113, 16), (150, 3), (159, 1), (201, 3), (213, 1), (233, 3), (242, 1), (274, 3), (284, 3), (291, 1)],
  [(24, 4), (31, 11), (37, 9), (44, 2), (45, 7), (65, 7), (90, 2), (91, 2), (97, 2), (107, 2), (109, 2), (110, 2), (175, 2), (181, 2), (183, 2), (184, 2), (190, 2), (191, 2), (227, 2), (254, 2), (308, 2)],
  [(14, 1), (28, 1), (51, 3), (105, 1), (119, 2), (288, 1)],
  [(12, 3), (13, 3), (26, 3), (27, 3), (49, 3), (103, 3), (115, 3), (117, 3), (118, 3), (286, 3), (287, 3)],
  [(0, 4), (56, 7), (64, 7), (128, 10), (300, 7)],
  [(11, 1), (25, 1), (116, 1), (285, 1), (339, 1), (341, 1)],
  [(32, 6)],
  [(41, 2)],
  [(31, 3), (37, 3), (45, 1), (65, 1)],
  [(124, 1)],
  [(56, 2), (64, 2), (128, 4), (300, 2)],
  [(69, 1)],
  [(41, 3)],
  [(29, 1)],
  [(0, 3), (56, 3), (64, 3), (128, 3), (300, 3)],
  [(48, 19), (70, 1), (101, 11), (113, 11), (150, 3), (159, 1), (201, 3), (213, 1), (233, 3), (242, 1), (274, 3), (284, 3), (291, 1)],
  [(333, 3)],
  [(0, 5), (138, 3)],
  [(333, 1)],
  [(11, 7), (25, 7), (116, 7), (268, 5), (285, 12), (315, 4), (329, 5), (339, 5), (341, 5)],
  [(48, 6), (70, 1), (101, 3), (113, 3), (150, 3), (156, 2), (159, 1), (170, 4), (201, 3), (207, 2), (213, 1), (222, 4), (233, 3), (239, 2), (242, 1), (249, 4), (274, 3), (280, 2), (284, 3), (291, 1), (303, 4), (330, 4)],
  [(163, 3), (173, 2), (217, 3), (225, 2), (246, 3), (252, 2), (295, 3), (306, 2), (342, 2)],
  [(154, 1), (205, 1), (237, 1), (278, 1)],
  [(0, 11), (56, 3), (64, 3), (128, 3), (138, 5), (300, 3)],
  [(24, 2), (31, 5), (37, 3), (44, 1), (45, 2), (65, 3), (90, 1), (91, 1), (97, 1), (107, 1), (109, 1), (110, 1), (175, 1), (181, 1), (183, 1), (184, 1), (190, 1), (191, 1), (227, 1), (254, 1), (308, 1)],
  [(11, 5), (25, 5), (116, 5), (268, 3), (285, 8), (315, 3), (329, 3)],
  [(8, 1), (33, 2), (167, 1), (173, 1), (179, 1), (225, 1), (252, 1), (306, 1)],
  [(135, 1)],
  [(48, 6), (70, 1), (101, 3), (113, 3), (150, 3), (156, 1), (159, 1), (170, 2), (201, 3), (207, 1), (213, 1), (222, 2), (233, 3), (239, 1), (242, 1), (249, 2), (274, 3), (280, 1), (284, 3), (291, 1), (303, 2), (330, 2)]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def CIndex : Array ℕ := #[0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 6, 1, 1, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 1, 9, 1, 1, 1, 1, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 1, 1, 1, 12, 1, 1, 1, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 14, 1, 1, 1, 1, 1, 1, 7, 1, 1, 15, 1, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 16, 1, 1, 1, 1, 1, 16, 1, 1, 16, 1, 1, 1, 1, 1, 1, 1, 17, 1, 1, 16, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 18, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 19, 1, 1, 1, 20, 1, 19, 1, 21, 19, 1, 1, 1, 22, 1, 1, 19, 1, 1, 1, 1, 1, 1, 1, 1, 23, 1, 1, 1, 1, 1, 1, 1, 1, 1, 24, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 26, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 26, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 27, 1, 28, 1, 29, 1, 26, 1, 1, 30]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def C : Tab (State 343) := fun i => CRows.getD (CIndex.getD i.val 0) []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem at_four : Matrix.trace ((mat C)^3)=396 := by
  rw [show (mat C)^3=mat C*mat C*mat C by simp [pow_succ],trace_triple]
  decide


end SphinxDirectedModel
end

section
namespace SphinxMasks

def indices (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

def pack (s : Finset ℕ) : ℕ := ((s.sort).map fun i => 2^i).sum

@[simp] theorem mem_indices (n i : ℕ) : i∈indices n ↔ n.testBit i := by
  simp [indices]

@[simp] theorem indices_pack (s : Finset ℕ) : indices (pack s)=s := by
  unfold indices pack
  rw [Nat.bitIndices_sum_map_two_pow s.sortedLT_sort]
  simp

@[simp] theorem pack_indices (n : ℕ) : pack (indices n)=n := by
  unfold pack
  have h : (indices n).sort=n.bitIndices := by
    apply (indices n).sortedLT_sort.eq_of_mem_iff Nat.bitIndices_sorted
    simp [indices]
  rw [h,Nat.sum_map_two_pow_bitIndices]

def equivalence : ℕ ≃ Finset ℕ := ⟨indices,pack,pack_indices,indices_pack⟩

@[simp] theorem indices_zero : indices 0=∅ := by simp [indices]

@[simp] theorem indices_or (a b : ℕ) : indices (a ||| b)=indices a ∪ indices b := by
  ext i
  simp

@[simp] theorem indices_and (a b : ℕ) : indices (a &&& b)=indices a ∩ indices b := by
  ext i
  simp

theorem disjoint_iff (a b : ℕ) : Disjoint (indices a) (indices b) ↔ (a &&& b)=0 := by
  rw [Finset.disjoint_iff_inter_eq_empty,←indices_and,← indices_zero]
  exact equivalence.injective.eq_iff

/- Removing the first eight bits reindexes every surviving cell by one column. -/
theorem mem_shift (a w i : ℕ) : i∈indices (a >>> w) ↔ w+i∈indices a := by
  simp [Nat.testBit_shiftRight,Nat.add_comm]

end SphinxMasks
end

section
namespace A366704Search
open Finset A366704Cut
variable {α : Type*} [DecidableEq α]

/- Tiles in a cover lie in its board. -/
theorem tile_subset {s T : Finset (Finset α)} {B t : Finset α} (hs : s∈solutions T B) (ht : t∈s) :
    t⊆B := by
  intro p hp
  rw [← (mem_solutions.mp hs).2.1]
  exact mem_occ.mpr ⟨t,ht,hp⟩

theorem far_irrelevant {T : Finset (Finset α)} {L B : Finset α} (d : Disjoint B L) :
    solutions (far T L) B=solutions T B := by
  ext s
  constructor
  · intro hs
    obtain ⟨hs,e,h⟩ := mem_solutions.mp hs
    exact mem_solutions.mpr ⟨hs.trans (filter_subset _ _),e,h⟩
  · intro hs
    obtain ⟨hT,e,h⟩ := mem_solutions.mp hs
    refine mem_solutions.mpr ⟨?_,e,h⟩
    intro t ht
    exact mem_filter.mpr ⟨hT ht,Finset.disjoint_left.mpr (fun _ hp hq =>
      Finset.disjoint_left.mp d (tile_subset hs ht hp) hq)⟩

/- Independent of the choice of the first cell, a full solution contains a unique
tile meeting it; the rest is an arbitrary solution on the smaller board. -/
def candidates (T : Finset (Finset α)) (B : Finset α) (p : α) :=
  T.filter (fun t => p∈t ∧ t⊆B)

theorem unique_tile {T : Finset (Finset α)} {B : Finset α} (p : α) (hp : p∈B)
    (s : Cover T B) : ∃! t, t∈s.val ∧ p∈t := by
  have h := mem_solutions.mp s.property
  obtain ⟨t,ht,hp'⟩ := mem_occ.mp (h.2.1 ▸ hp)
  refine ⟨t,⟨ht,hp'⟩,?_⟩
  rintro u ⟨hu,hpu⟩
  by_contra ne
  exact Finset.disjoint_left.mp (h.2.2 _ hu _ ht ne) hpu hp'

theorem erase_solution {T : Finset (Finset α)} {B t : Finset α} {s : Finset (Finset α)}
    (hs : s∈solutions T B) (ht : t∈s) : s.erase t∈solutions T (B\t) := by
  obtain ⟨hT,hocc,hsep⟩ := mem_solutions.mp hs
  refine mem_solutions.mpr ⟨(erase_subset _ _).trans hT,?_,sep_mono (erase_subset _ _) hsep⟩
  ext p
  constructor
  · intro h
    obtain ⟨u,hu,hp⟩ := mem_occ.mp h
    obtain ⟨ne,hu⟩ := mem_erase.mp hu
    exact mem_sdiff.mpr ⟨tile_subset hs hu hp,Finset.disjoint_left.mp (hsep _ hu _ ht ne) hp⟩
  · intro h
    obtain ⟨hp,hn⟩ := mem_sdiff.mp h
    rw [← hocc] at hp
    obtain ⟨u,hu,he⟩ := mem_occ.mp hp
    exact mem_occ.mpr ⟨u,mem_erase.mpr ⟨fun eqn => hn (eqn ▸ he),hu⟩,he⟩

theorem insert_solution {T : Finset (Finset α)} {B t : Finset α} {s : Finset (Finset α)}
    (hs : s∈solutions T (B\t)) (ht : t∈T) (hsub : t⊆B) : insert t s∈solutions T B := by
  obtain ⟨hT,e,sep⟩ := mem_solutions.mp hs
  have h1 : Separate {t} := by
    intro a ha b hb ne
    exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  have occ : occupied {t}=t := by simp [occupied]
  rw [← singleton_union]
  exact mem_solutions.mpr ⟨union_subset (singleton_subset_iff.mpr ht) hT,
    by rw [occ_union,occ,e,union_sdiff_of_subset hsub],
    sep_union h1 sep (by rw [occ,e]; exact Finset.disjoint_sdiff)⟩

abbrev SearchParts (T : Finset (Finset α)) (B : Finset α) (p : α) :=
  Σ t : ↥(candidates T B p), Cover T (B\t.val)

noncomputable def removeOne (T : Finset (Finset α)) (B : Finset α) (p : α) (hp : p∈B)
    (s : Cover T B) : SearchParts T B p := by
  let t := Classical.choose (unique_tile p hp s)
  have ht := (Classical.choose_spec (unique_tile p hp s)).1
  exact ⟨⟨t,mem_filter.mpr ⟨(mem_solutions.mp s.property).1 ht.1,ht.2,tile_subset s.property ht.1⟩⟩,
    ⟨s.val.erase t,erase_solution s.property ht.1⟩⟩

def putBack {T : Finset (Finset α)} {B : Finset α} {p : α} (x : SearchParts T B p) : Cover T B :=
  ⟨insert x.1.val x.2.val,insert_solution x.2.property (mem_filter.mp x.1.property).1
    (mem_filter.mp x.1.property).2.2⟩

noncomputable def searchEquiv (T : Finset (Finset α)) (B : Finset α) (p : α) (hp : p∈B) :
    Cover T B ≃ SearchParts T B p where
  toFun := removeOne T B p hp
  invFun := putBack
  left_inv s := Subtype.ext (insert_erase (Classical.choose_spec (unique_tile p hp s)).1.1)
  right_inv x := by
    rcases x with ⟨t,q⟩
    let s := putBack (T:=T) (B:=B) (p:=p) ⟨t,q⟩
    let u := Classical.choose (unique_tile p hp s)
    have ht := mem_filter.mp t.property
    have hchosen : t.val=u := (Classical.choose_spec (unique_tile p hp s)).2 t.val
      ⟨mem_insert_self _ _,ht.2.1⟩
    have ne : t.val∉q.val := by
      intro h
      exact (mem_sdiff.mp (tile_subset q.property h ht.2.1)).2 ht.2.1
    have same (y z : SearchParts T B p) (a : y.1.val=z.1.val) (b : y.2.val=z.2.val) : y=z := by
      rcases y with ⟨⟨v,hv⟩,⟨f,hf⟩⟩
      rcases z with ⟨⟨w,hw⟩,⟨g,hg⟩⟩
      change v=w at a; change f=g at b
      subst w; subst g; rfl
    apply same _ _ hchosen.symm
    change (insert t.val q.val).erase u=q.val
    rw [←hchosen,erase_insert ne]

/- Exact-cover branching with all board and tile tests taken from the input. -/
theorem search_count (T : Finset (Finset α)) (B : Finset α) (p : α) (hp : p∈B) :
    (solutions T B).card=∑ t : ↥(candidates T B p), (solutions T (B\t.val)).card := by
  classical
  simpa only [Fintype.card_sigma,Fintype.card_coe] using Fintype.card_congr (searchEquiv T B p hp)

theorem zero_board (T : Finset (Finset α)) (ht : ∅∉T) : (solutions T ∅).card=1 := by
  have e : solutions T ∅={∅} := by
    ext s
    constructor
    · intro h
      apply mem_singleton.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro t hmem
      have he : t=∅ := le_antisymm (tile_subset h hmem) (empty_subset _)
      exact ht (he ▸ (mem_solutions.mp h).1 hmem)
    · intro h
      rw [mem_singleton.mp h]
      exact mem_solutions.mpr ⟨empty_subset _,by simp [occupied],by simp [Separate]⟩
  simp [e]

/- Processing a whole column with preoccupied cells I only branches on the
new reservations U in the following columns. -/
theorem column_count (T : Finset (Finset α)) (L R I : Finset α) (h : Disjoint L R) :
    (solutions T ((L∪R)\I)).card =
      ∑ U : ↥(R\I).powerset, (solutions (near T (L\I)) ((L\I)∪U.val)).card *
        (solutions T (R\((I∩R)∪U.val))).card := by
  have hd : Disjoint (L\I) (R\I) := Finset.disjoint_left.mpr
    (fun _ h1 h2 => Finset.disjoint_left.mp h (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1)
  have b : (L∪R)\I=(L\I)∪(R\I) := by ext p; simp; tauto
  rw [b,cut_count T _ _ hd]
  apply sum_congr rfl
  intro U _
  have d : Disjoint ((R\I)\U.val) (L\I) := Finset.disjoint_left.mpr
    (fun _ h1 h2 => Finset.disjoint_left.mp hd h2 (mem_sdiff.mp h1).1)
  have e : (R\I)\U.val=R\((I∩R)∪U.val) := by ext p; simp; tauto
  rw [far_irrelevant d,e]

end A366704Search
end

section
namespace SphinxPartialCount
open A366704Cut A366704Search Finset
variable {α : Type*} [DecidableEq α]

/- Count completions of the preoccupied set I with final occupied set F.
The catalog T restricts each fresh tile to the patch being processed. -/
def count (T : Finset (Finset α)) (I F : Finset α) : ℕ :=
  if I⊆F then (solutions T (F\I)).card else 0

/- Choosing any uncovered core cell gives an exhaustive disjoint branch.
The admissible branch list depends only on I and the pivot, so a single traversal
can recover the counts for every possible final set F. -/
theorem branch (T : Finset (Finset α)) (I F : Finset α) (p : α)
    (inFinal : p∈F) (free : p∉I) :
    count T I F = ∑ t ∈ T.filter (fun t => p∈t ∧ Disjoint I t), count T (I∪t) F := by
  by_cases hi : I⊆F
  · rw [count,if_pos hi,search_count T (F\I) p (mem_sdiff.mpr ⟨inFinal,free⟩)]
    rw [(candidates T (F\I) p).sum_coe_sort (fun t : Finset α => (solutions T ((F\I)\t)).card)]
    simp only [candidates,sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases hp : p∈t
    · by_cases hd : Disjoint I t
      · by_cases sub : t⊆F
        · have within : t⊆F\I := fun a ha => mem_sdiff.mpr
              ⟨sub ha,fun h => disjoint_left.mp hd h ha⟩
          have together : I∪t⊆F := union_subset hi sub
          have diff : (F\I)\t=F\(I∪t) := by ext x; simp; tauto
          simp [hp,hd,within,count,together,diff]
        · have outside : ¬t⊆F\I := fun h => sub (h.trans sdiff_subset)
          have together : ¬I∪t⊆F := fun h => sub (subset_union_right.trans h)
          simp [hp,hd,outside,count,together]
      · have outside : ¬t⊆F\I := fun sub => hd (disjoint_left.mpr
            (fun _ hi' ht => (mem_sdiff.mp (sub ht)).2 hi'))
        simp [hp,hd,outside]
    · simp [hp]
  · rw [count,if_neg hi]
    symm
    apply sum_eq_zero
    intro t _
    have outside : ¬I∪t⊆F := fun sub => hi (subset_union_left.trans sub)
    simp [count,outside]

/- Once the core is covered, no tile in the local catalog can be selected. -/
theorem terminal (T : Finset (Finset α)) (core I F : Finset α)
    (covers : core⊆I) (meets : ∀ t∈T, ∃ p∈t, p∈core) :
    count T I F = if I=F then 1 else 0 := by
  by_cases same : I=F
  · subst F
    have nonempty : ∅∉T := fun h => by simpa using meets ∅ h
    simp [count,zero_board T nonempty]
  · rw [if_neg same]
    by_cases hi : I⊆F
    · rw [count,if_pos hi,card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      have h : s=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨p,htp,hin⟩ := meets t ((mem_solutions.mp hs).1 ht)
        exact (mem_sdiff.mp (tile_subset hs ht htp)).2 (covers hin)
      subst s
      have isempty : F\I=∅ := by simpa [occupied] using (mem_solutions.mp hs).2.1.symm
      exact same (le_antisymm hi (sdiff_eq_empty_iff_subset.mp isempty))
    · simp [count,hi]

end SphinxPartialCount
end

section
namespace SphinxMaskCount
open SphinxMasks SphinxPartialCount Finset

def ways (ts : Finset ℕ) (h f : ℕ) := count (ts.image indices) (indices h) (indices f)

@[simp] theorem indices_inj {a b : ℕ} : indices a=indices b ↔ a=b :=
  equivalence.injective.eq_iff

theorem branch (ts : Finset ℕ) {p h f : ℕ} (needed : f.testBit p=true)
    (missing : h.testBit p=false) :
    ways ts h f = ∑ t ∈ ts.filter (fun t => t.testBit p ∧ (h &&& t)=0), ways ts (h ||| t) f := by
  unfold ways
  rw [SphinxPartialCount.branch _ _ _ p ((mem_indices _ _).mpr needed)
    (by simpa using missing)]
  have same : ((ts.image indices).filter (fun t => p∈t ∧ Disjoint (indices h) t)) =
      (ts.filter (fun t => t.testBit p ∧ (h &&& t)=0)).image indices := by
    ext t
    obtain ⟨i,rfl⟩ := equivalence.surjective t
    change (indices i ∈ _) ↔ (indices i ∈ _)
    simp [disjoint_iff]
  rw [same,sum_image (fun _ _ _ _ eqn => indices_inj.mp eqn)]
  simp [indices_or]

theorem terminal (ts : Finset ℕ) {h f width : ℕ}
    (covers : range width ⊆ indices h)
    (meets : ∀ t∈ts, ∃ p<width, t.testBit p=true) :
    ways ts h f=if h=f then 1 else 0 := by
  unfold ways
  rw [SphinxPartialCount.terminal _ (range width) _ _ covers]
  · simp
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨p,lim,hp⟩ := meets v hv
    exact ⟨p,(mem_indices _ _).mpr hp,mem_range.mpr lim⟩

end SphinxMaskCount
end

section
namespace SphinxGuided
open Finset SphinxMasks SphinxMaskCount

def pick (width h word : ℕ) : Option ℕ :=
  if word%128<width ∧ h.testBit (word%128)=false then some (word%128)
  else (List.range width).find? fun i => !h.testBit i

theorem pick_some {w h word p : ℕ} (hf : pick w h word=some p) :
    p<w ∧ h.testBit p=false := by
  unfold pick at hf
  split at hf
  · rename_i hh
    cases hf
    exact hh
  · exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf),by simpa using List.find?_some hf⟩

theorem pick_none {w h word : ℕ} (hf : pick w h word=none) : range w ⊆ indices h := by
  unfold pick at hf
  split at hf
  · contradiction
  · intro p hp
    have hh := List.find?_eq_none.mp hf p (List.mem_range.mpr (mem_range.mp hp))
    simpa using hh

/- A base-128 digit suggests a free pivot; an invalid suggestion falls back
to the first free cell. Each compatible tile consumes the next subtree of digits. -/
def run (w : ℕ) (opt : ℕ → List ℕ) : ℕ → ℕ → ℕ → List ℕ × ℕ
  | 0,h,g => if (pick w h g).isNone then ([h],g) else ([],g)
  | n+1,h,g =>
    match pick w h g with
    | none => ([h],g)
    | some i => ((opt i).filter (fun t => h &&& t == 0)).foldl (fun out t =>
        let a := run w opt n (h ||| t) out.2
        (a.1++out.1,a.2)) ([],g/128)
termination_by structural n _ _ => n

private theorem fold_count (l : List ℕ) (f : ℕ) (fn : ℕ → ℕ → List ℕ×ℕ) (v : ℕ→ℕ)
    (good : ∀ t∈l, ∀ g, (fn t g).1.count f=v t) (base : List ℕ×ℕ) :
    (l.foldl (fun out t => let a := fn t out.2; (a.1++out.1,a.2)) base).1.count f =
      base.1.count f+(l.map v).sum := by
  induction l generalizing base with
  | nil => simp
  | cons t l ih =>
    rw [List.foldl_cons,ih (fun a ha => good a (List.mem_cons_of_mem _ ha))]
    simp [good t (by simp)]
    omega

private theorem singleton_count (h f : ℕ) : [h].count f=if h=f then 1 else 0 := by
  by_cases eq : h=f <;> simp [List.count_cons,eq]

theorem complete (ts : Finset ℕ) (w : ℕ) (opt : ℕ→List ℕ)
    (meets : ∀ t∈ts, ∃ p<w, t.testBit p=true)
    (without_repeats : ∀ i<w, (opt i).Nodup)
    (at_cell : ∀ i<w, (opt i).toFinset=ts.filter (fun t => t.testBit i))
    (f : ℕ) (contains_core : range w ⊆ indices f) (n : ℕ) :
    ∀ h g, (range w\indices h).card ≤ n →
      (run w opt n h g).1.count f = ways ts h f := by
  induction n with
  | zero =>
    intro h g hn
    have empty : range w\indices h=∅ := card_eq_zero.mp (by omega)
    have sub := sdiff_eq_empty_iff_subset.mp empty
    have none : pick w h g=none := by
      cases e : pick w h g with
      | none => rfl
      | some p =>
        obtain ⟨le,free⟩ := pick_some e
        have filled := (mem_indices _ _).mp (sub (mem_range.mpr le))
        simp [free] at filled
    simp [run,none,SphinxMaskCount.terminal ts sub meets,singleton_count]
  | succ n ih =>
    intro h g hn
    cases e : pick w h g with
    | none => simp [run,e,SphinxMaskCount.terminal ts (pick_none e) meets,singleton_count]
    | some p =>
      obtain ⟨hp,free⟩ := pick_some e
      have needed := (mem_indices _ _).mp (contains_core (mem_range.mpr hp))
      let choices := (opt p).filter fun t => h &&& t == 0
      have choicesEq : choices.toFinset=ts.filter (fun t => t.testBit p ∧ (h &&& t)=0) := by
        ext t
        have hopt := Finset.ext_iff.mp (at_cell p hp) t
        simp [choices] at hopt ⊢
        tauto
      have smaller (t : ℕ) (ht : t∈choices) : (range w\indices (h ||| t)).card ≤ n := by
        have legal := mem_filter.mp (choicesEq ▸ List.mem_toFinset.mpr ht)
        have sub : range w\indices (h ||| t) ⊂ range w\indices h := by
          apply Finset.ssubset_iff_subset_ne.mpr
          constructor
          · intro x hx
            obtain ⟨hw,hx⟩ := mem_sdiff.mp hx
            exact mem_sdiff.mpr ⟨hw,fun hh => hx (indices_or _ _ ▸ mem_union_left _ hh)⟩
          · intro eqn
            have was : p∈range w\indices h := mem_sdiff.mpr
              ⟨mem_range.mpr hp,by simpa using free⟩
            have now := mem_sdiff.mp (eqn ▸ was : p∈range w\indices (h ||| t))
            exact now.2 (indices_or _ _ ▸ mem_union_right _ ((mem_indices _ _).mpr legal.2.1))
        have strict := card_lt_card sub
        omega
      rw [run,e]
      change (choices.foldl _ ([],g/128)).1.count f=_
      rw [fold_count choices f (fun t word => run w opt n (h ||| t) word)
        (fun t => ways ts (h ||| t) f) (fun t ht word => ih _ _ (smaller t ht))]
      rw [SphinxMaskCount.branch ts needed free,←choicesEq,List.sum_toFinset _
        ((without_repeats p hp).filter _)]
      simp [choices]

end SphinxGuided
end

section
namespace SphinxCornerData

open SphinxSparse SphinxModel SphinxDirectedModel



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def catalog : List ℕ := [527367, 1051655, 1054734, 2103310, 2109468, 4206620, 4218936, 8413240, 8437872, 16826480, 16875744, 33652960, 33751488, 67305920, 67502976, 134611840, 1882195968, 1882198016, 3764391936, 3764396032, 7528783872, 7528792064, 15057567744, 15057584128, 30115135488, 30115168256, 60230270976, 60230336512, 68988437507, 68988962822, 68989486081, 68989487108, 69528453120, 137976875014, 137977925644, 137978972162, 137978974216, 138247929856, 139056906240, 275953750028, 275955851288, 275957944324, 275957948432, 276495859712, 278113812480, 551907500056, 551911702576, 551915888648, 551915896864, 552991719424, 556227624960, 1103815000112, 1103823405152, 1103831777296, 1103831793728, 1105983438848, 1112455249920, 2207630000224, 2207646810304, 2207663554592, 2207663587456, 2211966877696, 2224910499840, 4415260000448, 4415293620608, 4415327109184, 4415327174912, 4423933755392, 4449820999680, 8830520000896, 8830587241216, 8830654218368, 8830654349824, 8847867510784, 17731237711872, 35322617399296, 35462475423744, 52914535008256, 52914536058880, 70645234798592, 70924950847488, 105829070016512, 105829072117760, 123558156042240, 123558692913152, 141290469597184, 141849901694976, 211658140033024, 211658144235520, 247116312084480, 247117385826304, 282580939194368, 283699803389952, 423316280066048, 423316288471040, 494232624168960, 494234771652608, 565161878388736, 567399606779904, 846632560132096, 846632576942080, 988465248337920, 988469543305216, 1130323756777472, 1693265120264192, 1693265153884160, 1976930496675840, 1976939086610432, 2269460989214720, 2269529978699776, 2269598427119616, 2269598697127936, 2305057408155648, 4538921978429440, 4539059957399552, 4539196854239232, 4539197394255872, 4556857221840896, 4610114816311296, 9077843956858880, 9078119914799104, 9078393708478464, 9078394788511744, 9113714443681792, 9220229632622592, 18155687913717760, 18156239829598208, 18156787416956928, 18156789577023488, 18227428887363584, 18440459265245184, 36311375827435520, 36312479659196416, 36313574833913856, 36313579154046976, 36454857774727168, 36880918530490368, 72622751654871040, 72624959318392832, 72627149667827712, 72627158308093952, 72909715549454336, 73761837060980736, 145245503309742080, 145249918636785664, 145254299335655424, 145254316616187904, 145819431098908672, 292839804846997504, 581017266464751616, 585679609693995008, 869230050430418944, 869230188406243328, 1162034532929503232, 1171359219387990016, 1738460100860837888, 1738460376812486656, 2031158616316182528, 2031193800688271360, 2324069065859006464, 2342718438775980032, 3476920201721675776, 3476920753624973312, 4062317232632365056, 4062387601376542720, 4648138131718012928, 4685436877551960064, 6953840403443351552, 6953841507249946624, 8124634465264730112, 8124775202753085440, 9296276263436025856, 13907680806886703104, 13907683014499893248, 16249268930529460224, 16249550405506170880, 18737244048019423232, 18739513646177583104, 18741747510207840256, 18741765308552314880, 19327197800860483584, 37474488096038846464, 37479027292355166208, 37483495020415680512, 37483530617104629760, 37773941874570035200, 38654395601720967168, 74948976192077692928, 74958054584710332416, 74966990040831361024, 74967061234209259520, 75547883749140070400, 77308791203441934336, 149897952384155385856, 149916109169420664832, 149933980081662722048, 149934122468418519040, 151095767498280140800, 154617582406883868672, 333779853151681118208, 628058528418579349504, 667559706303362236416, 922918203221780463616, 922922742005779922944, 1256117056837158699008, 1335119412606724472832, 1845836406443560927232, 1845845484011559845888, 2177292261450030514176, 2177868722202333937664, 2512234113674317398016, 3691672812887121854464, 3691690968023119691776, 4354584522900061028352, 4355737444404667875328, 5036256117898300358656, 5054997847747602677760, 5073145102446092091392, 5073440088221684858880, 5736937406923670552576, 10072512235796600717312, 10109995695495205355520, 10146290204892184182784, 10146880176443369717760, 10459303889793315766272, 11473874813847341105152, 20145024471593201434624, 20219991390990410711040, 20292580409784368365568, 20293760352886739435520, 20918607779586631532544, 40290048943186402869248, 86848424020529175855104, 161483374082005718269952, 173696848041058351710208, 236746089902740688863232, 236783559851640411389952, 322966748164011436539904, 473492179805481377726464, 473567119703280822779904, 557829540788976840867840, 558419836599335546519552, 645933496328022873079808, 946984359610962755452928, 1115659081577953681735680, 1116839673198671093039104, 1289556537960813624819712, 1294629392581083751514112, 1298964377438405496143872, 1299314865575805977624576, 1468655976172459661459456, 4996964715150885599051776, 5007110424391425852440576, 5015780394106069341700096, 5016481370380870304661504, 5095433435016347185577984, 5355163591574177672331264, 7726972157595456980910080, 14743818455329391062810624, 17086112230832735088803840, 17096147259608833084882944, 19665335987218804595752960, 19702967345129172081049600, 19862273426949727768805376, 29961054150566464058294272, 58501856581409882318569472, 68022147410875087069380608, 68042217468427283061538816, 75104516543558837478621184, 75255632271010666125459456, 233060591845824165408931840, 271443986618588641705852928, 300115834719331692620808192, 300418066174235349914484736, 313201512243363479507959808, 316918014665381890291138560, 318027770788856256916357120, 318117495752030780175417344, 1252626599047104871513718784, 1267313158808829468128313344, 1271950522695007459728162816, 1272129972621356506246283264, 1924912136281393303425908736, 3730896195058197461790097408, 4347448363061658340890247168, 4362106588624485719633559552, 5010147496335721393018634240, 5087480969859194703038119936, 7699044082215765899116281856, 14923282548777886189866713088, 17389491220791729706267312128, 17447821891588135563946885120, 59692525732201737444879499264, 69557360420257111510481895424]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def incoming : List ℕ := [9, 18, 27, 35, 43, 50, 57, 63, 8, 17, 26, 34, 42, 49, 56, 62]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def options (i : ℕ) : List ℕ := (if i < 40 then (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then [527367, 1051655, 68988437507, 68989486081] else [527367, 1051655, 1054734, 2103310, 68988437507, 68988962822, 137976875014, 137978972162]) else (if i < 3 then [527367, 1051655, 1054734, 2103310, 2109468, 4206620, 68988962822, 68989487108, 137976875014, 137977925644, 275953750028, 275957944324] else (if i < 4 then [1054734, 2103310, 2109468, 4206620, 4218936, 8413240, 137977925644, 137978974216, 275953750028, 275955851288, 551907500056, 551915888648] else [2109468, 4206620, 4218936, 8413240, 8437872, 16826480, 275955851288, 275957948432, 551907500056, 551911702576, 1103815000112, 1103831777296]))) else (if i < 7 then (if i < 6 then [4218936, 8413240, 8437872, 16826480, 16875744, 33652960, 551911702576, 551915896864, 1103815000112, 1103823405152, 2207630000224, 2207663554592] else [8437872, 16826480, 16875744, 33652960, 33751488, 67305920, 1103823405152, 1103831793728, 2207630000224, 2207646810304, 4415260000448, 4415327109184]) else (if i < 8 then [16875744, 33652960, 33751488, 67305920, 67502976, 134611840, 2207646810304, 2207663587456, 4415260000448, 4415293620608, 8830520000896, 8830654218368] else (if i < 9 then [33751488, 67305920, 67502976, 134611840, 4415293620608, 4415327174912, 8830520000896, 8830587241216] else [67502976, 134611840, 8830587241216, 8830654349824])))) else (if i < 15 then (if i < 12 then (if i < 11 then [527367, 1051655, 68988437507, 68989486081] else [527367, 1051655, 1054734, 2103310, 1882195968, 68988962822, 68989487108, 137976875014, 137978972162, 35322617399296, 52914535008256]) else (if i < 13 then [1054734, 2103310, 2109468, 4206620, 1882198016, 3764391936, 137977925644, 137978974216, 275953750028, 275957944324, 17731237711872, 52914536058880, 70645234798592, 105829070016512] else (if i < 14 then [2109468, 4206620, 4218936, 8413240, 3764396032, 7528783872, 275955851288, 275957948432, 551907500056, 551915888648, 35462475423744, 105829072117760, 141290469597184, 211658140033024] else [4218936, 8413240, 8437872, 16826480, 7528792064, 15057567744, 551911702576, 551915896864, 1103815000112, 1103831777296, 70924950847488, 211658144235520, 282580939194368, 423316280066048]))) else (if i < 17 then (if i < 16 then [8437872, 16826480, 16875744, 33652960, 15057584128, 30115135488, 1103823405152, 1103831793728, 2207630000224, 2207663554592, 141849901694976, 423316288471040, 565161878388736, 846632560132096] else [16875744, 33652960, 33751488, 67305920, 30115168256, 60230270976, 2207646810304, 2207663587456, 4415260000448, 4415327109184, 283699803389952, 846632576942080, 1130323756777472, 1693265120264192]) else (if i < 18 then [33751488, 67305920, 67502976, 134611840, 60230336512, 4415293620608, 4415327174912, 8830520000896, 8830654218368, 567399606779904, 1693265153884160] else (if i < 19 then [67502976, 134611840, 8830587241216, 8830654349824] else [527367, 68988437507, 68989486081, 68989487108, 69528453120, 138247929856, 2269460989214720, 2269598427119616]))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then [1051655, 1054734, 1882195968, 1882198016, 68988962822, 68989486081, 68989487108, 69528453120, 137976875014, 137978972162, 137978974216, 138247929856, 139056906240, 276495859712, 35322617399296, 52914535008256, 2269460989214720, 2269529978699776, 4538921978429440, 4539196854239232] else [2103310, 2109468, 1882195968, 1882198016, 3764391936, 3764396032, 69528453120, 137977925644, 137978972162, 137978974216, 138247929856, 139056906240, 275953750028, 275957944324, 275957948432, 276495859712, 278113812480, 552991719424, 17731237711872, 52914536058880, 70645234798592, 105829070016512, 2269529978699776, 2269598697127936, 4538921978429440, 4539059957399552, 9077843956858880, 9078393708478464]) else (if i < 23 then [4206620, 4218936, 3764391936, 3764396032, 7528783872, 7528792064, 139056906240, 275955851288, 275957944324, 275957948432, 276495859712, 278113812480, 551907500056, 551915888648, 551915896864, 552991719424, 556227624960, 1105983438848, 35462475423744, 105829072117760, 141290469597184, 211658140033024, 4539059957399552, 4539197394255872, 9077843956858880, 9078119914799104, 18155687913717760, 18156787416956928] else (if i < 24 then [8413240, 8437872, 7528783872, 7528792064, 15057567744, 15057584128, 278113812480, 551911702576, 551915888648, 551915896864, 552991719424, 556227624960, 1103815000112, 1103831777296, 1103831793728, 1105983438848, 1112455249920, 2211966877696, 70924950847488, 211658144235520, 282580939194368, 423316280066048, 9078119914799104, 9078394788511744, 18155687913717760, 18156239829598208, 36311375827435520, 36313574833913856] else [16826480, 16875744, 15057567744, 15057584128, 30115135488, 30115168256, 556227624960, 1103823405152, 1103831777296, 1103831793728, 1105983438848, 1112455249920, 2207630000224, 2207663554592, 2207663587456, 2211966877696, 2224910499840, 4423933755392, 141849901694976, 423316288471040, 565161878388736, 846632560132096, 18156239829598208, 18156789577023488, 36311375827435520, 36312479659196416, 72622751654871040, 72627149667827712]))) else (if i < 27 then (if i < 26 then [33652960, 33751488, 30115135488, 30115168256, 60230270976, 60230336512, 1112455249920, 2207646810304, 2207663554592, 2207663587456, 2211966877696, 2224910499840, 4415260000448, 4415327109184, 4415327174912, 4423933755392, 4449820999680, 8847867510784, 283699803389952, 846632576942080, 1130323756777472, 1693265120264192, 36312479659196416, 36313579154046976, 72622751654871040, 72624959318392832, 145245503309742080, 145254299335655424] else [67305920, 67502976, 60230270976, 60230336512, 2224910499840, 4415293620608, 4415327109184, 4415327174912, 4423933755392, 4449820999680, 8830520000896, 8830654218368, 8830654349824, 8847867510784, 567399606779904, 1693265153884160, 72624959318392832, 72627158308093952, 145245503309742080, 145249918636785664]) else (if i < 28 then [134611840, 4449820999680, 8830587241216, 8830654218368, 8830654349824, 8847867510784, 145249918636785664, 145254316616187904] else (if i < 29 then [1882195968, 1882198016, 68988437507, 68988962822, 68989486081, 68989487108, 69528453120, 138247929856, 35322617399296, 2269460989214720, 2269598427119616] else [1882195968, 1882198016, 3764391936, 3764396032, 69528453120, 137976875014, 137977925644, 137978972162, 137978974216, 138247929856, 139056906240, 276495859712, 17731237711872, 35322617399296, 52914535008256, 52914536058880, 70645234798592, 123558156042240, 2269529978699776, 2269598697127936, 4538921978429440, 4539196854239232, 581017266464751616, 869230050430418944])))) else (if i < 35 then (if i < 32 then (if i < 31 then [1882195968, 1882198016, 3764391936, 3764396032, 7528783872, 7528792064, 139056906240, 275953750028, 275955851288, 275957944324, 275957948432, 276495859712, 278113812480, 552991719424, 17731237711872, 35462475423744, 70645234798592, 105829070016512, 105829072117760, 123558692913152, 141290469597184, 247116312084480, 4539059957399552, 4539197394255872, 9077843956858880, 9078393708478464, 292839804846997504, 869230188406243328, 1162034532929503232, 1738460100860837888] else [3764391936, 3764396032, 7528783872, 7528792064, 15057567744, 15057584128, 278113812480, 551907500056, 551911702576, 551915888648, 551915896864, 552991719424, 556227624960, 1105983438848, 35462475423744, 70924950847488, 141290469597184, 211658140033024, 211658144235520, 247117385826304, 282580939194368, 494232624168960, 9078119914799104, 9078394788511744, 18155687913717760, 18156787416956928, 585679609693995008, 1738460376812486656, 2324069065859006464, 3476920201721675776]) else (if i < 33 then [7528783872, 7528792064, 15057567744, 15057584128, 30115135488, 30115168256, 556227624960, 1103815000112, 1103823405152, 1103831777296, 1103831793728, 1105983438848, 1112455249920, 2211966877696, 70924950847488, 141849901694976, 282580939194368, 423316280066048, 423316288471040, 494234771652608, 565161878388736, 988465248337920, 18156239829598208, 18156789577023488, 36311375827435520, 36313574833913856, 1171359219387990016, 3476920753624973312, 4648138131718012928, 6953840403443351552] else (if i < 34 then [15057567744, 15057584128, 30115135488, 30115168256, 60230270976, 60230336512, 1112455249920, 2207630000224, 2207646810304, 2207663554592, 2207663587456, 2211966877696, 2224910499840, 4423933755392, 141849901694976, 283699803389952, 565161878388736, 846632560132096, 846632576942080, 988469543305216, 1130323756777472, 1976930496675840, 36312479659196416, 36313579154046976, 72622751654871040, 72627149667827712, 2342718438775980032, 6953841507249946624, 9296276263436025856, 13907680806886703104] else [30115135488, 30115168256, 60230270976, 60230336512, 2224910499840, 4415260000448, 4415293620608, 4415327109184, 4415327174912, 4423933755392, 4449820999680, 8847867510784, 283699803389952, 567399606779904, 1130323756777472, 1693265120264192, 1693265153884160, 1976939086610432, 72624959318392832, 72627158308093952, 145245503309742080, 145254299335655424, 4685436877551960064, 13907683014499893248]))) else (if i < 37 then (if i < 36 then [60230270976, 60230336512, 4449820999680, 8830520000896, 8830587241216, 8830654218368, 8830654349824, 8847867510784, 567399606779904, 145249918636785664, 145254316616187904] else [68988437507, 68988962822, 68989486081, 68989487108, 69528453120, 2269460989214720, 2269598427119616, 2269598697127936, 2305057408155648, 4556857221840896, 18737244048019423232, 18741747510207840256]) else (if i < 38 then [137976875014, 137977925644, 137978972162, 137978974216, 138247929856, 139056906240, 17731237711872, 35322617399296, 52914535008256, 52914536058880, 123558156042240, 123558692913152, 2269529978699776, 2269598427119616, 2269598697127936, 2305057408155648, 4538921978429440, 4539196854239232, 4539197394255872, 4556857221840896, 4610114816311296, 9113714443681792, 581017266464751616, 869230050430418944, 18737244048019423232, 18739513646177583104, 37474488096038846464, 37483495020415680512] else (if i < 39 then [275953750028, 275955851288, 275957944324, 275957948432, 276495859712, 278113812480, 35462475423744, 70645234798592, 105829070016512, 105829072117760, 123558156042240, 123558692913152, 247116312084480, 247117385826304, 2305057408155648, 4539059957399552, 4539196854239232, 4539197394255872, 4556857221840896, 4610114816311296, 9077843956858880, 9078393708478464, 9078394788511744, 9113714443681792, 9220229632622592, 18227428887363584, 292839804846997504, 869230188406243328, 1162034532929503232, 1738460100860837888, 18739513646177583104, 18741765308552314880, 37474488096038846464, 37479027292355166208, 74948976192077692928, 74966990040831361024] else [551907500056, 551911702576, 551915888648, 551915896864, 552991719424, 556227624960, 70924950847488, 141290469597184, 211658140033024, 211658144235520, 247116312084480, 247117385826304, 494232624168960, 494234771652608, 4610114816311296, 9078119914799104, 9078393708478464, 9078394788511744, 9113714443681792, 9220229632622592, 18155687913717760, 18156787416956928, 18156789577023488, 18227428887363584, 18440459265245184, 36454857774727168, 585679609693995008, 1738460376812486656, 2324069065859006464, 3476920201721675776, 37479027292355166208, 37483530617104629760, 74948976192077692928, 74958054584710332416, 149897952384155385856, 149933980081662722048])))))) else (if i < 60 then (if i < 50 then (if i < 45 then (if i < 42 then (if i < 41 then [1103815000112, 1103823405152, 1103831777296, 1103831793728, 1105983438848, 1112455249920, 141849901694976, 282580939194368, 423316280066048, 423316288471040, 494232624168960, 494234771652608, 988465248337920, 988469543305216, 9220229632622592, 18156239829598208, 18156787416956928, 18156789577023488, 18227428887363584, 18440459265245184, 36311375827435520, 36313574833913856, 36313579154046976, 36454857774727168, 36880918530490368, 72909715549454336, 1171359219387990016, 3476920753624973312, 4648138131718012928, 6953840403443351552, 74958054584710332416, 74967061234209259520, 149897952384155385856, 149916109169420664832] else [2207630000224, 2207646810304, 2207663554592, 2207663587456, 2211966877696, 2224910499840, 283699803389952, 565161878388736, 846632560132096, 846632576942080, 988465248337920, 988469543305216, 1976930496675840, 1976939086610432, 18440459265245184, 36312479659196416, 36313574833913856, 36313579154046976, 36454857774727168, 36880918530490368, 72622751654871040, 72627149667827712, 72627158308093952, 72909715549454336, 73761837060980736, 145819431098908672, 2342718438775980032, 6953841507249946624, 9296276263436025856, 13907680806886703104, 149916109169420664832, 149934122468418519040]) else (if i < 43 then [4415260000448, 4415293620608, 4415327109184, 4415327174912, 4423933755392, 4449820999680, 567399606779904, 1130323756777472, 1693265120264192, 1693265153884160, 1976930496675840, 1976939086610432, 36880918530490368, 72624959318392832, 72627149667827712, 72627158308093952, 72909715549454336, 73761837060980736, 145245503309742080, 145254299335655424, 145254316616187904, 145819431098908672, 4685436877551960064, 13907683014499893248] else (if i < 44 then [8830520000896, 8830587241216, 8830654218368, 8830654349824, 8847867510784, 73761837060980736, 145249918636785664, 145254299335655424, 145254316616187904, 145819431098908672] else [17731237711872, 52914535008256, 52914536058880, 123558156042240, 123558692913152, 2269460989214720, 2269529978699776, 2269598427119616, 2269598697127936, 2305057408155648, 4556857221840896, 581017266464751616, 18737244048019423232, 18741747510207840256]))) else (if i < 47 then (if i < 46 then [35322617399296, 35462475423744, 52914535008256, 52914536058880, 105829070016512, 105829072117760, 123558156042240, 123558692913152, 247116312084480, 247117385826304, 2305057408155648, 4538921978429440, 4539059957399552, 4539196854239232, 4539197394255872, 4556857221840896, 4610114816311296, 9113714443681792, 292839804846997504, 581017266464751616, 869230050430418944, 869230188406243328, 1162034532929503232, 2031158616316182528, 18739513646177583104, 18741765308552314880, 37474488096038846464, 37483495020415680512, 628058528418579349504, 922918203221780463616] else [70645234798592, 70924950847488, 105829070016512, 105829072117760, 123558156042240, 123558692913152, 211658140033024, 211658144235520, 247116312084480, 247117385826304, 494232624168960, 494234771652608, 4610114816311296, 9077843956858880, 9078119914799104, 9078393708478464, 9078394788511744, 9113714443681792, 9220229632622592, 18227428887363584, 292839804846997504, 585679609693995008, 1162034532929503232, 1738460100860837888, 1738460376812486656, 2031193800688271360, 2324069065859006464, 4062317232632365056, 37479027292355166208, 37483530617104629760, 74948976192077692928, 74966990040831361024, 333779853151681118208, 922922742005779922944, 1256117056837158699008, 1845836406443560927232]) else (if i < 48 then [141290469597184, 141849901694976, 211658140033024, 211658144235520, 247116312084480, 247117385826304, 423316280066048, 423316288471040, 494232624168960, 494234771652608, 988465248337920, 988469543305216, 9220229632622592, 18155687913717760, 18156239829598208, 18156787416956928, 18156789577023488, 18227428887363584, 18440459265245184, 36454857774727168, 585679609693995008, 1171359219387990016, 2324069065859006464, 3476920201721675776, 3476920753624973312, 4062387601376542720, 4648138131718012928, 8124634465264730112, 74958054584710332416, 74967061234209259520, 149897952384155385856, 149933980081662722048, 667559706303362236416, 1845845484011559845888, 2512234113674317398016, 3691672812887121854464] else (if i < 49 then [282580939194368, 283699803389952, 423316280066048, 423316288471040, 494232624168960, 494234771652608, 846632560132096, 846632576942080, 988465248337920, 988469543305216, 1976930496675840, 1976939086610432, 18440459265245184, 36311375827435520, 36312479659196416, 36313574833913856, 36313579154046976, 36454857774727168, 36880918530490368, 72909715549454336, 1171359219387990016, 2342718438775980032, 4648138131718012928, 6953840403443351552, 6953841507249946624, 8124775202753085440, 9296276263436025856, 16249268930529460224, 149916109169420664832, 149934122468418519040, 1335119412606724472832, 3691690968023119691776] else [565161878388736, 567399606779904, 846632560132096, 846632576942080, 988465248337920, 988469543305216, 1693265120264192, 1693265153884160, 1976930496675840, 1976939086610432, 36880918530490368, 72622751654871040, 72624959318392832, 72627149667827712, 72627158308093952, 72909715549454336, 73761837060980736, 145819431098908672, 2342718438775980032, 4685436877551960064, 9296276263436025856, 13907680806886703104, 13907683014499893248, 16249550405506170880])))) else (if i < 55 then (if i < 52 then (if i < 51 then [1130323756777472, 1693265120264192, 1693265153884160, 1976930496675840, 1976939086610432, 73761837060980736, 145245503309742080, 145249918636785664, 145254299335655424, 145254316616187904, 145819431098908672, 4685436877551960064] else [2269460989214720, 2269529978699776, 2269598427119616, 2269598697127936, 2305057408155648, 18737244048019423232, 18741747510207840256, 18741765308552314880, 19327197800860483584, 37773941874570035200, 5036256117898300358656, 5073145102446092091392]) else (if i < 53 then [4538921978429440, 4539059957399552, 4539196854239232, 4539197394255872, 4556857221840896, 4610114816311296, 292839804846997504, 581017266464751616, 869230050430418944, 869230188406243328, 2031158616316182528, 2031193800688271360, 18739513646177583104, 18741747510207840256, 18741765308552314880, 19327197800860483584, 37474488096038846464, 37483495020415680512, 37483530617104629760, 37773941874570035200, 38654395601720967168, 75547883749140070400, 628058528418579349504, 922918203221780463616, 5036256117898300358656, 5054997847747602677760, 10072512235796600717312, 10146290204892184182784] else (if i < 54 then [9077843956858880, 9078119914799104, 9078393708478464, 9078394788511744, 9113714443681792, 9220229632622592, 585679609693995008, 1162034532929503232, 1738460100860837888, 1738460376812486656, 2031158616316182528, 2031193800688271360, 4062317232632365056, 4062387601376542720, 19327197800860483584, 37479027292355166208, 37483495020415680512, 37483530617104629760, 37773941874570035200, 38654395601720967168, 74948976192077692928, 74966990040831361024, 74967061234209259520, 75547883749140070400, 77308791203441934336, 151095767498280140800, 333779853151681118208, 922922742005779922944, 1256117056837158699008, 1845836406443560927232, 5054997847747602677760, 5073440088221684858880, 10072512235796600717312, 10109995695495205355520, 20145024471593201434624, 20292580409784368365568] else [18155687913717760, 18156239829598208, 18156787416956928, 18156789577023488, 18227428887363584, 18440459265245184, 1171359219387990016, 2324069065859006464, 3476920201721675776, 3476920753624973312, 4062317232632365056, 4062387601376542720, 8124634465264730112, 8124775202753085440, 38654395601720967168, 74958054584710332416, 74966990040831361024, 74967061234209259520, 75547883749140070400, 77308791203441934336, 149897952384155385856, 149933980081662722048, 149934122468418519040, 151095767498280140800, 154617582406883868672, 667559706303362236416, 1845845484011559845888, 2512234113674317398016, 3691672812887121854464, 10109995695495205355520, 10146880176443369717760, 20145024471593201434624, 20219991390990410711040, 40290048943186402869248]))) else (if i < 57 then (if i < 56 then [36311375827435520, 36312479659196416, 36313574833913856, 36313579154046976, 36454857774727168, 36880918530490368, 2342718438775980032, 4648138131718012928, 6953840403443351552, 6953841507249946624, 8124634465264730112, 8124775202753085440, 16249268930529460224, 16249550405506170880, 77308791203441934336, 149916109169420664832, 149933980081662722048, 149934122468418519040, 151095767498280140800, 154617582406883868672, 1335119412606724472832, 3691690968023119691776, 20219991390990410711040, 20293760352886739435520, 40290048943186402869248] else [72622751654871040, 72624959318392832, 72627149667827712, 72627158308093952, 72909715549454336, 73761837060980736, 4685436877551960064, 9296276263436025856, 13907680806886703104, 13907683014499893248, 16249268930529460224, 16249550405506170880, 154617582406883868672]) else (if i < 58 then [145245503309742080, 145249918636785664, 145254299335655424, 145254316616187904, 145819431098908672] else (if i < 59 then [292839804846997504, 869230050430418944, 869230188406243328, 2031158616316182528, 2031193800688271360, 18737244048019423232, 18739513646177583104, 18741747510207840256, 18741765308552314880, 19327197800860483584, 37773941874570035200, 628058528418579349504, 5036256117898300358656, 5073145102446092091392] else [581017266464751616, 585679609693995008, 869230050430418944, 869230188406243328, 1738460100860837888, 1738460376812486656, 2031158616316182528, 2031193800688271360, 4062317232632365056, 4062387601376542720, 19327197800860483584, 37474488096038846464, 37479027292355166208, 37483495020415680512, 37483530617104629760, 37773941874570035200, 38654395601720967168, 75547883749140070400, 333779853151681118208, 628058528418579349504, 922918203221780463616, 922922742005779922944, 1256117056837158699008, 2177292261450030514176, 5054997847747602677760, 5073440088221684858880, 10072512235796600717312, 10146290204892184182784, 161483374082005718269952, 236746089902740688863232]))))) else (if i < 70 then (if i < 65 then (if i < 62 then (if i < 61 then [1162034532929503232, 1171359219387990016, 1738460100860837888, 1738460376812486656, 2031158616316182528, 2031193800688271360, 3476920201721675776, 3476920753624973312, 4062317232632365056, 4062387601376542720, 8124634465264730112, 8124775202753085440, 38654395601720967168, 74948976192077692928, 74958054584710332416, 74966990040831361024, 74967061234209259520, 75547883749140070400, 77308791203441934336, 151095767498280140800, 333779853151681118208, 667559706303362236416, 1256117056837158699008, 1845836406443560927232, 1845845484011559845888, 2177868722202333937664, 2512234113674317398016, 4354584522900061028352, 10109995695495205355520, 10146880176443369717760, 20145024471593201434624, 20292580409784368365568, 86848424020529175855104, 236783559851640411389952, 322966748164011436539904, 473492179805481377726464] else [2324069065859006464, 2342718438775980032, 3476920201721675776, 3476920753624973312, 4062317232632365056, 4062387601376542720, 6953840403443351552, 6953841507249946624, 8124634465264730112, 8124775202753085440, 16249268930529460224, 16249550405506170880, 77308791203441934336, 149897952384155385856, 149916109169420664832, 149933980081662722048, 149934122468418519040, 151095767498280140800, 154617582406883868672, 667559706303362236416, 1335119412606724472832, 2512234113674317398016, 3691672812887121854464, 3691690968023119691776, 4355737444404667875328, 20219991390990410711040, 20293760352886739435520, 40290048943186402869248, 173696848041058351710208, 473567119703280822779904, 645933496328022873079808, 946984359610962755452928]) else (if i < 63 then [4648138131718012928, 4685436877551960064, 6953840403443351552, 6953841507249946624, 8124634465264730112, 8124775202753085440, 13907680806886703104, 13907683014499893248, 16249268930529460224, 16249550405506170880, 154617582406883868672, 1335119412606724472832] else (if i < 64 then [9296276263436025856, 13907680806886703104, 13907683014499893248, 16249268930529460224, 16249550405506170880] else [18737244048019423232, 18739513646177583104, 18741747510207840256, 18741765308552314880, 19327197800860483584, 5036256117898300358656, 5073145102446092091392, 5073440088221684858880, 5736937406923670552576, 10459303889793315766272, 1289556537960813624819712, 1298964377438405496143872]))) else (if i < 67 then (if i < 66 then [37474488096038846464, 37479027292355166208, 37483495020415680512, 37483530617104629760, 37773941874570035200, 38654395601720967168, 333779853151681118208, 628058528418579349504, 922918203221780463616, 922922742005779922944, 2177292261450030514176, 2177868722202333937664, 5054997847747602677760, 5073145102446092091392, 5073440088221684858880, 5736937406923670552576, 10072512235796600717312, 10146290204892184182784, 10146880176443369717760, 10459303889793315766272, 11473874813847341105152, 20918607779586631532544, 161483374082005718269952, 236746089902740688863232, 1289556537960813624819712, 1294629392581083751514112, 4996964715150885599051776, 5015780394106069341700096] else [74948976192077692928, 74958054584710332416, 74966990040831361024, 74967061234209259520, 75547883749140070400, 77308791203441934336, 667559706303362236416, 1256117056837158699008, 1845836406443560927232, 1845845484011559845888, 2177292261450030514176, 2177868722202333937664, 4354584522900061028352, 4355737444404667875328, 5736937406923670552576, 10109995695495205355520, 10146290204892184182784, 10146880176443369717760, 10459303889793315766272, 11473874813847341105152, 20145024471593201434624, 20292580409784368365568, 20293760352886739435520, 20918607779586631532544, 86848424020529175855104, 236783559851640411389952, 322966748164011436539904, 473492179805481377726464, 1294629392581083751514112, 1299314865575805977624576, 4996964715150885599051776, 5007110424391425852440576, 19665335987218804595752960, 19702967345129172081049600]) else (if i < 68 then [149897952384155385856, 149916109169420664832, 149933980081662722048, 149934122468418519040, 151095767498280140800, 154617582406883868672, 1335119412606724472832, 2512234113674317398016, 3691672812887121854464, 3691690968023119691776, 4354584522900061028352, 4355737444404667875328, 11473874813847341105152, 20219991390990410711040, 20292580409784368365568, 20293760352886739435520, 20918607779586631532544, 40290048943186402869248, 173696848041058351710208, 473567119703280822779904, 645933496328022873079808, 946984359610962755452928, 5007110424391425852440576, 5016481370380870304661504, 19665335987218804595752960] else (if i < 69 then [333779853151681118208, 922918203221780463616, 922922742005779922944, 2177292261450030514176, 2177868722202333937664, 5036256117898300358656, 5054997847747602677760, 5073145102446092091392, 5073440088221684858880, 5736937406923670552576, 10459303889793315766272, 161483374082005718269952, 1289556537960813624819712, 1298964377438405496143872] else [628058528418579349504, 667559706303362236416, 922918203221780463616, 922922742005779922944, 1845836406443560927232, 1845845484011559845888, 2177292261450030514176, 2177868722202333937664, 4354584522900061028352, 4355737444404667875328, 5736937406923670552576, 10072512235796600717312, 10109995695495205355520, 10146290204892184182784, 10146880176443369717760, 10459303889793315766272, 11473874813847341105152, 20918607779586631532544, 86848424020529175855104, 161483374082005718269952, 236746089902740688863232, 236783559851640411389952, 322966748164011436539904, 557829540788976840867840, 1294629392581083751514112, 1299314865575805977624576, 4996964715150885599051776, 5015780394106069341700096, 14743818455329391062810624, 17086112230832735088803840])))) else (if i < 75 then (if i < 72 then (if i < 71 then [1256117056837158699008, 1335119412606724472832, 1845836406443560927232, 1845845484011559845888, 2177292261450030514176, 2177868722202333937664, 3691672812887121854464, 3691690968023119691776, 4354584522900061028352, 4355737444404667875328, 11473874813847341105152, 20145024471593201434624, 20219991390990410711040, 20292580409784368365568, 20293760352886739435520, 20918607779586631532544, 86848424020529175855104, 173696848041058351710208, 322966748164011436539904, 473492179805481377726464, 473567119703280822779904, 558419836599335546519552, 645933496328022873079808, 1115659081577953681735680, 5007110424391425852440576, 5016481370380870304661504, 7726972157595456980910080, 17096147259608833084882944, 19665335987218804595752960, 19702967345129172081049600, 58501856581409882318569472, 68022147410875087069380608] else [2512234113674317398016, 3691672812887121854464, 3691690968023119691776, 4354584522900061028352, 4355737444404667875328, 40290048943186402869248, 173696848041058351710208, 645933496328022873079808, 946984359610962755452928, 1116839673198671093039104, 29961054150566464058294272, 68042217468427283061538816, 233060591845824165408931840, 271443986618588641705852928]) else (if i < 73 then [5036256117898300358656, 5054997847747602677760, 5073145102446092091392, 5073440088221684858880, 5736937406923670552576, 1289556537960813624819712, 1298964377438405496143872, 1299314865575805977624576, 1468655976172459661459456, 5095433435016347185577984, 313201512243363479507959808, 318027770788856256916357120] else (if i < 74 then [10072512235796600717312, 10109995695495205355520, 10146290204892184182784, 10146880176443369717760, 10459303889793315766272, 11473874813847341105152, 86848424020529175855104, 161483374082005718269952, 236746089902740688863232, 236783559851640411389952, 557829540788976840867840, 558419836599335546519552, 1294629392581083751514112, 1298964377438405496143872, 1299314865575805977624576, 1468655976172459661459456, 4996964715150885599051776, 5015780394106069341700096, 5016481370380870304661504, 5095433435016347185577984, 5355163591574177672331264, 14743818455329391062810624, 17086112230832735088803840, 19862273426949727768805376, 313201512243363479507959808, 316918014665381890291138560, 1252626599047104871513718784, 1271950522695007459728162816] else [20145024471593201434624, 20219991390990410711040, 20292580409784368365568, 20293760352886739435520, 20918607779586631532544, 173696848041058351710208, 322966748164011436539904, 473492179805481377726464, 473567119703280822779904, 557829540788976840867840, 558419836599335546519552, 1115659081577953681735680, 1116839673198671093039104, 1468655976172459661459456, 5007110424391425852440576, 5015780394106069341700096, 5016481370380870304661504, 5095433435016347185577984, 5355163591574177672331264, 7726972157595456980910080, 17096147259608833084882944, 19665335987218804595752960, 19702967345129172081049600, 19862273426949727768805376, 58501856581409882318569472, 68022147410875087069380608, 316918014665381890291138560, 318117495752030780175417344, 1252626599047104871513718784, 1267313158808829468128313344, 5010147496335721393018634240, 5087480969859194703038119936]))) else (if i < 77 then (if i < 76 then [40290048943186402869248, 645933496328022873079808, 946984359610962755452928, 1115659081577953681735680, 1116839673198671093039104, 5355163591574177672331264, 19702967345129172081049600, 19862273426949727768805376, 29961054150566464058294272, 68042217468427283061538816, 233060591845824165408931840, 271443986618588641705852928, 1267313158808829468128313344, 1272129972621356506246283264, 5010147496335721393018634240] else [86848424020529175855104, 236746089902740688863232, 236783559851640411389952, 557829540788976840867840, 558419836599335546519552, 1289556537960813624819712, 1294629392581083751514112, 1298964377438405496143872, 1299314865575805977624576, 1468655976172459661459456, 5095433435016347185577984, 14743818455329391062810624, 313201512243363479507959808, 318027770788856256916357120]) else (if i < 78 then [161483374082005718269952, 173696848041058351710208, 236746089902740688863232, 236783559851640411389952, 473492179805481377726464, 473567119703280822779904, 557829540788976840867840, 558419836599335546519552, 1115659081577953681735680, 1116839673198671093039104, 1468655976172459661459456, 4996964715150885599051776, 5007110424391425852440576, 5015780394106069341700096, 5016481370380870304661504, 5095433435016347185577984, 5355163591574177672331264, 7726972157595456980910080, 14743818455329391062810624, 17086112230832735088803840, 17096147259608833084882944, 19862273426949727768805376, 58501856581409882318569472, 75104516543558837478621184, 316918014665381890291138560, 318117495752030780175417344, 1252626599047104871513718784, 1271950522695007459728162816, 3730896195058197461790097408, 4347448363061658340890247168] else (if i < 79 then [322966748164011436539904, 473492179805481377726464, 473567119703280822779904, 557829540788976840867840, 558419836599335546519552, 946984359610962755452928, 1115659081577953681735680, 1116839673198671093039104, 5355163591574177672331264, 7726972157595456980910080, 19665335987218804595752960, 19702967345129172081049600, 19862273426949727768805376, 29961054150566464058294272, 58501856581409882318569472, 68022147410875087069380608, 68042217468427283061538816, 75255632271010666125459456, 233060591845824165408931840, 300115834719331692620808192, 1267313158808829468128313344, 1272129972621356506246283264, 1924912136281393303425908736, 4362106588624485719633559552, 5010147496335721393018634240, 5087480969859194703038119936, 14923282548777886189866713088, 17389491220791729706267312128] else [645933496328022873079808, 946984359610962755452928, 1115659081577953681735680, 1116839673198671093039104, 29961054150566464058294272, 233060591845824165408931840, 271443986618588641705852928, 300418066174235349914484736, 7699044082215765899116281856, 17447821891588135563946885120, 59692525732201737444879499264, 69557360420257111510481895424])))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def guide (i : ℕ) : ℕ := (if i < 171 then (if i < 85 then (if i < 42 then (if i < 21 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then 0x587a6090a2190460e5f4b1214432222028f204023f9f1e53f8c2428864118397d2e2a60e1d3a89d1e6356c99fb9469d44e8f31ab64cc511b12106b370848880afdc0f20fcbbf50a1fa0081c3c5869dfb947161a76288d890834e817221cb8687c786228c306120dc2122202bf703c83f2efd4287e8020d687dbbf78bd411101473b6655c8510e48861cfdca320147063625a090ce48182221c1922244053c0859d0e1d03f728d8a0446c48486d828864248987e390230e44409442434e461c88812884869c8c39110251090d1e6b012187b52cd518722204a2121a7230e44409442434e461c88812884868f35aa912654a76424cbf3e0e02f6cfdc2008144321244c3f0a219092261fbf6c390230e4440944243381218796461c88812884864e9d90932fcf8374e9c8872e138f0c451860c26020461c8881288486702430f4cb418c261c3a07ee51b15c8111b12104862044408421428864248987e390230e44409442433812187967221c915f0db346cd1a444a7dfb90c8d7c36cd1b34691129f6288d86120ce00 else 0x12) else (if i < 3 then 0x1189 else (if i < 4 then 0x12 else 0x9))) else (if i < 7 then (if i < 6 then 0x11a23421fa310203b9 else 0x5098f284c7940d3a0540d062c19c0601f862041c89) else (if i < 8 then 0x9 else (if i < 9 then 0xe8d08054283e0c6840aa0f05042cec32e5a74e8f35a83510274e8f360c787161cc87001a874e9b356cd674e8f35343813a7479b063c38b0e6438099683184c2054a9a1bb673a7479b063c38b0e64380e92165094b833801fa23415fb81e74684027d028507dfcc8d367cf9d3e342993a7479b05b34427d8a93e3c1bf703c28d0a8144c8d367cf9d3e342993a7479b05b2162a47b43c1410b3a102ce9d1e6b06a80b359d3a3cd6aa589f07002059d3a3cd831e1c587321c07080b4e9d1e6c18f0e2c3990e027627c1ba74990366ad9ace9d1e6a686fe6cf9f3a7c69d3a3cd6c9d0b1529c7c09d3a3cd831e1c587321c0708132d06309840a9534376ce74e8f360c787161cc8701d247080b315ea0fa54c3d4a82ea67c96cf0b8f1efcb971eb478f1f0dda9625d9ce9d1e6c18f0e2c3990e027627dd2406700087288d2b else 0x40439)))) else (if i < 15 then (if i < 12 then (if i < 11 then 0x12 else 0x41c9b) else (if i < 13 then 0x12 else (if i < 14 then 0x1c89 else 0x12))) else (if i < 18 then (if i < 16 then 0x9 else (if i < 17 then 0x203b9 else 0x39)) else (if i < 19 then 0x12 else (if i < 20 then 0x1c9b else 0x12))))) else (if i < 31 then (if i < 26 then (if i < 23 then (if i < 22 then 0x1c89 else 0x12) else (if i < 24 then 0x9 else (if i < 25 then 0x39 else 0x2c3d308880a3c811104023e96444051e4088820127be8f2909110147975080246222028f204441008fa5c54c1c3be952a3a750d5b268ed9acc87323c5849982b466c4841acdc2122202b21e41f17101dc110e6119b126cd32401038750c1a358b0224166f93ab466c4841a740c28f1a3c79d1e3c78d05a293e861478d1e3ce8f1e3c682e1a1f1e884428f1a3c79d1e3c78d05c343e3c311461830906e1091101590f20f8b880ee0887308cd8936699200835a1f6e24338206088810842c786f17a8222028e76ccac28f1a3c79d1e3c78d054a1851e3478f3a3c78f1a0b81e882881c161478d1e3ce8f1e3c6823c32770447060aad19b12d048660a1c10304443832444880a7810b3a1c3af9af5b306a815a33624235121881110444057c3878f7ad4b35461c888129d3cd7ad9bb5529dc221218f8380bdb081268d8770c90040c1cc190a20409346c38510c44862044411101448620444111015b3e1c819090c3cb274ea14b69d1e2c16e9c4997c7c1ba751e3ce8f1e3c6529d0c78f3a3c78f19c271e884478f3a3c78f19c271e188a30c184c040c84861e99683184c3875cbd2c88d266ca9d3a4498f3e5c97ab533687323c584ed9b6749182e7cdd720568cd89081839832144081268d870a218890c4088822202be1c819090c3cb498ef16a94a5ddaf5096446933654e9d224c79f2e4bd4ebd429931de294cb5da78f1e52852d9ba74f1e643991e2c24eb99a852da7478b05ba774910c98ef16a52f263bc5a9540f70884498ef16a52e3c3867045f2488d9a3688957a54d0e6478b099b449121cc8f161354a7d82a0c8cd86120ce00))) else (if i < 28 then (if i < 27 then 0x12 else 0x1189) else (if i < 29 then 0x12 else (if i < 30 then 0x5098f284c7940d3a0540d062c19c06000031aa143e0c41589 else 0x9)))) else (if i < 36 then (if i < 33 then (if i < 32 then 0x7468402a141f0634205507828216742052c5c1c06b0614d913200350e9d2750d5b26810614d91320265a0c6130815e254ccda24850614d91320245c594252e0ce00284e6c79d3e3c380e80253e5d4287c88d2b else 0xb0f4a951c8880a3cb8720a10048f3021071161977c984a254ac3900835991101518722204a21219c0f541c8172220c0720f9c2a40104a254ac3900834e8144208a30c1848322202a30e4440944243381ea83902e444180e41f38548020d687db890c4088810842c786f08880a39db32a8828822ad19b12d04862044411122029e042ce894481520561c80410c5f0e1ef9a966a8c39110251090c7c1c0408158720104317c39c090c3c7be2c9d3be3e0dd3a44208a30c184c0702430f1ef932d06309894481520561c80410c5f0e702430f1ef8b2210455290c8cd86120ce00) else (if i < 34 then 0x12 else (if i < 35 then 0x1189 else 0x12))) else (if i < 39 then (if i < 37 then 0x9 else (if i < 38 then 0x44a8f8326e93800635f38541882b else 0x1589)) else (if i < 40 then 0x9 else (if i < 41 then 0x2b else 0x993ac022c103380c0203019f38548cd89)))))) else (if i < 63 then (if i < 52 then (if i < 47 then (if i < 44 then (if i < 43 then 0x12 else 0x2c3c3c29a0840785201083e4c68d10083598568d66c78b023c9952a3cd9d3e3ce9f1e44466e0786205c81a4010d1a201069d030a3c640a10a91f05a2840d1acd8f16047932a5479b3a7c79d3e3c888cc79f701818568d66c78b023c9952a3cd9d3e3ce9f1e44466e0786205c81a40106b40c4070576cca86203a1478c81421523e0b80c15a062014f021674d1a20102901cc1aa02c1939770d4f860700d1a20102901ce10160cc431f06e902842a47c074b58204ce0303184cd1a20102901ce10160c81421523e4c778b52a94aa0bb83468806067001b) else (if i < 45 then 0x12 else (if i < 46 then 0x44a8f8326e93800635f385418809 else 0x12))) else (if i < 49 then (if i < 48 then 0x9 else 0x2c3d2a54710147900e1d0048f3020762208177c9a2cc931e3c69d2a54f952a3bc50e080708359880a1c4193419c0f2e4039820203844ee08070834e810c18fbe70a91367cd0fa134201880a1c4193419c0f2e4039820203841ad0fb7441880710844058f0de080a39db32a59c070c388386ebc2a26cf909a0a21a220c403888f19db48b324c78f1a74a953e54a8ef19a642e04053c0859d6a8080708c5f0e1ef9a966a1c41950c1aa73418f83808080708c5f0e70a430f1ef8b274ef8f8374e83064cf9c2f4ea91367c9d09a1101c290c3c7be4cb418c26dd720201c2317c39c290c3c7be2c1c3254d166498f1e34e952a7ca951de33689223c8b324c78f1a74a953e54a8ef1aa55ee080687364c79d3e3c884f9c2a5a94ba2610e6c98f3a7c79109e2d4a5df284a9d4356c996b35c9d3ba490e6c98f3a7c791096a550c109a100ce00) else (if i < 50 then 0x2c3d3081120448117d2c8112045fcf8f29fc620448112045f4b8a99c87083599b3644286223d8a12e1dcb8401c2390e1069d021c89b3645a1f1e1819b3644286223d8a12e1dcb8401c20d687dbbf786cd910a39db32a58b07226cd911e18b051cd0339201c8983664d99364429e042ceb90e121b6201888522fc707223c3352cd43910c7c1c0721c2100c442917e403110a45fbf6c383911e18b072218f83741c89b364478606309b90e1080636148900c442917e383911e18b07226cd9192f16a52e3dc870c0ce00 else (if i < 51 then 0x9 else 0x11ab411664350993349d3e3bb6b0e5cd9f36545810e23376cdb28160420e7ee4391)))) else (if i < 57 then (if i < 54 then (if i < 53 then 0x4439b else 0x443b9) else (if i < 55 then 0xd91 else (if i < 56 then 0x9 else 0x1c91))) else (if i < 60 then (if i < 58 then 0x4439b else (if i < 59 then 0x39 else 0x11)) else (if i < 61 then 0x9 else (if i < 62 then 0x11 else 0x221d61e9841f4b20fa3ca08854b28c41f4b8a9882842a512a209881070106b30a198a12e60c1064802272041c041a740860614331425cc1820c90041ad032f707c80e0aed9952ce08051c19a3050e08063c0859d6a4101020e0235704030e0cd4f8607014a152860c78b0a3c78f1a4479901c1040120c78b0a3c78f1a4479901c100c3831f0c0dd0606309a54d2a5478f31db3831e2c28f1e3c6911e64074908202041c044a9a54a8f1e63b67063c5851e3c78d223cc80e9238201870642a512a2111e2152895106a95790701819c004439b))))) else (if i < 74 then (if i < 68 then (if i < 65 then (if i < 64 then 0x9 else 0x4020c2348f0ddb37c7ca962c39a3e4c9a3c78f29e3b66d94348f0ddb350c0f021611f1d1c301937c3821c001c8ab) else (if i < 66 then 0x88744a8f8326e93800635f38541882b else (if i < 67 then 0x9 else 0x2b))) else (if i < 71 then (if i < 69 then 0x4439b else (if i < 70 then 0x2c3c983841acd8070834e81851e3478f3a3c78f1a0b43e3c3036035a3c76cca8e0b0a3c68f1e7478f1e3411e193b460a0f021675a840a58b830c1839832141865eea3c79d1e3c78d01d2d4c3c303184c3840c1cc190a38b0f0d263bc5a94b8f0e1819c00e02010610a96042c98c060ce0087323c584cd30b021073e70a8391 else 0x11)) else (if i < 72 then 0x9 else (if i < 73 then 0x11 else 0x488)))) else (if i < 79 then (if i < 76 then (if i < 75 then 0x908 else 0x1c89) else (if i < 77 then 0x908 else (if i < 78 then 0x488 else 0x908))) else (if i < 82 then (if i < 80 then 0x488 else (if i < 81 then 0x908 else 0x488)) else (if i < 83 then 0x908 else (if i < 84 then 0x488 else 0x908))))))) else (if i < 128 then (if i < 106 then (if i < 95 then (if i < 90 then (if i < 87 then (if i < 86 then 0x488 else 0x908) else (if i < 88 then 0x11 else (if i < 89 then 0x11 else 0x8))) else (if i < 92 then (if i < 91 then 0x8 else 0x8) else (if i < 93 then 0x8 else (if i < 94 then 0x1b else 0x9)))) else (if i < 100 then (if i < 97 then (if i < 96 then 0x39 else 0x488) else (if i < 98 then 0x3a342016cd0f831a102b6687828216761c06cd9d276cb5303184c2052cd96a52e0ce000209aba4e749a84a9d4499d364356c996b35c9d3ba48700051efdc88 else (if i < 99 then 0x488 else 0x3d908))) else (if i < 103 then (if i < 101 then 0x488 else (if i < 102 then 0x109d1a100b6687c18d0815b343c1410b3ad5b3a4ed96a606309840a59b2d4a5c19c0074684027c18d0814f05042ceb574b5303184c2052d0e6c98f3a7c791096a52e0ce007cf80826ae939d26a12a750d5b265acd7274ee921c00799b35b0e6c98f3a7c791096a500314300a3d588 else 0x488)) else (if i < 104 then 0x1588 else (if i < 105 then 0x488 else 0x20939d27223c387112ad4c9dd27487003e0a3c7b80a3d508))))) else (if i < 117 then (if i < 111 then (if i < 108 then (if i < 107 then 0x8 else 0x8) else (if i < 109 then 0x8 else (if i < 110 then 0x8 else 0x8))) else (if i < 114 then (if i < 112 then 0x8 else (if i < 113 then 0x8 else 0x8)) else (if i < 115 then 0x8 else (if i < 116 then 0x8 else 0x8)))) else (if i < 122 then (if i < 119 then (if i < 118 then 0x8 else 0x8) else (if i < 120 then 0x8 else (if i < 121 then 0x8041845054b02164c6030670021321dfb9 else 0x1b))) else (if i < 125 then (if i < 123 then 0x9 else (if i < 124 then 0x72e0cb2 else 0x7c1008308a0a96042c98c060ce000078b0b021143042643ab)) else (if i < 126 then 0x2b else (if i < 127 then 0x1b else 0x9)))))) else (if i < 149 then (if i < 138 then (if i < 133 then (if i < 130 then (if i < 129 then 0x402ccb15691e1bb660938b26301833801f21321008308d23c376cdf1f2a58b0e68f93268f1e3ca78ed9b650d23c376cd4303c085847c7470c064df0e08700077084caa else 0xe519b) else (if i < 131 then 0x12 else (if i < 132 then 0x1189 else 0x1c89))) else (if i < 135 then (if i < 134 then 0x9 else 0x39) else (if i < 136 then 0x99a4e9f1ddb5872e6cf9b2a2c087119ac022c103380c02030a5fb830c519b else (if i < 137 then 0x12 else 0x1189)))) else (if i < 143 then (if i < 140 then (if i < 139 then 0x112c3d161a64ea274798d5b2608359850c5cc048b0d3841a74086061431730106951c14b0e0c1410b3a8020e0a18f8607390041c1431f0c0e72008382863e181c79abc1a06b010041c1431f0c0dd0606309a008382865f0db346cd1a444a7c303380189f3a045820670180000c6a96218809 else 0x9) else (if i < 141 then 0x824c4ca003e5c2a96288d08 else (if i < 142 then 0x6c391 else 0xe4391))) else (if i < 146 then (if i < 144 then 0x6c391 else (if i < 145 then 0x130b02107291cc4391 else 0xb0f261024d1b0ea08041acc2862e602346b363c5811e4ca951e6ce9f1e74f8f2223312642304e4020d3a0488f10261478c81421523e0b45081a359b1e2c08f2654a8f3674f8f3a7c7911198f3e243030a18b9808d1acd8f16047932a5479b3a7c79d3e3c888cc49908c06b478ed9951c202911e204c28f1902842a47c112193b40a15811106141e042ceb540402311c59389327c1ba223c40940a10a91f01d2d60813090c0c61340402311c5888f102049a361e23c1024d1b0ed52af202502842a47c98ef16a55295417121819c00407b8)) else (if i < 147 then 0x12 else (if i < 148 then 0x8c809 else 0x12))))) else (if i < 160 then (if i < 154 then (if i < 151 then (if i < 150 then 0x9 else 0x161e4d166498f1e34e952a7ca951de2808359850c5cc045e74086061431730106951c14b0e0c1410b3abc303184d0041c143254d166498f1e34e952a7ca951de33689223c8b324c78f1a74a953e54a8ef1aa55e1819c00e0823) else (if i < 152 then 0xac809 else (if i < 153 then 0x9 else 0x159a))) else (if i < 157 then (if i < 155 then 0x6881b else (if i < 156 then 0x12 else 0x161e4d166498f1e34e952a7ca951de2808359850c5cc045e74086061431730106951c14b0e0c1410b3abc303184d0041c143254d166498f1e34e952a7ca951de33689223c8b324c78f1a74a953e54a8ef1aa55e1819c00e0809)) else (if i < 158 then 0x9 else (if i < 159 then 0xf0ac4785323dc1a else 0x161e4d166498f1e34e952a7ca951de2808359850c5cc045e74086061431730106951c14b0e0c1410b3abc303184d0041c143254d166498f1e34e952a7ca951de33689223c8b324c78f1a74a953e54a8ef1aa55e1819c00e0811)))) else (if i < 165 then (if i < 162 then (if i < 161 then 0x9 else 0x11) else (if i < 163 then 0x11 else (if i < 164 then 0x11 else 0x488))) else (if i < 168 then (if i < 166 then 0x1c88 else (if i < 167 then 0x488 else 0x15fb81e74684027d028507dfcc8d367cf9d3e342993a7479b05b34427d8a93e3c1bf703c28d0a8144c8d367cf9d3e342993a7479b05b2162a47b43c1410b3a102ce9d1e6b06a80b359d3a3cd6aa589f07002059d3a3cd831e1c587321c07080b4e9d1e6c18f0e2c3990e027627c1ba74990366ad9ace9d1e6a686fe6cf9f3a7c69d3a3cd6c9d0b1529c7c09d3a3cd831e1c587321c0708132d06309840a9534376ce74e8f360c787161cc8701d247080b315ea0fa54c3d4a82ea67c96cf0b8f1efcb971eb478f1f0dda9625d9ce9d1e6c18f0e2c3990e027627dd240670008)) else (if i < 169 then 0x488 else (if i < 170 then 0x908 else 0x161e4d166498f1e34e952a7ca951de2808359850c5cc045e74086061431730106951c14b0e0c1410b3abc303184d0041c143254d166498f1e34e952a7ca951de33689223c8b324c78f1a74a953e54a8ef1aa55e1819c00e0809)))))))) else (if i < 257 then (if i < 214 then (if i < 192 then (if i < 181 then (if i < 176 then (if i < 173 then (if i < 172 then 0x908 else 0x488) else (if i < 174 then 0x908 else (if i < 175 then 0x11 else 0x11))) else (if i < 178 then (if i < 177 then 0x8 else 0x8) else (if i < 179 then 0x8 else (if i < 180 then 0x8 else 0x39)))) else (if i < 186 then (if i < 183 then (if i < 182 then 0x2c3d3180432fa5cf0865f47941c3388cc02197d2e2a60e106b39f2e5cc68edab688d99b07cc5c210a3c30762803840e1069d02d9a313e3c3039f2e5cc68edab688d99b07cc5c210a3c30762803841ad0fb70ac5e2f501473b66543056cc47852c58b0e1c643b40c1cc313214f02167438486d8c987e38b0f0c5c7870c0e00708d8c987e38b0f0c18f83749db2d4cc4786063098708183983214c987e38b0f0cd98ad4a5c7870c0ce00 else 0x2018d1b) else (if i < 184 then 0x12 else (if i < 185 then 0x1c89 else 0x12))) else (if i < 189 then (if i < 187 then 0x11 else (if i < 188 then 0x9 else 0x11)) else (if i < 190 then 0x81b else (if i < 191 then 0x12 else 0x809))))) else (if i < 203 then (if i < 197 then (if i < 194 then (if i < 193 then 0x12 else 0x809) else (if i < 195 then 0x9 else (if i < 196 then 0x1c9a else 0xb0f4586988041acc8880a3c81110402100834e81527c4991e0c8880a3c811104020d222028e2aa44991e444051cd048620444111014f0216748041c587a71264f839c4020e2c3d389327c1ce20107161e9c4993e0e3cd5224caf86d60100838b0f4e24c9f06e9489323c18c264020e2c3d4a51264b905224c8f067003f))) else (if i < 200 then (if i < 198 then 0x12 else (if i < 199 then 0x809 else 0x12)) else (if i < 201 then 0x9 else (if i < 202 then 0x823 else 0x809)))) else (if i < 208 then (if i < 205 then (if i < 204 then 0x9 else 0x159a) else (if i < 206 then 0x81b else (if i < 207 then 0x12 else 0x809))) else (if i < 211 then (if i < 209 then 0x9 else (if i < 210 then 0xf0a822cc86a1326693a7c776d61cb9b3e6ca8b021c466ed9b6502c0841ca5f9a else 0x11)) else (if i < 212 then 0x9 else (if i < 213 then 0x11 else 0x811)))))) else (if i < 235 then (if i < 224 then (if i < 219 then (if i < 216 then (if i < 215 then 0x9 else 0x11) else (if i < 217 then 0x11 else (if i < 218 then 0x11 else 0x488))) else (if i < 221 then (if i < 220 then 0x908 else 0x488) else (if i < 222 then 0x908 else (if i < 223 then 0x809 else 0x908)))) else (if i < 229 then (if i < 226 then (if i < 225 then 0x488 else 0x908) else (if i < 227 then 0x11 else (if i < 228 then 0x11 else 0x587a6111015b8f541c8171024d1b0ea100494202319f2e3111015b8f541c8171024d1b0ea1004971a2a6128952b4ea83900835991101518722204a212187aa0e40b881268d87548020944a93aa0e4020d3a05108228c306120c8880a8c39110251090c3d507205c409346c3aa40106b43e21891101473b66551051044305548cd89682431022208891014f0216744a240a9020541c80410c470f7ad4b350c883313e0e02a0e4100410c4720461c8881288486602430f2c19106627c1ba74884114618309808118722204a212198090c3d32d0630989448152040a8390082188e40f25a30e4440944243230e44409442434d9f36542461c888128848648b98090c3cb2210455290c8cd86120ce00))) else (if i < 232 then (if i < 230 then 0x12 else (if i < 231 then 0x1189 else 0x12)) else (if i < 233 then 0x9 else (if i < 234 then 0x2c4c7a64a8d2a33d8acd31e992a34a8cf62b47ad9db688d998d3a0664a8d2a33d8ad1eb676da236663418b06701800c4152b else 0x2b0c41509))))) else (if i < 246 then (if i < 240 then (if i < 237 then (if i < 236 then 0x9 else 0x2b) else (if i < 238 then 0x13e5cb98cd7a74eb008b040ce030080c06548cd89 else (if i < 239 then 0x12 else 0x2c4c7a64a8d2a33d8acd31e992a34a8cf62b47ad9db688d998d3a0664a8d2a33d8ad1eb676da236663418b06701800c41509))) else (if i < 243 then (if i < 241 then 0x9 else (if i < 242 then 0x161e98202b71e5c8070e8024a08c63080adc797201c3a008118c68a993a86ed62cc933e34f9f3e7cf9f3a53c9d3e3bc6c9880708359880a1c4193418797201c3a008a1bb74e403841a740860ccd7349d3e3bb6b0e5cd9f36545810e233992e6cf9b2a1345f31b343ea911a100c4050e20c9a0c3cb900e1d0041ad0fb1101473b6654b161c1c30e21325cd9f365425ea82a23414434441880710993349d3e3bb6b0e5cd9f36545810e23376cdb284f3e34e9f1db3b69166499f1a7cf9f3e7cf9d29e4e9f1de3666990880a7810b3ad50100e1188e1ef5a966a68cb13e0e020201c2311c8038832683305218796346589f06e9d060d2e6cf9b297a75488d088080388326833052187a65a0c6136eb90100e1188e40f25871064d060e20c9a0d367cd950838832683245cc14861e583863e953263ed22cc933e34f9f3e7cf9f3a53c9d3e3bc6cd1a445ab9bb56ebe2cc933e34f9f3e7cf9f3a53c9d3e3bc6c7d99f7490806793e6c984bd6aa4a5d11a100ce00 else 0x443ac4c7a64a8d2a33d8acd31e992a34a8cf62b47ad9db688d998d3a0664a8d2a33d8ad1eb676da236663418b06701800c4152b)) else (if i < 244 then 0x9 else (if i < 245 then 0x2b else 0x4439b)))) else (if i < 251 then (if i < 248 then (if i < 247 then 0xb0f4c42147860e80384948428f0c1d007093e5c642147860e80384971a2a60e106b342147860e803840e1069d033234d9f3e74f8d0a64e9d1e6c16cd0f8f0c0d0851e183a00e106b43edde2f501473b6654305991a6cf9f3a7c6853274e8f360b61e14b211c643b40c1cc27973e7ca76d17cb9f3e53c9f3214c7b321af6698c853c0859d0e10307306428e2c3c3171e1c303801c2060e60c850c1cc190ad87161e1831f06e93cd9f3e74f8d3a7479ada03a5a987860630987081839832147161e1a7c96cf16a52e3c386067002008041842a5810b263018338013cb9f3e53b68be5cf9f29e4f990a63d990d7b34c2c0841ca8391 else 0x488) else (if i < 249 then 0x908 else (if i < 250 then 0x2c4c7a64a8d2a33d8acd31e992a34a8cf62b47ad9db688d998d3a0664a8d2a33d8ad1eb676da236663418b06701800c41509 else 0x908))) else (if i < 254 then (if i < 252 then 0x488 else (if i < 253 then 0x908 else 0x11)) else (if i < 255 then 0x11 else (if i < 256 then 0x488 else 0x2b0a3d508))))))) else (if i < 300 then (if i < 278 then (if i < 267 then (if i < 262 then (if i < 259 then (if i < 258 then 0x488 else 0x824e749c484f27c884f27c99f2e6cb9f2e42f76967c99f2e6cb9f2e42f4eb53ba4e90e000a3d508) else (if i < 260 then 0x8 else (if i < 261 then 0x8 else 0x8))) else (if i < 264 then (if i < 263 then 0x8 else 0x8) else (if i < 265 then 0x8 else (if i < 266 then 0x5684caa else 0x1b)))) else (if i < 272 then (if i < 269 then (if i < 268 then 0x9 else 0x1008308d27c278ed9952c08593180c19c0084caa) else (if i < 270 then 0xb0f182f325461024d1b0f2a3081268d877b142294c2049a361c20d66143173010c171024d1b0e114881268d870834e810c0c2862e602182e2049a361c2291a547052c38305042cea9528020e0a1949f0c0e02008382863e181ba0c0c61352a50041c143081268d8788f0409346c3b54abd4860670032 else (if i < 271 then 0x12 else 0x1189))) else (if i < 275 then (if i < 273 then 0x12 else (if i < 274 then 0x9 else 0x161e305e64a8d2a33d8a114a6992a34a8cf62a75ea14c599263c78d3a54a9f2a54778a53041acc2862e602182f325469519ec568f5b3b6d11b3308a53a7992a34a8cf62b47ad9db688d99bc6ea420d3a043030a18b980860bcc951a5467b15a3d6cedb446ccc2291a547052c38305042cea9528020e0a1949f0c0e02008382863e181ba0c0c61352a50041c143254d166498f1e34e952a7ca951de33689223c8b324c78f1a74a953e54a8ef1aa55ea4303380152b)) else (if i < 276 then 0xad509 else (if i < 277 then 0x9 else 0x2b))))) else (if i < 289 then (if i < 283 then (if i < 280 then (if i < 279 then 0x6cd32 else 0x12) else (if i < 281 then 0x161e305e64a8d2a33d8a114a6992a34a8cf62a75ea14c599263c78d3a54a9f2a54778a53041acc2862e602182f325469519ec568f5b3b6d11b3308a53a7992a34a8cf62b47ad9db688d99bc6ea420d3a043030a18b980860bcc951a5467b15a3d6cedb446ccc2291a547052c38305042cea9528020e0a1949f0c0e02008382863e181ba0c0c61352a50041c143254d166498f1e34e952a7ca951de33689223c8b324c78f1a74a953e54a8ef1aa55ea43033801509 else (if i < 282 then 0x9 else 0x3b2))) else (if i < 286 then (if i < 284 then 0x548cd89 else (if i < 285 then 0x12 else 0x201909d1a100c28f1a3c79d1e3c78d05a1f0634205851e3478f3a3c78f1a0b43c1410b3ad42052c5c1ba8f1e7478f1e34074b5303184c2052d263bc5a94b833801481049d3cd7ad9bb553014296d3a3c582dd3ba3a4ddaf5096446933654e9d224c79f2e4bd4ebd429931de294cb5da78f1e52852d9ba74f1e643991e2c24eb99a852da7478b05ba77490e000a3d51b)) else (if i < 287 then 0x12 else (if i < 288 then 0x1509 else 0x12)))) else (if i < 294 then (if i < 291 then (if i < 290 then 0x9 else 0x2c3d304051e4038740125080a3c8070e8024f97184051e4038740125c68a9880708359880a3c8070e802100e1069d022109f851e3071064d0682d149f541878310147900e1d0041ad0fb7782028e76ccaa10e415280a88d0510d1106201c4211014f02167480708883100e210880a394861e59a871064d063e0e0100e11106201c4211015106201c4211015b0e52187960e20c9a0c7c1ba1084388326834074b53295418783184c80708883100e210880a394861e5838620195284a5d11a100ce00) else (if i < 292 then 0x161e305e64a8d2a33d8a114a6992a34a8cf62a75ea14c599263c78d3a54a9f2a54778a53041acc2862e602182f325469519ec568f5b3b6d11b3308a53a7992a34a8cf62b47ad9db688d99bc6ea420d3a043030a18b980860bcc951a5467b15a3d6cedb446ccc2291a547052c38305042cea9528020e0a1949f0c0e02008382863e181ba0c0c61352a50041c143254d166498f1e34e952a7ca951de33689223c8b324c78f1a74a953e54a8ef1aa55ea430338003b2 else (if i < 293 then 0x9 else 0xa8391))) else (if i < 297 then (if i < 295 then 0x6c391 else (if i < 296 then 0xa8391 else 0x6c391)) else (if i < 298 then 0xa8391 else (if i < 299 then 0x11 else 0x9)))))) else (if i < 321 then (if i < 310 then (if i < 305 then (if i < 302 then (if i < 301 then 0x11 else 0x488) else (if i < 303 then 0x908 else (if i < 304 then 0x161e305e64a8d2a33d8a114a6992a34a8cf62a75ea14c599263c78d3a54a9f2a54778a53041acc2862e602182f325469519ec568f5b3b6d11b3308a53a7992a34a8cf62b47ad9db688d99bc6ea420d3a043030a18b980860bcc951a5467b15a3d6cedb446ccc2291a547052c38305042cea9528020e0a1949f0c0e02008382863e181ba0c0c61352a50041c143254d166498f1e34e952a7ca951de33689223c8b324c78f1a74a953e54a8ef1aa55ea43033801509 else 0x908))) else (if i < 307 then (if i < 306 then 0x488 else 0x908) else (if i < 308 then 0x11 else (if i < 309 then 0x11 else 0x8)))) else (if i < 315 then (if i < 312 then (if i < 311 then 0x8 else 0x8) else (if i < 313 then 0x8 else (if i < 314 then 0x1b else 0x9))) else (if i < 318 then (if i < 316 then 0x213a34201851e3478f3a3c78f1a0b43e0c6840b0a3c68f1e7478f1e34168782821675a840a58b83751e3ce8f1e3c680e96a606309840a5a4c778b5297067002902093a79af5b376aa602852da7478b05ba774749bb5ea12c88d266ca9d3a4498f3e5c97a9d7a853263bc52996bb4f1e3ca50a5b374e9e3cc87323c5849d73350a5b4e8f160b74ee921c00147aa else (if i < 317 then 0x488 else 0x1508)) else (if i < 319 then 0x488 else (if i < 320 then 0x1508 else 0x8))))) else (if i < 332 then (if i < 326 then (if i < 323 then (if i < 322 then 0x8 else 0x8) else (if i < 324 then 0x8 else (if i < 325 then 0x8 else 0x8))) else (if i < 329 then (if i < 327 then 0x2a else (if i < 328 then 0x1b else 0x9)) else (if i < 330 then 0x2a else (if i < 331 then 0x161e305e64a8d2a33d8a114a6992a34a8cf62a75ea14c599263c78d3a54a9f2a54778a53041acc2862e602182f325469519ec568f5b3b6d11b3308a53a7992a34a8cf62b47ad9db688d99bc6ea420d3a043030a18b980860bcc951a5467b15a3d6cedb446ccc2291a547052c38305042cea9528020e0a1949f0c0e02008382863e181ba0c0c61352a50041c143254d166498f1e34e952a7ca951de33689223c8b324c78f1a74a953e54a8ef1aa55ea4303380119b else 0x12)))) else (if i < 337 then (if i < 334 then (if i < 333 then 0x1189 else 0x161e6e993a86ed62cc933e34f9f3e7cf9f3a53c9d3e3bc6c9820d661431730114376e9c20d3a043030a18b980834a8e0a587060a0859d6a8020e0a19a9f0c0e02008382863e181ba0c0c6136eb90041c1431f4a9931f69166499f1a7cf9f3e7cf9d29e4e9f1de3668d222d5cddab75f166499f1a7cf9f3e7cf9d29e4e9f1de363eccfba481819c00b14263d1a3468acd4263d1a3468ad274f8ed5db688d99a81a740c68d1a2b49d3e3b576da23666a0683160ce030018809) else (if i < 335 then 0x9 else (if i < 336 then 0x3a3420150be636687cf9f520c6840abd41e0a0859d08154962e0e0040aa4b1706e9d469b2a3cf96f53af50a63bc529a0294cb418c26102a92cbd6a84a5c19c0088d08 else 0x6c391))) else (if i < 340 then (if i < 338 then 0x4020c2293e54b161cd1a3c76cd44c66997c694f5db44c9949e042c2293a3860326a47043800391 else (if i < 339 then 0x488 else 0x213a34201851e3478f3a3c78f1a0b43e0c6840b0a3c68f1e7478f1e34168782821675a840a58b83751e3ce8f1e3c680e96a606309840a5a4c778b5297067002902093a79af5b376aa602852da7478b05ba774749bb5ea12c88d266ca9d3a4498f3e5c97a9d7a853263bc52996bb4f1e3ca50a5b374e9e3cc87323c5849d73350a5b4e8f160b74ee921c0014788)) else (if i < 341 then 0x8 else (if i < 342 then 0x8 else 0x161e988428f0c1d00709290851e183a00e127cb8c8428f0c1d007092e3454c1c20d668428f0c1d007081c20d3a066469b3e7ce9f1a14c9d3a3cd82d9a1f1e181a10a3c307401c20d687dbbc5ea028e76cca860b3234d9f3e74f8d0a64e9d1e6c16c3c2964238c8768183984f2e7cf94eda2f973e7ca793e64298f66435ecd3190a7810b3a1c2060e60c851c587862e3c38607003840c1cc190a183983215b0e2c3c3063e0dd279b3e7ce9f1a74e8f35b4074b530f0c0c6130e10307306428e2c3c34f92d9e2d4a5c7870c0ce00)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def initial (s : ℕ) : ℕ :=
  ((List.range 16).filter s.testBit).foldl (fun m j => m ||| (1 <<< incoming[j]!)) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def maskAt (s : State 343) := masks.getD s.val 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def finalMask (port : ℕ) := (2^80-1) ||| (port <<< 80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expected (s : State 343) := (C s).flatMap fun e => List.replicate e.2 (finalMask (maskAt e.1))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def result (s : State 343) := SphinxGuided.run 80 options 80 (initial (maskAt s)) (guide s.val)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def verifies (s : State 343) : Bool :=
  let r := result s
  r.2 == 0 && List.insertionSort (· ≤ ·) r.1 == List.insertionSort (· ≤ ·) (expected s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem catalog_nodup : catalog.Nodup := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_options : (List.range 80).all
    (fun i => options i == catalog.filter (fun t => t.testBit i))=true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem options_eq {i : ℕ} (hi : i<80) :
    options i=catalog.filter (fun t => t.testBit i) := by
  exact beq_iff_eq.mp ((List.all_eq_true.mp all_options) i (List.mem_range.mpr hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_meet : catalog.all
    (fun t => (List.range 80).any fun p => t.testBit p)=true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem meets : ∀ t∈catalog.toFinset, ∃ p<80, t.testBit p=true := by
  intro t ht
  obtain ⟨p,hp,good⟩ := List.any_eq_true.mp
    ((List.all_eq_true.mp all_meet) t (List.mem_toFinset.mp ht))
  exact ⟨p,List.mem_range.mp hp,good⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem count_result (s : State 343) (f : ℕ)
    (core : Finset.range 80 ⊆ SphinxMasks.indices f) :
    (result s).1.count f=SphinxMaskCount.ways catalog.toFinset (initial (maskAt s)) f := by
  have nodup (i : ℕ) (hi : i<80) : (options i).Nodup := by
    rw [options_eq hi]
    exact catalog_nodup.filter _
  have opts (i : ℕ) (hi : i<80) :
      (options i).toFinset=catalog.toFinset.filter (fun t => t.testBit i) := by
    rw [options_eq hi]
    ext t
    simp
  have bound : (Finset.range 80 \ SphinxMasks.indices (initial (maskAt s))).card ≤ 80 := by
    exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range 80)
  exact SphinxGuided.complete catalog.toFinset 80 options meets nodup opts f core 80 _ _ bound



end SphinxCornerData
end

section
namespace SphinxCornerShapes
open OMA.S_oeis_a366704 SphinxCornerData Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def points : List Point := [(1, 1), (1, 4), (1, 7), (1, 10), (1, 13), (1, 16), (1, 19), (1, 22), (1, 25), (1, 28), (2, 2), (2, 5), (2, 8), (2, 11), (2, 14), (2, 17), (2, 20), (2, 23), (2, 26), (4, 1), (4, 4), (4, 7), (4, 10), (4, 13), (4, 16), (4, 19), (4, 22), (4, 25), (5, 2), (5, 5), (5, 8), (5, 11), (5, 14), (5, 17), (5, 20), (5, 23), (7, 1), (7, 4), (7, 7), (7, 10), (7, 13), (7, 16), (7, 19), (7, 22), (8, 2), (8, 5), (8, 8), (8, 11), (8, 14), (8, 17), (8, 20), (10, 1), (10, 4), (10, 7), (10, 10), (10, 13), (10, 16), (10, 19), (11, 2), (11, 5), (11, 8), (11, 11), (11, 14), (11, 17), (13, 1), (13, 4), (13, 7), (13, 10), (14, 2), (14, 5), (14, 8), (14, 11), (16, 1), (16, 4), (16, 7), (16, 10), (17, 2), (17, 5), (17, 8), (17, 11), (19, 1), (20, 2), (19, 4), (20, 5), (19, 7), (20, 8), (19, 10), (20, 11), (22, 1), (23, 2), (22, 4), (23, 5), (22, 7), (23, 8), (22, 10), (23, 11)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def region : Finset Point := points.toFinset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def core : Finset Point := region.filter (fun p => p.1 < 18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def offset (x : ℕ) : ℕ := (if x<9 then (if x<4 then (if x<2 then (if x<1 then 0 else 0) else (if x<3 then 10 else 0)) else (if x<6 then (if x<5 then 19 else 28) else (if x<7 then 0 else (if x<8 then 36 else 44)))) else (if x<13 then (if x<11 then (if x<10 then 0 else 51) else (if x<12 then 58 else 0)) else (if x<15 then (if x<14 then 64 else 68) else (if x<16 then 0 else (if x<17 then 72 else 76)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slot (p : Point) : ℕ :=
  let x:=p.1.toNat
  let y:=p.2.toNat
  if x<18 then offset x+y/3 else 80+8*((x-18)/3)+2*(y/3)+(y%3-1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mask (t : Finset Point) := t.sum fun p => 2^(slot p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def legal (p : Point) : Prop := 0<p.1 ∧ 0<p.2 ∧ p.1%3=p.2%3 ∧ p.1%3≠0 ∧
  (p.1<18 ∧ p.1+p.2<30 ∧ (p.1<12 ∨ p.2<12) ∨ 18≤p.1 ∧ p.1<24 ∧ p.2<12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance (p : Point) : Decidable (legal p) := by unfold legal; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fromAnchor (p : Point) : Finset ℕ :=
  (((copiesAt p).filter (fun t => (∀ q∈t, legal q) ∧ ∃ q∈t, q.1<18)).image mask)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fromRegistered := region.biUnion fromAnchor

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def box : Finset Point := ((range 24).product (range 30)).image
  (fun p => ((p.1:ℤ),(p.2:ℤ)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_region : region=box.filter legal := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mem_region {p : Point} : p∈region ↔ legal p := by
  rw [checked_region,mem_filter]
  constructor
  · exact And.right
  · intro hp
    refine ⟨?_,hp⟩
    rcases p with ⟨x,y⟩
    unfold legal at hp
    dsimp at hp
    apply mem_image.mpr
    refine ⟨(x.toNat,y.toNat), mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_range.mpr (by dsimp; omega)⟩, ?_⟩
    ext <;> dsimp <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem registered_iff (h : ℕ) : h∈fromRegistered ↔
    ∃ a∈region, ∃ t∈copiesAt a, t⊆region ∧ (∃ q∈t, q.1<18) ∧ mask t=h := by
  simp only [fromRegistered,fromAnchor,mem_biUnion,mem_image,mem_filter]
  constructor
  · rintro ⟨a,ha,t,⟨ht,hq,hc⟩,eqn⟩
    exact ⟨a,ha,t,ht,fun p hp => mem_region.mpr (hq p hp),hc,eqn⟩
  · rintro ⟨a,ha,t,ht,sub,hc,eqn⟩
    exact ⟨a,ha,t,⟨ht,fun p hp => mem_region.mp (sub hp),hc⟩,eqn⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem indexed : points.map slot=List.range 96 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem physical_catalog : fromRegistered=catalog.toFinset := by decide

end SphinxCornerShapes
end

section
namespace SphinxStrips
open OMA.S_oeis_a366704 Finset

def Inside (n : ℕ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 < 3*(n:ℤ) ∧ p.1%3=p.2%3 ∧ p.1%3≠0

theorem mem_triangle (n : ℕ) (p : Point) : p∈triangle n ↔ Inside n p := by
  obtain ⟨x,y⟩ := p
  simp only [triangle, mem_image, mem_filter, Inside, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a,b⟩,⟨hs,h1,h2,h3⟩,h4,h5⟩
    obtain ⟨ha,hb⟩ := mem_product.mp hs
    simp only [mem_range] at ha hb
    dsimp only at *
    omega
  · intro h
    refine ⟨(x.toNat,y.toNat),⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,?_⟩,?_⟩ <;>
      dsimp only at * <;> omega

theorem mem_frame (n : ℕ) (p : Point) :
    p∈frame n ↔ Inside (n+12) p ∧
      (p.1 < 12 ∨ p.2 < 12 ∨ 3*((n:ℤ)+12)-p.1-p.2 < 12) := by
  obtain ⟨x,y⟩ := p
  rw [frame,mem_sdiff,mem_triangle]
  have inner : (x,y)∈(triangle n).image (fun p => p+(12,12)) ↔ Inside n (x-12,y-12) := by
    rw [mem_image]
    constructor
    · rintro ⟨⟨a,b⟩,ha,h⟩
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      change a+12=x at hx
      change b+12=y at hy
      rw [←hx,←hy]
      simpa using (mem_triangle n (a,b)).mp ha
    · intro h
      exact ⟨(x-12,y-12),(mem_triangle _ _).mpr h,by ext <;> simp⟩
  rw [inner]
  unfold Inside
  dsimp only
  push_cast
  omega

/- A sphinx spans at most six centroid units in each of the three lattice axes. -/
theorem oriented_span : ∀ g : Fin 6 × Bool, ∀ p ∈ sphinx, ∀ q ∈ sphinx,
    (orient g p).1-(orient g q).1 ≤ 6 ∧ (orient g p).2-(orient g q).2 ≤ 6 ∧
    (orient g p).1+(orient g p).2-((orient g q).1+(orient g q).2) ≤ 6 := by
  decide +kernel

theorem placement_span {a p q : Point} {T : Finset Point}
    (h : T ∈ copiesAt a) (hp : p∈T) (hq : q∈T) :
    p.1-q.1 ≤ 6 ∧ p.2-q.2 ≤ 6 ∧ (p.1+p.2)-(q.1+q.2) ≤ 6 := by
  obtain ⟨g,_,rfl⟩ := mem_image.mp h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
  have span := oriented_span g u hu v hv
  change _ + (_-_) - (_+(_-_)) ≤ 6 ∧ _ + (_-_) - (_+(_-_)) ≤ 6 ∧
    (_+(_-_)+(_+(_-_)))-(_+(_-_)+(_+(_-_))) ≤ 6
  omega

end SphinxStrips
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 SphinxStrips Finset

def perimeterSum (n : ℕ) : ℤ := 3*((n:ℤ)+12)
def third (n : ℕ) (p : Point) : ℤ := perimeterSum n - p.1 - p.2

def wedge (H x y z : ℤ) : Prop :=
  (x<18 ∧ H-30≤z) ∨ (18≤x ∧ x<H-30 ∧ y<12)

def zone (n : ℕ) (p : Point) : Fin 3 → Prop
  | 0 => wedge (perimeterSum n) p.1 p.2 (third n p)
  | 1 => wedge (perimeterSum n) p.2 (third n p) p.1
  | 2 => wedge (perimeterSum n) (third n p) p.1 p.2

instance (n : ℕ) (p : Point) : (i : Fin 3) → Decidable (zone n p i)
  | 0 => by unfold zone wedge; infer_instance
  | 1 => by unfold zone wedge; infer_instance
  | 2 => by unfold zone wedge; infer_instance

theorem zone_unique {n : ℕ} (hn : 4 ≤ n) {p : Point} (hp : p∈frame n) :
    ∃! i, zone n p i := by
  obtain ⟨hi,hs⟩ := (mem_frame _ _).mp hp
  have hv : 48 ≤ perimeterSum n := by unfold perimeterSum; omega
  have sum : p.1+p.2+third n p=perimeterSum n := by unfold third; ring
  change p.1 < 12 ∨ p.2 < 12 ∨ third n p < 12 at hs
  have exists_ : ∃ i, zone n p i := by
    by_contra! fail
    have h0 := fail 0
    have h1 := fail 1
    have h2 := fail 2
    simp only [zone,wedge] at h0 h1 h2
    omega
  obtain ⟨i,hi⟩ := exists_
  refine ⟨i,hi,?_⟩
  intro j hj
  fin_cases i <;> fin_cases j <;> simp_all only [zone,wedge] <;> omega

theorem wedge_bounds {H x y z : ℤ} (hH : 48≤H) (h : x+y+z=H)
    (a : wedge H x y z) : x<H-30 ∧ 18≤z := by
  unfold wedge at a
  omega

/- Three sectors cannot meet one tile: proximity to each sector would put
all three coordinates of a cell beyond the inner boundary. -/
theorem not_three {n : ℕ} (hn : 4≤n) {a : Point} {t : Finset Point} (ht : t ∈ copiesAt a)
    (sub : t⊆frame n) :
    ¬ ((∃ p∈t, zone n p 0) ∧ (∃ p∈t, zone n p 1) ∧ (∃ p∈t, zone n p 2)) := by
  rintro ⟨⟨u,hu,h0⟩,⟨v,hv,h1⟩,⟨w,hw,h2⟩⟩
  have hH : 48≤perimeterSum n := by unfold perimeterSum; omega
  have h₀ := (wedge_bounds hH (show u.1+u.2+third n u=perimeterSum n by unfold third; ring) h0).2
  have h₁ := (wedge_bounds hH (show v.2+third n v+v.1=perimeterSum n by unfold third; ring) h1).2
  have h₂ := (wedge_bounds hH (show third n w+w.1+w.2=perimeterSum n by unfold third; ring) h2).2
  have gap₁ := placement_span ht hv hu
  have gap₂ := placement_span ht hw hu
  have bound := ((mem_frame n u).mp (sub hu)).2
  change u.1 < 12 ∨ u.2 < 12 ∨ third n u < 12 at bound
  omega

def block (n : ℕ) (i : Fin 3) := (frame n).filter fun p => zone n p i

def touches (n : ℕ) (t : Finset Point) (i : Fin 3) : Prop := ∃ p∈t, zone n p i
instance (n : ℕ) (t : Finset Point) (i : Fin 3) : Decidable (touches n t i) := by
  unfold touches
  infer_instance

def owner (n : ℕ) (t : Finset Point) : Fin 3 :=
  if touches n t 0 ∧ ¬touches n t 2 then 0
  else if touches n t 1 ∧ ¬touches n t 0 then 1 else 2

def nextZone : Equiv.Perm (Fin 3) := Equiv.addRight 1

theorem blocks_disjoint {n : ℕ} (hn : 4≤n) {i j : Fin 3} (ne : i≠j) :
    Disjoint (block n i) (block n j) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨hf,hi⟩ := mem_filter.mp hp
  have hj := (mem_filter.mp hq).2
  have unique := zone_unique hn hf
  exact ne (unique.unique hi hj)

theorem blocks_union {n : ℕ} (hn : 4≤n) : univ.biUnion (block n)=frame n := by
  ext p
  simp only [mem_biUnion,mem_univ,true_and,block,mem_filter]
  constructor
  · rintro ⟨i,h,_⟩; exact h
  · intro h
    obtain ⟨i,hi,_⟩ := zone_unique hn h
    exact ⟨i,h,hi⟩

theorem fit {n : ℕ} (hn : 4≤n) {a : Point} {t : Finset Point} (ht : t ∈ copiesAt a)
    (sub : t⊆frame n) : t⊆block n (owner n t) ∪ block n (nextZone (owner n t)) := by
  have few := not_three hn ht sub
  change ¬ (touches n t 0 ∧ touches n t 1 ∧ touches n t 2) at few
  intro p hp
  have hf := sub hp
  obtain ⟨i,hi,_⟩ := zone_unique hn hf
  have touch : touches n t i := ⟨p,hp,hi⟩
  have member : p∈block n i := mem_filter.mpr ⟨hf,hi⟩
  suffices i=owner n t ∨ i=nextZone (owner n t) by
    rcases this with he|he
    · exact mem_union_left _ (he ▸ member)
    · exact mem_union_right _ (he ▸ member)
  clear member hi hp hf sub ht hn
  unfold owner
  revert touch
  fin_cases i <;> by_cases h0 : touches n t 0 <;> by_cases h1 : touches n t 1 <;>
    by_cases h2 : touches n t 2 <;> simp_all [nextZone]

/- A tile crossing the cut from sector zero to sector one lies wholly in a
six-unit collar on either side of x=H-30, within the strip y<12. -/
theorem crossing01 {n : ℕ} (hn : 4≤n) {a : Point} {t : Finset Point} (ht : t ∈ copiesAt a)
    (sub : t⊆frame n) (touch₀ : touches n t 0) (touch₁ : touches n t 1) :
    ∀ p∈t, p.2<12 ∧ perimeterSum n-36≤p.1 ∧ p.1<perimeterSum n-24 := by
  obtain ⟨u,hu,h0⟩ := touch₀
  obtain ⟨v,hv,h1⟩ := touch₁
  have hH : 48≤perimeterSum n := by unfold perimeterSum; omega
  have b0 := wedge_bounds hH (show u.1+u.2+third n u=perimeterSum n by unfold third; ring) h0
  have b1 := wedge_bounds hH (show v.2+third n v+v.1=perimeterSum n by unfold third; ring) h1
  have allY (p) (hp : p∈t) : p.2<12 := by
    have gx := placement_span ht hv hp
    have gz := placement_span ht hp hu
    have f := ((mem_frame n p).mp (sub hp)).2
    change p.1 < 12 ∨ p.2 < 12 ∨ third n p < 12 at f
    unfold third at f b0
    omega
  have vY := allY v hv
  change wedge (perimeterSum n) v.2 (third n v) v.1 at h1
  unfold wedge at h1
  intro p hp
  have gl := placement_span ht hv hp
  have gh := placement_span ht hp hu
  exact ⟨allY p hp,by omega,by omega⟩

end SphinxSectors
end

section
namespace A366704Cycle
open Finset A366704Cut
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]

/- Each allowed tile belongs to one region and can protrude only into its successor. -/
structure Layout (ι α : Type*) [DecidableEq ι] [Fintype ι] [DecidableEq α] where
  tiles : Finset (Finset α)
  block : ι → Finset α
  owner : Finset α → ι
  next : Equiv.Perm ι
  different : ∀ i, next i ≠ i
  disjoint : ∀ i j, i≠j → Disjoint (block i) (block j)
  fit : ∀ t∈tiles, t⊆block (owner t) ∪ block (next (owner t))

namespace Layout
variable (G : Layout ι α)

def board := univ.biUnion G.block
def group (s : Finset (Finset α)) (i : ι) := s.filter (fun t => G.owner t=i)
def footprint (s : Finset (Finset α)) (i : ι) := occupied (G.group s i)
def mask (s : Finset (Finset α)) (i : ι) := G.footprint s i ∩ G.block (G.next i)

theorem own_mem {s : Finset (Finset α)} {t : Finset α} (ht : t∈s) :
    t∈G.group s (G.owner t) := mem_filter.mpr ⟨ht,rfl⟩

theorem foot_fit {s : Finset (Finset α)} (h : s⊆G.tiles) (i : ι) :
    G.footprint s i⊆G.block i∪G.block (G.next i) := by
  intro p hp
  obtain ⟨t,ht,hp⟩ := mem_occ.mp hp
  obtain ⟨hs,ho⟩ := mem_filter.mp ht
  simpa [ho] using G.fit t (h hs) hp

theorem footprints_disjoint {s : Finset (Finset α)} (hs : Separate s) {i j : ι} (hne : i≠j) :
    Disjoint (G.footprint s i) (G.footprint s j) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨t,ht,hp⟩ := mem_occ.mp hp
  obtain ⟨u,hu,hq⟩ := mem_occ.mp hq
  obtain ⟨ht,hi⟩ := mem_filter.mp ht
  obtain ⟨hu,hj⟩ := mem_filter.mp hu
  have ne : t≠u := by rintro rfl; exact hne (hi.symm.trans hj)
  exact Finset.disjoint_left.mp (hs _ ht _ hu ne) hp hq

theorem local_options {s : Finset (Finset α)} (hs : s⊆G.tiles) {i j : ι} {p : α}
    (hi : p∈G.block i) (hj : p∈G.footprint s j) : j=i ∨ G.next j=i := by
  have same {k : ι} (hk : p∈G.block k) : k=i := by
    by_contra ne
    exact Finset.disjoint_left.mp (G.disjoint k i ne) hk hi
  exact (mem_union.mp (G.foot_fit hs j hj)).imp same (fun h => same h)

theorem mask_covers (s : Cover G.tiles G.board) (i : ι) :
    G.footprint s.val i =
      (G.block i \ G.mask s.val (G.next.symm i)) ∪ G.mask s.val i := by
  obtain ⟨hs,e,sep⟩ := mem_solutions.mp s.property
  ext p
  constructor
  · intro hp
    rcases mem_union.mp (G.foot_fit hs i hp) with h|h
    · apply mem_union_left
      apply mem_sdiff.mpr
      refine ⟨h,?_⟩
      intro hmask
      have different : i ≠ G.next.symm i := by
        intro eqn
        apply G.different i
        simpa only [Equiv.apply_symm_apply] using congrArg G.next eqn
      exact Finset.disjoint_left.mp (G.footprints_disjoint sep different) hp (mem_inter.mp hmask).1
    · exact mem_union_right _ (mem_inter.mpr ⟨hp,h⟩)
  · intro hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨hb,absent⟩ := mem_sdiff.mp h
      have occ : p∈occupied s.val := by
        rw [e]; exact mem_biUnion.mpr ⟨i,mem_univ _,hb⟩
      obtain ⟨t,ht,hp⟩ := mem_occ.mp occ
      have ho : p∈G.footprint s.val (G.owner t) := mem_occ.mpr ⟨t,G.own_mem ht,hp⟩
      rcases G.local_options hs hb ho with h|h
      · rwa [h] at ho
      · have eqn : G.owner t=G.next.symm i := G.next.apply_eq_iff_eq_symm_apply.mp h
        exact (absent (mem_inter.mpr ⟨eqn ▸ ho,by simpa using hb⟩)).elim
    · exact (mem_inter.mp h).1

abbrev Masks := (i : ι) → ↥(G.block (G.next i)).powerset
def region (U : G.Masks) (i : ι) := (G.block i \ (U (G.next.symm i)).val) ∪ (U i).val
abbrev Parts := Σ U : G.Masks, (i : ι) → Cover (G.group G.tiles i) (G.region U i)

def split (s : Cover G.tiles G.board) : G.Parts := by
  let U : G.Masks := fun i => ⟨G.mask s.val i,mem_powerset.mpr inter_subset_right⟩
  refine ⟨U,fun i => ⟨G.group s.val i,mem_solutions.mpr ⟨?_,G.mask_covers s i,?_⟩⟩⟩
  · intro t ht
    obtain ⟨ht,ho⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_solutions.mp s.property).1 ht,ho⟩
  · exact sep_mono (filter_subset _ _) (mem_solutions.mp s.property).2.2

theorem belongs_one (U : G.Masks) {p : α} {i : ι} (hp : p∈G.block i) (j : ι) :
    p∈G.region U j ↔
      (j=i ∧ p∉(U (G.next.symm i)).val) ∨ (j=G.next.symm i ∧ p∈(U j).val) := by
  have same {k : ι} (hk : p∈G.block k) : k=i := by
    by_contra ne
    exact Finset.disjoint_left.mp (G.disjoint k i ne) hk hp
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨h,hn⟩ := mem_sdiff.mp h
      have e := same h
      exact Or.inl ⟨e,e ▸ hn⟩
    · have he := same ((mem_powerset.mp (U j).property) h)
      exact Or.inr ⟨G.next.apply_eq_iff_eq_symm_apply.mp he,h⟩
  · rintro (⟨rfl,h⟩|⟨_,h⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
    · exact mem_union_right _ h

theorem region_cover (U : G.Masks) : univ.biUnion (G.region U)=G.board := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    rcases mem_union.mp h with h|h
    · exact mem_biUnion.mpr ⟨i,mem_univ _,(mem_sdiff.mp h).1⟩
    · exact mem_biUnion.mpr ⟨G.next i,mem_univ _,(mem_powerset.mp (U i).property) h⟩
  · intro hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    by_cases hm : p∈(U (G.next.symm i)).val
    · exact mem_biUnion.mpr ⟨_,mem_univ _,(G.belongs_one U h _).mpr (.inr ⟨rfl,hm⟩)⟩
    · exact mem_biUnion.mpr ⟨_,mem_univ _,(G.belongs_one U h _).mpr (.inl ⟨rfl,hm⟩)⟩

theorem region_disjoint (U : G.Masks) {i j : ι} (he : i≠j) : Disjoint (G.region U i) (G.region U j) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have hp : p∈G.board := by rw [← G.region_cover U]; exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hp
  have a := (G.belongs_one U hk i).mp hi
  have b := (G.belongs_one U hk j).mp hj
  rcases a with ⟨rfl,ha⟩|⟨ha,hm⟩ <;> rcases b with ⟨hb,hb'⟩|⟨hb,hb'⟩
  · exact he hb.symm
  · exact ha (hb ▸ hb')
  · exact hb' (ha ▸ hm)
  · exact he (ha.trans hb.symm)

def collect (f : ι → Finset (Finset α)) := univ.biUnion f

theorem occ_collect (f : ι → Finset (Finset α)) :
    occupied (collect f)=univ.biUnion (fun i => occupied (f i)) := by
  ext p
  simp only [collect,mem_occ,mem_biUnion,mem_univ,true_and]
  aesop

def glue (p : G.Parts) : Cover G.tiles G.board := by
  let f (i : ι) := (p.2 i).val
  have h (i) := mem_solutions.mp (p.2 i).property
  refine ⟨collect f,mem_solutions.mpr ⟨?_,?_,?_⟩⟩
  · intro t ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact (mem_filter.mp ((h i).1 hi)).1
  · rw [occ_collect]
    have eqn (i) : occupied (f i)=G.region p.1 i := (h i).2.1
    simp only [eqn,G.region_cover]
  · intro t ht u hu ne
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
    by_cases he : i=j
    · subst j; exact (h i).2.2 t hi u hj ne
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      have e1 : x∈occupied (f i) := mem_occ.mpr ⟨t,hi,hx⟩
      have e2 : x∈occupied (f j) := mem_occ.mpr ⟨u,hj,hy⟩
      exact Finset.disjoint_left.mp (G.region_disjoint p.1 he) ((h i).2.1 ▸ e1) ((h j).2.1 ▸ e2)

theorem parts_ext {s t : G.Parts} (hu : ∀ i, (s.1 i).val=(t.1 i).val)
    (hf : ∀ i, (s.2 i).val=(t.2 i).val) : s=t := by
  rcases s with ⟨u,f⟩
  rcases t with ⟨v,g⟩
  have he : u=v := funext fun i => Subtype.ext (hu i)
  subst v
  have hg : f=g := funext fun i => Subtype.ext (hf i)
  subst g; rfl

def equivalence : Cover G.tiles G.board ≃ G.Parts where
  toFun := G.split
  invFun := G.glue
  left_inv s := by
    apply Subtype.ext
    change collect (G.group s.val)=s.val
    ext t
    simp [collect,group]
  right_inv p := by
    let f (i : ι) := (p.2 i).val
    have tag (i : ι) {t} (ht : t∈f i) : G.owner t=i :=
      (mem_filter.mp ((mem_solutions.mp (p.2 i).property).1 ht)).2
    have group_eq (i : ι) : G.group (collect f) i = f i := by
      ext t
      constructor
      · intro h
        obtain ⟨ht,he⟩ := mem_filter.mp h
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp ht
        exact ((tag j hj).symm.trans he) ▸ hj
      · intro h
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,h⟩,tag i h⟩
    apply G.parts_ext _ group_eq
    intro i
    change occupied (G.group (collect f) i)∩G.block (G.next i)=(p.1 i).val
    rw [group_eq,(mem_solutions.mp (p.2 i).property).2.1]
    ext x
    have u : x∈(p.1 i).val → x∈G.block (G.next i) := fun h => mem_powerset.mp (p.1 i).property h
    have dis : x∈G.block i → x∈G.block (G.next i) → False :=
      fun a b => Finset.disjoint_left.mp (G.disjoint i (G.next i) (Ne.symm (G.different i))) a b
    simp only [region,mem_inter,mem_union,mem_sdiff]
    tauto

theorem count : (solutions G.tiles G.board).card =
    ∑ U : G.Masks, ∏ i, (solutions (G.group G.tiles i) (G.region U i)).card := by
  classical
  simpa only [Fintype.card_coe,Fintype.card_sigma,Fintype.card_pi] using Fintype.card_congr G.equivalence

end Layout
end A366704Cycle
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 A366704Cut A366704Cycle Finset

def layout (n : ℕ) (hn : 4≤n) : Layout (Fin 3) Point where
  tiles := placements n
  block := block n
  owner := owner n
  next := nextZone
  different := by decide +kernel
  disjoint _ _ ne := blocks_disjoint hn ne
  fit t ht := by
    obtain ⟨found,sub⟩ := mem_filter.mp ht
    obtain ⟨p,_,has⟩ := mem_biUnion.mp found
    exact fit hn has sub

theorem official_sector_count (n : ℕ) (hn : 4≤n) :
    a n = ∑ U : (layout n hn).Masks, ∏ i : Fin 3,
      (solutions ((layout n hn).group (placements n) i) ((layout n hn).region U i)).card := by
  have h := (layout n hn).count
  have cover : (layout n hn).board=frame n := blocks_union hn
  rw [cover] at h
  exact h

end SphinxSectors
end

section
namespace A366704Placement
open Finset OMA.S_oeis_a366704

def lattice (u : Point) : Prop := u.1%3=0 ∧ u.2%3=0

/- A translated oriented set of cells, with its absolute lattice translation. -/
def placed (g : Fin 6 × Bool) (u : Point) := sphinx.image (fun p => u+orient g p)

theorem anchor_mem (g : Fin 6 × Bool) (u : Point) : u+orient g (1,1) ∈ placed g u := by
  exact mem_image.mpr ⟨(1,1),by simp [sphinx],rfl⟩

/- Equivalence between the registered anchor equation and an absolute placement. -/
theorem copiesAt_iff (a : Point) (t : Finset Point) :
    t∈copiesAt a ↔ ∃ g u, lattice u ∧ a=u+orient g (1,1) ∧ t=placed g u := by
  constructor
  · intro h
    obtain ⟨g,hg,he⟩ := mem_image.mp h
    obtain ⟨_,hx,hy⟩ := mem_filter.mp hg
    refine ⟨g,a-orient g (1,1),⟨hx,hy⟩,by abel,?_⟩
    rw [← he]
    unfold placed
    congr 1
    funext p
    abel
  · rintro ⟨g,u,hu,rfl,rfl⟩
    apply mem_image.mpr
    refine ⟨g,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simpa [lattice] using hu
    · unfold placed
      congr 1
      funext p
      abel

/- The official family is exactly the set of lattice copies contained in the board. -/
theorem allowed_iff (B : Finset Point) (t : Finset Point) :
    t∈(B.biUnion copiesAt).filter (fun t => t⊆B) ↔
      t⊆B ∧ ∃ g u, lattice u ∧ t=placed g u := by
  constructor
  · intro h
    obtain ⟨hb,ht⟩ := mem_filter.mp h
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hb
    obtain ⟨g,u,hu,_,he⟩ := (copiesAt_iff _ _).mp ha
    exact ⟨ht,g,u,hu,he⟩
  · rintro ⟨ht,g,u,hu,rfl⟩
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,ht (anchor_mem g u),
      (copiesAt_iff _ _).mpr ⟨g,u,hu,rfl,rfl⟩⟩,ht⟩

theorem mem_triangle (N : ℕ) (p : Point) :
    p∈triangle N ↔ 0<p.1 ∧ 0<p.2 ∧ p.1+p.2<3*(N:ℤ) ∧ p.1%3=p.2%3 ∧ p.1%3≠0 := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hh,hp⟩ := mem_image.mp h
    obtain ⟨_,hxy,hn,hs⟩ := mem_filter.mp hh
    subst p
    change 0<(x:ℤ) ∧ 0<(y:ℤ) ∧ (x:ℤ)+y<3*(N:ℤ) ∧ (x:ℤ)%3=(y:ℤ)%3 ∧ (x:ℤ)%3≠0
    omega
  · rintro ⟨hx,hy,hb,hc,hn⟩
    refine mem_image.mpr ⟨(p.1.toNat,p.2.toNat), mem_filter.mpr ⟨?_,?_⟩,?_⟩
    · apply mem_product.mpr
      exact ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
    · change p.1.toNat%3=p.2.toNat%3 ∧ p.1.toNat%3≠0 ∧ p.1.toNat+p.2.toNat < 3*N
      omega
    · ext <;> simp <;> omega

/- Positive barycentric triple x,y,z with sum 3(n+12), outside the translated hole. -/
theorem mem_frame (n : ℕ) (p : Point) :
    p∈frame n ↔ 0<p.1 ∧ 0<p.2 ∧ 0<3*((n:ℤ)+12)-p.1-p.2 ∧
      p.1%3=p.2%3 ∧ p.1%3≠0 ∧ (p.1<12 ∨ p.2<12 ∨ 3*((n:ℤ)+12)-p.1-p.2<12) := by
  have inner : p∈(triangle n).image (fun q => q+(12,12)) ↔ p-(12,12)∈triangle n := by
    constructor
    · rintro hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      simpa using hq
    · intro hq
      exact mem_image.mpr ⟨p-(12,12),hq,by abel⟩
  simp only [frame,mem_sdiff,inner,mem_triangle,Prod.fst_sub,Prod.snd_sub,Nat.cast_add,Nat.cast_ofNat]
  omega

end A366704Placement
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 SphinxStrips A366704Cut A366704Cycle A366704Placement Finset

def grid (p : Point) : Prop :=
  0<p.1 ∧ 0<p.2 ∧ p.1%3=p.2%3 ∧ p.1%3≠0

def core (p : Point) : Prop :=
  grid p ∧ p.1<18 ∧ p.1+p.2<30 ∧ (p.1<12 ∨ p.2<12)

def axial (left right : ℤ) (p : Point) : Prop :=
  grid p ∧ left≤p.1 ∧ p.1<right ∧ p.2<12

instance (a b : ℤ) (p : Point) : Decidable (axial a b p) := by
  unfold axial grid; infer_instance

theorem block_zero_iff {n : ℕ} (hn : 4≤n) (p : Point) :
    p∈block n 0 ↔ core p ∨ axial 18 (perimeterSum n-30) p := by
  rw [block,mem_filter,A366704Placement.mem_frame]
  simp only [zone,wedge,core,axial,grid,third,perimeterSum]
  omega

def outlet (n : ℕ) := (frame n).filter (axial (perimeterSum n-30) (perimeterSum n-24))
def window (n : ℕ) := block n 0 ∪ outlet n

theorem mem_outlet {n : ℕ} (hn : 4≤n) (p : Point) :
    p∈outlet n ↔ axial (perimeterSum n-30) (perimeterSum n-24) p := by
  simp only [outlet,mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    rw [A366704Placement.mem_frame]
    unfold axial grid perimeterSum at h
    omega

theorem outlet_next {n : ℕ} (hn : 4≤n) : outlet n ⊆ block n 1 := by
  intro p hp
  obtain ⟨hf,hr⟩ := mem_filter.mp hp
  apply mem_filter.mpr
  refine ⟨hf,?_⟩
  change wedge (perimeterSum n) p.2 (third n p) p.1
  exact Or.inl ⟨by unfold axial at hr; omega,hr.2.1⟩

theorem window_iff {n : ℕ} (hn : 4≤n) (p : Point) :
    p∈window n ↔ core p ∨ axial 18 (perimeterSum n-24) p := by
  rw [window,mem_union,block_zero_iff hn,mem_outlet hn]
  constructor
  · rintro ((hc|ha)|ha)
    · exact Or.inl hc
    · exact Or.inr ⟨ha.1,ha.2.1,by have := ha.2.2.1; omega,ha.2.2.2⟩
    · exact Or.inr ⟨ha.1,by have := ha.2.1; unfold perimeterSum at *; omega,ha.2.2⟩
  · rintro (hc|ha)
    · exact Or.inl (Or.inl hc)
    · by_cases h : p.1 < perimeterSum n-30
      · exact Or.inl (Or.inr ⟨ha.1,ha.2.1,h,ha.2.2.2⟩)
      · exact Or.inr ⟨ha.1,by omega,ha.2.2⟩

def allowed (B : Finset Point) := (B.biUnion copiesAt).filter fun t => t⊆B

private theorem owner_zero_iff (n : ℕ) (t : Finset Point) :
    owner n t=0 ↔ touches n t 0 ∧ ¬ touches n t 2 := by
  unfold owner
  split_ifs <;> simp_all

/- The actual family owned by sector zero is precisely the set of lattice
placements fitting its corner and straight strip, plus the six-unit outlet,
and touching its own sector at least once. -/
theorem group_zero {n : ℕ} (hn : 4≤n) :
    (layout n hn).group (placements n) 0 =
      (allowed (window n)).filter (fun t => touches n t 0) := by
  ext t
  change (t∈((placements n).filter (fun v => owner n v=0))) ↔ _
  simp only [mem_filter,owner_zero_iff]
  have inside : window n ⊆ frame n := by
    intro p hp
    rcases mem_union.mp hp with h|h <;> exact (mem_filter.mp h).1
  change (t∈allowed (frame n) ∧ touches n t 0 ∧ ¬touches n t 2) ↔
    t∈allowed (window n) ∧ touches n t 0
  simp only [allowed,allowed_iff]
  constructor
  · rintro ⟨⟨hs,g,u,lu,he⟩,h0,hn2⟩
    refine ⟨⟨?_,g,u,lu,he⟩,h0⟩
    have hm : t∈placements n := (allowed_iff _ _).mpr ⟨hs,g,u,lu,he⟩
    obtain ⟨hfind,_⟩ := mem_filter.mp hm
    obtain ⟨a,_,ht⟩ := mem_biUnion.mp hfind
    intro p hp
    obtain ⟨i,hi,_⟩ := zone_unique hn (hs hp)
    fin_cases i
    · exact mem_union_left _ (mem_filter.mpr ⟨hs hp,hi⟩)
    · have cr := crossing01 hn ht hs h0 (show touches n t 1 from ⟨p,hp,hi⟩) p hp
      have hx : perimeterSum n-30≤p.1 := by
        change wedge (perimeterSum n) p.2 (third n p) p.1 at hi
        unfold wedge at hi
        omega
      have hf := (A366704Placement.mem_frame n p).mp (hs hp)
      exact mem_union_right _ ((mem_outlet hn p).mpr ⟨⟨hf.1,hf.2.1,hf.2.2.2.1,hf.2.2.2.2.1⟩,hx,cr.2.2,cr.1⟩)
    · exact False.elim (hn2 ⟨p,hp,hi⟩)
  · rintro ⟨⟨hs,g,u,lu,he⟩,h0⟩
    refine ⟨⟨hs.trans inside,g,u,lu,he⟩,h0,?_⟩
    rintro ⟨p,hp,h2⟩
    have b2 : p∈block n 2 := mem_filter.mpr ⟨inside (hs hp),h2⟩
    rcases mem_union.mp (hs hp) with b0|ho
    · exact Finset.disjoint_left.mp (blocks_disjoint hn (show (0:Fin 3)≠2 by decide)) b0 b2
    · exact Finset.disjoint_left.mp (blocks_disjoint hn (show (1:Fin 3)≠2 by decide)) (outlet_next hn ho) b2

end SphinxSectors
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 SphinxStrips A366704Placement Finset

def rotate (n : ℕ) : Equiv.Perm Point where
  toFun p := (p.2, third n p)
  invFun p := (third n p,p.1)
  left_inv := by rintro ⟨x,y⟩; simp [third] <;> ring
  right_inv := by rintro ⟨x,y⟩; simp [third] <;> ring

theorem rotate_pair (n : ℕ) (p : Point) : rotate n p=(p.2,third n p) := rfl

theorem rot_third (n : ℕ) (p : Point) : third n (rotate n p)=p.1 := by
  rw [rotate_pair]; dsimp [third]; ring

theorem rot_frame (n : ℕ) (p : Point) : rotate n p ∈ frame n ↔ p∈frame n := by
  rw [A366704Placement.mem_frame,A366704Placement.mem_frame]
  obtain ⟨x,y⟩ := p
  rw [rotate_pair]
  dsimp [third,perimeterSum]
  omega

theorem rot_zone (n : ℕ) (p : Point) (i : Fin 3) :
    zone n (rotate n p) i ↔ zone n p (nextZone i) := by
  fin_cases i <;> change wedge _ _ _ _ ↔ wedge _ _ _ _ <;>
    simp only [rot_third] <;> rfl

def rotDir (g : Fin 6 × Bool) : Fin 6 × Bool := (g.1+4,g.2)
def linearRot (p : Point) : Point := (p.2,-p.1-p.2)

theorem rot_orient : ∀ g : Fin 6 × Bool, ∀ p∈sphinx,
    linearRot (orient g p)=orient (rotDir g) p := by decide +kernel

theorem rot_add (n : ℕ) (u v : Point) : rotate n (u+v) = rotate n u+linearRot v := by
  simp only [rotate_pair]
  ext <;> dsimp [third,linearRot] <;> ring

theorem rot_lattice (n : ℕ) {u : Point} (lu : lattice u) : lattice (rotate n u) := by
  rw [rotate_pair]
  dsimp [lattice,third,perimeterSum] at *
  omega

theorem rot_placed (n : ℕ) (g : Fin 6 × Bool) (u : Point) :
    (placed g u).map (rotate n).toEmbedding = placed (rotDir g) (rotate n u) := by
  ext p
  simp only [placed,mem_map,mem_image,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨q,hq,by rw [rot_add,rot_orient _ q hq]⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨u+orient g q,⟨q,hq,rfl⟩,by rw [rot_add,rot_orient _ q hq]⟩

theorem rot_preserves_placement (n : ℕ) {t : Finset Point}
    (ht : t∈((frame n).biUnion copiesAt).filter (fun v => v⊆frame n)) :
    t.map (rotate n).toEmbedding ∈ ((frame n).biUnion copiesAt).filter (fun v => v⊆frame n) := by
  obtain ⟨sub,g,u,lu,rfl⟩ := (allowed_iff _ _).mp ht
  apply (allowed_iff _ _).mpr
  constructor
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    exact (rot_frame _ _).mpr (sub hq)
  · exact ⟨rotDir g,rotate n u,rot_lattice n lu,rot_placed n g u⟩

end SphinxSectors
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 A366704Cut A366704Cycle Finset

def edge (n : ℕ) := perimeterSum n-30

def belt (x : ℤ) (k : ℕ) : Finset Point :=
  (((range (3*k)) ×ˢ (range 12)).image (fun q => (x+(q.1:ℤ),(q.2:ℤ)))).filter
    (fun p => 0<p.2 ∧ p.1%3=p.2%3 ∧ p.1%3≠0)

theorem mem_belt (x : ℤ) (k : ℕ) (p : Point) :
    p∈belt x k ↔ x≤p.1 ∧ p.1<x+3*(k:ℤ) ∧ 0<p.2 ∧ p.2<12 ∧ p.1%3=p.2%3 ∧ p.1%3≠0 := by
  simp only [belt,mem_filter,mem_image,mem_product,mem_range]
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩,hy,hc,hn⟩
    exact ⟨by dsimp; omega,by dsimp; omega,hy,by dsimp; omega,hc,hn⟩
  · rintro ⟨lo,hi,hy,hy',hc,hn⟩
    refine ⟨⟨⟨(p.1-x).toNat,p.2.toNat⟩,⟨by dsimp; omega,by dsimp; omega⟩,?_⟩,hy,hc,hn⟩
    ext <;> dsimp <;> omega

def shift (x : ℤ) : Equiv.Perm Point where
  toFun p := (p.1+x,p.2)
  invFun p := (p.1-x,p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem belt_shift (x y : ℤ) (k : ℕ) (h : y%3=0) :
    (belt x k).map (shift y).toEmbedding = belt (x+y) k := by
  ext p
  obtain ⟨q,rfl⟩ := (shift y).surjective p
  rw [mem_map_equiv (f:=(shift y)),Equiv.symm_apply_apply,mem_belt,mem_belt]
  change _ ↔ x+y≤q.1+y ∧ q.1+y<x+y+3*(k:ℤ) ∧ _
  simp only [shift,Equiv.coe_fn_mk] 
  omega

theorem belt_append (x : ℤ) (a b : ℕ) :
    belt x (a+b) = belt x a ∪ belt (x+3*(a:ℤ)) b := by
  ext p
  simp only [mem_union,mem_belt,Nat.cast_add]
  omega

theorem belt_disjoint (x y : ℤ) (a b : ℕ) (h : x+3*(a:ℤ)≤y) : Disjoint (belt x a) (belt y b) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  rw [mem_belt] at hp hq
  omega

theorem outlet_belt {n : ℕ} (hn : 4≤n) : outlet n=belt (edge n) 2 := by
  ext p
  simp only [mem_outlet hn,mem_belt,axial,grid,edge,perimeterSum]
  norm_num
  omega

def corner := block 4 0

theorem mem_corner (p : Point) : p∈corner ↔ core p := by
  rw [corner,block_zero_iff (by decide : 4≤4)]
  norm_num [axial,perimeterSum] <;> omega

theorem block_belt {n : ℕ} (hn : 4≤n) :
    block n 0=corner ∪ belt 18 (n-4) := by
  ext p
  rw [block_zero_iff hn,mem_union,mem_corner,mem_belt]
  apply or_congr Iff.rfl
  simp only [axial,grid,perimeterSum,Nat.cast_sub hn,Nat.cast_ofNat]
  omega

theorem corner_disjoint (x : ℤ) (k : ℕ) (hx : 18≤x) : Disjoint corner (belt x k) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  rw [mem_corner] at hp
  rw [mem_belt] at hq
  unfold core at hp
  omega

def incoming : Equiv.Perm Point where
  toFun p := (p.2,30-p.1-p.2)
  invFun p := (30-p.2-p.1,p.1)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring

theorem incoming_corner : (belt 0 2).map incoming.toEmbedding ⊆ corner := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
  rw [mem_belt] at hq
  rw [mem_corner]
  simp only [incoming,Equiv.toEmbedding_apply,Equiv.coe_fn_mk,core,grid]
  omega

theorem shift_input (n : ℕ) :
    (shift (edge n)).toEmbedding.trans (rotate n).toEmbedding = incoming.toEmbedding := by
  apply Function.Embedding.ext
  intro p
  change (p.2,perimeterSum n-(p.1+edge n)-p.2)=(p.2,30-p.1-p.2)
  unfold edge
  congr 1
  ring

end SphinxSectors
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 A366704Cut A366704Transfer A366704Placement Finset

def run (B I O : Finset Point) := choices (allowed (B∪O)) B I O

theorem allowed_mono {X Y : Finset Point} (sub : X⊆Y) : allowed X ⊆ allowed Y := by
  intro t ht
  obtain ⟨hs,loc⟩ := (allowed_iff X t).mp ht
  exact (allowed_iff Y t).mpr ⟨hs.trans sub,loc⟩

theorem choices_local {B I O A : Finset Point} (sub : B∪O⊆A) :
    choices (allowed A) B I O=run B I O := by
  ext S
  simp only [run,mem_choices]
  constructor
  · rintro ⟨sel,sep,dis,eqn⟩
    refine ⟨?_,sep,dis,eqn⟩
    intro t ht
    obtain ⟨tile,hit⟩ := mem_filter.mp (sel ht)
    apply mem_filter.mpr
    refine ⟨(allowed_iff _ _).mpr ⟨?_,((allowed_iff _ _).mp tile).2⟩,hit⟩
    intro p hp
    rw [← eqn]
    exact mem_union_right _ (mem_occ.mpr ⟨t,ht,hp⟩)
  · rintro ⟨sel,sep,dis,eqn⟩
    refine ⟨?_,sep,dis,eqn⟩
    intro t ht
    obtain ⟨tile,hit⟩ := mem_filter.mp (sel ht)
    exact mem_filter.mpr ⟨allowed_mono sub tile,hit⟩

theorem run_append (B D I O : Finset Point) (dis : Disjoint B (D∪O)) :
    (run (B∪D) I O).card =
      ∑ J : ↥(D∪O).powerset, (run B I J.val).card * (run D J.val O).card := by
  unfold run
  rw [compose_count _ _ _ _ _ dis]
  apply sum_congr rfl
  intro J _
  have jd : J.val⊆D∪O := mem_powerset.mp J.property
  have left : B∪J.val⊆(B∪D)∪O := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact mem_union_left _ (mem_union_left _ h)
    · rcases mem_union.mp (jd h) with h|h
      · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_right _ h
  have right : D∪O ⊆ (B∪D)∪O := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h
  rw [choices_local left,choices_local right]
  rfl

theorem input_subset {B I O : Finset Point} {S} (h : S∈run B I O) : I⊆B∪O := by
  rw [← (mem_choices.mp h).2.2.2]
  exact subset_union_left

end SphinxSectors
end

section
namespace A366704CornerCoords
open Finset OMA.S_oeis_a366704 A366704Bits A366704Cut A366704Transfer A366704Embed
open SphinxSectors

set_option maxRecDepth 32768 in
def cell (j : ℕ) : Point := if j<96 then SphinxCornerShapes.points[j]! else (-(j:ℤ),0)

set_option maxRecDepth 32768 in
private theorem lookup : ∀ j : Fin 96, SphinxCornerShapes.slot (cell j.val)=j.val ∧
    0<(cell j.val).2 := by decide +kernel

set_option maxRecDepth 32768 in
theorem cell_inj : Function.Injective cell := by
  intro a b e
  by_cases ha : a<96
  · have aa := lookup ⟨a,ha⟩
    by_cases hb : b<96
    · have bb := lookup ⟨b,hb⟩
      exact aa.1.symm.trans ((congrArg SphinxCornerShapes.slot e).trans bb.1)
    · rw [e] at aa
      simp [cell,hb] at aa
  · by_cases hb : b<96
    · have bb := lookup ⟨b,hb⟩
      rw [←e] at bb
      simp [cell,ha] at bb
    · have eqn := congrArg Prod.fst e
      simp [cell,ha,hb] at eqn
      exact eqn

set_option maxRecDepth 32768 in
def addr : ℕ ↪ Point := ⟨cell,cell_inj⟩

set_option maxRecDepth 32768 in
private theorem roundtrip : ∀ p∈SphinxCornerShapes.region, cell (SphinxCornerShapes.slot p)=p := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem decode_shape {t : Finset Point} (ht : t⊆SphinxCornerShapes.region) :
    (bits (SphinxCornerShapes.mask t)).map addr=t := by
  have unique : Set.InjOn SphinxCornerShapes.slot (t : Set Point) := by
    intro a ha b hb eqn
    exact (roundtrip a (ht ha)).symm.trans ((congrArg cell eqn).trans (roundtrip b (ht hb)))
  have sums : SphinxCornerShapes.mask t=∑ j∈t.image SphinxCornerShapes.slot, 2^j :=
    (sum_image unique).symm
  rw [sums]
  simp only [bits,Finset.equivBitIndices_apply,Finset.toFinset_bitIndices_sum_two_pow]
  ext p
  constructor
  · intro hp
    obtain ⟨_,hj,rfl⟩ := mem_map.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    change cell (SphinxCornerShapes.slot q) ∈ t
    rw [roundtrip q (ht hq)]
    exact hq
  · intro hp
    exact mem_map.mpr ⟨_,mem_image.mpr ⟨p,hp,rfl⟩,roundtrip p (ht hp)⟩

set_option maxRecDepth 32768 in
theorem region_eq : SphinxCornerShapes.region=corner∪belt 18 2 := by
  ext p
  simp only [SphinxCornerShapes.mem_region,SphinxCornerShapes.legal,mem_union,mem_corner,mem_belt,
    SphinxSectors.core,grid]
  norm_num
  omega

set_option maxRecDepth 32768 in
theorem core_eq : SphinxCornerShapes.core=corner := by
  ext p
  simp only [SphinxCornerShapes.core,mem_filter,SphinxCornerShapes.mem_region,
    SphinxCornerShapes.legal,mem_corner,SphinxSectors.core,grid]
  omega

set_option maxRecDepth 32768 in
theorem core_indices : (range 80).map addr=corner := by
  rw [←core_eq]
  decide +kernel

set_option maxRecDepth 32768 in
def candidates := near (allowed SphinxCornerShapes.region) corner

set_option maxRecDepth 32768 in
theorem encoded_catalog : candidates.image SphinxCornerShapes.mask=SphinxCornerData.catalog.toFinset := by
  ext m
  rw [←SphinxCornerShapes.physical_catalog,SphinxCornerShapes.registered_iff,mem_image]
  constructor
  · rintro ⟨t,ht,hm⟩
    obtain ⟨pool,hit⟩ := mem_filter.mp ht
    obtain ⟨found,sub⟩ := mem_filter.mp pool
    obtain ⟨a,ha,ht⟩ := mem_biUnion.mp found
    obtain ⟨p,hp,hc⟩ := Finset.not_disjoint_iff.mp hit
    rw [mem_corner] at hc
    exact ⟨a,ha,t,ht,sub,⟨p,hp,hc.2.1⟩,hm⟩
  · rintro ⟨a,ha,t,ht,sub,⟨p,hp,hx⟩,hm⟩
    have hc : p∈corner := by
      rw [←core_eq]
      exact mem_filter.mpr ⟨sub hp,hx⟩
    exact ⟨t,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,ha,ht⟩,sub⟩,
      Finset.not_disjoint_iff.mpr ⟨p,hp,hc⟩⟩,hm⟩

set_option maxRecDepth 32768 in
theorem decoded_catalog :
    (SphinxCornerData.catalog.toFinset.image SphinxMasks.indices).map (lift addr)=candidates := by
  rw [← encoded_catalog,map_eq_image]
  ext t
  constructor
  · rintro h
    obtain ⟨_,hx,rfl⟩ := mem_image.mp h
    obtain ⟨_,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
    have q := decode_shape (mem_filter.mp (mem_filter.mp hs).1).2
    change (SphinxMasks.indices (SphinxCornerShapes.mask s)).map addr ∈ candidates
    rw [show (SphinxMasks.indices (SphinxCornerShapes.mask s)).map addr=s from q]
    exact hs
  · intro h
    refine mem_image.mpr ⟨_,mem_image.mpr ⟨_,mem_image.mpr ⟨t,h,rfl⟩,rfl⟩,?_⟩
    exact decode_shape (mem_filter.mp (mem_filter.mp h).1).2

end A366704CornerCoords
end

section
namespace A366704Transfer
open Finset A366704Cut A366704Search
variable {α : Type*} [DecidableEq α]

def newTiles (T : Finset (Finset α)) (I : Finset α) (p : α) :=
  T.filter (fun t => p∈t ∧ Disjoint t I)

theorem choices_empty {T : Finset (Finset α)} {B I O : Finset α} (bad : ¬I⊆B∪O) :
    choices T B I O = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro S h
  apply bad
  rw [← (mem_choices.mp h).2.2.2]
  exact subset_union_left

/- Branch on the tile at a required, initially free cell. This is the recursion
used by the bit-mask strip enumerator; tiles extending past the requested
output automatically have zero continuations. -/
theorem advance_step (T : Finset (Finset α)) (B I O : Finset α) (p : α)
    (hp : p∈B) (free : p∉I) : (choices T B I O).card =
    ∑ t ∈ newTiles T I p, (choices T B (I∪t) O).card := by
  by_cases valid : I⊆B∪O
  · rw [choices_eq valid]
    have hp' : p∈(B∪O)\I := mem_sdiff.mpr ⟨mem_union_left _ hp,free⟩
    rw [search_count _ _ _ hp']
    let R := (B∪O)\I
    let C := candidates (near T B) R p
    change (∑ t : ↥C, (solutions (near T B) (R\t.val)).card) = _
    rw [C.sum_coe_sort (fun t => (solutions (near T B) (R\t)).card)]
    have sub : C⊆newTiles T I p := by
      intro t ht
      obtain ⟨ht,hp1,fit⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(mem_filter.mp ht).1,hp1, Finset.disjoint_left.mpr
        (fun _ hx => (mem_sdiff.mp (fit hx)).2)⟩
    calc
      _ = ∑ t ∈ C, (choices T B (I∪t) O).card := by
        apply sum_congr rfl
        intro t ht
        have hfit := (mem_filter.mp ht).2.2
        have wt : t⊆B∪O := fun _ hx => (mem_sdiff.mp (hfit hx)).1
        rw [choices_eq (union_subset valid wt)]
        have d : R\t = (B∪O)\(I∪t) := by
          ext x
          simp only [R,mem_sdiff,mem_union,not_or]
          exact and_assoc
        rw [d]
      _ = _ := by
        apply sum_subset sub
        intro t ht hbad
        obtain ⟨tile,hpt,dis⟩ := mem_filter.mp ht
        have bad : ¬ I∪t⊆B∪O := by
          intro h
          apply hbad
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨tile, Finset.not_disjoint_iff.mpr ⟨p,hpt,hp⟩⟩,hpt,?_⟩
          intro x hx
          exact mem_sdiff.mpr ⟨h (mem_union_right _ hx),fun hi => Finset.disjoint_left.mp dis hx hi⟩
        simp [choices_empty bad]
  · rw [choices_empty valid,card_empty]
    symm
    apply sum_eq_zero
    intro t _
    have bad : ¬I∪t⊆B∪O := fun h => valid (subset_union_left.trans h)
    simp [choices_empty bad]

/- When all required cells are occupied, the empty family is the only
possible continuation and it records precisely the incoming overhang. -/
theorem advance_done (T : Finset (Finset α)) (B I O : Finset α) (covered : B⊆I)
    (dis : Disjoint O B) : (choices T B I O).card=if O=I\B then 1 else 0 := by
  have empty_of (S : Finset (Finset α)) (h : S∈choices T B I O) : S=∅ := by
    obtain ⟨sel,_,free,_⟩ := mem_choices.mp h
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨p,hp,hb⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp (sel ht)).2
    exact Finset.disjoint_left.mp free (covered hb) (mem_occ.mpr ⟨t,ht,hp⟩)
  have iff' : ∅∈choices T B I O ↔ O=I\B := by
    have base : ∅∈choices T B I O ↔ I=B∪O := by simp [mem_choices,occupied,Separate]
    rw [base]
    constructor
    · intro eqn
      rw [eqn]
      ext x
      simp only [mem_sdiff,mem_union]
      have h (v : x∈O) : x∉B := fun u => Finset.disjoint_left.mp dis v u
      tauto
    · rintro rfl
      exact (union_sdiff_of_subset covered).symm
  split_ifs with h
  · have e : choices T B I O={∅} := by
      ext S
      exact ⟨fun hs => mem_singleton.mpr (empty_of _ hs),
        fun hs => (mem_singleton.mp hs) ▸ iff'.mpr h⟩
    simp [e]
  · have e : choices T B I O=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hs
      exact h (iff'.mp (empty_of _ hs ▸ hs))
    simp [e]

end A366704Transfer
end

section
namespace A366704MaskRec
open Finset A366704Bits A366704Cut A366704Transfer

def active (tiles : List ℕ) (mask p : ℕ) :=
  tiles.filter (fun t => t.testBit p && (mask &&& t == 0))

def advance (tiles : List ℕ) (width fuel mask : ℕ) : List ℕ :=
  match fuel with
  | 0 => match (List.range width).find? (fun j => !mask.testBit j) with
    | none => [mask >>> width]
    | some _ => []
  | k+1 => match (List.range width).find? (fun j => !mask.testBit j) with
    | none => [mask >>> width]
    | some p => (active tiles mask p).flatMap (fun t => advance tiles width k (mask ||| t))
termination_by structural fuel

def tileSets (tiles : List ℕ) := tiles.toFinset.map bits.toEmbedding

theorem active_set (tiles : List ℕ) (mask p : ℕ) :
    (active tiles mask p).toFinset.map bits.toEmbedding = newTiles (tileSets tiles) (bits mask) p := by
  ext t
  obtain ⟨m,rfl⟩ := bits.surjective t
  change bits.toEmbedding m ∈ (active tiles mask p).toFinset.map bits.toEmbedding ↔
    bits.toEmbedding m ∈ newTiles (tileSets tiles) (bits mask) p
  rw [mem_map' bits.toEmbedding]
  simp only [newTiles,tileSets,mem_filter,List.mem_toFinset,active,List.mem_filter,
    Bool.and_eq_true,beq_iff_eq,Equiv.toEmbedding_apply,mem_bits]
  rw [disjoint_comm,bits_disjoint]
  have adj : bits m∈tiles.toFinset.map bits.toEmbedding ↔ m∈tiles :=
    (mem_map' bits.toEmbedding (a:=m)).trans List.mem_toFinset
  rw [adj]

private theorem list_sum {l : List ℕ} (h : l.Nodup) (f : ℕ → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp h
    simp [hx,ih hl]

/- Multiplicity of a mask in the actual recursive output is the exact number
of unordered disjoint choices giving that overhang. -/
theorem advance_correct (tiles : List ℕ) (nodup : tiles.Nodup) (width fuel : ℕ) :
    ∀ mask o, ((range width)\bits mask).card ≤ fuel →
    (advance tiles width fuel mask).count o =
      (choices (tileSets tiles) (range width) (bits mask) ((bits o).map (up width))).card := by
  intro mask o size
  cases hf : (List.range width).find? (fun j => !mask.testBit j) with
  | none =>
    have covered : range width ⊆ bits mask := by
      intro p hp
      have v := (List.find?_eq_none.mp hf) p (List.mem_range.mpr (mem_range.mp hp))
      simpa using v
    rw [advance_done _ _ _ _ covered (out_disjoint width o)]
    simp only [same_output]
    have eqif : (if mask >>> width == o then 1 else 0)=(if o=mask >>> width then 1 else 0) := by
      by_cases h : o=mask >>> width
      · rw [h]; simp
      · simp only [beq_iff_eq, if_neg (Ne.symm h), if_neg h]
    cases fuel <;> rw [advance,hf,List.count_singleton] <;> exact eqif
  | some p =>
    have hp := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have free : p∉bits mask := by
      have v := List.find?_some hf
      simpa using v
    have hpB := mem_range.mpr hp
    have hfree : p∈range width\bits mask := mem_sdiff.mpr ⟨hpB,free⟩
    cases fuel with
    | zero =>
      have empty := card_eq_zero.mp (Nat.le_zero.mp size)
      rw [empty] at hfree
      exact (notMem_empty _ hfree).elim
    | succ k =>
      rw [advance_step _ _ _ _ p hpB free,← active_set]
      rw [Finset.sum_map]
      rw [advance,hf,List.count_flatMap]
      have uniq : (active tiles mask p).Nodup := nodup.filter _
      rw [list_sum uniq (List.count o ∘ fun t => advance tiles width k (mask ||| t))]
      apply sum_congr rfl
      intro t ht
      obtain ⟨_,test⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht)
      simp only [Bool.and_eq_true] at test
      have pbit : p∈bits t := (mem_bits _ _).mpr test.1
      have drop := strict_gain (range width) (bits mask) (bits t) hpB free pbit
      have ih := advance_correct tiles nodup width k (mask ||| t) o
      rw [bits_union] at ih
      exact ih (by omega)
termination_by fuel

end A366704MaskRec
end

section
namespace A366704Coordinates
open OMA.S_oeis_a366704 A366704Bits Finset

/- Eight cells per column, in the bit order used by the straight-strip table. -/
def coordinate (dx : ℤ) (i : ℕ) : Point :=
  (dx + (3*(i/8)+i%2+1 : ℕ), (3*(i%8/2)+i%2+1 : ℕ))

theorem coordinate_inj (dx : ℤ) : Function.Injective (coordinate dx) := by
  intro i j h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  simp only [coordinate, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at x y
  omega

def embed (dx : ℤ) : ℕ ↪ Point := ⟨coordinate dx,coordinate_inj dx⟩

theorem next_coord (dx : ℤ) (j : ℕ) : coordinate dx (8+j)=coordinate (dx+3) j := by
  ext <;> simp only [coordinate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] <;> omega

theorem next_embed (dx : ℤ) : (up 8).trans (embed dx) = embed (dx+3) := by
  apply Function.Embedding.ext
  exact next_coord dx

def window (dx : ℤ) (width : ℕ) := (range (8*width)).image (coordinate dx)

def encode (dx : ℤ) (width : ℕ) (t : Finset Point) : ℕ :=
  ((range (8*width)).filter fun i => coordinate dx i∈t).sum fun i => 2^i

theorem window_map (dx : ℤ) (width : ℕ) : window dx width=(range (8*width)).map (embed dx) := by
  exact (Finset.map_eq_image (embed dx) (range (8*width))).symm

theorem bits_encode (dx : ℤ) (w : ℕ) (t : Finset Point) : bits (encode dx w t) =
    (range (8*w)).filter fun i => coordinate dx i ∈ t := by
  simp only [bits,Finset.equivBitIndices_apply,encode,Finset.toFinset_bitIndices_sum_two_pow]

theorem decode_encode {dx : ℤ} {w : ℕ} {t : Finset Point} (ht : t⊆window dx w) :
    (bits (encode dx w t)).map (embed dx)=t := by
  rw [bits_encode]
  ext p
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hi).2
  · intro hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (ht hp)
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hp⟩,rfl⟩

/- Decoding the enumerator's finite list recovers the full geometric
placement family, including the coordinate of every one of its six cells. -/
theorem decode_catalog {dx : ℤ} {w : ℕ} (T : Finset (Finset Point))
    (fit : ∀ t∈T,t⊆window dx w) :
    ((T.image (encode dx w)).map bits.toEmbedding).image (fun t => t.map (embed dx)) = T := by
  ext t
  constructor
  · intro h
    obtain ⟨_,ht,rfl⟩ := mem_image.mp h
    obtain ⟨_,hm,rfl⟩ := mem_map.mp ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
    exact (decode_encode (fit s hs)).symm ▸ hs
  · intro h
    refine mem_image.mpr ⟨_,mem_map.mpr ⟨_,mem_image.mpr ⟨t,h,rfl⟩,rfl⟩,?_⟩
    exact decode_encode (fit t h)

end A366704Coordinates
end

section
namespace A366704StripBridge
open Finset OMA.S_oeis_a366704 A366704Bits A366704Coordinates A366704MaskRec A366704Transfer

/- Input and output masks are decoded on adjacent vertical cuts, in the same
bit order as the registered lattice placement calculation. The list count
therefore computes a cardinality of unordered families of actual six-cell
geometric tiles. -/
theorem exact_column (dx : ℤ) (T : Finset (Finset Point)) (tiles : List ℕ)
    (nodup : tiles.Nodup) (complete : tiles.toFinset=T.image (encode dx 3))
    (fit : ∀ t∈T, t⊆window dx 3) (mask o : ℕ) :
    (advance tiles 8 8 mask).count o =
      (choices T (window dx 1) ((bits mask).map (embed dx)) ((bits o).map (embed (dx+3)))).card := by
  have bound : ((range 8) \ bits mask).card ≤ 8 :=
    (Finset.card_le_card sdiff_subset).trans_eq (card_range _)
  have h := advance_correct tiles nodup 8 8 mask o bound
  have dec : (tileSets tiles).map (A366704Embed.lift (embed dx)) = T := by
    rw [tileSets,complete,Finset.map_eq_image]
    exact decode_catalog T fit
  have eqn := A366704Embed.choices_map (embed dx) (tileSets tiles) (range 8) (bits mask)
    ((bits o).map (up 8))
  rw [dec,map_map,next_embed] at eqn
  rw [window_map]
  change _ = (choices T ((range 8).map (embed dx)) _ _).card
  rw [eqn,card_map]
  exact h

end A366704StripBridge
end

section
namespace SphinxStrip
def starts : List ℕ := [287, 1055, 1148, 4220, 15880, 15904, 63520, 63616, 66311, 67100, 67331, 67352, 265244, 268400, 269324, 269408, 407584, 790024, 920584, 923680, 1060976, 1077296, 1630336, 3160096, 3682336, 3694720, 12640384, 14729344]

def crosses : List ℕ := [66311, 67100, 67331, 67352, 73472, 265244, 268400, 269324, 269408, 270080, 293888, 407584, 790024, 920584, 923680, 1060976, 1077296, 1080320, 1630336, 3160096, 3682336, 3694720, 4065280, 4071424, 12640384, 14729344, 16261120, 16285696, 16975616, 17177600, 17236736, 17242112, 67902464, 68710400, 68946944, 68968448, 104341504, 202246144, 235669504, 236462080, 271609856, 275787776, 417366016, 808984576, 942678016, 945848320, 3235938304, 3770712064]

end SphinxStrip
end

section
namespace SphinxStrip
open OMA.S_oeis_a366704 SphinxSparse SphinxModel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def advance (fuel mask : ℕ) : List ℕ :=
  match fuel with
  | 0 => if mask % 256 == 255 then [mask >>> 8] else []
  | n+1 =>
    match (List.range 8).find? (fun j => !mask.testBit j) with
    | none => [mask >>> 8]
    | some i => (starts.filter fun t => t.testBit i && (mask &&& t == 0)).flatMap
        fun t => advance n (mask ||| t)
termination_by structural fuel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inputMask (s : State 343) : ℕ := masks.getD s.val 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rowMasks (i : State 343) : List ℕ :=
  (M i).flatMap fun e => List.replicate e.2 (inputMask e.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_one_column : (List.finRange 343).all (fun i =>
    decide (List.insertionSort (· ≤ ·) (advance 8 (inputMask i)) = List.insertionSort (· ≤ ·) (rowMasks i))) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem one_column (i : State 343) :
    List.insertionSort (· ≤ ·) (advance 8 (inputMask i))=List.insertionSort (· ≤ ·) (rowMasks i) := by
  simpa only [List.all_eq_true,decide_eq_true_eq] using
    (show _ from (List.all_eq_true.mp all_one_column) i (List.mem_finRange i))

end SphinxStrip
end

section
namespace A366704Table
private theorem low_full (m : ℕ) : (List.range 8).find? (fun j => !m.testBit j)=none ↔
    m%256=255 := by
  have low (i : Fin 8) : (m%256).testBit i.val=m.testBit i.val := by
    rw [show 256=2^8 by rfl,Nat.testBit_mod_two_pow]
    simp [i.isLt]
  have checked : ∀ a : Fin 256, (∀ i : Fin 8, a.val.testBit i.val=true) ↔ a.val=255 := by
    decide +kernel
  rw [← checked ⟨m%256,Nat.mod_lt _ (by decide)⟩]
  simp only [low,List.find?_eq_none,List.mem_range,Bool.not_eq_true,Bool.not_eq_false']
  constructor
  · intro h i
    simpa using h i.val i.isLt
  · intro h i hi
    simpa using h ⟨i,hi⟩

theorem advance_eq (fuel : ℕ) : ∀ m,
    A366704MaskRec.advance SphinxStrip.starts 8 fuel m=SphinxStrip.advance fuel m := by
  induction fuel with
  | zero =>
    intro m
    rw [A366704MaskRec.advance,SphinxStrip.advance]
    cases hf : (List.range 8).find? (fun j => !m.testBit j) with
    | none => simp [(low_full m).mp hf]
    | some j =>
      have h : m%256≠255 := fun e => by simpa [hf] using (low_full m).mpr e
      simp [h]
  | succ k ih =>
    intro m
    rw [A366704MaskRec.advance,SphinxStrip.advance]
    cases (List.range 8).find? (fun j => !m.testBit j) <;>
      simp only [A366704MaskRec.active,ih]

end A366704Table
end

section
namespace SphinxStrip
open OMA.S_oeis_a366704 SphinxSparse SphinxModel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def coordinate (dx : ℤ) (i : ℕ) : Point :=
  (dx + (3*(i/8)+i%2+1 : ℕ), (3*(i%8/2)+i%2+1 : ℕ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def window (dx : ℤ) (width : ℕ) := (Finset.range (8*width)).image (coordinate dx)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tiles (region : Finset Point) :=
  (region.biUnion copiesAt).filter fun t => t⊆region

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def encode (dx : ℤ) (width : ℕ) (tile : Finset Point) : ℕ :=
  ((Finset.range (8*width)).filter fun i => coordinate dx i ∈ tile).sum fun i => 2^i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def startsRegion := ((tiles (window 0 3)).filter fun t =>
  ∃ p ∈ t, p.1 < 3).image (encode 0 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def crossesRegion := ((tiles (window (-6) 4)).filter fun t =>
  (∃ p ∈ t, p.1 < 0) ∧ ∃ p ∈ t, 0 < p.1).image (encode (-6) 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem starts_complete : starts.toFinset=startsRegion := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem crosses_complete : crosses.toFinset=crossesRegion := by decide

end SphinxStrip
end

section
namespace A366704Table
open Finset OMA.S_oeis_a366704 A366704Bits A366704Coordinates A366704Transfer
open SphinxSparse

def catalog := (SphinxStrip.tiles (SphinxStrip.window 0 3)).filter fun t => ∃ p ∈ t,p.1<3

/- Each multiplicity in the 343-state straight-strip table is the exact
number of unordered registered tile sets with these two boundary masks. -/
theorem row_exact (i : State 343) (o : ℕ) :
    (SphinxStrip.rowMasks i).count o =
    (choices catalog (window 0 1) ((bits (SphinxStrip.inputMask i)).map (embed 0))
      ((bits o).map (embed 3))).card := by
  have h := A366704StripBridge.exact_column 0 catalog SphinxStrip.starts
    (by decide) SphinxStrip.starts_complete (fun t ht => (mem_filter.mp (mem_filter.mp ht).1).2)
    (SphinxStrip.inputMask i) o
  rw [advance_eq] at h
  have row := congrArg (List.count o) (SphinxStrip.one_column i)
  rw [(List.perm_insertionSort _ _).count_eq,(List.perm_insertionSort _ _).count_eq] at row
  exact row.symm.trans h

end A366704Table
end

section
namespace A366704Transfer
open Finset A366704Cut
variable {α : Type*} [DecidableEq α]

theorem initial_fits {T S : Finset (Finset α)} {B I O : Finset α}
    (h : S∈choices T B I O) : I⊆B∪O := by
  rw [← (mem_choices.mp h).2.2.2]
  exact subset_union_left

theorem output_fits {T S : Finset (Finset α)} {B I O K : Finset α}
    (h : S∈choices T B I O) (dis : Disjoint O B) (hi : I⊆B∪K)
    (ht : ∀ t∈near T B, t⊆B∪K) : O⊆K := by
  intro x hx
  have nx : x∉B := fun hB => Finset.disjoint_left.mp dis hx hB
  have f := mem_choices.mp h
  have all : x∈I∪occupied S := f.2.2.2 ▸ mem_union_right B hx
  rcases mem_union.mp all with hI|hS
  · exact (mem_union.mp (hi hI)).resolve_left nx
  · obtain ⟨t,hs,hp⟩ := mem_occ.mp hS
    exact (mem_union.mp (ht t (f.1 hs) hp)).resolve_left nx

/- Every boundary state in the composition may be restricted to the physical
collar K, including states with zero legal continuations. -/
theorem compose_collar (T : Finset (Finset α)) (B D I O K : Finset α)
    (hd : Disjoint B (D∪O)) (hi : I⊆B∪K)
    (ht : ∀ t∈near T B, t⊆B∪K) :
    (choices T (B∪D) I O).card = ∑ J ∈ K.powerset,
      (choices T B I J).card * (choices T D J O).card := by
  rw [compose_count _ _ _ _ _ hd, (D∪O).powerset.sum_coe_sort
    (fun J : Finset α => (choices T B I J).card * (choices T D J O).card)]
  let f (J : Finset α) := (choices T B I J).card * (choices T D J O).card
  change ∑ J ∈ (D∪O).powerset, f J = ∑ J ∈ K.powerset, f J
  let H := (D∪O).powerset ∩ K.powerset
  have left : ∑ J ∈ H, f J = ∑ J ∈ (D∪O).powerset, f J := by
    apply sum_subset inter_subset_left
    intro J hJ outside
    have jsub := mem_powerset.mp hJ
    have dj : Disjoint J B := hd.symm.mono_left jsub
    have zero : choices T B I J=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact outside (mem_inter.mpr ⟨hJ,mem_powerset.mpr (output_fits hs dj hi ht)⟩)
    simp [f,zero]
  have right : ∑ J ∈ H, f J = ∑ J ∈ K.powerset, f J := by
    apply sum_subset inter_subset_right
    intro J hJ outside
    have zero : choices T D J O=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact outside (mem_inter.mpr ⟨mem_powerset.mpr (initial_fits hs),hJ⟩)
    simp [f,zero]
  exact left.symm.trans right

theorem choices_of_near {T T' : Finset (Finset α)} {B I O : Finset α}
    (h : near T B=near T' B) : choices T B I O = choices T' B I O := by
  unfold choices
  rw [h]

end A366704Transfer
end

section
namespace A366704RegisteredColumn
open Finset OMA.S_oeis_a366704 SphinxSectors A366704Table A366704Bits A366704Coordinates
open A366704Cut A366704Transfer SphinxSparse

set_option maxRecDepth 16384 in
private theorem win1 : A366704Coordinates.window 0 1=belt 0 1 := by decide +kernel
set_option maxRecDepth 16384 in
private theorem win2 : A366704Coordinates.window 0 2=belt 0 2 := by decide +kernel
set_option maxRecDepth 16384 in
private theorem win3 : A366704Coordinates.window 0 3=belt 0 3 := by decide +kernel

set_option maxRecDepth 16384 in
theorem catalog_eq : catalog=near (allowed (belt 0 3)) (belt 0 1) := by
  unfold catalog
  rw [show SphinxStrip.tiles (SphinxStrip.window 0 3) = allowed (belt 0 3) from
    congrArg allowed win3]
  ext t
  simp only [near,mem_filter]
  apply and_congr_right
  intro ht
  have sub := (A366704Placement.allowed_iff _ _).mp ht |>.1
  rw [Finset.not_disjoint_iff]
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  have h := (mem_belt _ _ _).mp (sub hp)
  rw [mem_belt]
  norm_num at h ⊢
  omega

set_option maxRecDepth 16384 in
theorem legal (i : State 343) : (bits (SphinxStrip.inputMask i)).map (embed 0) ⊆ belt 0 2 := by
  have bound : ∀ i : State 343, SphinxStrip.inputMask i < 2^16 := by decide +kernel
  rw [← win2,window_map]
  apply map_subset_map.mpr
  intro j hj
  have upper := bound i
  have b := Nat.ge_two_pow_of_testBit ((mem_bits _ _).mp hj)
  have lt16 : j<16 := by
    by_contra! h
    have pow : 2^16 ≤ 2^j := Nat.pow_le_pow_right (by decide) h
    omega
  exact mem_range.mpr lt16

set_option maxRecDepth 16384 in
def mask (i : State 343) : ↥(belt 0 2).powerset :=
  ⟨(bits (SphinxStrip.inputMask i)).map (embed 0),mem_powerset.mpr (legal i)⟩

set_option maxRecDepth 16384 in
theorem code_inj : Function.Injective SphinxStrip.inputMask := by
  have h : StrictMono SphinxStrip.inputMask := Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  exact h.injective

set_option maxRecDepth 16384 in
theorem tally_eq (i j : State 343) : (SphinxStrip.rowMasks i).count (SphinxStrip.inputMask j)=
    (mat SphinxModel.M) i j := by
  unfold SphinxStrip.rowMasks mat tally
  rw [List.count_flatMap]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply,List.count_replicate,beq_iff_eq,code_inj.eq_iff]

set_option maxRecDepth 16384 in
theorem exact_run (i : State 343) (v : ↥(belt 0 2).powerset) :
    (run (belt 0 1) (mask i).val (v.val.map (shift 3).toEmbedding)).card =
      (SphinxStrip.rowMasks i).count (encode 0 2 v.val) := by
  have within : v.val ⊆ A366704Coordinates.window 0 2 := by rw [win2]; exact mem_powerset.mp v.property
  have de := decode_encode within
  have sh : (embed 0).trans (shift 3).toEmbedding=embed 3 := by
    apply Function.Embedding.ext
    intro j
    ext <;> simp [embed,coordinate,shift,add_comm]
  have out : (bits (encode 0 2 v.val)).map (embed 3) = v.val.map (shift 3).toEmbedding := by
    have q := congrArg (fun t : Finset Point => t.map (shift 3).toEmbedding) de
    simpa only [map_map,sh] using q
  have e := row_exact i (encode 0 2 v.val)
  rw [win1,out,catalog_eq] at e
  have idnear (T : Finset (Finset Point)) (B : Finset Point) : near (near T B) B = near T B := by
    ext t
    simp [near]
  rw [choices_of_near (idnear _ _)] at e
  have sub : (belt 0 1)∪(v.val.map (shift 3).toEmbedding) ⊆ belt 0 3 := by
    have hu : v.val.map (shift 3).toEmbedding ⊆ (belt 0 2).map (shift 3).toEmbedding :=
      map_subset_map.mpr (mem_powerset.mp v.property)
    rw [belt_shift 0 3 2 (by decide)] at hu
    calc
      _ ⊆ belt 0 1 ∪ belt 3 2 := union_subset_union_right (by simpa using hu)
      _ = belt 0 3 := (belt_append 0 1 2).symm
  rw [SphinxSectors.choices_local sub] at e
  exact e.symm

set_option maxRecDepth 16384 in
theorem registered_M (i j : State 343) :
    (run (belt 0 1) (mask i).val ((mask j).val.map (shift 3).toEmbedding)).card = mat SphinxModel.M i j := by
  rw [exact_run,← tally_eq]
  apply congrArg (fun z => (SphinxStrip.rowMasks i).count z)
  apply bits.injective
  have within : (mask j).val⊆A366704Coordinates.window 0 2 := by rw [win2]; exact legal j
  exact (map_injective (embed 0)) (decode_encode within)

end A366704RegisteredColumn
end

section
namespace SphinxWeightedRows
open SphinxModel SphinxSparse SphinxMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def code (s : State 343) := masks.getD s.val 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem increasing : masks.toList.IsChain (· < ·) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code_injective : Function.Injective code := by
  intro a b eqn
  have hn : masks.toList.Nodup := (List.isChain_iff_pairwise.mp increasing).nodup
  have get_eq (i : State 343) : masks.toList[i.val]'(by change i.val < 343; exact i.isLt) = code i := by
    have hi : i.val < masks.size := i.isLt
    simp [code,Array.getD,hi]
  exact Fin.ext (hn.getElem_inj_iff.mp ((get_eq a).trans (eqn.trans (get_eq b).symm)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def filled (width port : ℕ) := (2^width-1) ||| (port <<< width)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shift_filled (w m : ℕ) : filled w m >>> w=m := by
  have h : (2^w-1) >>> w=0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by have := Nat.two_pow_pos w; omega)
  simp [filled,Nat.shiftRight_or_distrib,h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mark_injective (w : ℕ) : Function.Injective (fun s : State 343 => filled w (code s)) := by
  intro i j h
  apply code_injective
  simpa only [shift_filled] using congrArg (fun t => t >>> w) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem replicate_count {ι : Type*} [DecidableEq ι] (row : List (Edge ι)) (mark : ι→ℕ)
    (injective : Function.Injective mark) (j : ι) :
    (row.flatMap (fun e => List.replicate e.2 (mark e.1))).count (mark j)=tally row j := by
  induction row with
  | nil => simp [tally]
  | cons a row ih =>
    rcases a with ⟨i,n⟩
    by_cases e : i=j
    · subst i
      simp [tally,List.count_append] at ih ⊢
      omega
    · have neq := injective.ne e
      simp [tally,List.count_append,List.count_replicate,e,neq] at ih ⊢
      exact ih

end SphinxWeightedRows
end

section
namespace A366704CornerPorts
open Finset A366704Bits A366704Coordinates A366704CornerCoords SphinxSectors
open SphinxSparse A366704RegisteredColumn

set_option maxRecDepth 32768 in
private theorem small (i : State 343) : bits (SphinxStrip.inputMask i) ⊆ range 16 := by
  have upper : ∀ i : State 343, SphinxStrip.inputMask i < 2^16 := by decide +kernel
  intro p hp
  have a := Nat.ge_two_pow_of_testBit ((mem_bits _ _).mp hp)
  apply mem_range.mpr
  by_contra! le
  have contra : 2^16 ≤ SphinxStrip.inputMask i := (Nat.pow_le_pow_right (by decide) le).trans a
  exact Nat.not_le_of_gt (upper i) contra

set_option maxRecDepth 32768 in
private theorem one_bit (j : ℕ) : bits (1 <<< j)={j} := by
  simp [Nat.shiftLeft_eq,bits,Finset.equivBitIndices]

set_option maxRecDepth 32768 in
private abbrev inlet (j : ℕ) : ℕ := SphinxCornerData.incoming[j]!

set_option maxRecDepth 32768 in
private theorem scatter (js : List ℕ) (a : ℕ) :
    bits (js.foldl (fun m j => m ||| (1 <<< inlet j)) a) =
      bits a ∪ js.toFinset.image inlet := by
  induction js generalizing a with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons,ih,bits_union,one_bit,List.toFinset_cons,Finset.image_insert]
    ext p
    simp only [mem_union,mem_singleton,mem_insert]
    tauto

set_option maxRecDepth 32768 in
private theorem inlet_coord : ∀ j : Fin 16, addr (inlet j.val)=incoming (embed 0 j.val) := by decide +kernel
set_option maxRecDepth 32768 in
private theorem outlet_coord : ∀ j : Fin 16, addr (80+j.val)=shift 18 (embed 0 j.val) := by decide +kernel

set_option maxRecDepth 32768 in
theorem input_geo (i : State 343) :
    (bits (SphinxCornerData.initial (SphinxCornerData.maskAt i))).map addr =
    (mask i).val.map incoming.toEmbedding := by
  let m := SphinxStrip.inputMask i
  have sub : bits m ⊆ range 16 := small i
  have filter : ((List.range 16).filter m.testBit).toFinset=bits m := by
    ext j
    simp only [List.mem_toFinset,List.mem_filter,List.mem_range,mem_bits]
    exact ⟨And.right,fun h => ⟨mem_range.mp (sub ((mem_bits _ _).mpr h)),h⟩⟩
  change (bits (((List.range 16).filter m.testBit).foldl (fun a j => a ||| (1 <<< inlet j)) 0)).map addr =
    ((bits m).map (embed 0)).map incoming.toEmbedding
  rw [scatter,filter]
  have em : bits 0=∅ := by simp [bits,Finset.equivBitIndices]
  simp only [em,empty_union,map_eq_image,image_image]
  apply image_congr
  intro j hj
  exact inlet_coord ⟨j,mem_range.mp (sub hj)⟩

set_option maxRecDepth 32768 in
private theorem shifted (m w : ℕ) : bits (m <<< w)=(bits m).map (up w) := by
  have h : m <<< w = 2^w*m := by rw [Nat.shiftLeft_eq]; ac_rfl
  ext j
  simp only [h,bits,Finset.equivBitIndices_apply,Nat.bitIndices_two_pow_mul,List.mem_toFinset,
    List.mem_map,mem_map]
  constructor <;> rintro ⟨k,hk,ek⟩
  · exact ⟨k,hk,by change w+k=j; simpa [Nat.add_comm] using ek⟩
  · exact ⟨k,hk,by change w+k=j at ek; simpa [Nat.add_comm] using ek⟩

set_option maxRecDepth 32768 in
theorem final_geo (j : State 343) :
    (bits (SphinxCornerData.finalMask (SphinxCornerData.maskAt j))).map addr =
      corner∪(mask j).val.map (shift 18).toEmbedding := by
  have full : bits (2^80-1)=range 80 := by decide +kernel
  have fits := small j
  unfold SphinxCornerData.finalMask
  rw [bits_union,full,shifted,map_union,core_indices]
  apply congrArg (fun x => corner∪x)
  change ((bits (SphinxStrip.inputMask j)).map (up 80)).map addr =
    ((bits (SphinxStrip.inputMask j)).map (embed 0)).map (shift 18).toEmbedding
  simp only [map_eq_image,image_image]
  apply image_congr
  intro k hk
  exact outlet_coord ⟨k,mem_range.mp (fits hk)⟩

end A366704CornerPorts
end

section
namespace A366704Embed
open A366704Cut Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem mem_solutions_map (f : α ↪ β) (T S : Finset (Finset α)) (B : Finset α) :
    S.map (lift f) ∈ solutions (T.map (lift f)) (B.map f) ↔ S∈solutions T B := by
  simp only [mem_solutions,map_subset_map,occ_map,map_inj,sep_map]

theorem solutions_map (f : α ↪ β) (T : Finset (Finset α)) (B : Finset α) :
    solutions (T.map (lift f)) (B.map f) = (solutions T B).map (lift (lift f)) := by
  ext S
  constructor
  · intro h
    have sub := (mem_solutions.mp h).1
    rw [map_eq_image] at sub
    obtain ⟨s,_,eqn⟩ := subset_image_iff.mp sub
    rw [←map_eq_image] at eqn
    subst S
    exact mem_map.mpr ⟨s,(mem_solutions_map _ _ _ _).mp h,rfl⟩
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_map.mp h
    exact (mem_solutions_map _ _ _ _).mpr hs

end A366704Embed
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 SphinxStrips A366704Cut A366704Transfer Finset

set_option maxRecDepth 8192 in
def armRegion (k : ℕ) := corner ∪ belt 18 k
set_option maxRecDepth 8192 in
def cut (k : ℕ) : ℤ := 18+3*(k:ℤ)

set_option maxRecDepth 8192 in
theorem prefix_x {k : ℕ} {p : Point} (hp : p∈armRegion k) : p.1 < cut k := by
  rcases mem_union.mp hp with h|h
  · rw [mem_corner] at h
    unfold core at h
    unfold cut
    omega
  · exact ((mem_belt _ _ _).mp h).2.1

set_option maxRecDepth 8192 in
theorem prefix_succ (k : ℕ) : armRegion (k+1) = armRegion k ∪ belt (cut k) 1 := by
  unfold armRegion cut
  rw [belt_append,union_assoc]

set_option maxRecDepth 8192 in
theorem cut_succ (k : ℕ) : cut (k+1)=cut k+3 := by unfold cut; push_cast; ring

set_option maxRecDepth 8192 in
theorem after_x {k : ℕ} {O : Finset Point} (ho : O⊆belt (cut k+3) 2)
    {p : Point} (hp : p∈belt (cut k) 1 ∪ O) :
    cut k ≤ p.1 ∧ 0<p.2 ∧ p.2<12 ∧ p.1%3=p.2%3 ∧ p.1%3≠0 := by
  rcases mem_union.mp hp with h|h
  · have q := (mem_belt _ _ _).mp h
    exact ⟨q.1,q.2.2⟩
  · have q := (mem_belt _ _ _).mp (ho h)
    exact ⟨by omega,q.2.2⟩

/- For any partial exact cover of a prefix, no occupied cell beyond its cut
can be more than six coordinate units ahead of the last owned tile start. -/
set_option maxRecDepth 8192 in
theorem spill {k : ℕ} {I J O : Finset Point} (hi : I⊆armRegion k)
    (ho : O⊆belt (cut k+3) 2) (hj : J⊆belt (cut k) 1∪O)
    (has : (run (armRegion k) I J).Nonempty) : J ⊆ belt (cut k) 2 := by
  obtain ⟨S,hS⟩ := has
  unfold run at hS
  obtain ⟨sel,_,_,eqn⟩ := (mem_choices (B:=armRegion k) (I:=I) (O:=J)).mp hS
  intro p hp
  have c := after_x ho (hj hp)
  have outside : p∉armRegion k := fun h => (not_lt_of_ge c.1) (prefix_x h)
  have used : p∈I∪occupied S := by
    rw [eqn]
    exact mem_union_right _ hp
  have owned := (mem_union.mp used).resolve_left (fun h => outside (hi h))
  obtain ⟨t,ht,pt⟩ := mem_occ.mp owned
  obtain ⟨ha,hit⟩ := mem_filter.mp (sel ht)
  obtain ⟨anchor,_,placed⟩ := mem_biUnion.mp (mem_filter.mp ha).1
  obtain ⟨q,qt,qb⟩ := Finset.not_disjoint_iff.mp hit
  have span := (placement_span placed pt qt).1
  have before := prefix_x qb
  apply (mem_belt _ _ _).mpr
  exact ⟨c.1,by omega,c.2⟩

set_option maxRecDepth 8192 in
theorem result_sum {α : Type*} [DecidableEq α] (T U : Finset α) (f : α → ℕ)
    (ht : ∀ a∈T, f a≠0 → a∈U) (hu : ∀ a∈U, f a≠0 → a∈T) :
    ∑ a∈T, f a = ∑ a∈U, f a := by
  have left : ∑ a∈T∩U, f a = ∑ a∈T, f a := by
    apply sum_subset inter_subset_left
    intro x hx hn
    by_contra h
    exact hn (mem_inter.mpr ⟨hx,ht x hx h⟩)
  rw [← left]
  apply sum_subset inter_subset_right
  intro x hx hn
  by_contra h
  exact hn (mem_inter.mpr ⟨hu x hx h,hx⟩)

set_option maxRecDepth 8192 in
theorem prefix_recurrence {k : ℕ} {I O : Finset Point} (hi : I⊆armRegion k)
    (ho : O⊆belt (cut k+3) 2) :
    (run (armRegion (k+1)) I O).card =
      ∑ J∈(belt (cut k) 2).powerset,
        (run (armRegion k) I J).card * (run (belt (cut k) 1) J O).card := by
  rw [prefix_succ]
  have dis : Disjoint (armRegion k) (belt (cut k) 1∪O) := by
    apply Finset.disjoint_left.mpr
    intro p h q
    exact (not_lt_of_ge (after_x ho q).1) (prefix_x h)
  rw [run_append _ _ _ _ dis]
  let f (J : Finset Point) := (run (armRegion k) I J).card * (run (belt (cut k) 1) J O).card
  change (∑ J : ↥(belt (cut k) 1∪O).powerset, f J.val) = ∑ J∈_, f J
  rw [Finset.sum_coe_sort]
  apply result_sum
  · intro J hJ h
    have pos : 0<(run (armRegion k) I J).card := by
      by_contra! fail
      exact h (by simp [f,Nat.eq_zero_of_le_zero fail])
    exact mem_powerset.mpr (spill hi ho (mem_powerset.mp hJ) (card_pos.mp pos))
  · intro J _ h
    have pos : 0<(run (belt (cut k) 1) J O).card := by
      by_contra! fail
      exact h (by simp [f,Nat.eq_zero_of_le_zero fail])
    obtain ⟨S,hS⟩ := card_pos.mp pos
    exact mem_powerset.mpr (input_subset hS)

end SphinxSectors
end

section
namespace SphinxTransport
open A366704Cut Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem occ_map (e : α ≃ β) (s : Finset (Finset α)) :
    occupied (s.map e.finsetCongr.toEmbedding)=(occupied s).map e.toEmbedding := by
  ext p
  obtain ⟨q,rfl⟩ := e.surjective p
  rw [mem_occ,mem_map_equiv (f:=e),Equiv.symm_apply_apply,mem_occ]
  constructor
  · rintro ⟨_,ht,h⟩
    obtain ⟨a,ha,rfl⟩ := mem_map.mp ht
    exact ⟨a,ha,(mem_map' e.toEmbedding).mp h⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨e.finsetCongr t,mem_map.mpr ⟨t,ht,rfl⟩,(mem_map' e.toEmbedding).mpr h⟩

theorem separate_map (e : α ≃ β) (s : Finset (Finset α)) :
    Separate (s.map e.finsetCongr.toEmbedding) ↔ Separate s := by
  constructor
  · intro h t ht u hu ne
    exact (disjoint_map e.toEmbedding).mp (h _ (mem_map.mpr ⟨t,ht,rfl⟩) _
      (mem_map.mpr ⟨u,hu,rfl⟩) (fun eqn => ne (e.finsetCongr.injective eqn)))
  · intro h t ht u hu ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp ht
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hu
    exact (disjoint_map e.toEmbedding).mpr (h _ ha _ hb (fun eqn => ne (congrArg _ eqn)))

theorem solutions_map (e : α ≃ β) (T : Finset (Finset α)) (B : Finset α) :
    (solutions T B).map e.finsetCongr.finsetCongr.toEmbedding =
      solutions (T.map e.finsetCongr.toEmbedding) (B.map e.toEmbedding) := by
  ext s
  obtain ⟨t,rfl⟩ := e.finsetCongr.finsetCongr.surjective s
  rw [mem_map_equiv (f:=e.finsetCongr.finsetCongr),Equiv.symm_apply_apply,mem_solutions,mem_solutions]
  change _ ↔ t.map e.finsetCongr.toEmbedding ⊆ _ ∧ occupied (t.map e.finsetCongr.toEmbedding)=_ ∧ Separate (t.map e.finsetCongr.toEmbedding)
  rw [map_subset_map,occ_map,map_inj,separate_map]

theorem count_map (e : α ≃ β) (T : Finset (Finset α)) (B : Finset α) :
    (solutions (T.map e.finsetCongr.toEmbedding) (B.map e.toEmbedding)).card =
      (solutions T B).card := by rw [← solutions_map,card_map]

end SphinxTransport
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 A366704Cut A366704Transfer A366704Placement SphinxTransport Finset

theorem shift_placed (x : ℤ) (g : Fin 6 × Bool) (u : Point) :
    (placed g u).map (shift x).toEmbedding = placed g (shift x u) := by
  unfold placed
  rw [map_eq_image,image_image]
  congr 1
  funext p
  change ((u.1+(orient g p).1)+x,u.2+(orient g p).2)=((u.1+x)+(orient g p).1,u.2+(orient g p).2)
  congr 1
  ring

theorem allowed_shift (x : ℤ) (B : Finset Point) (h : x%3=0) :
    (allowed B).map (shift x).finsetCongr.toEmbedding = allowed (B.map (shift x).toEmbedding) := by
  ext t
  obtain ⟨q,rfl⟩ := (shift x).finsetCongr.surjective t
  rw [mem_map_equiv (f:=(shift x).finsetCongr),Equiv.symm_apply_apply]
  change q∈(B.biUnion copiesAt).filter _ ↔ q.map (shift x).toEmbedding ∈ allowed _
  rw [allowed_iff]
  unfold allowed
  rw [allowed_iff,map_subset_map]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨g,u,hu,rfl⟩
    exact ⟨g,shift x u,⟨by change (u.1+x)%3=0; unfold lattice at hu; omega,hu.2⟩,shift_placed ..⟩
  · rintro ⟨g,u,hu,eqn⟩
    let v := (shift x).symm u
    refine ⟨g,v,⟨by change (u.1-x)%3=0; unfold lattice at hu; omega,hu.2⟩,?_⟩
    apply (map_injective (shift x).toEmbedding)
    rw [eqn,shift_placed]
    simp [v]

theorem near_map {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (T : Finset (Finset α)) (B : Finset α) :
    (near T B).map e.finsetCongr.toEmbedding = near (T.map e.finsetCongr.toEmbedding) (B.map e.toEmbedding) := by
  ext t
  obtain ⟨q,rfl⟩ := e.finsetCongr.surjective t
  rw [mem_map_equiv (f:=e.finsetCongr),Equiv.symm_apply_apply]
  simp only [near,mem_filter,Equiv.toEmbedding_apply,Equiv.finsetCongr_apply]
  change (q∈T ∧ ¬Disjoint q B) ↔ (e.finsetCongr.toEmbedding q ∈ T.map e.finsetCongr.toEmbedding ∧ _)
  rw [mem_map',disjoint_map]

theorem choices_map {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (T : Finset (Finset α)) (B I O : Finset α) :
    (choices T B I O).map e.finsetCongr.finsetCongr.toEmbedding =
      choices (T.map e.finsetCongr.toEmbedding) (B.map e.toEmbedding) (I.map e.toEmbedding) (O.map e.toEmbedding) := by
  ext S
  obtain ⟨q,rfl⟩ := e.finsetCongr.finsetCongr.surjective S
  rw [mem_map_equiv (f:=e.finsetCongr.finsetCongr),Equiv.symm_apply_apply,mem_choices,mem_choices,← near_map]
  change _ ↔ q.map e.finsetCongr.toEmbedding ⊆ _ ∧ Separate (q.map e.finsetCongr.toEmbedding) ∧ _
  rw [map_subset_map,separate_map]
  change _ ↔ _ ∧ _ ∧ Disjoint _ (occupied (q.map e.finsetCongr.toEmbedding)) ∧ _ ∪ occupied (q.map e.finsetCongr.toEmbedding)=_
  rw [occ_map,disjoint_map,← map_union,← map_union,map_inj]

theorem run_shift (x : ℤ) (h : x%3=0) (B I O : Finset Point) :
    (run (B.map (shift x).toEmbedding) (I.map (shift x).toEmbedding) (O.map (shift x).toEmbedding)).card =
      (run B I O).card := by
  unfold run
  rw [← map_union,← allowed_shift x _ h,← choices_map,card_map]

end SphinxSectors
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 Finset

set_option maxRecDepth 8192 in
abbrev BoundaryMask := ↥(belt 0 2).powerset

set_option maxRecDepth 8192 in
def atCut (x : ℤ) (u : BoundaryMask) := u.val.map (shift x).toEmbedding

set_option maxRecDepth 8192 in
theorem atCut_sub (x : ℤ) (hx : x%3=0) (u : BoundaryMask) : atCut x u⊆belt x 2 := by
  have h : (belt 0 2).map (shift x).toEmbedding=belt x 2 := by simpa using belt_shift 0 x 2 hx
  rw [← h]
  exact map_subset_map.mpr (mem_powerset.mp u.property)

set_option maxRecDepth 8192 in
def maskEquiv (x : ℤ) (hx : x%3=0) : BoundaryMask ≃ ↥(belt x 2).powerset where
  toFun m := ⟨atCut x m,mem_powerset.mpr (atCut_sub x hx m)⟩
  invFun m := ⟨m.val.map (shift x).symm.toEmbedding,by
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    have hq' := (mem_powerset.mp m.property) hq
    have h : (belt 0 2).map (shift x).toEmbedding=belt x 2 := by simpa using belt_shift 0 x 2 hx
    rw [← h] at hq'
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hq'
    simpa using ha⟩
  left_inv m := by apply Subtype.ext; ext p; simp [atCut]
  right_inv m := by apply Subtype.ext; ext p; simp [atCut]

set_option maxRecDepth 8192 in
theorem shift_sum (x : ℤ) (hx : x%3=0) (f : Finset Point → ℕ) :
    ∑ J∈(belt x 2).powerset, f J = ∑ m : BoundaryMask, f (atCut x m) := by
  rw [← Finset.sum_coe_sort]
  exact ((maskEquiv x hx).sum_comp (fun j => f j.val)).symm

set_option maxRecDepth 8192 in
theorem atCut_shift (x y : ℤ) (m : BoundaryMask) :
    (atCut x m).map (shift y).toEmbedding=atCut (x+y) m := by
  unfold atCut
  rw [map_map]
  congr 1
  apply Function.Embedding.ext
  intro p
  change ((p.1+x)+y,p.2)=(p.1+(x+y),p.2)
  rw [add_assoc]

set_option maxRecDepth 8192 in
def armMatrix (k : ℕ) : Matrix BoundaryMask BoundaryMask ℕ := Matrix.of fun u v =>
  (run (armRegion k) (u.val.map incoming.toEmbedding) (atCut (cut k) v)).card

set_option maxRecDepth 8192 in
def columnMatrix : Matrix BoundaryMask BoundaryMask ℕ := Matrix.of fun u v =>
  (run (belt 0 1) u.val (atCut 3 v)).card

set_option maxRecDepth 8192 in
theorem column_translation (k : ℕ) (u v : BoundaryMask) :
    (run (belt (cut k) 1) (atCut (cut k) u) (atCut (cut (k+1)) v)).card=columnMatrix u v := by
  have residue : cut k%3=0 := by unfold cut; omega
  have h := run_shift (cut k) residue (belt 0 1) u.val (atCut 3 v)
  rw [belt_shift 0 _ 1 residue,zero_add,atCut_shift,add_comm 3,← cut_succ] at h
  exact h

set_option maxRecDepth 8192 in
theorem arm_step (k : ℕ) : armMatrix (k+1)=armMatrix k*columnMatrix := by
  ext u v
  change (run (armRegion (k+1)) (u.val.map incoming.toEmbedding) (atCut (cut (k+1)) v)).card=_
  have residue : cut k%3=0 := by unfold cut; omega
  have hi : u.val.map incoming.toEmbedding ⊆ armRegion k :=
    ((map_subset_map.mpr (mem_powerset.mp u.property)).trans incoming_corner).trans subset_union_left
  have ho : atCut (cut (k+1)) v⊆belt (cut k+3) 2 := by
    rw [cut_succ]
    exact atCut_sub _ (by omega) v
  rw [prefix_recurrence hi ho,shift_sum _ residue]
  simp only [Matrix.mul_apply]
  apply sum_congr rfl
  intro m _
  rw [column_translation]
  rfl

set_option maxRecDepth 8192 in
theorem arm_power (k : ℕ) : armMatrix k=armMatrix 0*columnMatrix^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [arm_step,ih,pow_succ,Matrix.mul_assoc]

end SphinxSectors
end

section
namespace A366704CornerWeight
open Finset A366704Bits A366704CornerCoords A366704CornerPorts A366704RegisteredColumn
open SphinxSectors SphinxSparse A366704Cut A366704Transfer

set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
private theorem geometry_count (T : Finset ℕ) (h f : ℕ) (B I O : Finset OMA.S_oeis_a366704.Point)
    (hi : I⊆B) (pool : Finset (Finset OMA.S_oeis_a366704.Point))
    (ini : (SphinxMasks.indices h).map addr=I) (fin : (SphinxMasks.indices f).map addr=B∪O)
    (table : (T.image SphinxMasks.indices).map (A366704Embed.lift addr)=pool) :
    (solutions pool ((B∪O) \ I)).card=SphinxMaskCount.ways T h f := by
  have subset : SphinxMasks.indices h⊆SphinxMasks.indices f := by
    apply (map_subset_map (f:=addr)).mp
    rw [ini,fin]
    exact hi.trans subset_union_left
  unfold SphinxMaskCount.ways SphinxPartialCount.count
  rw [if_pos subset]
  have e := A366704Embed.solutions_map addr (T.image SphinxMasks.indices)
    ((SphinxMasks.indices f) \ (SphinxMasks.indices h))
  rw [table,Finset.map_sdiff,ini,fin] at e
  rw [e,card_map]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
private theorem run_geometry (B I O A : Finset OMA.S_oeis_a366704.Point)
    (inc : I⊆B) (envelope : B∪O⊆A) :
    (run B I O).card=(solutions (near (allowed A) B) ((B∪O) \ I)).card :=
  congrArg Finset.card ((SphinxSectors.choices_local (I:=I) envelope).symm.trans
    (choices_eq (inc.trans subset_union_left)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
private theorem arm_zero : armRegion 0=corner := by
  unfold armRegion
  have em : belt 18 0=∅ := by simp [belt]
  simp [em]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
private theorem arm_entry (u v : BoundaryMask) : armMatrix 0 u v =
    (run (armRegion 0) (u.val.map incoming.toEmbedding) (v.val.map (shift 18).toEmbedding)).card := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
private theorem incoming_in (u : BoundaryMask) : u.val.map incoming.toEmbedding⊆corner :=
  (Finset.map_subset_map.mpr (mem_powerset.mp u.property)).trans incoming_corner

set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
private theorem outgoing_in (v : BoundaryMask) : v.val.map (shift 18).toEmbedding ⊆ belt 18 2 := by
  have sub : v.val.map (shift 18).toEmbedding ⊆ (belt 0 2).map (shift 18).toEmbedding :=
    map_subset_map.mpr (mem_powerset.mp v.property)
  exact (belt_shift 0 18 2 (by decide)) ▸ sub

set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
private theorem frame_envelope (O : Finset OMA.S_oeis_a366704.Point) (ho : O⊆belt 18 2) :
    corner ∪ O ⊆ SphinxCornerShapes.region :=
  region_eq.symm ▸ union_subset_union_right ho

set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
private theorem interpret (u v : BoundaryMask) (T : Finset ℕ) (h f : ℕ)
    (ini : (SphinxMasks.indices h).map addr=u.val.map incoming.toEmbedding)
    (fin : (SphinxMasks.indices f).map addr=corner ∪ v.val.map (shift 18).toEmbedding)
    (pool : (T.image SphinxMasks.indices).map (A366704Embed.lift addr)=candidates) :
    armMatrix 0 u v=SphinxMaskCount.ways T h f := by
  let I := u.val.map incoming.toEmbedding
  let O := v.val.map (shift 18).toEmbedding
  have zero := congrArg (fun B => (run B I O).card) arm_zero
  exact (arm_entry u v).trans (zero.trans ((run_geometry corner I O SphinxCornerShapes.region
    (incoming_in u) (frame_envelope O (outgoing_in v))).trans
      (geometry_count T h f corner I O (incoming_in u) candidates ini fin pool)))

/- Count the registered corner by searching the finite table with its two prescribed ports. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 900000 in
theorem registered_corner (i j : State 343) : armMatrix 0 (mask i) (mask j) =
    SphinxMaskCount.ways SphinxCornerData.catalog.toFinset
      (SphinxCornerData.initial (SphinxCornerData.maskAt i))
      (SphinxCornerData.finalMask (SphinxCornerData.maskAt j)) :=
  interpret (mask i) (mask j) SphinxCornerData.catalog.toFinset
    (SphinxCornerData.initial (SphinxCornerData.maskAt i))
    (SphinxCornerData.finalMask (SphinxCornerData.maskAt j)) (input_geo i) (final_geo j) decoded_catalog

end A366704CornerWeight
end

section
namespace SphinxCornerCheck
open SphinxCornerData SphinxSparse

def atNat (n : ℕ) : Bool := if h:n<343 then verifies ⟨n,h⟩ else true
def block (lo size : ℕ) : Bool := (List.range size).all fun i => atNat (lo+i)

theorem from_block {lo size : ℕ} (h : block lo size=true) (s : State 343)
    (low : lo ≤ s.val) (high : s.val < lo+size) : verifies s=true := by
  have cert := List.all_eq_true.mp h (s.val-lo) (List.mem_range.mpr (by omega))
  have e : lo+(s.val-lo)=s.val := by omega
  simpa only [atNat,e,dif_pos s.isLt,Fin.eta] using cert

private theorem sorted_count (xs ys : List ℕ) (f : ℕ)
    (eqn : List.insertionSort (· ≤ ·) xs=List.insertionSort (· ≤ ·) ys) :
    xs.count f=ys.count f := by
  calc
    _ = (List.insertionSort (· ≤ ·) xs).count f :=
      (List.perm_insertionSort (· ≤ ·) xs).symm.count_eq _
    _ = (List.insertionSort (· ≤ ·) ys).count f := congrArg (List.count f) eqn
    _ = _ := (List.perm_insertionSort (· ≤ ·) ys).count_eq _

theorem exact_row (s : State 343) (hs : verifies s=true) (f : ℕ)
    (core : Finset.range 80 ⊆ SphinxMasks.indices f) :
    SphinxMaskCount.ways catalog.toFinset (initial (maskAt s)) f=(expected s).count f := by
  have eqn := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hs).2
  exact (count_result s f core).symm.trans (sorted_count _ _ f eqn)

end SphinxCornerCheck
end

section
namespace SphinxCornerWeights
open SphinxSparse SphinxMasks SphinxWeightedRows SphinxCornerData SphinxDirectedModel

theorem entry_from_check (s t : State 343) (ok : verifies s=true) :
    SphinxMaskCount.ways catalog.toFinset (initial (maskAt s)) (finalMask (maskAt t))=mat C s t := by
  have contains : Finset.range 80 ⊆ indices (finalMask (maskAt t)) := by
    intro i hi
    simp only [mem_indices,finalMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact Or.inl (Finset.mem_range.mp hi)
  have injective : Function.Injective (fun v => finalMask (maskAt v)) := mark_injective 80
  exact (SphinxCornerCheck.exact_row s ok _ contains).trans
    (replicate_count (C s) _ injective t)

end SphinxCornerWeights
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment0 : block 0 8=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment1 : block 8 17=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment2 : block 25 1=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment3 : block 26 17=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment4 : block 43 6=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment5 : block 49 20=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment6 : block 69 69=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment7 : block 138 21=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment8 : block 159 22=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment9 : block 181 47=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment10 : block 228 13=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment11 : block 241 5=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment12 : block 246 28=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment13 : block 274 16=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment14 : block 290 13=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment15 : block 303 30=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment16 : block 333 9=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segment17 : block 342 1=true := by decide
end SphinxCornerCheck
end

section
namespace SphinxCornerCheck
open SphinxSparse SphinxCornerData
theorem every_row (s : State 343) : verifies s=true := by
  have range := s.isLt
  by_cases lt0 : s.val<8
  · exact from_block segment0 s (by omega) (by omega)
  by_cases lt1 : s.val<25
  · exact from_block segment1 s (by omega) (by omega)
  by_cases lt2 : s.val<26
  · exact from_block segment2 s (by omega) (by omega)
  by_cases lt3 : s.val<43
  · exact from_block segment3 s (by omega) (by omega)
  by_cases lt4 : s.val<49
  · exact from_block segment4 s (by omega) (by omega)
  by_cases lt5 : s.val<69
  · exact from_block segment5 s (by omega) (by omega)
  by_cases lt6 : s.val<138
  · exact from_block segment6 s (by omega) (by omega)
  by_cases lt7 : s.val<159
  · exact from_block segment7 s (by omega) (by omega)
  by_cases lt8 : s.val<181
  · exact from_block segment8 s (by omega) (by omega)
  by_cases lt9 : s.val<228
  · exact from_block segment9 s (by omega) (by omega)
  by_cases lt10 : s.val<241
  · exact from_block segment10 s (by omega) (by omega)
  by_cases lt11 : s.val<246
  · exact from_block segment11 s (by omega) (by omega)
  by_cases lt12 : s.val<274
  · exact from_block segment12 s (by omega) (by omega)
  by_cases lt13 : s.val<290
  · exact from_block segment13 s (by omega) (by omega)
  by_cases lt14 : s.val<303
  · exact from_block segment14 s (by omega) (by omega)
  by_cases lt15 : s.val<333
  · exact from_block segment15 s (by omega) (by omega)
  by_cases lt16 : s.val<342
  · exact from_block segment16 s (by omega) (by omega)
  exact from_block segment17 s (by omega) (by omega)
end SphinxCornerCheck
end

section
namespace A366704CornerChecked
open A366704RegisteredColumn SphinxSectors SphinxSparse

theorem corner_entry (i j : State 343) :
    armMatrix 0 (mask i) (mask j) = mat SphinxDirectedModel.C i j :=
  (A366704CornerWeight.registered_corner i j).trans
    (SphinxCornerWeights.entry_from_check i j (SphinxCornerCheck.every_row i))

end A366704CornerChecked
end

section
namespace SphinxStrip
open SphinxModel

/- Choose any disjoint family of whole tiles at the cut, and take its bit union. -/
inductive DisjointUnion : List ℕ → ℕ → Prop where
  | nil : DisjointUnion [] 0
  | skipTile {tiles t h} : DisjointUnion tiles h → DisjointUnion (t::tiles) h
  | useTile {tiles t h} : DisjointUnion tiles h → (h &&& t)=0 →
      DisjointUnion (t::tiles) (h ||| t)

def unions : List ℕ → List ℕ
  | [] => [0]
  | t::tiles =>
    let rest := unions tiles
    rest ++ (rest.filter fun h => h &&& t == 0).map (fun h => h ||| t)

theorem mem_unions (tiles : List ℕ) (h : ℕ) :
    h ∈ unions tiles ↔ DisjointUnion tiles h := by
  induction tiles generalizing h with
  | nil =>
    constructor
    · intro hh
      have : h=0 := by simpa [unions] using hh
      subst h
      exact .nil
    · intro hh
      cases hh
      simp [unions]
  | cons t tiles ih =>
    rw [unions,List.mem_append]
    simp only [List.mem_map,List.mem_filter,beq_iff_eq,ih]
    constructor
    · rintro (hh | ⟨a,⟨ha,hd⟩,rfl⟩)
      · exact .skipTile hh
      · exact .useTile ha hd
    · intro hh
      cases hh with
      | skipTile ht => exact Or.inl ht
      | useTile ht hd => exact Or.inr ⟨_,⟨ht,hd⟩,rfl⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def projected := (unions crosses).map (fun h => h >>> 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tags : List ℕ → ℕ
  | [] => 0
  | j::js => (1 <<< j) ||| tags js

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tagged (js : List ℕ) (i : ℕ) : (tags js).testBit i=true ↔ i∈js := by
  induction js with
  | nil => simp [tags]
  | cons x xs ih =>
    simp only [tags,Nat.testBit_or, Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
        Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem same_tags : tags projected=tags masks.toList := by decide

/- The table contains exactly the masks of all disjoint crossing families. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem states_exact (i : ℕ) :
    i∈masks.toList ↔ ∃ h, DisjointUnion crosses h ∧ h >>> 16 = i := by
  rw [←tagged,←same_tags,tagged]
  simp [projected,mem_unions]

end SphinxStrip
end

section
namespace A366704CrossDecode
open Finset A366704Bits A366704Coordinates A366704Cut SphinxStrip

def decoded (tiles : List ℕ) := tiles.toFinset.map bits.toEmbedding

private theorem ins_occ (t : Finset ℕ) (F : Finset (Finset ℕ)) :
    occupied (insert t F)=t∪occupied F := by simp [occupied]

private theorem singleton_sep (t : Finset ℕ) : Separate {t} := by
  intro a ha b hb ne
  exact False.elim (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm))

theorem crossing_equiv (tiles : List ℕ) (h : ℕ) : DisjointUnion tiles h ↔
    ∃ F ⊆ decoded tiles, Separate F ∧ occupied F=bits h := by
  induction tiles generalizing h with
  | nil =>
    constructor
    · intro d
      cases d
      exact ⟨∅,empty_subset _,by simp [Separate],by simp [occupied,bits]⟩
    · rintro ⟨F,sub,_,occ⟩
      have em : F=∅ := eq_empty_iff_forall_notMem.mpr (fun _ h => by simpa [decoded] using sub h)
      subst F
      have hz : h=0 := bits.injective (by simpa [occupied,bits] using occ.symm)
      subst h
      exact .nil
  | cons t tiles ih =>
    have eqn : decoded (t::tiles)=insert (bits t) (decoded tiles) := by simp [decoded]
    rw [eqn]
    constructor
    · intro d
      cases d with
      | skipTile rest =>
        obtain ⟨F,s,e,o⟩ := (ih _).mp rest
        exact ⟨F,s.trans (subset_insert _ _),e,o⟩
      | useTile rest dis =>
        obtain ⟨F,s,e,o⟩ := (ih _).mp rest
        refine ⟨insert (bits t) F,insert_subset_insert _ s,?_,?_⟩
        · rw [← singleton_union]
          apply sep_union (singleton_sep _) e
          simpa [occupied] using (show Disjoint (bits t) (occupied F) by
            rw [o,disjoint_comm,bits_disjoint]; exact dis)
        · rw [ins_occ,o,bits_union,union_comm]
    · rintro ⟨F,sub,se,oc⟩
      by_cases ht : bits t∈F
      · let A := F.erase (bits t)
        let m := bits.symm (occupied A)
        have em : bits m=occupied A := bits.apply_symm_apply _
        have within : A⊆decoded tiles := by
          intro x hx
          obtain ⟨ne,hx⟩ := mem_erase.mp hx
          exact (mem_insert.mp (sub hx)).resolve_left ne
        have d := (ih m).mpr ⟨A,within,sep_mono (erase_subset _ _) se,em.symm⟩
        have dj : Disjoint (occupied A) (bits t) := by
          apply disjoint_left.mpr
          intro x hx hy
          obtain ⟨q,hq,px⟩ := mem_occ.mp hx
          obtain ⟨ne,hq⟩ := mem_erase.mp hq
          exact disjoint_left.mp (se _ hq _ ht ne) px hy
        have zero : m &&& t=0 := (bits_disjoint _ _).mp (em ▸ dj)
        have finish : h=m ||| t := by
          apply bits.injective
          rw [bits_union,em,←oc,union_comm,←ins_occ]
          exact congrArg occupied (insert_erase ht).symm
        rw [finish]
        exact .useTile d zero
      · apply DisjointUnion.skipTile
        apply (ih _).mpr
        exact ⟨F,fun x hx => (mem_insert.mp (sub hx)).resolve_left (fun e => ht (e ▸ hx)),se,oc⟩

theorem projection (m : ℕ) : ((bits m).map (A366704Coordinates.embed (-6))).filter (fun p => 0≤p.1) =
    (bits (m >>> 16)).map (A366704Coordinates.embed 0) := by
  have sh : (up 16).trans (A366704Coordinates.embed (-6))=A366704Coordinates.embed 0 := by
    apply Function.Embedding.ext
    intro j
    change A366704Coordinates.coordinate (-6) (16+j)=A366704Coordinates.coordinate 0 j
    rw [show 16+j=8+(8+j) by omega,next_coord,next_coord]
    rfl
  have side (j : ℕ) : 0≤(A366704Coordinates.embed (-6) j).1 ↔ 16≤j := by
    change 0≤(-6:ℤ)+(3*(j/8)+j%2+1 : ℕ) ↔ 16≤j
    push_cast
    omega
  rw [←sh,←map_map,out_cells,Finset.filter_map]
  apply congrArg (fun u : Finset ℕ => u.map (A366704Coordinates.embed (-6)))
  ext j
  simp only [mem_filter,Function.comp_apply,side,mem_sdiff,mem_range,not_lt]

end A366704CrossDecode
end

section
namespace A366704PhysicalCodes
open Finset A366704Bits A366704Cut A366704Embed A366704CrossDecode
open A366704Coordinates SphinxSparse SphinxModel

/- All registered placements crossing the origin in the four-column window. -/
def crossing := (SphinxStrip.tiles (SphinxStrip.window (-6) 4)).filter fun t =>
  (∃ p∈t,p.1<0) ∧ ∃ p∈t,0<p.1

theorem crossing_catalog : (decoded SphinxStrip.crosses).map (lift (embed (-6)))=crossing := by
  rw [decoded,SphinxStrip.crosses_complete]
  change (map (lift (embed (-6))) ((crossing.image (encode (-6) 4)).map bits.toEmbedding))=_
  rw [map_eq_image]
  exact decode_catalog crossing (fun t ht => (mem_filter.mp (mem_filter.mp ht).1).2)

theorem realizable (Y : Finset OMA.S_oeis_a366704.Point) :
    (∃ F⊆crossing, Separate F ∧ occupied F=Y) ↔
    ∃ h, SphinxStrip.DisjointUnion SphinxStrip.crosses h ∧ (bits h).map (embed (-6))=Y := by
  rw [← crossing_catalog]
  constructor
  · rintro ⟨F,sub,sep,eqn⟩
    rw [map_eq_image] at sub
    obtain ⟨K,subK,im⟩ := subset_image_iff.mp sub
    rw [←map_eq_image] at im
    subst F
    let h := bits.symm (occupied K)
    have eh : bits h=occupied K := bits.apply_symm_apply _
    refine ⟨h,(crossing_equiv _ _).mpr ⟨K,subK,(sep_map _ _).mp sep,eh.symm⟩,?_⟩
    rw [eh,←occ_map]
    exact eqn
  · rintro ⟨h,valid,eqn⟩
    obtain ⟨K,subK,sep,occ⟩ := (crossing_equiv _ _).mp valid
    exact ⟨K.map (lift _),map_subset_map.mpr subK,(sep_map _ _).mpr sep,by rw [occ_map,occ,eqn]⟩

private theorem enumerated (m : ℕ) : m∈masks.toList ↔
    ∃ i : State 343, SphinxStrip.inputMask i=m := by
  have sz : masks.size=343 := by decide +kernel
  rw [Array.mem_toList_iff,Array.mem_iff_getElem]
  constructor
  · rintro ⟨k,hk,e⟩
    have he := Array.getElem_eq_getD (xs:=masks) (h:=hk) 0
    exact ⟨⟨k,sz ▸ hk⟩,he.symm.trans e⟩
  · rintro ⟨i,h⟩
    have hi : i.val < masks.size := by rw [sz]; exact i.isLt
    exact ⟨i.val,hi,(Array.getElem_eq_getD (xs:=masks) (h:=hi) 0).trans h⟩

/- A geometric outlet reservation occurs as the forward part of a disjoint
family of official crossing tiles iff it is one of the 343 table masks. -/
theorem physical_codes (v : Finset OMA.S_oeis_a366704.Point) :
    (∃ F⊆crossing, Separate F ∧ v=(occupied F).filter (fun p => 0≤p.1)) ↔
    ∃ i : State 343, v=(bits (SphinxStrip.inputMask i)).map (embed 0) := by
  constructor
  · rintro ⟨F,sub,sep,rfl⟩
    obtain ⟨h,du,eqn⟩ := (realizable (occupied F)).mp ⟨F,sub,sep,rfl⟩
    have listed := (SphinxStrip.states_exact (h >>> 16)).mpr ⟨h,du,rfl⟩
    obtain ⟨i,code⟩ := (enumerated _).mp listed
    exact ⟨i,by rw [←eqn,code,projection]⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨h,du,code⟩ := (SphinxStrip.states_exact _).mp ((enumerated _).mpr ⟨i,rfl⟩)
    obtain ⟨F,sub,sep,eqn⟩ := (realizable _).mpr ⟨h,du,rfl⟩
    exact ⟨F,sub,sep,by rw [eqn,projection,code]⟩

end A366704PhysicalCodes
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 SphinxStrips A366704Cut A366704Transfer Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
def across (x : ℤ) (t : Finset Point) : Prop :=
  (∃ p∈t,p.1<x) ∧ ∃ p∈t,x≤p.1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
instance (x : ℤ) (t : Finset Point) : Decidable (across x t) := by unfold across; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem prefix_grid {k : ℕ} {p : Point} (hp : p∈armRegion k) (hx : 12≤p.1) :
    0<p.2 ∧ p.2<12 ∧ p.1%3=p.2%3 ∧ p.1%3≠0 := by
  rcases mem_union.mp hp with h|h
  · rw [mem_corner] at h
    simp only [core,grid] at h
    omega
  · exact ((mem_belt _ _ _).mp h).2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem across_collar {k : ℕ} {O t : Finset Point} (ho : O⊆belt (cut k) 2)
    (ht : t∈allowed (armRegion k∪O)) (cross : across (cut k) t) :
    t ⊆ belt (cut k-6) 4 := by
  obtain ⟨⟨u,hu,lt⟩,v,hv,ge⟩ := cross
  obtain ⟨ha,sub⟩ := mem_filter.mp ht
  obtain ⟨a,_,placed⟩ := mem_biUnion.mp ha
  intro p hp
  have left := (placement_span placed hv hp).1
  have right := (placement_span placed hp hu).1
  have kg : 18≤cut k := by unfold cut; omega
  have hg : 0<p.2 ∧ p.2<12 ∧ p.1%3=p.2%3 ∧ p.1%3≠0 := by
    rcases mem_union.mp (sub hp) with hb|hb
    · exact prefix_grid hb (by omega)
    · exact ((mem_belt _ _ _).mp (ho hb)).2.2
  apply (mem_belt _ _ _).mpr
  exact ⟨by omega,by omega,hg⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem move_allowed (A B : Finset Point) (t : Finset Point) (ha : t∈allowed A) (fit : t⊆B) : t∈allowed B := by
  unfold allowed at ha ⊢
  obtain ⟨_,h⟩ := (A366704Placement.allowed_iff A t).mp ha
  exact (A366704Placement.allowed_iff B t).mpr ⟨fit,h⟩


/- All filled endpoint states are projections of disjoint families of registered
crossing placements wholly contained in the four-column cut window. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem physical_output {k : ℕ} {I O : Finset Point} (hi : I⊆armRegion k)
    (ho : O⊆belt (cut k) 2) {S} (filled : S∈run (armRegion k) I O) :
    ∃ F : Finset (Finset Point), Separate F ∧
      (∀ t∈F,t∈allowed (belt (cut k-6) 4) ∧ across (cut k) t) ∧
      O=(occupied F).filter (fun p => cut k≤p.1) := by
  unfold run at filled
  obtain ⟨sel,sep,_,eqn⟩ := (mem_choices (B:=armRegion k) (I:=I) (O:=O)).mp filled
  let F := S.filter (across (cut k))
  refine ⟨F,sep_mono (filter_subset _ _) sep,?_,?_⟩
  · intro t ht
    change t ∈ S.filter (across (cut k)) at ht
    obtain ⟨hs,cross⟩ := mem_filter.mp ht
    have a : t∈allowed (armRegion k∪O) := (mem_filter.mp (sel hs)).1
    have fits : t⊆belt (cut k-6) 4 := across_collar (k:=k) (O:=O) (t:=t) ho a cross
    constructor
    · with_reducible_and_instances exact move_allowed (armRegion k∪O) (belt (cut k-6) 4) t a fits
    · with_reducible_and_instances exact cross
  · ext p
    constructor
    · intro hp
      have x := ((mem_belt _ _ _).mp (ho hp)).1
      have fresh : p∉I := fun h => (not_lt_of_ge x) (prefix_x (hi h))
      have all : p∈I∪occupied S := by rw [eqn]; exact mem_union_right _ hp
      obtain ⟨t,ht,pt⟩ := mem_occ.mp ((mem_union.mp all).resolve_left fresh)
      obtain ⟨q,qt,qb⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp (sel ht)).2
      have hf : t∈F := mem_filter.mpr ⟨ht,⟨q,qt,prefix_x qb⟩,p,pt,x⟩
      exact mem_filter.mpr ⟨mem_occ.mpr ⟨t,hf,pt⟩,x⟩
    · intro hp
      obtain ⟨hf,x⟩ := mem_filter.mp hp
      obtain ⟨t,ht,pt⟩ := mem_occ.mp hf
      have inS := mem_occ.mpr ⟨t,(mem_filter.mp ht).1,pt⟩
      have all : p∈armRegion k ∪ O := by rw [← eqn]; exact mem_union_right I inS
      exact (mem_union.mp all).resolve_left (fun h => (not_lt_of_ge x) (prefix_x h))

end SphinxSectors
end

section
namespace SphinxRestrict
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]

def cols (A : Matrix α α ℕ) := ∀ i j, ¬P j → A i j=0

def keep (A : Matrix α α ℕ) : Matrix (Subtype P) (Subtype P) ℕ :=
  A.submatrix Subtype.val Subtype.val

theorem sum_keep (f : α → ℕ) (h : ∀ i, ¬P i → f i=0) :
    (∑ i, f i)=∑ i : Subtype P, f i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype P f]
  have z : (∑ i : {i // ¬P i}, f i.val)=0 := sum_eq_zero (fun i _ => h i i.property)
  rw [z,add_zero]

theorem product_cols (A B : Matrix α α ℕ) (hb : cols P B) : cols P (A*B) := by
  intro i j hj
  simp [Matrix.mul_apply,hb _ _ hj]

theorem product_keep (A B : Matrix α α ℕ) (ha : cols P A) :
    keep P (A*B)=keep P A*keep P B := by
  ext i j
  change (∑ x, A i.val x*B x j.val)=∑ x : Subtype P, A i.val x.val*B x.val j.val
  apply sum_keep
  intro x hx
  rw [ha _ _ hx,zero_mul]

theorem cube_keep (A : Matrix α α ℕ) (ha : cols P A) :
    (A^3).trace=((keep P A)^3).trace := by
  have hs : cols P (A^2) := by simpa [pow_two] using product_cols P A A ha
  have ht : cols P (A^3) := by
    rw [show A^3=A^2*A from pow_succ A 2]
    exact product_cols P (A^2) A ha
  have h : keep P (A^3)=(keep P A)^3 := by
    rw [pow_succ,product_keep _ _ _ hs,pow_two,product_keep _ _ _ ha,pow_succ,pow_two]
  rw [← h]
  exact sum_keep P (fun i => (A^3) i i) (fun i hi => ht i i hi)

theorem sequence_keep (A : ℕ → Matrix α α ℕ) (M : Matrix α α ℕ)
    (step : ∀ k,A (k+1)=A k*M) (valid : ∀ k,cols P (A k)) (k : ℕ) :
    (A k^3).trace=((keep P (A 0)*keep P M^k)^3).trace := by
  have powers (k : ℕ) : keep P (A k)=keep P (A 0)*keep P M^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [step,product_keep _ _ _ (valid k),ih,pow_succ,Matrix.mul_assoc]
  rw [cube_keep P _ (valid k),powers]

end SphinxRestrict
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 SphinxTransport A366704Cut Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
def crossingTiles := (allowed (belt (-6) 4)).filter (across 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
def physical (m : BoundaryMask) : Prop := ∃ F ⊆ crossingTiles, Separate F ∧
  m.val=(occupied F).filter (fun p => 0≤p.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem across_shift (x : ℤ) (t : Finset Point) (ht : across x t) :
    across 0 (t.map (shift (-x)).toEmbedding) := by
  obtain ⟨⟨a,ha,lt⟩,b,hb,ge⟩ := ht
  constructor
  · refine ⟨shift (-x) a,mem_map.mpr ⟨a,ha,rfl⟩,?_⟩
    change a.1 + -x < 0
    omega
  · refine ⟨shift (-x) b,mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
    change 0 ≤ b.1 + -x
    omega


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem shifted_allowed (x : ℤ) (B : Finset Point) (t : Finset Point)
    (hx : x%3=0) (h : t∈allowed B) :
    t.map (shift x).toEmbedding∈allowed (B.map (shift x).toEmbedding) := by
  rw [←allowed_shift x B hx]
  exact mem_map_of_mem (shift x).finsetCongr.toEmbedding h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem shift_cross (x : ℤ) (K L : Finset Point) (t : Finset Point)
    (hx : (-x)%3=0) (eqn : K.map (shift (-x)).toEmbedding=L)
    (ha : t∈allowed K) (h : across x t) :
    t.map (shift (-x)).toEmbedding ∈ (allowed L).filter (across 0) := by
  refine mem_filter.mpr ⟨?_,across_shift x t h⟩
  rw [←eqn]
  exact shifted_allowed _ _ _ hx ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem anchor_window (x : ℤ) (res : (-x)%3=0) :
    (belt (x-6) 4).map (shift (-x)).toEmbedding = belt (-6) 4 := by
  rw [belt_shift (x-6) (-x) 4 res,show x-6 + -x = -6 by ring]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem physical_of_arm {k : ℕ} {u v : BoundaryMask} (positive : armMatrix k u v ≠0) :
    physical v := by
  let x := cut k
  have hx : x%3=0 := by unfold x cut; omega
  have hi : u.val.map incoming.toEmbedding ⊆ armRegion k := by
    unfold armRegion
    exact ((map_subset_map.mpr (mem_powerset.mp u.property)).trans incoming_corner).trans subset_union_left
  change (run (armRegion k) (u.val.map incoming.toEmbedding) (atCut x v)).card ≠ 0 at positive
  obtain ⟨S,hS⟩ := card_pos.mp (Nat.pos_of_ne_zero positive)
  obtain ⟨F,sep,ok,eqn⟩ := physical_output (k:=k) (I:=u.val.map incoming.toEmbedding) (O:=atCut x v) (S:=S) hi (atCut_sub x hx v) hS
  let e := shift (-x)
  refine ⟨F.map e.finsetCongr.toEmbedding,?_,(separate_map _ _).mpr sep,?_⟩
  · intro t ht
    obtain ⟨q,hq,rfl⟩ := mem_map.mp ht
    unfold crossingTiles
    change q.map (shift (-x)).toEmbedding∈(allowed (belt (-6) 4)).filter (across 0)
    with_reducible_and_instances exact shift_cross x (belt (x-6) 4) (belt (-6) 4) q (by omega) (anchor_window x (by omega)) (ok q hq).1 (ok q hq).2
  · rw [occ_map]
    ext p
    have point : e.symm p = shift x p := by ext <;> simp [e,shift]
    have atp := Finset.ext_iff.mp eqn (shift x p)
    change _ ∈ v.val.map (shift x).toEmbedding ↔ (shift x) p ∈ _ at atp
    rw [mem_map_equiv,Equiv.symm_apply_apply,mem_filter] at atp
    rw [mem_filter,mem_map_equiv,point]
    change _ ↔ _ ∧ 0≤p.1
    have hiff : cut k≤((shift x) p).1 ↔ 0≤p.1 := by change x≤p.1+x ↔ _; omega
    rwa [hiff] at atp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
noncomputable instance : DecidablePred physical := Classical.decPred _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem physical_power (k : ℕ) :
    (armMatrix k^3).trace =
      ((SphinxRestrict.keep physical (armMatrix 0) * SphinxRestrict.keep physical columnMatrix^k)^3).trace := by
  apply SphinxRestrict.sequence_keep _ _ _ arm_step
  intro r u v hv
  by_contra nonzero
  exact hv (physical_of_arm nonzero)

end SphinxSectors
end

section
namespace A366704CrossPool
open Finset OMA.S_oeis_a366704 A366704PhysicalCodes SphinxSectors

private theorem criteria (T : Finset (Finset Point))
    (nonzero : ∀ t∈T, ∀ p∈t, p.1≠0) :
    T.filter (fun t => (∃ p∈t,p.1<0) ∧ ∃ p∈t,0<p.1)=T.filter (across 0) := by
  apply filter_congr
  intro t ht
  unfold across
  apply and_congr_right
  intro _
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  have n := nonzero t ht p hp
  omega

private theorem allowed_nonzero (x : ℤ) (w : ℕ) (t : Finset Point) (ht : t∈allowed (belt x w))
    (p : Point) (hp : p∈t) : p.1≠0 := by
  have sub : t⊆belt x w := ((A366704Placement.allowed_iff (belt x w) t).mp ht).1
  have b := (mem_belt x w p).mp (sub hp)
  rintro e
  exact b.2.2.2.2.2 (by rw [e]; decide)

private theorem tiles_eq (R : Finset Point) : SphinxStrip.tiles R=allowed R := rfl

theorem crossing_same : crossing=crossingTiles := by
  have w : SphinxStrip.window (-6) 4=belt (-6) 4 := by decide +kernel
  unfold crossing crossingTiles
  rw [tiles_eq,w]
  exact criteria (allowed (belt (-6) 4)) (allowed_nonzero (-6) 4)

end A366704CrossPool
end

section
namespace A366704PhysicalMatrix
open Finset OMA.S_oeis_a366704 SphinxSectors A366704RegisteredColumn A366704PhysicalCodes
open A366704Coordinates A366704Bits SphinxSparse

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
theorem crossing_same : A366704PhysicalCodes.crossing = crossingTiles := A366704CrossPool.crossing_same

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
theorem physical_iff (v : BoundaryMask) : physical v ↔ ∃ i : State 343, mask i = v := by
  unfold physical
  rw [← crossing_same,physical_codes]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,Subtype.ext h.symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
noncomputable def stateEquiv : State 343 ≃ {v : BoundaryMask // physical v} :=
  Equiv.ofBijective (fun i => ⟨mask i,(physical_iff _).mpr ⟨i,rfl⟩⟩) (by
    constructor
    · intro i j h
      apply code_inj
      apply bits.injective
      apply Finset.map_injective (embed 0)
      exact congrArg (fun v : {v : BoundaryMask // physical v} => v.val.val) h
    · intro v
      obtain ⟨i,h⟩ := (physical_iff _).mp v.property
      exact ⟨i,Subtype.ext h⟩)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
theorem state_val (i : State 343) : (stateEquiv i).val=mask i := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
theorem keep_entry (A : Matrix BoundaryMask BoundaryMask ℕ) (i j : State 343) :
    SphinxRestrict.keep physical A (stateEquiv i) (stateEquiv j)=A (mask i) (mask j) := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
private theorem column_entry (u v : BoundaryMask) : columnMatrix u v=
    (run (belt 0 1) u.val (v.val.map (shift 3).toEmbedding)).card := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
theorem restricted_column (i j : State 343) :
    SphinxRestrict.keep physical columnMatrix (stateEquiv i) (stateEquiv j) = mat SphinxModel.M i j :=
  (keep_entry columnMatrix i j).trans ((column_entry (mask i) (mask j)).trans (registered_M i j))

end A366704PhysicalMatrix
end

section
namespace A366704Pieces
open Finset A366704Cut
variable {α ι μ : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]

def group (o : Finset α → ι) (S : Finset (Finset α)) (i : ι) := S.filter (fun t => o t=i)
def area (o : Finset α → ι) (S : Finset (Finset α)) (i : ι) := occupied (group o S i)
def collect (f : ι → Finset (Finset α)) := univ.biUnion f

omit [DecidableEq α] [Fintype ι] in
theorem mem_group {o : Finset α → ι} {S : Finset (Finset α)} {i : ι} {t : Finset α} :
    t∈group o S i ↔ t∈S ∧ o t=i := mem_filter

theorem mem_area {o : Finset α → ι} {S : Finset (Finset α)} {i : ι} {p : α} :
    p∈area o S i ↔ ∃ t∈S, o t=i ∧ p∈t := by
  simp only [area,mem_occ,mem_group]
  aesop

theorem area_disjoint {o : Finset α → ι} {S : Finset (Finset α)} (hs : Separate S)
    {i j : ι} (ne : i≠j) : Disjoint (area o S i) (area o S j) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨a,ha,h1,hp⟩ := mem_area.mp hp
  obtain ⟨b,hb,h2,hq⟩ := mem_area.mp hq
  have hne : a≠b := by rintro rfl; exact ne (h1.symm.trans h2)
  exact Finset.disjoint_left.mp (hs _ ha _ hb hne) hp hq

theorem area_all (o : Finset α → ι) (S : Finset (Finset α)) : univ.biUnion (area o S)=occupied S := by
  ext p
  simp only [mem_biUnion,mem_univ,true_and,mem_area,mem_occ]
  aesop

omit [DecidableEq ι] in
theorem union_collect (f : ι → Finset (Finset α)) :
    occupied (collect f)=univ.biUnion (fun i => occupied (f i)) := by
  ext p
  simp only [mem_occ,collect,mem_biUnion,mem_univ,true_and]
  aesop

/- A finite certificate of crossing cells determines one board for each owner.
It can represent two-end reservations, a directed cycle, or disjoint components. -/
structure Interfaces (T : Finset (Finset α)) (B : Finset α) (o : Finset α → ι) (μ : Type*) where
  cells : μ → ι → Finset α
  union_eq : ∀ u, univ.biUnion (cells u)=B
  disjoint : ∀ u i j, i≠j → Disjoint (cells u i) (cells u j)
  encode : Cover T B → μ
  exact_cells : ∀ s i, area o s.val i=cells (encode s) i
  inj : Function.Injective cells

namespace Interfaces
variable {T : Finset (Finset α)} {B : Finset α} {o : Finset α → ι} (E : Interfaces T B o μ)

abbrev Parts := Σ u : μ, (i : ι) → Cover (group o T i) (E.cells u i)

def split (s : Cover T B) : E.Parts := by
  refine ⟨E.encode s,fun i => ⟨group o s.val i,mem_solutions.mpr ⟨?_,E.exact_cells s i,?_⟩⟩⟩
  · intro t ht
    obtain ⟨ht,hi⟩ := mem_group.mp ht
    exact mem_group.mpr ⟨(mem_solutions.mp s.property).1 ht,hi⟩
  · exact sep_mono (filter_subset _ _) (mem_solutions.mp s.property).2.2

def glue (p : E.Parts) : Cover T B := by
  let f (i : ι) := (p.2 i).val
  have h (i) := mem_solutions.mp (p.2 i).property
  refine ⟨collect f,mem_solutions.mpr ⟨?_,?_,?_⟩⟩
  · intro t ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact (mem_group.mp ((h i).1 hi)).1
  · rw [union_collect]
    have eqn (i) : occupied (f i)=E.cells p.1 i := (h i).2.1
    simp only [eqn,E.union_eq]
  · intro t ht u hu ne
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
    by_cases he : i=j
    · subst j; exact (h i).2.2 t hi u hj ne
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      have e1 : x∈occupied (f i) := mem_occ.mpr ⟨t,hi,hx⟩
      have e2 : x∈occupied (f j) := mem_occ.mpr ⟨u,hj,hy⟩
      exact Finset.disjoint_left.mp (E.disjoint p.1 i j he) ((h i).2.1 ▸ e1) ((h j).2.1 ▸ e2)

theorem parts_ext {s t : E.Parts} (hu : s.1=t.1)
    (hf : ∀ i, (s.2 i).val=(t.2 i).val) : s=t := by
  rcases s with ⟨u,f⟩
  rcases t with ⟨v,g⟩
  change u=v at hu
  subst v
  have hg : f=g := funext (fun i => Subtype.ext (hf i))
  subst g; rfl

def equivalence : Cover T B ≃ E.Parts where
  toFun := E.split
  invFun := E.glue
  left_inv s := by
    apply Subtype.ext
    change collect (group o s.val)=s.val
    ext t
    simp [collect,group]
  right_inv p := by
    let f (i : ι) := (p.2 i).val
    have tag (i : ι) {t} (ht : t∈f i) : o t=i :=
      (mem_group.mp ((mem_solutions.mp (p.2 i).property).1 ht)).2
    have hf (i : ι) : group o (collect f) i=f i := by
      ext t
      constructor
      · intro h
        obtain ⟨ht,he⟩ := mem_group.mp h
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp ht
        exact ((tag j hj).symm.trans he) ▸ hj
      · intro h
        exact mem_group.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,h⟩,tag i h⟩
    apply E.parts_ext _ hf
    apply E.inj
    funext i
    change E.cells (E.encode (E.glue p)) i=E.cells p.1 i
    rw [← E.exact_cells (E.glue p) i]
    change occupied (group o (collect f) i)=E.cells p.1 i
    rw [hf]
    exact (mem_solutions.mp (p.2 i).property).2.1

theorem count [Fintype μ] : (solutions T B).card =
    ∑ u : μ, ∏ i, (solutions (group o T i) (E.cells u i)).card := by
  classical
  simpa only [Fintype.card_coe,Fintype.card_sigma,Fintype.card_pi] using Fintype.card_congr E.equivalence

end Interfaces
end A366704Pieces
end

section
namespace A366704PortTrace
open Finset A366704Cut A366704Cycle A366704Pieces
variable {α ι σ : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]

/- A finite port code need only represent masks actually arising from complete tilings. -/
structure Ports (G : Layout ι α) (σ : Type*) where
  decode : ι → σ → Finset α
  into : ∀ i k, decode i k ⊆ G.block (G.next i)
  unique : ∀ i, Function.Injective (decode i)
  allMasks : ∀ s : Cover G.tiles G.board, ∀ i, ∃ k, decode i k=G.mask s.val i

namespace Ports
variable {G : Layout ι α} (P : Ports G σ)

def masks (f : ι → σ) : G.Masks :=
  fun i => ⟨P.decode i (f i),mem_powerset.mpr (P.into i (f i))⟩

theorem recover (f : ι → σ) (i : ι) :
    G.region (P.masks f) i ∩ G.block (G.next i)=P.decode i (f i) := by
  ext p
  have u : p∈P.decode i (f i) → p∈G.block (G.next i) := fun h => P.into i _ h
  have dis : p∈G.block i → p∈G.block (G.next i) → False :=
    fun a b => Finset.disjoint_left.mp (G.disjoint i _ (Ne.symm (G.different i))) a b
  simp only [Layout.region,masks,mem_union,mem_sdiff,mem_inter]
  tauto

noncomputable def interfaces : Interfaces G.tiles G.board G.owner (ι → σ) where
  cells f := G.region (P.masks f)
  union_eq f := G.region_cover (P.masks f)
  disjoint f _ _ h := G.region_disjoint (P.masks f) h
  encode s i := Classical.choose (P.allMasks s i)
  exact_cells s i := by
    have e (j : ι) := Classical.choose_spec (P.allMasks s j)
    change G.footprint s.val i = _
    simpa only [Layout.region,masks,e] using G.mask_covers s i
  inj := by
    intro f g he
    funext i
    apply P.unique i
    rw [← P.recover f i,← P.recover g i]
    exact congrArg (fun r => r i ∩ G.block (G.next i)) he

def weight (i : ι) (u v : σ) : ℕ := (solutions (G.group G.tiles i)
  ((G.block i \ P.decode (G.next.symm i) u) ∪ P.decode i v)).card

theorem count [Fintype σ] : (solutions G.tiles G.board).card =
    ∑ f : ι → σ, ∏ i, P.weight i (f (G.next.symm i)) (f i) := P.interfaces.count

end Ports

def flatten3 (σ : Type*) : (Fin 3 → σ) ≃ σ × σ × σ where
  toFun f := (f 2,f 0,f 1)
  invFun a := ![a.2.1,a.2.2,a.1]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv a := rfl

/- Contract the three local transfer matrices with the actual interfaces in cyclic order. -/
theorem count_trace {G : Layout (Fin 3) α} [Fintype σ] [DecidableEq σ] (P : Ports G σ)
    (cyc : G.next=Equiv.addRight 1) :
    (solutions G.tiles G.board).card =
      ((Matrix.of (P.weight 0))*(Matrix.of (P.weight 1))*(Matrix.of (P.weight 2))).trace := by
  classical
  rw [P.count]
  have e0 : G.next.symm 0=2 := by rw [cyc]; rfl
  have e1 : G.next.symm 1=0 := by rw [cyc]; rfl
  have e2 : G.next.symm 2=1 := by rw [cyc]; rfl
  simp only [Fin.prod_univ_three,e0,e1,e2]
  let H (a : σ × σ × σ) := P.weight 0 a.1 a.2.1*P.weight 1 a.2.1 a.2.2*P.weight 2 a.2.2 a.1
  have hs := (flatten3 σ).sum_comp H
  change (∑ f : Fin 3 → σ, H (flatten3 σ f))=∑ a, H a at hs
  rw [show (∑ f : Fin 3 → σ, P.weight 0 (f 2) (f 0)*P.weight 1 (f 0) (f 1)*P.weight 2 (f 1) (f 2))=∑ a, H a from hs]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.of_apply,Finset.sum_mul,Fintype.sum_prod_type,H]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]

end A366704PortTrace
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 SphinxStrips A366704Cut A366704Cycle A366704PortTrace Finset

def normal (n : ℕ) : Fin 3 → Equiv.Perm Point
  | 0 => Equiv.refl _
  | 1 => rotate n
  | 2 => (rotate n).trans (rotate n)

theorem normal_zone (n : ℕ) (i j : Fin 3) (p : Point) :
    zone n (normal n i p) j ↔ zone n p (i+j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [normal,Equiv.refl_apply,Equiv.trans_apply,rot_zone] <;> rfl

theorem normal_frame (n : ℕ) (i : Fin 3) (p : Point) : normal n i p ∈ frame n ↔ p∈frame n := by
  fin_cases i <;> simp only [normal,Equiv.refl_apply,Equiv.trans_apply,rot_frame]

theorem normal_placement (n : ℕ) (i : Fin 3) {t : Finset Point} (ht : t∈placements n) :
    t.map (normal n i).toEmbedding ∈ placements n := by
  fin_cases i
  · simpa [normal] using ht
  · exact rot_preserves_placement n ht
  · have h := rot_preserves_placement n (rot_preserves_placement n ht)
    rw [map_map] at h
    have eqn : (rotate n).toEmbedding.trans (rotate n).toEmbedding =
        (normal n 2).toEmbedding := by apply Function.Embedding.ext; intro p; rfl
    rw [eqn] at h
    exact h

theorem normal_touches (n : ℕ) (i j : Fin 3) (t : Finset Point) :
    touches n (t.map (normal n i).toEmbedding) j ↔ touches n t (i+j) := by
  unfold touches
  constructor
  · rintro ⟨_,hp,z⟩
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    exact ⟨q,hq,(normal_zone _ _ _ _).mp z⟩
  · rintro ⟨q,hq,z⟩
    exact ⟨normal n i q,mem_map.mpr ⟨q,hq,rfl⟩,(normal_zone _ _ _ _).mpr z⟩

theorem owner_touched {n : ℕ} (hn : 4≤n) {t : Finset Point}
    (board : t⊆frame n) {p : Point} (hp : p∈t) : touches n t (owner n t) := by
  obtain ⟨j,hj,_⟩ := zone_unique hn (board hp)
  have used : touches n t j := ⟨p,hp,hj⟩
  clear hj hp board hn
  unfold owner
  fin_cases j <;> by_cases h0 : touches n t 0 <;> by_cases h1 : touches n t 1 <;>
    by_cases h2 : touches n t 2 <;> simp_all

theorem mask_in_outlet {n : ℕ} (hn : 4≤n) (s : Cover (placements n) (layout n hn).board)
    (i : Fin 3) {p : Point} (hp : p ∈ (layout n hn).mask s.val i) :
    normal n i p∈outlet n := by
  obtain ⟨foot,blockNext⟩ := mem_inter.mp hp
  obtain ⟨t,gt,pt⟩ := mem_occ.mp foot
  obtain ⟨ts,own⟩ := mem_filter.mp gt
  change owner n t=i at own
  have tile := (mem_solutions.mp s.property).1 ts
  have sub := (mem_filter.mp tile).2
  have h0 := owner_touched hn sub pt
  rw [own] at h0
  have h1 : touches n t (nextZone i) := ⟨p,pt,(mem_filter.mp blockNext).2⟩
  let T := t.map (normal n i).toEmbedding
  have TT := normal_placement n i tile
  obtain ⟨loc,sub'⟩ := mem_filter.mp TT
  obtain ⟨a,_,ht⟩ := mem_biUnion.mp loc
  have pT : normal n i p ∈ T := mem_map.mpr ⟨p,pt,rfl⟩
  have tz : touches n T 0 := (normal_touches n i 0 t).mpr (by simpa using h0)
  have tn : touches n T 1 := (normal_touches n i 1 t).mpr h1
  have cr := crossing01 hn ht sub' tz tn _ pT
  have zin : zone n (normal n i p) 1 := (normal_zone n i 1 p).mpr (mem_filter.mp blockNext).2
  change wedge (perimeterSum n) _ _ _ at zin
  unfold wedge at zin
  have hx : perimeterSum n-30 ≤ (normal n i p).1 := by omega
  have hf := (A366704Placement.mem_frame n _).mp (sub' pT)
  exact (mem_outlet hn _).mpr ⟨⟨hf.1,hf.2.1,hf.2.2.2.1,hf.2.2.2.2.1⟩,hx,cr.2.2,cr.1⟩

abbrev PortCode (n : ℕ) := ↥(outlet n).powerset

def ports (n : ℕ) (hn : 4≤n) : Ports (layout n hn) (PortCode n) where
  decode i k := k.val.map (normal n i).symm.toEmbedding
  into i k p hp := by
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hp
    have out := (mem_powerset.mp k.property) hz
    obtain ⟨hf,ha⟩ := mem_filter.mp (outlet_next hn out)
    apply mem_filter.mpr
    change _∈frame n ∧ zone n _ (nextZone i)
    have back := (normal n i).apply_symm_apply z
    constructor
    · apply (normal_frame n i _).mp
      simpa using hf
    · apply (normal_zone n i 1 _).mp
      simpa using ha
  unique i x y eqn := Subtype.ext ((map_injective (normal n i).symm.toEmbedding) eqn)
  allMasks s i := by
    let M := (layout n hn).mask s.val i
    let k := M.map (normal n i).toEmbedding
    have hk : k ⊆ outlet n := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
      exact mask_in_outlet hn s i hp
    refine ⟨⟨k,mem_powerset.mpr hk⟩,?_⟩
    change (M.map _).map _=M
    ext p
    simp

theorem official_port_trace (n : ℕ) (hn : 4≤n) :
    a n = ((Matrix.of ((ports n hn).weight 0))*(Matrix.of ((ports n hn).weight 1))*
      (Matrix.of ((ports n hn).weight 2))).trace := by
  have h := count_trace (ports n hn) rfl
  have board : (layout n hn).board=frame n := blocks_union hn
  rw [board] at h
  exact h

end SphinxSectors
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 A366704Cut A366704Cycle A366704PortTrace Finset

theorem block_normal (n : ℕ) (i : Fin 3) :
    (block n i).map (normal n i).toEmbedding=block n 0 := by
  ext p
  obtain ⟨q,rfl⟩ := (normal n i).surjective p
  rw [mem_map_equiv (f:=(normal n i)),Equiv.symm_apply_apply]
  simp only [block,mem_filter,normal_zone,normal_frame,add_zero]

theorem placements_normal (n : ℕ) (i : Fin 3) :
    (placements n).map (normal n i).finsetCongr.toEmbedding=placements n := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨q,hq,rfl⟩ := mem_map.mp ht
    exact normal_placement n i hq
  · simp

theorem owner_at {n : ℕ} {t : Finset Point} (someZone : ∃ j, touches n t j)
    (few : ¬ (touches n t 0 ∧ touches n t 1 ∧ touches n t 2)) (i : Fin 3) :
    owner n t=i ↔ touches n t i ∧ ¬touches n t (i+2) := by
  obtain ⟨j,hj⟩ := someZone
  unfold owner
  fin_cases i <;> fin_cases j <;> by_cases h0 : touches n t 0 <;> by_cases h1 : touches n t 1 <;>
    by_cases h2 : touches n t 2 <;> simp_all

theorem placement_has_zone {n : ℕ} (hn : 4≤n) {t : Finset Point} (ht : t∈placements n) :
    (∃ i,touches n t i) ∧ ¬ (touches n t 0 ∧ touches n t 1 ∧ touches n t 2) := by
  obtain ⟨found,sub⟩ := mem_filter.mp ht
  obtain ⟨p,_,ha⟩ := mem_biUnion.mp found
  obtain ⟨g,u,lu,anc,eqn⟩ := (A366704Placement.copiesAt_iff p t).mp ha
  have hp : p∈t := by rw [eqn,anc]; exact A366704Placement.anchor_mem _ _
  obtain ⟨j,hj,_⟩ := zone_unique hn (sub hp)
  exact ⟨⟨j,p,hp,hj⟩,not_three hn ha sub⟩

theorem group_normal {n : ℕ} (hn : 4≤n) (i : Fin 3) :
    (((layout n hn).group (placements n) i).map (normal n i).finsetCongr.toEmbedding) =
      (layout n hn).group (placements n) 0 := by
  ext t
  obtain ⟨q,rfl⟩ := (normal n i).finsetCongr.surjective t
  rw [mem_map_equiv (f:=(normal n i).finsetCongr),Equiv.symm_apply_apply]
  change (q∈(placements n).filter (fun t => owner n t=i)) ↔
    (q.map (normal n i).toEmbedding ∈ (placements n).filter (fun t => owner n t=0))
  rw [mem_filter,mem_filter]
  have valid : q.map (normal n i).toEmbedding ∈ placements n ↔ q∈placements n := by
    have h := mem_map' (normal n i).finsetCongr.toEmbedding (s:=placements n) (a:=q)
    rw [placements_normal n i] at h
    exact h
  rw [valid]
  apply and_congr_right
  intro hq
  obtain ⟨some1,few1⟩ := placement_has_zone hn hq
  obtain ⟨some2,few2⟩ := placement_has_zone hn (valid.mpr hq)
  rw [owner_at some1 few1,owner_at some2 few2,normal_touches,normal_touches]
  simp

theorem rot_inv_pair (n : ℕ) (p : Point) : (rotate n).symm p=(third n p,p.1) := rfl

theorem mapping_input (n : ℕ) (i : Fin 3) :
    (normal n (nextZone.symm i)).symm.toEmbedding.trans (normal n i).toEmbedding =
      (normal n 2).symm.toEmbedding := by
  apply Function.Embedding.ext
  intro p
  have h0 : nextZone.symm 0=2 := rfl
  have h1 : nextZone.symm 1=0 := rfl
  have h2 : nextZone.symm 2=1 := rfl
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  fin_cases i <;> simp [h0,h1,h2,normal,rot_inv_pair,rotate_pair,third] <;> ring_nf

theorem weight_normal {n : ℕ} (hn : 4≤n) (i : Fin 3) (u v : PortCode n) :
    (ports n hn).weight i u v = (ports n hn).weight 0 u v := by
  let e := normal n i
  have region : (((block n i) \ (ports n hn).decode (nextZone.symm i) u) ∪
        (ports n hn).decode i v).map e.toEmbedding =
      (block n 0 \ (ports n hn).decode 2 u) ∪ (ports n hn).decode 0 v := by
    dsimp only [e]
    rw [map_union,Finset.map_sdiff,block_normal]
    change ((_ \ (u.val.map _).map _) ∪ (v.val.map _).map _) =
      (_ \ u.val.map _) ∪ v.val.map (normal n 0).symm.toEmbedding
    rw [map_map,mapping_input]
    have cancel : (v.val.map (normal n i).symm.toEmbedding).map (normal n i).toEmbedding=v.val := by
      ext p
      simp only [mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
    rw [cancel]
    simp [normal]
  have data := SphinxTransport.count_map e ((layout n hn).group (placements n) i)
      (((block n i) \ (ports n hn).decode (nextZone.symm i) u) ∪ (ports n hn).decode i v)
  rw [group_normal,region] at data
  exact data.symm

theorem official_trace_cube (n : ℕ) (hn : 4≤n) :
    a n = ((Matrix.of ((ports n hn).weight 0))^3).trace := by
  rw [official_port_trace n hn]
  have one : (ports n hn).weight 1 = (ports n hn).weight 0 :=
    funext fun u => funext fun v => weight_normal hn 1 u v
  have two : (ports n hn).weight 2 = (ports n hn).weight 0 :=
    funext fun u => funext fun v => weight_normal hn 2 u v
  rw [one,two,pow_succ,pow_two]

end SphinxSectors
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 A366704Cut A366704Transfer A366704Cycle A366704PortTrace Finset

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
abbrev Mask := ↥(belt 0 2).powerset

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem shift_base (n : ℕ) :
    (belt 0 2).map (shift (edge n)).toEmbedding = belt (edge n) 2 := by
  simpa using belt_shift 0 (edge n) 2 (by unfold edge perimeterSum; omega)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def codeAt (n : ℕ) (hn : 4≤n) : Mask ≃ PortCode n where
  toFun m := ⟨m.val.map (shift (edge n)).toEmbedding, by
    apply mem_powerset.mpr
    rw [outlet_belt hn,← shift_base n]
    exact Finset.map_subset_map.mpr (mem_powerset.mp m.property)⟩
  invFun m := ⟨m.val.map (shift (edge n)).symm.toEmbedding,by
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    have hu := (mem_powerset.mp m.property) hq
    rw [outlet_belt hn,← shift_base n] at hu
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    simpa using ha⟩
  left_inv m := by apply Subtype.ext; ext p; simp
  right_inv m := by apply Subtype.ext; ext p; simp

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem owned_near {n : ℕ} (hn : 4≤n) : (layout n hn).group (placements n) 0 =
    near (allowed (window n)) (block n 0) := by
  rw [group_zero hn]
  ext t
  simp only [near,mem_filter]
  apply and_congr_right
  intro ht
  have sub := (A366704Placement.allowed_iff _ _).mp ht |>.1
  have board : window n⊆frame n := by
    intro p hp
    rcases mem_union.mp hp with h|h <;> exact (mem_filter.mp h).1
  rw [Finset.not_disjoint_iff]
  constructor
  · rintro ⟨p,hp,z⟩
    exact ⟨p,hp,mem_filter.mpr ⟨board (sub hp),z⟩⟩
  · rintro ⟨p,hp,hb⟩
    exact ⟨p,hp,(mem_filter.mp hb).2⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem shift_incoming (n : ℕ) :
    (shift (edge n)).toEmbedding.trans (normal n 2).symm.toEmbedding=incoming.toEmbedding := by
  rw [← shift_input n]
  apply Function.Embedding.ext
  intro p
  change (rotate n).symm ((rotate n).symm _) = rotate n _
  ext <;> simp [rotate,third,shift,edge,perimeterSum] <;> ring

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
private theorem board_union_diff (B I O : Finset Point) (dis : Disjoint I O) :
    (B \ I)∪O=(B∪O)\I := by
  ext p
  have hd : p∈I → p∈O → False := fun h q => Finset.disjoint_left.mp dis h q
  simp only [mem_sdiff,mem_union]
  tauto

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem zero_weight_run {n : ℕ} (hn : 4≤n) (u v : Mask) :
    (ports n hn).weight 0 (codeAt n hn u) (codeAt n hn v) =
    (run (block n 0) (u.val.map incoming.toEmbedding) (v.val.map (shift (edge n)).toEmbedding)).card := by
  let B := block n 0
  let I := u.val.map incoming.toEmbedding
  let O := v.val.map (shift (edge n)).toEmbedding
  have hin : I⊆B := by
    rw [show B=corner∪belt 18 (n-4) from block_belt hn]
    exact ((map_subset_map.mpr (mem_powerset.mp u.property)).trans incoming_corner).trans subset_union_left
  have hout : O⊆outlet n := mem_powerset.mp (codeAt n hn v).property
  have dis : Disjoint I O :=
    (blocks_disjoint hn (show (0:Fin 3)≠1 by decide)).mono hin (hout.trans (outlet_next hn))
  have sub : B∪O⊆window n := union_subset_union_right hout
  have getI : (ports n hn).decode (nextZone.symm 0) (codeAt n hn u)=I := by
    change (u.val.map _).map (normal n 2).symm.toEmbedding=I
    rw [map_map,shift_incoming]
  have getO : (ports n hn).decode 0 (codeAt n hn v)=O := by
    change (v.val.map _).map (normal n 0).symm.toEmbedding=O
    simp [normal,O]
  change (solutions ((layout n hn).group (placements n) 0) ((B \ (ports n hn).decode (nextZone.symm 0) _) ∪ (ports n hn).decode 0 _)).card=(run B I O).card
  rw [getI,getO,owned_near hn,← choices_local sub,choices_eq (hin.trans subset_union_left)]
  rw [board_union_diff B I O dis]

end SphinxSectors
end

section
namespace SphinxSectors
open OMA.S_oeis_a366704 A366704PortTrace Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem edge_eq_cut {n : ℕ} (hn : 4≤n) : edge n=cut (n-4) := by
  unfold edge perimeterSum cut
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem arm_of_weight {n : ℕ} (hn : 4≤n) (u v : Mask) :
    (ports n hn).weight 0 (codeAt n hn u) (codeAt n hn v)=armMatrix (n-4) u v := by
  rw [zero_weight_run]
  change (run (block n 0) _ (v.val.map (shift (edge n)).toEmbedding)).card = (run (corner∪belt 18 (n-4)) _ (v.val.map (shift (cut (n-4))).toEmbedding)).card
  rw [block_belt hn,edge_eq_cut hn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem trace_relabel {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (A : Matrix β β ℕ) (B : Matrix α α ℕ)
    (eqn : ∀ u v, A (e u) (e v)=B u v) : (A^3).trace=(B^3).trace := by
  let f := Matrix.reindexRingEquiv ℕ e.symm
  have h : f A=B := by
    ext u v
    exact eqn u v
  rw [← h,← map_pow]
  unfold Matrix.trace
  exact (e.sum_comp (fun i => (A^3) i i)).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem official_transfer (n : ℕ) (hn : 4≤n) :
    a n = ((armMatrix 0*columnMatrix^(n-4))^3).trace := by
  rw [official_trace_cube n hn,← arm_power]
  exact trace_relabel (codeAt n hn) _ _ (arm_of_weight hn)

end SphinxSectors
end

section
namespace A366704Reindex
open SphinxSectors

/- Reindex both factors by one bijection before taking the trace of a cube. -/
theorem transfer {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (A B : Matrix β β ℕ) (D E : Matrix α α ℕ) (k : ℕ)
    (corn : ∀ u v, A (e u) (e v)=D u v) (strip : ∀ u v, B (e u) (e v)=E u v) :
    ((A*B^k)^3).trace=((D*E^k)^3).trace := by
  let f := Matrix.reindexRingEquiv ℕ e.symm
  have a : f A=D := by ext i j; exact corn i j
  have b : f B=E := by ext i j; exact strip i j
  have prod : f (A*B^k)=D*E^k := by rw [map_mul,map_pow,a,b]
  exact trace_relabel e _ _ (fun i j => congrFun (congrFun prod i) j)

end A366704Reindex
end

section
namespace A366704TraceBridge
open A366704PhysicalMatrix A366704RegisteredColumn OMA.S_oeis_a366704 SphinxSparse SphinxSectors

set_option maxRecDepth 32768 in
def cornerWeights : Matrix (State 343) (State 343) ℕ :=
  fun i j => armMatrix 0 (mask i) (mask j)

set_option maxRecDepth 32768 in
private theorem corner_entry (i j : State 343) :
    SphinxRestrict.keep physical (armMatrix 0) (stateEquiv i) (stateEquiv j) = cornerWeights i j :=
  keep_entry (armMatrix 0) i j

/- For every n≥4 the only geometric data left are the registered counts in
the fixed corner. The straight-strip matrix is researcher 3's certified M. -/
set_option maxRecDepth 32768 in
theorem official_sparse (n : ℕ) (hn : 4≤n) :
    a n=((cornerWeights * (mat SphinxModel.M)^(n-4))^3).trace := by
  rw [official_transfer n hn,←arm_power,physical_power]
  exact A366704Reindex.transfer stateEquiv (SphinxRestrict.keep physical (armMatrix 0))
    (SphinxRestrict.keep physical columnMatrix) cornerWeights (mat SphinxModel.M) (n-4) corner_entry restricted_column

end A366704TraceBridge
end

section
namespace SphinxFinalTrace
open SphinxSparse

theorem derive {N : ℕ} {P D G : Tab (State N)} {R V : Rel (State N)}
    (corner column : Matrix (State N) (State N) ℕ) (r a b : ℕ)
    (seed : mat P=corner*column^r) (period : mat D=column^3)
    (hp : checkSupport P R=true) (hg : checkSupport G R=true)
    (hf : checkForward D R=true) (hb : checkBack D V=true)
    (ht : checkTriangles R V=true) (hd : checkDifference P D G V=true)
    (v0 : Matrix.trace (mat P*mat P*mat P)=a)
    (v1 : Matrix.trace (mat P*mat P*mat G)=b)
    (v2 : Matrix.trace (mat P*mat G*mat P)=b)
    (v3 : Matrix.trace (mat G*mat P*mat P)=b)
    (v4 : Matrix.trace (mat P*mat G*mat G)=0)
    (v5 : Matrix.trace (mat G*mat P*mat G)=0)
    (v6 : Matrix.trace (mat G*mat G*mat P)=0)
    (v7 : Matrix.trace (mat G*mat G*mat G)=0) (k : ℕ) :
    Matrix.trace ((corner*column^(r+3*k))^3)=a+(3*b)*k := by
  have split : corner*column^(r+3*k)=mat P*(mat D)^k := by
    rw [seed,period,pow_add,pow_mul,mul_assoc]
  rw [split,all_exponents hp hg hf hb ht hd,SphinxCycleAlgebra.trace_cube,v0,v1,v2,v3,v4,v5,v6,v7]
  ring

end SphinxFinalTrace
end

section
namespace SphinxDirected5

open SphinxSparse SphinxModel SphinxDirectedModel



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def P := product C M

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def RRows : Array (List (State 343)) := #[
  [144],
  [],
  [0, 56, 64, 80, 128, 138, 300],
  [14, 28, 51, 74, 119, 135, 158, 209, 241, 282, 288, 333],
  [6, 339, 341],
  [46, 67, 148, 155, 199, 206, 231, 238, 272, 279],
  [8, 33, 163, 167, 173, 179, 217, 225, 246, 252, 295, 306, 342],
  [24, 44, 45, 65, 90, 91, 109, 110, 175, 181, 183, 184, 190, 191, 227, 254, 308],
  [1, 2],
  [120],
  [51, 74, 135],
  [140],
  [8, 33, 167, 173, 179, 225, 252, 306],
  [24, 97, 107],
  [69],
  [163, 173, 217, 225, 246, 252, 295, 306, 342],
  [24, 31, 37, 44, 45, 65, 90, 91, 109, 110, 175, 181, 183, 184, 190, 191, 227, 254, 308],
  [48, 101, 113],
  [124],
  [156, 170, 207, 222, 239, 249, 280, 303, 330],
  [268, 329]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def RIndex : Array ℕ := #[0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 6, 1, 1, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 1, 9, 1, 1, 1, 1, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 1, 1, 1, 12, 1, 1, 1, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 1, 1, 1, 1, 1, 1, 7, 1, 1, 0, 1, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 6, 1, 1, 1, 1, 1, 6, 1, 1, 6, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 14, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 15, 1, 1, 1, 14, 1, 15, 1, 16, 15, 1, 1, 1, 2, 1, 1, 15, 1, 1, 1, 1, 1, 1, 1, 1, 17, 1, 1, 1, 1, 1, 1, 1, 1, 1, 18, 1, 1, 1, 1, 1, 6, 1, 1, 1, 1, 1, 6, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6, 1, 1, 16, 1, 19, 1, 20, 1, 3, 1, 1, 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R : Rel (State 343) := fun i => RRows.getD (RIndex.getD i.val 0) []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def VRows : Array (List (State 343)) := #[
  [],
  [25, 285, 315, 339],
  [181],
  [51, 135, 209, 241],
  [69],
  [31],
  [241, 333]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def VIndex : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 6, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def V : Rel (State 343) := fun i => VRows.getD (VIndex.getD i.val 0) []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def GRows : Array (List (Edge (State 343))) := #[
  []]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def GIndex : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def G : Tab (State 343) := fun i => GRows.getD (GIndex.getD i.val 0) []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cp : checkSupport P R=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg : checkSupport G R=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cf : checkForward D R=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb : checkBack D V=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct : checkTriangles R V=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cd : checkDifference P D G V=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v0 : Matrix.trace (mat P*mat P*mat P)=144 := by
  rw [trace_triple]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1 : Matrix.trace (mat P*mat P*mat G)=0 := by
  rw [trace_triple]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2 : Matrix.trace (mat P*mat G*mat P)=0 := by
  rw [trace_triple]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v3 : Matrix.trace (mat G*mat P*mat P)=0 := by
  rw [trace_triple]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v4 : Matrix.trace (mat P*mat G*mat G)=0 := by
  rw [trace_triple]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v5 : Matrix.trace (mat G*mat P*mat G)=0 := by
  rw [trace_triple]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v6 : Matrix.trace (mat G*mat G*mat P)=0 := by
  rw [trace_triple]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v7 : Matrix.trace (mat G*mat G*mat G)=0 := by
  rw [trace_triple]
  decide
end SphinxDirected5
end

section
open SphinxSparse SphinxModel SphinxDirectedModel
namespace SphinxDirected5

theorem checked_all (k : ℕ) :
    Matrix.trace ((mat C*(mat M)^(1+3*k))^3)=144 := by
  have seed : mat P=mat C*(mat M)^1 := by
    simpa only [P,pow_one] using mat_product C M
  simpa only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using
    SphinxFinalTrace.derive (P:=P) (D:=D) (G:=G) (R:=R) (V:=V)
      (mat C) (mat M) 1 144 0 seed D_eq cp cg cf cb ct cd v0 v1 v2 v3 v4 v5 v6 v7 k

end SphinxDirected5
end

section
namespace SphinxDirected7

open SphinxSparse SphinxModel SphinxDirectedModel



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def P := product C D

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def RRows : Array (List (State 343)) := #[
  [29],
  [],
  [48, 101, 113, 156, 170, 207, 222, 239, 249, 280, 303, 330],
  [24, 31, 44, 45, 65, 90, 91, 97, 107, 109, 110, 175, 181, 183, 184, 190, 191, 227, 254, 308],
  [14, 28, 51, 105, 119, 288],
  [0, 56, 64, 128, 138, 300],
  [11, 25, 116, 285, 339, 341],
  [41],
  [31, 45],
  [124],
  [56, 64, 128, 300],
  [69],
  [333],
  [0, 138],
  [11, 25, 116, 268, 285, 329, 339, 341],
  [163, 173, 217, 225, 246, 252, 295, 306, 342],
  [154, 205, 237, 278],
  [8, 33, 167, 173, 179, 225, 252, 306],
  [135]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def RIndex : Array ℕ := #[0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 1, 1, 1, 1, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 1, 1, 1, 10, 1, 1, 1, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 1, 1, 1, 1, 1, 1, 6, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 1, 5, 1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 12, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 13, 1, 1, 1, 12, 1, 13, 1, 14, 13, 1, 1, 1, 2, 1, 1, 13, 1, 1, 1, 1, 1, 1, 1, 1, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 16, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 14, 1, 17, 1, 18, 1, 3, 1, 1, 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R : Rel (State 343) := fun i => RRows.getD (RIndex.getD i.val 0) []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def VRows : Array (List (State 343)) := #[
  [],
  [31, 181],
  [51, 105, 209, 241],
  [25, 285, 315, 339],
  [31],
  [69],
  [333],
  [237],
  [25, 268, 285, 315, 339]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def VIndex : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def V : Rel (State 343) := fun i => VRows.getD (VIndex.getD i.val 0) []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def GRows : Array (List (Edge (State 343))) := #[
  [],
  [(339, 2)],
  [(339, 10)]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def GIndex : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def G : Tab (State 343) := fun i => GRows.getD (GIndex.getD i.val 0) []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cp : checkSupport P R=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg : checkSupport G R=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cf : checkForward D R=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb : checkBack D V=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct : checkTriangles R V=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cd : checkDifference P D G V=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v0 : Matrix.trace (mat P*mat P*mat P)=576 := by
  rw [trace_triple]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1 : Matrix.trace (mat P*mat P*mat G)=60 := by
  rw [trace_triple]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2 : Matrix.trace (mat P*mat G*mat P)=60 := by
  rw [trace_triple]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v3 : Matrix.trace (mat G*mat P*mat P)=60 := by
  rw [trace_triple]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v4 : Matrix.trace (mat P*mat G*mat G)=0 := by
  rw [trace_triple]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v5 : Matrix.trace (mat G*mat P*mat G)=0 := by
  rw [trace_triple]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v6 : Matrix.trace (mat G*mat G*mat P)=0 := by
  rw [trace_triple]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v7 : Matrix.trace (mat G*mat G*mat G)=0 := by
  rw [trace_triple]
  decide
end SphinxDirected7
end

section
open SphinxSparse SphinxModel SphinxDirectedModel
namespace SphinxDirected7

theorem checked_all (k : ℕ) :
    Matrix.trace ((mat C*(mat M)^(3+3*k))^3)=576+180*k := by
  have seed : mat P=mat C*(mat M)^3 := (mat_product C D).trans
    (congrArg (fun A => mat C*A) D_eq)
  exact SphinxFinalTrace.derive (P:=P) (D:=D) (G:=G) (R:=R) (V:=V)
    (mat C) (mat M) 3 576 60 seed D_eq cp cg cf cb ct cd v0 v1 v2 v3 v4 v5 v6 v7 k

end SphinxDirected7
end

section
namespace SphinxAllDirected
open SphinxModel SphinxSparse SphinxDirectedModel

private theorem combine {N : ℕ} (C M : Matrix (Fin N) (Fin N) ℕ)
    (f : ℕ→ℕ) (one : f 1=216) (two : f 2=144)
    (useModel : ∀ n, 4≤n → f n=Matrix.trace ((C*M^(n-4))^3))
    (atFour : Matrix.trace (C^3)=396)
    (atFive : ∀ j : ℕ, Matrix.trace ((C*M^(1+3*j))^3)=144)
    (atSeven : ∀ j : ℕ, Matrix.trace ((C*M^(3+3*j))^3)=576+180*j) :
    (∀ k, f (3*k+2)=144) ∧ (∀ k, f (3*k+1)=180*k+216) := by
  constructor
  · intro k
    cases k with
    | zero => exact two
    | succ j =>
      rw [useModel _ (by omega)]
      have e : 3*(j+1)+2-4=1+3*j := by omega
      rw [e,atFive]
  · intro k
    cases k with
    | zero => exact one
    | succ j =>
      cases j with
      | zero =>
        rw [useModel _ (by decide)]
        simpa only [show 3*1+1-4=0 by decide,pow_zero,mul_one] using atFour
      | succ i =>
        rw [useModel _ (by omega)]
        have e : 3*(i+1+1)+1-4=3+3*i := by omega
        rw [e,atSeven]
        omega

theorem registered_of_counts
    (one : OMA.S_oeis_a366704.a 1=216) (two : OMA.S_oeis_a366704.a 2=144)
    (sector : ∀ n, 4≤n → OMA.S_oeis_a366704.a n=
      Matrix.trace (((mat C)*(mat M)^(n-4))^3)) :
    (∀ k, OMA.S_oeis_a366704.a (3*k+2)=144) ∧
    (∀ k, OMA.S_oeis_a366704.a (3*k+1)=180*k+216) :=
  combine (mat C) (mat M) _ one two sector at_four SphinxDirected5.checked_all
    SphinxDirected7.checked_all

end SphinxAllDirected
end

section
namespace A366704ExceptSmall
open OMA.S_oeis_a366704 SphinxSparse SphinxSectors A366704RegisteredColumn A366704CornerWeight
open A366704TraceBridge

theorem corner_checked : cornerWeights = mat SphinxDirectedModel.C := by
  ext i j
  exact A366704CornerChecked.corner_entry i j

theorem all_large (n : ℕ) (hn : 4≤n) :
    a n=((mat SphinxDirectedModel.C*(mat SphinxModel.M)^(n-4))^3).trace := by
  rw [official_sparse n hn,corner_checked]

theorem large_formulas :
    (∀ k : ℕ, 1≤k → a (3*k+2)=144) ∧ (∀ k : ℕ, 1≤k → a (3*k+1)=180*k+216) := by
  constructor
  · rintro (_ | k) hk
    · omega
    · rw [all_large _ (by omega),show 3*(k+1)+2-4=1+3*k by omega,SphinxDirected5.checked_all]
  · rintro (_ | k) hk
    · omega
    · cases k with
      | zero =>
        rw [all_large _ (by decide)]
        simpa only [show 3*1+1-4=0 by decide,pow_zero,mul_one] using SphinxDirectedModel.at_four
      | succ j =>
        rw [all_large _ (by omega),show 3*(j+1+1)+1-4=3+3*j by omega,SphinxDirected7.checked_all]
        omega

theorem of_small (one : a 1=216) (two : a 2=144) :
    (∀ k, a (3*k+2)=144) ∧ (∀ k, a (3*k+1)=180*k+216) :=
  SphinxAllDirected.registered_of_counts one two all_large

end A366704ExceptSmall
end

section
namespace SphinxListCounts

theorem sort_count (xs ys : List ℕ) (f : ℕ)
    (eqn : List.insertionSort (· ≤ ·) xs=List.insertionSort (· ≤ ·) ys) :
    xs.count f=ys.count f := by
  calc
    _ = (List.insertionSort (· ≤ ·) xs).count f := (List.perm_insertionSort (· ≤ ·) xs).symm.count_eq _
    _ = (List.insertionSort (· ≤ ·) ys).count f := congrArg (List.count f) eqn
    _ = _ := (List.perm_insertionSort (· ≤ ·) ys).count_eq _

theorem mark_count {N : ℕ} (mark : ℕ→ℕ)
    (inj : Function.Injective (fun s : Fin N => mark s.val)) (j : Fin N) (xs : List ℕ)
    (bound : ∀ x∈xs, x<N) : (xs.map mark).count (mark j.val)=xs.count j.val := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    have hq := bound q (by simp)
    have htail := ih (fun x hx => bound _ (List.mem_cons_of_mem _ hx))
    by_cases h : q=j.val
    · subst q
      simp [htail]
    · have hm : mark q≠mark j.val := by
        intro same
        have equal : (⟨q,hq⟩ : Fin N)=j := inj same
        exact h (congrArg Fin.val equal)
      simp [List.count_cons,h,hm,htail]

end SphinxListCounts
end

section
namespace SphinxIndexRows
open SphinxSparse

def edges (N : ℕ) : List ℕ → List (Edge (Fin N))
  | [] => []
  | q::qs => if h:q<N then (⟨q,h⟩,1)::edges N qs else edges N qs

theorem entries {N : ℕ} (xs : List ℕ) (j : Fin N) :
    tally (edges N xs) j=xs.count j.val := by
  induction xs with
  | nil => simp [edges,tally]
  | cons q qs ih =>
    by_cases valid : q<N
    · by_cases hit : q=j.val
      · subst q
        simp [edges,j.isLt,tally,List.count_cons] at ih ⊢
        omega
      · have different : (⟨q,valid⟩ : Fin N) ≠ j := fun e => hit (congrArg Fin.val e)
        simp [edges,valid,tally,different,List.count_cons,hit] at ih ⊢
        exact ih
    · have miss : q≠j.val := fun e => valid (e ▸ j.isLt)
      simp [edges,valid,List.count_cons,miss,ih]

end SphinxIndexRows
end

section
namespace SphinxSmall1
open OMA.S_oeis_a366704 SphinxMasks SphinxMaskCount Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cells : List Point := [(1,1), (1,4), (1,7), (1,10), (1,13), (1,16), (2,2), (2,5), (2,8), (2,11), (2,14), (2,17), (4,1), (4,4), (4,7), (4,10), (4,13), (4,16), (5,2), (5,5), (5,8), (5,11), (5,14), (7,1), (7,4), (7,7), (7,10), (7,13), (8,2), (8,5), (8,8), (8,11), (8,14), (10,1), (10,4), (10,7), (10,10), (10,13), (11,2), (11,5), (11,8), (11,11), (13,1), (13,4), (13,7), (13,10), (14,2), (14,5), (14,8), (14,11), (16,1), (16,4), (16,7), (17,2), (17,5), (19,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def catalog : List ℕ := [0x10c7, 0x20c7, 0x218e, 0x418e, 0x431c, 0x831c, 0x8638, 0x10638, 0x1c6080, 0x1c6100, 0x38c100, 0x38c200, 0x718200, 0x718400, 0x841043, 0x842086, 0x843041, 0x843084, 0x8c7000, 0x1082086, 0x108410c, 0x1086082, 0x1086108, 0x10c7000, 0x118e000, 0x210410c, 0x2108218, 0x210c104, 0x210c210, 0x218e000, 0x231c000, 0x4208218, 0x4210430, 0x4218208, 0x4218420, 0x431c000, 0x4638000, 0x8410430, 0x8430410, 0x8638000, 0x11184100, 0x210c2080, 0x22308200, 0x31082080, 0x31084100, 0x42184100, 0x44610400, 0x62104100, 0x62108200, 0x73080000, 0x73100000, 0x84308200, 0xc4208200, 0xc4210400, 0xe6100000, 0xe6200000, 0x108610400, 0x188410400, 0x188420800, 0x1cc200000, 0x1cc400000, 0x210843000, 0x211086000, 0x211841000, 0x211884000, 0x233800000, 0x421086000, 0x42210c000, 0x423082000, 0x423108000, 0x433800000, 0x467000000, 0x84210c000, 0x844218000, 0x846104000, 0x846210000, 0x867000000, 0x8ce000000, 0x1084218000, 0x1088430000, 0x108c208000, 0x108c420000, 0x10ce000000, 0x2108430000, 0x4462100000, 0x8431080000, 0x88c4200000, 0xc421080000, 0xc422100000, 0x10862100000, 0x11188400000, 0x18842100000, 0x18844200000, 0x1cc20000000, 0x1cc40000000, 0x210c4200000, 0x31084200000, 0x31088400000, 0x39840000000, 0x39880000000, 0x44211800000, 0x44423000000, 0x44610800000, 0x44622000000, 0x4ce00000000, 0x88423000000, 0x88846000000, 0x88c21000000, 0x88c44000000, 0x8ce00000000, 0x99c00000000, 0x110846000000, 0x11108c000000, 0x111842000000, 0x111888000000, 0x119c00000000, 0x133800000000, 0x22108c000000, 0x223084000000, 0x233800000000, 0x498840000000, 0x88c420000000, 0x931080000000, 0xc88420000000, 0xc88840000000, 0x1118840000000, 0x1910840000000, 0x1911080000000, 0x1d88000000000, 0x1d90000000000, 0x2231080000000, 0x3221080000000, 0x3222100000000, 0x3b10000000000, 0x3b20000000000, 0x4444600000000, 0x4488c00000000, 0x44c4200000000, 0x44c8800000000, 0x4dc0000000000, 0x8888c00000000, 0x8911800000000, 0x8988400000000, 0x8991000000000, 0x8dc0000000000, 0x9b80000000000, 0x11111800000000, 0x11223000000000, 0x11310800000000, 0x11322000000000, 0x11b80000000000, 0x29910000000000, 0x48c88000000000, 0x53220000000000, 0x68888000000000, 0x68910000000000, 0xa44c0000000000, 0xa8980000000000, 0xac440000000000, 0xac900000000000, 0xfc000000000000, 0x820ac000000000000, 0x10c3080000000000000, 0x2000048980000000000, 0x2000051300000000000, 0x2000058880000000000, 0x2000059200000000000, 0x200007c000000000000, 0x2082058000000000000, 0x20820a4000000000000, 0x20820d0000000000000, 0x20c3080000000000000, 0x42000068800000000000, 0x42080048800000000000, 0x42080051000000000000, 0x43000058000000000000, 0x63040040000000000000, 0x63080040000000000000, 0x842082080000000000000, 0x843000048000000000000, 0x843080080000000000000, 0x8842080040000000000000, 0x10000000011910000000000, 0x10000000051110000000000, 0x10000000051220000000000, 0x10000000078800000000000, 0x10000000079000000000000, 0x10002080051000000000000, 0x10800000011300000000000, 0x18800000051000000000000, 0x18840000011000000000000, 0x118c00000010000000000000, 0x200000000002223000000000, 0x210002000058000000000000, 0x210800000011100000000000, 0x210800000058000000000000, 0x210841000010000000000000, 0x218840000002000000000000, 0x218c00000010000000000000, 0x2200000000003220000000000, 0x2210000000002220000000000, 0x2210000000051000000000000, 0x2210000000052000000000000, 0x2210840000002000000000000, 0x3308000000002000000000000, 0x3310000000002000000000000, 0x22210800000010000000000000, 0x22300000000002200000000000, 0x22310000000010000000000000, 0x122210000000002000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inputs : List ℕ := [0x0, 0x820, 0x10c30, 0x20000, 0x20820, 0x20c30, 0x30c30, 0x420000, 0x420800, 0x430000, 0x430c30, 0x630400, 0x630800, 0x630c20, 0x8420820, 0x8430000, 0x8430800, 0x88420800, 0x100000000, 0x100000820, 0x100010c30, 0x100020800, 0x100020820, 0x100020c30, 0x100630400, 0x100630800, 0x100630c20, 0x108000000, 0x108000820, 0x108010c30, 0x108020820, 0x108020c30, 0x108420000, 0x108420800, 0x108420820, 0x108430000, 0x108430800, 0x108430c30, 0x108630400, 0x108630800, 0x108630c20, 0x188000000, 0x188000820, 0x188010c30, 0x188020820, 0x188020c30, 0x188400000, 0x188400820, 0x188410c30, 0x188420000, 0x188420800, 0x188420820, 0x188420c30, 0x188430c30, 0x118c000000, 0x118c000820, 0x118c010c30, 0x118c020000, 0x118c020820, 0x118c020c30, 0x118c030c30, 0x118c420000, 0x118c420800, 0x118c430c30, 0x118c630400, 0x118c630800, 0x118c630c20, 0x2000000000, 0x2000000820, 0x2000010c30, 0x2000020000, 0x2000020820, 0x2000020c30, 0x2000030c30, 0x2000420000, 0x2000420800, 0x2000430000, 0x2000430c30, 0x2000630400, 0x2000630800, 0x2000630c20, 0x2008420820, 0x2008430000, 0x2008430800, 0x2088420800, 0x2100000000, 0x2100000820, 0x2100010c30, 0x2100020000, 0x2100020800, 0x2100020820, 0x2100020c30, 0x2100030c30, 0x2100630400, 0x2100630800, 0x2100630c20, 0x2108000000, 0x2108000820, 0x2108010c30, 0x2108020820, 0x2108020c30, 0x2108410000, 0x2108410820, 0x2108420000, 0x2108420800, 0x2108420820, 0x2108430000, 0x2108430800, 0x2108430820, 0x2108430c30, 0x2108630400, 0x2108630800, 0x2108630c20, 0x2188000000, 0x2188000820, 0x2188010c30, 0x2188020820, 0x2188020c30, 0x2188400000, 0x2188400820, 0x2188410c30, 0x2188420000, 0x2188420800, 0x2188420820, 0x2188420c30, 0x2188430c30, 0x218c000000, 0x218c000820, 0x218c010c30, 0x218c020000, 0x218c020820, 0x218c020c30, 0x218c030c30, 0x218c420000, 0x218c420800, 0x218c430c30, 0x218c630400, 0x218c630800, 0x218c630c20, 0x318c000000, 0x318c000820, 0x318c010c30, 0x318c020000, 0x318c020820, 0x318c020c30, 0x318c030c30, 0x318c420000, 0x318c420800, 0x318c430c30, 0x318c630400, 0x318c630800, 0x318c630c20, 0x22000000000, 0x22000000820, 0x22000010c30, 0x22000020000, 0x22000020820, 0x22000020c30, 0x22000030c30, 0x22000420000, 0x22000420800, 0x22000430000, 0x22000430c30, 0x22000630400, 0x22000630800, 0x22000630c20, 0x22008420820, 0x22008430000, 0x22008430800, 0x22088420800, 0x22100000000, 0x22100000820, 0x22100010c30, 0x22100020000, 0x22100020820, 0x22100020c30, 0x22100030c30, 0x22100420000, 0x22100420800, 0x22100430000, 0x22100430c30, 0x22100630400, 0x22100630800, 0x22100630c20, 0x22108400000, 0x22108400820, 0x22108410c30, 0x22108420000, 0x22108420820, 0x22108420c30, 0x22108430000, 0x22108430800, 0x22108430c30, 0x22188420800, 0x2318c000000, 0x2318c000820, 0x2318c010c30, 0x2318c020000, 0x2318c020820, 0x2318c020c30, 0x2318c030c30, 0x2318c420000, 0x2318c420800, 0x2318c430c30, 0x2318c630400, 0x2318c630800, 0x2318c630c20, 0x33080000000, 0x33080000820, 0x33080010c30, 0x33080020000, 0x33080020820, 0x33080020c30, 0x33080030c30, 0x33080420000, 0x33080420800, 0x33080430000, 0x33080430c30, 0x33080630400, 0x33080630800, 0x33080630c20, 0x33088420820, 0x33088430000, 0x33088430800, 0x33100000000, 0x33100000820, 0x33100010c30, 0x33100020000, 0x33100020820, 0x33100020c30, 0x33100030c30, 0x33100420000, 0x33100420800, 0x33100430000, 0x33100430c30, 0x33100630400, 0x33100630800, 0x33100630c20, 0x33108420820, 0x33108430000, 0x33108430800, 0x33180000000, 0x33180000820, 0x33180010c30, 0x33180020800, 0x33180020820, 0x33180020c30, 0x33180630400, 0x33180630800, 0x33180630c20, 0x33188000000, 0x33188000820, 0x33188010c30, 0x33188020820, 0x33188020c30, 0x33188420000, 0x33188420800, 0x33188420820, 0x33188430000, 0x33188430800, 0x33188430c30, 0x33188630400, 0x33188630800, 0x33188630c20, 0x222108000000, 0x222108000820, 0x222108010c30, 0x222108020000, 0x222108020820, 0x222108020c30, 0x222108030c30, 0x222108420000, 0x222108420800, 0x222108430c30, 0x222108630400, 0x222108630800, 0x222108630c20, 0x223000000000, 0x223000000820, 0x223000010c30, 0x223000020000, 0x223000020820, 0x223000020c30, 0x223000030c30, 0x223000420000, 0x223000420800, 0x223000430000, 0x223000430c30, 0x223000630400, 0x223000630800, 0x223000630c20, 0x223008420820, 0x223008430000, 0x223008430800, 0x223088420800, 0x223100000000, 0x223100000820, 0x223100010c30, 0x223100020000, 0x223100020800, 0x223100020820, 0x223100020c30, 0x223100030c30, 0x223100420000, 0x223100420800, 0x223100430c30, 0x223100630400, 0x223100630800, 0x223100630c20, 0x223108420820, 0x223108430000, 0x223108430800, 0x223188000000, 0x223188000820, 0x223188010c30, 0x223188020820, 0x223188020c30, 0x223188400000, 0x223188400820, 0x223188410c30, 0x223188420000, 0x223188420800, 0x223188420820, 0x223188420c30, 0x223188430c30, 0x1222100000000, 0x1222100000820, 0x1222100010c30, 0x1222100020000, 0x1222100020820, 0x1222100020c30, 0x1222100030c30, 0x1222100420000, 0x1222100420800, 0x1222100430000, 0x1222100430c30, 0x1222100630400, 0x1222100630800, 0x1222100630c20, 0x1222108420820, 0x1222108430000, 0x1222108430800, 0x1222188420800]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def state (i : ℕ) : ℕ := (if i<171 then (if i<85 then (if i<42 then (if i<21 then (if i<10 then (if i<5 then (if i<2 then (if i<1 then 0x0 else 0x820) else (if i<3 then 0x10c30 else (if i<4 then 0x20000 else 0x20820))) else (if i<7 then (if i<6 then 0x20c30 else 0x30c30) else (if i<8 then 0x420000 else (if i<9 then 0x420800 else 0x430000)))) else (if i<15 then (if i<12 then (if i<11 then 0x430c30 else 0x630400) else (if i<13 then 0x630800 else (if i<14 then 0x630c20 else 0x8420820))) else (if i<18 then (if i<16 then 0x8430000 else (if i<17 then 0x8430800 else 0x88420800)) else (if i<19 then 0x100000000 else (if i<20 then 0x100000820 else 0x100010c30))))) else (if i<31 then (if i<26 then (if i<23 then (if i<22 then 0x100020800 else 0x100020820) else (if i<24 then 0x100020c30 else (if i<25 then 0x100630400 else 0x100630800))) else (if i<28 then (if i<27 then 0x100630c20 else 0x108000000) else (if i<29 then 0x108000820 else (if i<30 then 0x108010c30 else 0x108020820)))) else (if i<36 then (if i<33 then (if i<32 then 0x108020c30 else 0x108420000) else (if i<34 then 0x108420800 else (if i<35 then 0x108420820 else 0x108430000))) else (if i<39 then (if i<37 then 0x108430800 else (if i<38 then 0x108430c30 else 0x108630400)) else (if i<40 then 0x108630800 else (if i<41 then 0x108630c20 else 0x188000000)))))) else (if i<63 then (if i<52 then (if i<47 then (if i<44 then (if i<43 then 0x188000820 else 0x188010c30) else (if i<45 then 0x188020820 else (if i<46 then 0x188020c30 else 0x188400000))) else (if i<49 then (if i<48 then 0x188400820 else 0x188410c30) else (if i<50 then 0x188420000 else (if i<51 then 0x188420800 else 0x188420820)))) else (if i<57 then (if i<54 then (if i<53 then 0x188420c30 else 0x188430c30) else (if i<55 then 0x118c000000 else (if i<56 then 0x118c000820 else 0x118c010c30))) else (if i<60 then (if i<58 then 0x118c020000 else (if i<59 then 0x118c020820 else 0x118c020c30)) else (if i<61 then 0x118c030c30 else (if i<62 then 0x118c420000 else 0x118c420800))))) else (if i<74 then (if i<68 then (if i<65 then (if i<64 then 0x118c430c30 else 0x118c630400) else (if i<66 then 0x118c630800 else (if i<67 then 0x118c630c20 else 0x2000000000))) else (if i<71 then (if i<69 then 0x2000000820 else (if i<70 then 0x2000010c30 else 0x2000020000)) else (if i<72 then 0x2000020820 else (if i<73 then 0x2000020c30 else 0x2000030c30)))) else (if i<79 then (if i<76 then (if i<75 then 0x2000420000 else 0x2000420800) else (if i<77 then 0x2000430000 else (if i<78 then 0x2000430c30 else 0x2000630400))) else (if i<82 then (if i<80 then 0x2000630800 else (if i<81 then 0x2000630c20 else 0x2008420820)) else (if i<83 then 0x2008430000 else (if i<84 then 0x2008430800 else 0x2088420800))))))) else (if i<128 then (if i<106 then (if i<95 then (if i<90 then (if i<87 then (if i<86 then 0x2100000000 else 0x2100000820) else (if i<88 then 0x2100010c30 else (if i<89 then 0x2100020000 else 0x2100020800))) else (if i<92 then (if i<91 then 0x2100020820 else 0x2100020c30) else (if i<93 then 0x2100030c30 else (if i<94 then 0x2100630400 else 0x2100630800)))) else (if i<100 then (if i<97 then (if i<96 then 0x2100630c20 else 0x2108000000) else (if i<98 then 0x2108000820 else (if i<99 then 0x2108010c30 else 0x2108020820))) else (if i<103 then (if i<101 then 0x2108020c30 else (if i<102 then 0x2108410000 else 0x2108410820)) else (if i<104 then 0x2108420000 else (if i<105 then 0x2108420800 else 0x2108420820))))) else (if i<117 then (if i<111 then (if i<108 then (if i<107 then 0x2108430000 else 0x2108430800) else (if i<109 then 0x2108430820 else (if i<110 then 0x2108430c30 else 0x2108630400))) else (if i<114 then (if i<112 then 0x2108630800 else (if i<113 then 0x2108630c20 else 0x2188000000)) else (if i<115 then 0x2188000820 else (if i<116 then 0x2188010c30 else 0x2188020820)))) else (if i<122 then (if i<119 then (if i<118 then 0x2188020c30 else 0x2188400000) else (if i<120 then 0x2188400820 else (if i<121 then 0x2188410c30 else 0x2188420000))) else (if i<125 then (if i<123 then 0x2188420800 else (if i<124 then 0x2188420820 else 0x2188420c30)) else (if i<126 then 0x2188430c30 else (if i<127 then 0x218c000000 else 0x218c000820)))))) else (if i<149 then (if i<138 then (if i<133 then (if i<130 then (if i<129 then 0x218c010c30 else 0x218c020000) else (if i<131 then 0x218c020820 else (if i<132 then 0x218c020c30 else 0x218c030c30))) else (if i<135 then (if i<134 then 0x218c420000 else 0x218c420800) else (if i<136 then 0x218c430c30 else (if i<137 then 0x218c630400 else 0x218c630800)))) else (if i<143 then (if i<140 then (if i<139 then 0x218c630c20 else 0x318c000000) else (if i<141 then 0x318c000820 else (if i<142 then 0x318c010c30 else 0x318c020000))) else (if i<146 then (if i<144 then 0x318c020820 else (if i<145 then 0x318c020c30 else 0x318c030c30)) else (if i<147 then 0x318c420000 else (if i<148 then 0x318c420800 else 0x318c430c30))))) else (if i<160 then (if i<154 then (if i<151 then (if i<150 then 0x318c630400 else 0x318c630800) else (if i<152 then 0x318c630c20 else (if i<153 then 0x22000000000 else 0x22000000820))) else (if i<157 then (if i<155 then 0x22000010c30 else (if i<156 then 0x22000020000 else 0x22000020820)) else (if i<158 then 0x22000020c30 else (if i<159 then 0x22000030c30 else 0x22000420000)))) else (if i<165 then (if i<162 then (if i<161 then 0x22000420800 else 0x22000430000) else (if i<163 then 0x22000430c30 else (if i<164 then 0x22000630400 else 0x22000630800))) else (if i<168 then (if i<166 then 0x22000630c20 else (if i<167 then 0x22008420820 else 0x22008430000)) else (if i<169 then 0x22008430800 else (if i<170 then 0x22088420800 else 0x22100000000)))))))) else (if i<257 then (if i<214 then (if i<192 then (if i<181 then (if i<176 then (if i<173 then (if i<172 then 0x22100000820 else 0x22100010c30) else (if i<174 then 0x22100020000 else (if i<175 then 0x22100020820 else 0x22100020c30))) else (if i<178 then (if i<177 then 0x22100030c30 else 0x22100420000) else (if i<179 then 0x22100420800 else (if i<180 then 0x22100430000 else 0x22100430c30)))) else (if i<186 then (if i<183 then (if i<182 then 0x22100630400 else 0x22100630800) else (if i<184 then 0x22100630c20 else (if i<185 then 0x22108400000 else 0x22108400820))) else (if i<189 then (if i<187 then 0x22108410c30 else (if i<188 then 0x22108420000 else 0x22108420820)) else (if i<190 then 0x22108420c30 else (if i<191 then 0x22108430000 else 0x22108430800))))) else (if i<203 then (if i<197 then (if i<194 then (if i<193 then 0x22108430c30 else 0x22188420800) else (if i<195 then 0x2318c000000 else (if i<196 then 0x2318c000820 else 0x2318c010c30))) else (if i<200 then (if i<198 then 0x2318c020000 else (if i<199 then 0x2318c020820 else 0x2318c020c30)) else (if i<201 then 0x2318c030c30 else (if i<202 then 0x2318c420000 else 0x2318c420800)))) else (if i<208 then (if i<205 then (if i<204 then 0x2318c430c30 else 0x2318c630400) else (if i<206 then 0x2318c630800 else (if i<207 then 0x2318c630c20 else 0x33080000000))) else (if i<211 then (if i<209 then 0x33080000820 else (if i<210 then 0x33080010c30 else 0x33080020000)) else (if i<212 then 0x33080020820 else (if i<213 then 0x33080020c30 else 0x33080030c30)))))) else (if i<235 then (if i<224 then (if i<219 then (if i<216 then (if i<215 then 0x33080420000 else 0x33080420800) else (if i<217 then 0x33080430000 else (if i<218 then 0x33080430c30 else 0x33080630400))) else (if i<221 then (if i<220 then 0x33080630800 else 0x33080630c20) else (if i<222 then 0x33088420820 else (if i<223 then 0x33088430000 else 0x33088430800)))) else (if i<229 then (if i<226 then (if i<225 then 0x33100000000 else 0x33100000820) else (if i<227 then 0x33100010c30 else (if i<228 then 0x33100020000 else 0x33100020820))) else (if i<232 then (if i<230 then 0x33100020c30 else (if i<231 then 0x33100030c30 else 0x33100420000)) else (if i<233 then 0x33100420800 else (if i<234 then 0x33100430000 else 0x33100430c30))))) else (if i<246 then (if i<240 then (if i<237 then (if i<236 then 0x33100630400 else 0x33100630800) else (if i<238 then 0x33100630c20 else (if i<239 then 0x33108420820 else 0x33108430000))) else (if i<243 then (if i<241 then 0x33108430800 else (if i<242 then 0x33180000000 else 0x33180000820)) else (if i<244 then 0x33180010c30 else (if i<245 then 0x33180020800 else 0x33180020820)))) else (if i<251 then (if i<248 then (if i<247 then 0x33180020c30 else 0x33180630400) else (if i<249 then 0x33180630800 else (if i<250 then 0x33180630c20 else 0x33188000000))) else (if i<254 then (if i<252 then 0x33188000820 else (if i<253 then 0x33188010c30 else 0x33188020820)) else (if i<255 then 0x33188020c30 else (if i<256 then 0x33188420000 else 0x33188420800))))))) else (if i<300 then (if i<278 then (if i<267 then (if i<262 then (if i<259 then (if i<258 then 0x33188420820 else 0x33188430000) else (if i<260 then 0x33188430800 else (if i<261 then 0x33188430c30 else 0x33188630400))) else (if i<264 then (if i<263 then 0x33188630800 else 0x33188630c20) else (if i<265 then 0x222108000000 else (if i<266 then 0x222108000820 else 0x222108010c30)))) else (if i<272 then (if i<269 then (if i<268 then 0x222108020000 else 0x222108020820) else (if i<270 then 0x222108020c30 else (if i<271 then 0x222108030c30 else 0x222108420000))) else (if i<275 then (if i<273 then 0x222108420800 else (if i<274 then 0x222108430c30 else 0x222108630400)) else (if i<276 then 0x222108630800 else (if i<277 then 0x222108630c20 else 0x223000000000))))) else (if i<289 then (if i<283 then (if i<280 then (if i<279 then 0x223000000820 else 0x223000010c30) else (if i<281 then 0x223000020000 else (if i<282 then 0x223000020820 else 0x223000020c30))) else (if i<286 then (if i<284 then 0x223000030c30 else (if i<285 then 0x223000420000 else 0x223000420800)) else (if i<287 then 0x223000430000 else (if i<288 then 0x223000430c30 else 0x223000630400)))) else (if i<294 then (if i<291 then (if i<290 then 0x223000630800 else 0x223000630c20) else (if i<292 then 0x223008420820 else (if i<293 then 0x223008430000 else 0x223008430800))) else (if i<297 then (if i<295 then 0x223088420800 else (if i<296 then 0x223100000000 else 0x223100000820)) else (if i<298 then 0x223100010c30 else (if i<299 then 0x223100020000 else 0x223100020800)))))) else (if i<321 then (if i<310 then (if i<305 then (if i<302 then (if i<301 then 0x223100020820 else 0x223100020c30) else (if i<303 then 0x223100030c30 else (if i<304 then 0x223100420000 else 0x223100420800))) else (if i<307 then (if i<306 then 0x223100430c30 else 0x223100630400) else (if i<308 then 0x223100630800 else (if i<309 then 0x223100630c20 else 0x223108420820)))) else (if i<315 then (if i<312 then (if i<311 then 0x223108430000 else 0x223108430800) else (if i<313 then 0x223188000000 else (if i<314 then 0x223188000820 else 0x223188010c30))) else (if i<318 then (if i<316 then 0x223188020820 else (if i<317 then 0x223188020c30 else 0x223188400000)) else (if i<319 then 0x223188400820 else (if i<320 then 0x223188410c30 else 0x223188420000))))) else (if i<332 then (if i<326 then (if i<323 then (if i<322 then 0x223188420800 else 0x223188420820) else (if i<324 then 0x223188420c30 else (if i<325 then 0x223188430c30 else 0x1222100000000))) else (if i<329 then (if i<327 then 0x1222100000820 else (if i<328 then 0x1222100010c30 else 0x1222100020000)) else (if i<330 then 0x1222100020820 else (if i<331 then 0x1222100020c30 else 0x1222100030c30)))) else (if i<337 then (if i<334 then (if i<333 then 0x1222100420000 else 0x1222100420800) else (if i<335 then 0x1222100430000 else (if i<336 then 0x1222100430c30 else 0x1222100630400))) else (if i<340 then (if i<338 then 0x1222100630800 else (if i<339 then 0x1222100630c20 else 0x1222108420820)) else (if i<341 then 0x1222108430000 else (if i<342 then 0x1222108430800 else 0x1222188420800)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def expected (i : ℕ) : List ℕ := (if i<171 then (if i<85 then (if i<42 then (if i<21 then (if i<10 then (if i<5 then (if i<2 then (if i<1 then [75, 75, 75, 86, 89, 89, 89, 113, 113, 113, 218, 218, 218, 219, 219, 219, 235, 235, 235, 236, 236, 236, 256, 256, 256, 336, 336, 336, 337, 337, 337, 342, 342, 342] else [20, 20, 20, 23, 23, 23, 34, 34, 34, 36, 36, 36, 63, 63, 63, 135, 135, 135, 273, 273, 273, 305, 305, 305]) else (if i<3 then [] else (if i<4 then [] else [87, 87, 87, 91, 91, 91, 105, 105, 105, 107, 107, 107, 116, 116, 148, 285, 299, 312]))) else (if i<7 then (if i<6 then [] else []) else (if i<8 then [] else (if i<9 then [67, 73, 93, 94, 122, 151, 319, 323] else [])))) else (if i<15 then (if i<12 then (if i<11 then [] else []) else (if i<13 then [] else (if i<14 then [] else []))) else (if i<18 then (if i<16 then [] else (if i<17 then [] else [])) else (if i<19 then [] else (if i<20 then [67, 67, 73, 73, 93, 93, 94, 94, 122, 122, 151, 151, 319, 319, 323, 323] else []))))) else (if i<31 then (if i<26 then (if i<23 then (if i<22 then [67, 67, 73, 73, 93, 93, 94, 94, 122, 122, 151, 151, 319, 319, 323, 323] else []) else (if i<24 then [71, 120, 120, 124, 124, 186, 189, 209, 212, 221, 223, 226, 229, 238, 240, 327, 330, 339, 341] else (if i<25 then [] else [86]))) else (if i<28 then (if i<27 then [] else []) else (if i<29 then [] else (if i<30 then [] else [])))) else (if i<36 then (if i<33 then (if i<32 then [118, 125, 171, 184, 192, 207, 213, 224, 230, 247, 248, 325, 331] else []) else (if i<34 then [] else (if i<35 then [] else []))) else (if i<39 then (if i<37 then [71, 71, 120, 120, 120, 120, 124, 124, 124, 124, 186, 186, 189, 189, 209, 209, 212, 212, 221, 221, 223, 223, 226, 226, 229, 229, 238, 238, 240, 240, 327, 327, 330, 330, 339, 339, 341, 341] else (if i<38 then [67, 67, 73, 73, 93, 93, 94, 94, 122, 122, 151, 151, 319, 319, 323, 323] else [])) else (if i<40 then [243, 243, 243, 246, 246, 246, 257, 257, 257, 259, 259, 259] else (if i<41 then [] else [])))))) else (if i<63 then (if i<52 then (if i<47 then (if i<44 then (if i<43 then [] else []) else (if i<45 then [71, 120, 120, 120, 120, 124, 124, 124, 124, 186, 186, 189, 189, 209, 209, 212, 212, 221, 221, 223, 223, 226, 226, 229, 229, 238, 238, 240, 240, 327, 327, 330, 330, 339, 339, 341, 341] else (if i<46 then [217, 234, 335] else []))) else (if i<49 then (if i<48 then [] else []) else (if i<50 then [] else (if i<51 then [75, 75, 75, 86, 89, 89, 89, 113, 113, 113, 218, 218, 218, 219, 219, 219, 235, 235, 235, 236, 236, 236, 256, 256, 256, 336, 336, 336, 337, 337, 337, 342, 342, 342] else [])))) else (if i<57 then (if i<54 then (if i<53 then [87, 87, 87, 91, 91, 91, 105, 105, 105, 107, 107, 107, 116, 116, 148, 285, 299, 312] else []) else (if i<55 then [] else (if i<56 then [] else []))) else (if i<60 then (if i<58 then [] else (if i<59 then [] else [])) else (if i<61 then [] else (if i<62 then [] else []))))) else (if i<74 then (if i<68 then (if i<65 then (if i<64 then [] else []) else (if i<66 then [215, 215, 232, 232, 333, 333] else (if i<67 then [] else []))) else (if i<71 then (if i<69 then [] else (if i<70 then [] else [])) else (if i<72 then [1, 98, 100, 152, 158, 181, 182, 193, 206, 242, 260] else (if i<73 then [] else [])))) else (if i<79 then (if i<76 then (if i<75 then [] else [172, 172, 175, 175, 188, 188, 191, 191, 203]) else (if i<77 then [] else (if i<78 then [] else []))) else (if i<82 then (if i<80 then [] else (if i<81 then [] else [])) else (if i<83 then [] else (if i<84 then [] else []))))))) else (if i<128 then (if i<106 then (if i<95 then (if i<90 then (if i<87 then (if i<86 then [] else [172, 172, 172, 172, 172, 175, 175, 175, 175, 175, 188, 188, 188, 188, 188, 191, 191, 191, 191, 191, 203, 203, 203]) else (if i<88 then [] else (if i<89 then [] else [123, 172, 172, 172, 172, 172, 175, 175, 175, 175, 175, 188, 188, 188, 188, 188, 188, 191, 191, 191, 191, 191, 203, 203, 203, 211, 228, 263, 329]))) else (if i<92 then (if i<91 then [170, 176] else [118, 125, 171, 184, 192, 207, 213, 224, 230, 247, 248, 325, 331]) else (if i<93 then [] else (if i<94 then [] else [243, 243, 243, 246, 246, 246, 257, 257, 257, 259, 259, 259])))) else (if i<100 then (if i<97 then (if i<96 then [] else []) else (if i<98 then [] else (if i<99 then [] else [56, 56, 59, 59, 109, 109, 109, 128, 128, 131, 131, 266, 266, 269, 269, 297, 297, 297, 301, 301, 301, 309, 309, 309, 311, 311, 311]))) else (if i<103 then (if i<101 then [20, 23, 34, 36, 63, 135, 273, 305] else (if i<102 then [] else [])) else (if i<104 then [] else (if i<105 then [64, 64, 64, 64, 65, 65, 65, 65, 112, 120, 124, 136, 136, 136, 136, 137, 137, 137, 137, 186, 189, 209, 212, 221, 223, 226, 229, 238, 240, 274, 274, 274, 274, 275, 275, 275, 275, 277, 283, 306, 306, 306, 306, 306, 307, 307, 307, 307, 307, 321, 321, 321, 321, 321, 327, 330, 339, 341] else []))))) else (if i<117 then (if i<111 then (if i<108 then (if i<107 then [] else []) else (if i<109 then [] else (if i<110 then [172, 172, 172, 172, 172, 175, 175, 175, 175, 175, 188, 188, 188, 188, 188, 191, 191, 191, 191, 191, 203, 203, 203] else []))) else (if i<114 then (if i<112 then [0, 0, 6, 6, 66, 66, 99, 99, 99, 138, 138, 276, 276, 308, 308] else (if i<113 then [98, 100] else [])) else (if i<115 then [] else (if i<116 then [] else [])))) else (if i<122 then (if i<119 then (if i<118 then [] else []) else (if i<120 then [] else (if i<121 then [] else []))) else (if i<125 then (if i<123 then [] else (if i<124 then [] else [1, 152, 158, 181, 182, 193, 206, 242, 260])) else (if i<126 then [] else (if i<127 then [] else [])))))) else (if i<149 then (if i<138 then (if i<133 then (if i<130 then (if i<129 then [] else []) else (if i<131 then [196, 199] else (if i<132 then [172, 172, 172, 175, 175, 175, 188, 188, 188, 191, 191, 191, 203, 203] else []))) else (if i<135 then (if i<134 then [] else [0, 178, 204, 205, 241]) else (if i<136 then [] else (if i<137 then [] else [1, 152, 158, 181, 182, 193, 206, 242, 260])))) else (if i<143 then (if i<140 then (if i<139 then [] else []) else (if i<141 then [] else (if i<142 then [] else []))) else (if i<146 then (if i<144 then [] else (if i<145 then [170, 176] else [])) else (if i<147 then [] else (if i<148 then [] else []))))) else (if i<160 then (if i<154 then (if i<151 then (if i<150 then [] else [4, 4, 4, 4, 9, 9, 88, 88, 96, 96, 245, 245, 310, 310]) else (if i<152 then [] else (if i<153 then [] else []))) else (if i<157 then (if i<155 then [] else (if i<156 then [] else [288, 289, 294, 313])) else (if i<158 then [] else (if i<159 then [] else [])))) else (if i<165 then (if i<162 then (if i<161 then [279, 282, 291, 293] else []) else (if i<163 then [] else (if i<164 then [] else []))) else (if i<168 then (if i<166 then [] else (if i<167 then [] else [])) else (if i<169 then [] else (if i<170 then [] else [])))))))) else (if i<257 then (if i<214 then (if i<192 then (if i<181 then (if i<176 then (if i<173 then (if i<172 then [279, 279, 282, 282, 291, 291, 293, 293] else []) else (if i<174 then [] else (if i<175 then [64, 65, 120, 124, 136, 137, 186, 189, 209, 212, 221, 223, 226, 229, 238, 240, 274, 275, 277, 283, 306, 306, 307, 307, 321, 321, 327, 330, 339, 341] else [217, 234, 335]))) else (if i<178 then (if i<177 then [] else []) else (if i<179 then [218, 218, 218, 218, 218, 219, 219, 219, 219, 219, 235, 235, 235, 235, 235, 236, 236, 236, 236, 236, 256, 256, 256, 256, 256, 256, 256, 256, 297, 297, 297, 297, 301, 301, 301, 301, 309, 309, 309, 309, 311, 311, 311, 311, 315, 315, 315, 336, 336, 336, 336, 336, 337, 337, 337, 337, 337, 342, 342, 342, 342, 342] else (if i<180 then [] else [])))) else (if i<186 then (if i<183 then (if i<182 then [] else [220, 237, 338]) else (if i<184 then [] else (if i<185 then [] else []))) else (if i<189 then (if i<187 then [] else (if i<188 then [] else [])) else (if i<190 then [] else (if i<191 then [] else []))))) else (if i<203 then (if i<197 then (if i<194 then (if i<193 then [279, 279, 282, 282, 291, 291, 293, 293] else []) else (if i<195 then [] else (if i<196 then [] else []))) else (if i<200 then (if i<198 then [] else (if i<199 then [] else [64, 65, 120, 124, 136, 137, 186, 189, 209, 212, 221, 223, 226, 229, 238, 240, 274, 275, 277, 283, 306, 306, 307, 307, 321, 321, 327, 330, 339, 341])) else (if i<201 then [] else (if i<202 then [] else [])))) else (if i<208 then (if i<205 then (if i<204 then [] else []) else (if i<206 then [218, 218, 218, 219, 219, 219, 235, 235, 235, 236, 236, 236, 256, 256, 256, 256, 256, 297, 297, 297, 301, 301, 301, 309, 309, 309, 311, 311, 311, 315, 315, 336, 336, 336, 337, 337, 337, 342, 342, 342] else (if i<207 then [] else []))) else (if i<211 then (if i<209 then [] else (if i<210 then [] else [])) else (if i<212 then [252, 254] else (if i<213 then [] else [])))))) else (if i<235 then (if i<224 then (if i<219 then (if i<216 then (if i<215 then [] else []) else (if i<217 then [] else (if i<218 then [] else []))) else (if i<221 then (if i<220 then [] else []) else (if i<222 then [] else (if i<223 then [] else [])))) else (if i<229 then (if i<226 then (if i<225 then [] else []) else (if i<227 then [] else (if i<228 then [] else [252, 254]))) else (if i<232 then (if i<230 then [260] else (if i<231 then [] else [])) else (if i<233 then [121, 187, 210, 227, 261, 262, 328] else (if i<234 then [] else []))))) else (if i<246 then (if i<240 then (if i<237 then (if i<236 then [] else [123, 188, 211, 228, 263, 329]) else (if i<238 then [] else (if i<239 then [] else []))) else (if i<243 then (if i<241 then [260, 260] else (if i<242 then [] else [])) else (if i<244 then [] else (if i<245 then [] else [])))) else (if i<251 then (if i<248 then (if i<247 then [] else []) else (if i<249 then [] else (if i<250 then [] else []))) else (if i<254 then (if i<252 then [] else (if i<253 then [] else [260])) else (if i<255 then [] else (if i<256 then [] else [123, 188, 211, 228, 263, 329]))))))) else (if i<300 then (if i<278 then (if i<267 then (if i<262 then (if i<259 then (if i<258 then [] else []) else (if i<260 then [] else (if i<261 then [] else []))) else (if i<264 then (if i<263 then [253, 277, 283] else [252, 254]) else (if i<265 then [] else (if i<266 then [] else [])))) else (if i<272 then (if i<269 then (if i<268 then [] else []) else (if i<270 then [] else (if i<271 then [] else []))) else (if i<275 then (if i<273 then [] else (if i<274 then [120, 120, 124, 124, 186, 186, 189, 189, 209, 209, 212, 212, 221, 221, 223, 223, 226, 226, 229, 229, 238, 238, 240, 240, 327, 327, 330, 330, 339, 339, 341, 341] else [])) else (if i<276 then [] else (if i<277 then [] else [215, 215, 215, 232, 232, 232, 242, 244, 244, 244, 333, 333, 333]))))) else (if i<289 then (if i<283 then (if i<280 then (if i<279 then [] else []) else (if i<281 then [] else (if i<282 then [243, 243, 243, 246, 246, 246, 257, 257, 257, 259, 259, 259] else []))) else (if i<286 then (if i<284 then [] else (if i<285 then [] else [118, 125, 171, 184, 192, 207, 213, 224, 230, 247, 248, 325, 331])) else (if i<287 then [] else (if i<288 then [] else [])))) else (if i<294 then (if i<291 then (if i<290 then [] else []) else (if i<292 then [] else (if i<293 then [] else []))) else (if i<297 then (if i<295 then [] else (if i<296 then [] else [118, 118, 125, 125, 171, 171, 184, 184, 192, 192, 207, 207, 213, 213, 224, 224, 230, 230, 247, 247, 248, 248, 325, 325, 331, 331])) else (if i<298 then [] else (if i<299 then [] else [118, 118, 125, 125, 171, 171, 184, 184, 192, 192, 207, 207, 213, 213, 224, 224, 230, 230, 247, 247, 248, 248, 325, 325, 331, 331])))))) else (if i<321 then (if i<310 then (if i<305 then (if i<302 then (if i<301 then [] else [123, 172, 175, 188, 188, 191, 211, 228, 329]) else (if i<303 then [] else (if i<304 then [] else [241]))) else (if i<307 then (if i<306 then [] else []) else (if i<308 then [242] else (if i<309 then [] else [])))) else (if i<315 then (if i<312 then (if i<311 then [] else [123, 123, 172, 172, 175, 175, 188, 188, 188, 188, 191, 191, 211, 211, 228, 228, 329, 329]) else (if i<313 then [] else (if i<314 then [] else []))) else (if i<318 then (if i<316 then [123, 172, 175, 188, 188, 191, 211, 228, 329] else (if i<317 then [] else [])) else (if i<319 then [] else (if i<320 then [] else []))))) else (if i<332 then (if i<326 then (if i<323 then (if i<322 then [215, 215, 215, 232, 232, 232, 242, 244, 244, 244, 333, 333, 333] else []) else (if i<324 then [243, 243, 243, 246, 246, 246, 257, 257, 257, 259, 259, 259] else (if i<325 then [] else []))) else (if i<329 then (if i<327 then [243, 243, 243, 246, 246, 246, 257, 257, 257, 259, 259, 259] else (if i<328 then [] else [])) else (if i<330 then [] else (if i<331 then [] else [])))) else (if i<337 then (if i<334 then (if i<333 then [] else [174, 174, 174]) else (if i<335 then [] else (if i<336 then [] else []))) else (if i<340 then (if i<338 then [] else (if i<339 then [] else [])) else (if i<341 then [] else (if i<342 then [] else [])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def options (i : ℕ) : List ℕ := (if i<28 then (if i<14 then (if i<7 then (if i<3 then (if i<1 then [0x10c7, 0x20c7, 0x841043, 0x843041] else (if i<2 then [0x10c7, 0x20c7, 0x218e, 0x418e, 0x841043, 0x842086, 0x1082086, 0x1086082] else [0x10c7, 0x20c7, 0x218e, 0x418e, 0x431c, 0x831c, 0x842086, 0x843084, 0x1082086, 0x108410c, 0x210410c, 0x210c104])) else (if i<5 then (if i<4 then [0x218e, 0x418e, 0x431c, 0x831c, 0x8638, 0x10638, 0x108410c, 0x1086108, 0x210410c, 0x2108218, 0x4208218, 0x4218208] else [0x431c, 0x831c, 0x8638, 0x10638, 0x2108218, 0x210c210, 0x4208218, 0x4210430, 0x8410430, 0x8430410]) else (if i<6 then [0x8638, 0x10638, 0x4210430, 0x4218420, 0x8410430] else [0x10c7, 0x20c7, 0x841043, 0x843041]))) else (if i<10 then (if i<8 then [0x10c7, 0x20c7, 0x218e, 0x418e, 0x1c6080, 0x842086, 0x843084, 0x1082086, 0x1086082, 0x210c2080, 0x31082080] else (if i<9 then [0x218e, 0x418e, 0x431c, 0x831c, 0x1c6100, 0x38c100, 0x108410c, 0x1086108, 0x210410c, 0x210c104, 0x11184100, 0x31084100, 0x42184100, 0x62104100] else [0x431c, 0x831c, 0x8638, 0x10638, 0x38c200, 0x718200, 0x2108218, 0x210c210, 0x4208218, 0x4218208, 0x22308200, 0x62108200, 0x84308200, 0xc4208200])) else (if i<12 then (if i<11 then [0x8638, 0x10638, 0x718400, 0x4210430, 0x4218420, 0x8410430, 0x8430410, 0x44610400, 0xc4210400, 0x108610400, 0x188410400] else [0x188420800]) else (if i<13 then [0x10c7, 0x841043, 0x843041, 0x843084, 0x8c7000, 0x10c7000, 0x210843000, 0x211841000] else [0x20c7, 0x218e, 0x1c6080, 0x1c6100, 0x842086, 0x843041, 0x843084, 0x8c7000, 0x1082086, 0x1086082, 0x1086108, 0x10c7000, 0x118e000, 0x218e000, 0x210c2080, 0x31082080, 0x210843000, 0x211086000, 0x421086000, 0x423082000])))) else (if i<21 then (if i<17 then (if i<15 then [0x418e, 0x431c, 0x1c6080, 0x1c6100, 0x38c100, 0x38c200, 0x8c7000, 0x108410c, 0x1086082, 0x1086108, 0x10c7000, 0x118e000, 0x210410c, 0x210c104, 0x210c210, 0x218e000, 0x231c000, 0x431c000, 0x11184100, 0x31084100, 0x42184100, 0x62104100, 0x211086000, 0x211884000, 0x421086000, 0x42210c000, 0x84210c000, 0x846104000] else (if i<16 then [0x831c, 0x8638, 0x38c100, 0x38c200, 0x718200, 0x718400, 0x118e000, 0x2108218, 0x210c104, 0x210c210, 0x218e000, 0x231c000, 0x4208218, 0x4218208, 0x4218420, 0x431c000, 0x4638000, 0x8638000, 0x22308200, 0x62108200, 0x84308200, 0xc4208200, 0x42210c000, 0x423108000, 0x84210c000, 0x844218000, 0x1084218000, 0x108c208000] else [0x10638, 0x718200, 0x718400, 0x231c000, 0x4210430, 0x4218208, 0x4218420, 0x431c000, 0x4638000, 0x8410430, 0x8430410, 0x8638000, 0x44610400, 0xc4210400, 0x108610400, 0x188410400, 0x844218000, 0x846210000, 0x1084218000, 0x1088430000, 0x2108430000])) else (if i<19 then (if i<18 then [0x4638000, 0x8430410, 0x8638000, 0x188420800, 0x1088430000, 0x108c420000, 0x2108430000] else [0x1c6080, 0x1c6100, 0x841043, 0x842086, 0x843041, 0x843084, 0x8c7000, 0x10c7000, 0x210c2080, 0x210843000, 0x211841000]) else (if i<20 then [0x1c6080, 0x1c6100, 0x38c100, 0x38c200, 0x8c7000, 0x1082086, 0x108410c, 0x1086082, 0x1086108, 0x10c7000, 0x118e000, 0x218e000, 0x11184100, 0x210c2080, 0x31082080, 0x31084100, 0x42184100, 0x73080000, 0x211086000, 0x211884000, 0x421086000, 0x423082000, 0x8431080000, 0xc421080000] else [0x1c6080, 0x1c6100, 0x38c100, 0x38c200, 0x718200, 0x718400, 0x118e000, 0x210410c, 0x2108218, 0x210c104, 0x210c210, 0x218e000, 0x231c000, 0x431c000, 0x11184100, 0x22308200, 0x42184100, 0x62104100, 0x62108200, 0x73100000, 0x84308200, 0xe6100000, 0x42210c000, 0x423108000, 0x84210c000, 0x846104000, 0x4462100000, 0xc422100000, 0x10862100000, 0x18842100000]))) else (if i<24 then (if i<22 then [0x38c100, 0x38c200, 0x718200, 0x718400, 0x231c000, 0x4208218, 0x4210430, 0x4218208, 0x4218420, 0x431c000, 0x4638000, 0x8638000, 0x22308200, 0x44610400, 0x84308200, 0xc4208200, 0xc4210400, 0xe6200000, 0x108610400, 0x1cc200000, 0x844218000, 0x846210000, 0x1084218000, 0x108c208000, 0x88c4200000, 0x18844200000, 0x210c4200000, 0x31084200000] else (if i<23 then [0x718200, 0x718400, 0x4638000, 0x8410430, 0x8430410, 0x8638000, 0x44610400, 0x108610400, 0x188410400, 0x188420800, 0x1cc400000, 0x1088430000, 0x108c420000, 0x2108430000, 0x11188400000, 0x31088400000] else [0x841043, 0x842086, 0x843041, 0x843084, 0x8c7000, 0x210843000, 0x211841000, 0x211884000, 0x233800000, 0x433800000, 0x44211800000, 0x44610800000])) else (if i<26 then (if i<25 then [0x1082086, 0x108410c, 0x1086082, 0x1086108, 0x10c7000, 0x118e000, 0x11184100, 0x210c2080, 0x31082080, 0x31084100, 0x73080000, 0x73100000, 0x211086000, 0x211841000, 0x211884000, 0x233800000, 0x421086000, 0x423082000, 0x423108000, 0x433800000, 0x467000000, 0x867000000, 0x8431080000, 0xc421080000, 0x44211800000, 0x44423000000, 0x88423000000, 0x88c21000000] else [0x210410c, 0x2108218, 0x210c104, 0x210c210, 0x218e000, 0x231c000, 0x22308200, 0x42184100, 0x62104100, 0x62108200, 0x73080000, 0x73100000, 0xe6100000, 0xe6200000, 0x233800000, 0x42210c000, 0x423082000, 0x423108000, 0x433800000, 0x467000000, 0x84210c000, 0x846104000, 0x846210000, 0x867000000, 0x8ce000000, 0x10ce000000, 0x4462100000, 0xc422100000, 0x10862100000, 0x18842100000, 0x44423000000, 0x44622000000, 0x88423000000, 0x88846000000, 0x110846000000, 0x111842000000]) else (if i<27 then [0x4208218, 0x4210430, 0x4218208, 0x4218420, 0x431c000, 0x4638000, 0x44610400, 0x84308200, 0xc4208200, 0xc4210400, 0xe6100000, 0xe6200000, 0x1cc200000, 0x1cc400000, 0x467000000, 0x844218000, 0x846104000, 0x846210000, 0x867000000, 0x8ce000000, 0x1084218000, 0x108c208000, 0x108c420000, 0x10ce000000, 0x88c4200000, 0x18844200000, 0x210c4200000, 0x31084200000, 0x88846000000, 0x88c44000000, 0x110846000000, 0x11108c000000, 0x22108c000000, 0x223084000000] else [0x8410430, 0x8430410, 0x8638000, 0x108610400, 0x188410400, 0x188420800, 0x1cc200000, 0x1cc400000, 0x8ce000000, 0x1088430000, 0x108c208000, 0x108c420000, 0x10ce000000, 0x2108430000, 0x11188400000, 0x31088400000, 0x11108c000000, 0x111888000000, 0x22108c000000]))))) else (if i<42 then (if i<35 then (if i<31 then (if i<29 then [0x11184100, 0x31082080, 0x31084100, 0x73080000, 0x73100000, 0x210843000, 0x211086000, 0x211841000, 0x211884000, 0x233800000, 0x433800000, 0x8431080000, 0x44211800000, 0x44610800000] else (if i<30 then [0x210c2080, 0x22308200, 0x31082080, 0x31084100, 0x62104100, 0x62108200, 0x73080000, 0x73100000, 0xe6100000, 0xe6200000, 0x233800000, 0x421086000, 0x42210c000, 0x423082000, 0x423108000, 0x433800000, 0x467000000, 0x867000000, 0x4462100000, 0x8431080000, 0xc421080000, 0xc422100000, 0x10862100000, 0x1cc20000000, 0x44423000000, 0x44622000000, 0x88423000000, 0x88c21000000, 0x88c420000000, 0xc88420000000] else [0x42184100, 0x44610400, 0x62104100, 0x62108200, 0x73080000, 0x73100000, 0xc4208200, 0xc4210400, 0xe6100000, 0xe6200000, 0x1cc200000, 0x1cc400000, 0x467000000, 0x84210c000, 0x844218000, 0x846104000, 0x846210000, 0x867000000, 0x8ce000000, 0x10ce000000, 0x4462100000, 0x88c4200000, 0x10862100000, 0x18842100000, 0x18844200000, 0x1cc40000000, 0x210c4200000, 0x39840000000, 0x88846000000, 0x88c44000000, 0x110846000000, 0x111842000000, 0x498840000000, 0xc88840000000, 0x1118840000000, 0x1910840000000])) else (if i<33 then (if i<32 then [0x84308200, 0xc4208200, 0xc4210400, 0xe6100000, 0xe6200000, 0x188410400, 0x188420800, 0x1cc200000, 0x1cc400000, 0x8ce000000, 0x1084218000, 0x1088430000, 0x108c208000, 0x108c420000, 0x10ce000000, 0x88c4200000, 0x11188400000, 0x210c4200000, 0x31084200000, 0x31088400000, 0x39880000000, 0x11108c000000, 0x111888000000, 0x22108c000000, 0x223084000000, 0x931080000000, 0x1911080000000, 0x2231080000000, 0x3221080000000] else [0x108610400, 0x188410400, 0x188420800, 0x1cc200000, 0x1cc400000, 0x2108430000, 0x11188400000, 0x3222100000000]) else (if i<34 then [0x210843000, 0x211086000, 0x211841000, 0x211884000, 0x233800000, 0x44211800000, 0x44610800000, 0x44622000000, 0x4ce00000000, 0x8ce00000000, 0x4444600000000, 0x44c4200000000] else [0x421086000, 0x42210c000, 0x423082000, 0x423108000, 0x433800000, 0x467000000, 0x4462100000, 0x8431080000, 0xc421080000, 0xc422100000, 0x1cc20000000, 0x1cc40000000, 0x44423000000, 0x44610800000, 0x44622000000, 0x4ce00000000, 0x88423000000, 0x88c21000000, 0x88c44000000, 0x8ce00000000, 0x99c00000000, 0x119c00000000, 0x88c420000000, 0xc88420000000, 0x4444600000000, 0x4488c00000000, 0x8888c00000000, 0x8988400000000]))) else (if i<38 then (if i<36 then [0x84210c000, 0x844218000, 0x846104000, 0x846210000, 0x867000000, 0x8ce000000, 0x88c4200000, 0x10862100000, 0x18842100000, 0x18844200000, 0x1cc20000000, 0x1cc40000000, 0x39840000000, 0x39880000000, 0x4ce00000000, 0x88846000000, 0x88c21000000, 0x88c44000000, 0x8ce00000000, 0x99c00000000, 0x110846000000, 0x111842000000, 0x111888000000, 0x119c00000000, 0x133800000000, 0x233800000000, 0x498840000000, 0xc88840000000, 0x1118840000000, 0x1910840000000, 0x4488c00000000, 0x44c8800000000, 0x8888c00000000, 0x8911800000000, 0x11111800000000, 0x11310800000000] else (if i<37 then [0x1084218000, 0x1088430000, 0x108c208000, 0x108c420000, 0x10ce000000, 0x11188400000, 0x210c4200000, 0x31084200000, 0x31088400000, 0x39840000000, 0x39880000000, 0x99c00000000, 0x11108c000000, 0x111842000000, 0x111888000000, 0x119c00000000, 0x133800000000, 0x22108c000000, 0x223084000000, 0x233800000000, 0x931080000000, 0x1911080000000, 0x2231080000000, 0x3221080000000, 0x8911800000000, 0x8991000000000, 0x11111800000000, 0x11223000000000, 0x200000000002223000000000] else [0x2108430000, 0x133800000000, 0x223084000000, 0x233800000000, 0x3222100000000, 0x11223000000000, 0x11322000000000, 0x200000000002223000000000])) else (if i<40 then (if i<39 then [0x4462100000, 0xc421080000, 0xc422100000, 0x1cc20000000, 0x1cc40000000, 0x44211800000, 0x44423000000, 0x44610800000, 0x44622000000, 0x4ce00000000, 0x8ce00000000, 0x88c420000000, 0x4444600000000, 0x44c4200000000] else [0x8431080000, 0x88c4200000, 0xc421080000, 0xc422100000, 0x18842100000, 0x18844200000, 0x1cc20000000, 0x1cc40000000, 0x39840000000, 0x39880000000, 0x4ce00000000, 0x88423000000, 0x88846000000, 0x88c21000000, 0x88c44000000, 0x8ce00000000, 0x99c00000000, 0x119c00000000, 0x498840000000, 0x88c420000000, 0xc88420000000, 0xc88840000000, 0x1118840000000, 0x1d88000000000, 0x4488c00000000, 0x44c8800000000, 0x8888c00000000, 0x8988400000000, 0x48c88000000000, 0x68888000000000]) else (if i<41 then [0x10862100000, 0x11188400000, 0x18842100000, 0x18844200000, 0x1cc20000000, 0x1cc40000000, 0x31084200000, 0x31088400000, 0x39840000000, 0x39880000000, 0x99c00000000, 0x110846000000, 0x11108c000000, 0x111842000000, 0x111888000000, 0x119c00000000, 0x133800000000, 0x233800000000, 0x498840000000, 0x931080000000, 0x1118840000000, 0x1910840000000, 0x1911080000000, 0x1d90000000000, 0x2231080000000, 0x3b10000000000, 0x8911800000000, 0x8991000000000, 0x11111800000000, 0x11310800000000, 0x29910000000000, 0x68910000000000, 0x10000000011910000000000, 0x10000000051110000000000] else [0x210c4200000, 0x31084200000, 0x31088400000, 0x39840000000, 0x39880000000, 0x133800000000, 0x22108c000000, 0x223084000000, 0x233800000000, 0x931080000000, 0x2231080000000, 0x3221080000000, 0x3222100000000, 0x3b20000000000, 0x11223000000000, 0x11322000000000, 0x53220000000000, 0x10000000051220000000000, 0x200000000002223000000000, 0x2200000000003220000000000, 0x2210000000002220000000000])))) else (if i<49 then (if i<45 then (if i<43 then [0x44211800000, 0x44423000000, 0x44610800000, 0x44622000000, 0x4ce00000000, 0x4444600000000, 0x44c4200000000, 0x44c8800000000, 0x4dc0000000000, 0x8dc0000000000, 0xa44c0000000000, 0xac440000000000] else (if i<44 then [0x88423000000, 0x88846000000, 0x88c21000000, 0x88c44000000, 0x8ce00000000, 0x99c00000000, 0x498840000000, 0x88c420000000, 0xc88420000000, 0xc88840000000, 0x1d88000000000, 0x1d90000000000, 0x4488c00000000, 0x44c4200000000, 0x44c8800000000, 0x4dc0000000000, 0x8888c00000000, 0x8988400000000, 0x8991000000000, 0x8dc0000000000, 0x9b80000000000, 0x11b80000000000, 0x48c88000000000, 0x68888000000000, 0xa44c0000000000, 0xa8980000000000, 0x2000048980000000000, 0x2000058880000000000] else [0x110846000000, 0x11108c000000, 0x111842000000, 0x111888000000, 0x119c00000000, 0x133800000000, 0x931080000000, 0x1118840000000, 0x1910840000000, 0x1911080000000, 0x1d88000000000, 0x1d90000000000, 0x3b10000000000, 0x3b20000000000, 0x4dc0000000000, 0x8911800000000, 0x8988400000000, 0x8991000000000, 0x8dc0000000000, 0x9b80000000000, 0x11111800000000, 0x11310800000000, 0x11322000000000, 0x11b80000000000, 0x29910000000000, 0x68910000000000, 0xa8980000000000, 0xac900000000000, 0x2000048980000000000, 0x2000051300000000000, 0x10000000011910000000000, 0x10000000051110000000000, 0x10800000011300000000000, 0x210800000011100000000000])) else (if i<47 then (if i<46 then [0x22108c000000, 0x223084000000, 0x233800000000, 0x2231080000000, 0x3221080000000, 0x3222100000000, 0x3b10000000000, 0x3b20000000000, 0x9b80000000000, 0x11223000000000, 0x11310800000000, 0x11322000000000, 0x11b80000000000, 0x53220000000000, 0x2000051300000000000, 0x2000059200000000000, 0x10000000051220000000000, 0x10800000011300000000000, 0x200000000002223000000000, 0x2200000000003220000000000, 0x2210000000002220000000000, 0x22300000000002200000000000] else [0x498840000000, 0xc88420000000, 0xc88840000000, 0x1d88000000000, 0x1d90000000000, 0x4444600000000, 0x4488c00000000, 0x44c4200000000, 0x44c8800000000, 0x4dc0000000000, 0x8dc0000000000, 0x48c88000000000, 0xa44c0000000000, 0xac440000000000]) else (if i<48 then [0x88c420000000, 0x931080000000, 0xc88420000000, 0xc88840000000, 0x1910840000000, 0x1911080000000, 0x1d88000000000, 0x1d90000000000, 0x3b10000000000, 0x3b20000000000, 0x4dc0000000000, 0x8888c00000000, 0x8911800000000, 0x8988400000000, 0x8991000000000, 0x8dc0000000000, 0x9b80000000000, 0x11b80000000000, 0x29910000000000, 0x48c88000000000, 0x68888000000000, 0x68910000000000, 0xa8980000000000, 0xac900000000000, 0x2000048980000000000, 0x2000058880000000000, 0x42000068800000000000, 0x42080048800000000000, 0x10000000011910000000000, 0x10000000078800000000000] else [0x1118840000000, 0x1910840000000, 0x1911080000000, 0x1d88000000000, 0x1d90000000000, 0x3221080000000, 0x3222100000000, 0x3b10000000000, 0x3b20000000000, 0x9b80000000000, 0x11111800000000, 0x11223000000000, 0x11310800000000, 0x11322000000000, 0x11b80000000000, 0x29910000000000, 0x53220000000000, 0x2000051300000000000, 0x2000059200000000000, 0x42080051000000000000, 0x10000000011910000000000, 0x10000000051110000000000, 0x10000000051220000000000, 0x10000000079000000000000, 0x10002080051000000000000, 0x10800000011300000000000, 0x18800000051000000000000, 0x18840000011000000000000, 0x210800000011100000000000, 0x2200000000003220000000000, 0x2210000000051000000000000]))) else (if i<52 then (if i<50 then [0x2231080000000, 0x3221080000000, 0x3222100000000, 0x3b10000000000, 0x3b20000000000, 0x53220000000000, 0x200000000002223000000000, 0x218840000002000000000000, 0x2200000000003220000000000, 0x2210000000002220000000000, 0x2210000000052000000000000, 0x2210840000002000000000000, 0x3308000000002000000000000, 0x3310000000002000000000000, 0x22300000000002200000000000, 0x122210000000002000000000000] else (if i<51 then [0x4444600000000, 0x4488c00000000, 0x44c4200000000, 0x44c8800000000, 0x4dc0000000000, 0xa44c0000000000, 0xac440000000000, 0xac900000000000, 0xfc000000000000, 0x820ac000000000000, 0x200007c000000000000, 0x20820a4000000000000] else [0x8888c00000000, 0x8911800000000, 0x8988400000000, 0x8991000000000, 0x8dc0000000000, 0x9b80000000000, 0x29910000000000, 0x48c88000000000, 0x68888000000000, 0x68910000000000, 0xa8980000000000, 0xac440000000000, 0xac900000000000, 0xfc000000000000, 0x820ac000000000000, 0x2000048980000000000, 0x2000058880000000000, 0x2000059200000000000, 0x200007c000000000000, 0x2082058000000000000, 0x42000068800000000000, 0x42080048800000000000, 0x43000058000000000000, 0x843000048000000000000, 0x10000000078800000000000, 0x10000000079000000000000, 0x210002000058000000000000, 0x210800000058000000000000])) else (if i<54 then (if i<53 then [0x11111800000000, 0x11223000000000, 0x11310800000000, 0x11322000000000, 0x11b80000000000, 0x53220000000000, 0xfc000000000000, 0x2000051300000000000, 0x2000058880000000000, 0x2000059200000000000, 0x200007c000000000000, 0x2082058000000000000, 0x20820d0000000000000, 0x42080051000000000000, 0x43000058000000000000, 0x10000000011910000000000, 0x10000000051110000000000, 0x10000000051220000000000, 0x10000000078800000000000, 0x10000000079000000000000, 0x10002080051000000000000, 0x10800000011300000000000, 0x18800000051000000000000, 0x18840000011000000000000, 0x118c00000010000000000000, 0x210002000058000000000000, 0x210800000011100000000000, 0x210800000058000000000000, 0x210841000010000000000000, 0x218c00000010000000000000, 0x2210000000051000000000000, 0x2210000000052000000000000, 0x22210800000010000000000000, 0x22310000000010000000000000] else [0x29910000000000, 0x68888000000000, 0x68910000000000, 0xa44c0000000000, 0xa8980000000000, 0xac440000000000, 0xac900000000000, 0xfc000000000000, 0x820ac000000000000, 0x200007c000000000000, 0x20820a4000000000000, 0x42000068800000000000, 0x10000000078800000000000, 0x10000000079000000000000]) else (if i<55 then [0x48c88000000000, 0x53220000000000, 0x68888000000000, 0x68910000000000, 0xfc000000000000, 0x2000048980000000000, 0x2000051300000000000, 0x2000058880000000000, 0x2000059200000000000, 0x200007c000000000000, 0x2082058000000000000, 0x20820d0000000000000, 0x42000068800000000000, 0x42080048800000000000, 0x42080051000000000000, 0x43000058000000000000, 0x63040040000000000000, 0x63080040000000000000, 0x843000048000000000000, 0x8842080040000000000000, 0x10000000051110000000000, 0x10000000051220000000000, 0x10000000078800000000000, 0x10000000079000000000000, 0x10002080051000000000000, 0x18800000051000000000000, 0x210002000058000000000000, 0x210800000058000000000000, 0x2210000000051000000000000, 0x2210000000052000000000000] else [0xa44c0000000000, 0xa8980000000000, 0xac440000000000, 0xac900000000000, 0xfc000000000000, 0x820ac000000000000, 0x10c3080000000000000, 0x20820a4000000000000, 0x20820d0000000000000, 0x20c3080000000000000, 0x842082080000000000000, 0x843080080000000000000]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def guide (i : ℕ) : ℕ := (if i<171 then (if i<85 then (if i<42 then (if i<21 then (if i<10 then (if i<5 then (if i<2 then (if i<1 then 0x9890805ab06cc163562c58b6569111506242056ac1b3058d58b162d95a444502820e4c2051e401aa0814790061028f200d22634d983162c5b245498e9906206040a3d9a45074c10064800b else 0x3864a3768ddaa13251bb46ed5127469172442249a008041b768ddaa24e8d22e48850090844a8e1e3c522225010708445080630211140c900) else (if i<3 then 0x15004910024889810e081920600f000625011 else (if i<4 then 0xb else 0x1008308892a84e84a8e1e3c522326512354ad0a84e8521b405010708912b158d982d46a95ac6cc9bb554ad63664d59aa489898a100c6184a74cb76ed1aa44a9d0ab58d99376aa95ac6cc9ab354913171410900))) else (if i<7 then (if i<6 then 0x3840d1b4690c9a368d2196e911b54051090448d7aa5cad09a402498106404820e811a64a5898c0680f3330650a22e60ca1445cc194288bb16cc929e2c0c900 else 0x1015063131a000c4a526043820648180000c496) else (if i<8 then 0xb else (if i<9 then 0x13121009b36541890814d940a08393081479006d02051e401840a3c8036ca91ab58d9935540cda64c68da34865a1a368d219346d1a432d952b58d99355464e8310302055060ca1445da18328511730650a22ed962b58d9935545cf0f366080324000a544912b158dd82d469db2f50915336ed9a3248b9087042060f2400820 else 0x585)))) else (if i<15 then (if i<12 then (if i<11 then 0x3664a1b3250d892604d89061c19206004a0 else 0x5) else (if i<13 then 0x1048d31a2630d98346d1a4327509e34693172401005 else (if i<14 then 0x80418436387820e304030648020 else 0x8041841c3c1071820183240100a))) else (if i<18 then (if i<16 then 0x585 else (if i<17 then 0xf995c90082183402248b8c001055005 else 0x4c484029111506242054888a05041c9a34898d243a64188181028f4874c100648020)) else (if i<19 then 0xb else (if i<20 then 0x70c944a84c944a8922562b1bb05a8d3b65ea122a66ddb346491721124c20106951244ac563760b51a76cbd42454cdbb668c922e422420a1c28894041c20a100c604140c900 else 0x150049113021c103240c013021c103240c013021c103240c0315ead4000625291))))) else (if i<31 then (if i<26 then (if i<23 then (if i<22 then 0x3864a254264a2544912b158dd82d469db2f50915336ed9a3248b9089264c4840254b034a8922562b1bb05a8d3b65ea122a66ddb3464917210824296281410726941963a64b0310312830658900 else 0x2c94d994468d9b4a8d42732a12995094ca10e0420a) else (if i<24 then 0x25346d2a35ed59b760ddbb668a18b162c5ba8486509b4a94d1c021c103240c016 else (if i<25 then 0x5 else 0x411b468cd2a4a6d313186cc1a36951b348a0c9d3694f1a4294da62e48005))) else (if i<28 then (if i<27 then 0x10083086c70f041c608060c900 else 0xb) else (if i<29 then 0xa0e04211 else (if i<30 then 0x11 else 0x1608041841c3c10718201832400d25447cf9f3e950990e0420a)))) else (if i<36 then (if i<33 then (if i<32 then 0xd253e650a246d98af54c59b16ed1a3462d98b25c84d1c021c103240c016 else 0xb) else (if i<34 then 0x262420142792a5447d42850ad5a84a9111506242054a88f940a08393081479006a92901e0cfa63494f9d320c40c08147a54a7ce98200c900 else (if i<35 then 0x1008308387820e30403064800a else 0x585))) else (if i<39 then (if i<37 then 0x41252a4c6153064c9544bdab36ec1bb76cd143162c58b750911225c74f254694faf6acdbb06eddb3450c58b162dd4242a84aa62e48005 else (if i<38 then 0x1c32512a132512a248958ac6ec16a34ed97a848a99b76cd19245c8449302951244ac563760b51a76cbd42454cdbb668c922e42241870648180 else 0x5)) else (if i<40 then 0x2091ab62bd63162c58326ec5aaa4c6898c3e7cfa5306929f3275bb168d1a316ed53a134ad8af58c58b160c9bb16aa8d262e48005 else (if i<41 then 0x1008308892a84e8470f041c608060c900 else 0xb)))))) else (if i<63 then (if i<52 then (if i<47 then (if i<44 then (if i<43 then 0xa0e04211 else 0x11) else (if i<45 then 0x8041841c3c10718201832400d3760c58b162dd22744bdab36ec1bb76cd143162c58b750910990e0420a else (if i<46 then 0x60c182f62ddaa44268d1c021c103240c016 else 0xb))) else (if i<49 then (if i<48 then 0xa else 0x11) else (if i<50 then 0xb else (if i<51 then 0x1312100b560d982c6ac58b16cad2222a0c4840ad583660b1ab162c5b2b4888a05041c9840a3c803541028f200c2051e401a44c69b3062c58b648a931d320c40c08147b348a0e98200c900 else 0xa)))) else (if i<57 then (if i<54 then (if i<53 then 0x40809020848748958ac6cc16a354ad63664ddaaa56b1b326acd5244c4c6033094e996edda3548953a156b1b326ed552b58d993566a92262e0c900 else 0x2a0c6263400189) else (if i<55 then 0xb else (if i<56 then 0x110e0420a else 0x11))) else (if i<60 then (if i<58 then 0xb else (if i<59 then 0x190e0420a else 0x19325e0c61932a1296)) else (if i<61 then 0x16 else (if i<62 then 0xb else 0x50c992f1a30c9e2a402a5))))) else (if i<74 then (if i<68 then (if i<65 then (if i<64 then 0x2a0092226043820648180260438206481802604382064818062bd5a8000c4a5 else 0x5) else (if i<66 then 0x104c57ab504c62864c97b15eacb9e2401285 else (if i<67 then 0x100a1423c7280e304030648025 else 0x1312100a4445418908152222814107261028f200c2051e401840a3c8036ca94a44898d243a64188181028f4874c10064800b))) else (if i<71 then (if i<69 then 0x1004020d009082888e1e3c522225010708445080630211140c900 else (if i<70 then 0x1011 else 0xb)) else (if i<72 then 0x201061113758a13a12a3878f1489014041c23654a52244c4c5080630c3260cdbb668c99b166a4e9948b5bb562bd62742913171410900 else (if i<73 then 0x102024082121d1a626301a952a561e064800006404a0 else 0x202a0c626340018926043820648180000c496)))) else (if i<79 then (if i<76 then (if i<75 then 0xb else 0x2dd4b568c1bb460bd13752913a45c91087042060f2400820) else (if i<77 then 0x585 else (if i<78 then 0x4a0 else 0x5))) else (if i<82 then (if i<80 then 0x1005 else (if i<81 then 0x20 else 0x100a)) else (if i<83 then 0x585 else (if i<84 then 0x1005 else 0x20))))))) else (if i<128 then (if i<106 then (if i<95 then (if i<90 then (if i<87 then (if i<86 then 0xb else 0x70c946ea5ab460dda305e84c946ea5ab460dda305e89ba9489d22e488449308041b752d5a306ed182f44dd4a44e91724422420a1c28894041c20a100c604140c900) else (if i<88 then 0x1526043820648180000c491 else (if i<89 then 0xb else 0xe1928dd4b568c1bb460bd09928dd4b568c1bb460bd13752913a45c91089264c4840254b036ea5ab460dda305e89ba9489d22e48842090a58a05041c9a34c0cb1d3258188181028f5ad99b162c961d30401830658900))) else (if i<92 then (if i<91 then 0x2c100b0061070f040c20e1e09bb4529d10718201832400d994468d9b529d1a748654a952a151966dda3252b8ca10e0420a else 0x408090208487469898c06b4c194288bb666c4c194288bb258781920068da94690ca1448db315ea98b362dda3468c5b3164b90a246bd52e5684d1c021c103240c016) else (if i<93 then 0x15063131a000c496 else (if i<94 then 0x5 else 0x8246ad8af58c58b160c9bb16aa93234c6898c3660d1b528d2193add8b468d18b76a9cf1a42ad8af58c58b160c9bb16aa8d262e48005)))) else (if i<100 then (if i<97 then (if i<96 then 0x10083086c70f041c608060c900 else 0xb) else (if i<98 then 0xa0e04211 else (if i<99 then 0x11 else 0x1608041841c3c10718201832400d3468d1a374e88fb468d1a3750ddaac6aa5bad6a7d0990e0420a))) else (if i<103 then (if i<101 then 0x3768ddaa13e68d1c021c103240c016 else (if i<102 then 0x585 else 0xa)) else (if i<104 then 0xb else (if i<105 then 0x989080509e44c58b162dd3a36cb5a3468d97aa66dda325ab90b568d1a365888fb54888a8312102b568d1a365888f940a08393067cfa3541028f200c19f4c69a3468d95263e74c8310302051ea1b33587ce98200c900 else 0x1008308387820e30403064800a))))) else (if i<117 then (if i<111 then (if i<108 then (if i<107 then 0x585 else 0x2091a62a4c6153064c9544911225c74f2746b0fa42a84aa62e48005) else (if i<109 then 0xa else (if i<110 then 0x1c3251ba96ad183768c17a13251ba96ad183768c17a26ea522748b9221124c0b752d5a306ed182f44dd4a44e9172442241870648180 else 0x5))) else (if i<114 then (if i<112 then 0x82344c62e58a192c50cdbb46cc8fa730cdbb46cc8f9a3a6931a2e48005 else (if i<113 then 0x80418444dd6284e8470f041c608060c900 else 0xb)) else (if i<115 then 0xa0e04211 else (if i<116 then 0x11 else 0x8041841c3c10718201832400d2444910990e0420a)))) else (if i<122 then (if i<119 then (if i<118 then 0x244268d1c021c103240c016 else 0xb) else (if i<120 then 0xa else (if i<121 then 0x11 else 0xb))) else (if i<125 then (if i<123 then 0x26242014888a8312102a444502820e4c2051e401840a3c803081479006d9529489131a4874c8310302051e90e98200c900 else (if i<124 then 0xa else 0x102024082121db2a5291226263019864c19b76cd193362cd49d32916b76ac57ac4e852262e0c900)) else (if i<126 then 0xaa43400189 else (if i<127 then 0xb else 0x110e0420a)))))) else (if i<149 then (if i<138 then (if i<133 then (if i<130 then (if i<129 then 0x11 else 0xb) else (if i<131 then 0xc1bb4529d1190e0420a else (if i<132 then 0x1ba96ad183768c17a132dd4b568c1bb460bd13752913a45c9109c021c103240c016 else 0x16))) else (if i<135 then (if i<134 then 0xb else 0x20983668c54aa4c6460d0054805) else (if i<136 then 0x2a4c087040c9030000189 else (if i<137 then 0x5 else 0x413654a52244c4c61864c19b76cd193362cd49d32916b76ac57ac4e852262e48005)))) else (if i<143 then (if i<140 then (if i<139 then 0x201061070f041c608060c900 else 0xb) else (if i<141 then 0x110e0420a else (if i<142 then 0x11 else 0xb))) else (if i<146 then (if i<144 then 0x190e0420a else (if i<145 then 0xca2529d1a952a542a66dda3252b909c021c103240c016 else 0x16)) else (if i<147 then 0xb else (if i<148 then 0x1046460d0054805 else 0x2a4c087040c9030000189))))) else (if i<160 then (if i<154 then (if i<151 then (if i<150 then 0x5 else 0x104a51a956b162968cd7b06cd18a964a5aaa4c4c61832d1aa94e854ab58b14b466bd83668c54b252d55262e48005) else (if i<152 then 0x201061070f041c608060c900 else (if i<153 then 0x1312100a4445418908152222814107261028f200c2051e401840a3c8036cb55244898d243a64188181028f4874c10064800b else 0x1004020d009082888e1e3c522225010708445080630211140c900))) else (if i<157 then (if i<155 then 0x1011 else (if i<156 then 0xb else 0x20106113a23e5470f1e2912028083846cb5524489898a100c61866c1b3060c992d3a6522742913171410900)) else (if i<158 then 0x102024082121d1a626301ad30650a22ed99b130650a22ec961e06480000641016 else (if i<159 then 0x2a0c626340018926043820648180000c496 else 0xb)))) else (if i<165 then (if i<162 then (if i<161 then 0xb060c17af5a89bad489d22e5a91087042060f2400820 else 0x585) else (if i<163 then 0x4a0 else (if i<164 then 0x5 else 0x1005))) else (if i<168 then (if i<166 then 0x20 else (if i<167 then 0x100a else 0x585)) else (if i<169 then 0x1005 else (if i<170 then 0x20 else 0xb)))))))) else (if i<257 then (if i<214 then (if i<192 then (if i<181 then (if i<176 then (if i<173 then (if i<172 then 0x3864a3060c17af5a84c9460c182f5eb51375a913a45cb5221124c20106c18305ebd6a26eb522748b96a4422420a1c28894041c20a100c604140c900 else 0x1526043820648180000c491) else (if i<174 then 0xb else (if i<175 then 0x1608041841c3c10308387826ec13a20e30403064802f6ab4d9932898b162c5ba746d96b468d1b2f54cdbb464b57214e8521b0e0420a else 0x346d8b76a8d21942891af54b95a15eb4d1c021c103240c016))) else (if i<178 then (if i<177 then 0x16 else 0xb) else (if i<179 then 0x4c484026cd95062420536502820e4c2051e401ad203d8b162d918336a98b162d95ad62b17b664b5bad6aa819b4c98d1b62c58b64690caa62c58b656b58ac5ed992d6eb5aaa3274188181029832dda355a9d0b162c5b2b5ac562f6cc96b75ad55262e3cd98200c900 else (if i<180 then 0x585 else 0xd99286cc94362498136241870648180)))) else (if i<186 then (if i<183 then (if i<182 then 0x5 else 0x2091a6344c61b3068db362d99234864ea13c68d262e48005) else (if i<184 then 0x10083086c70f041c608060c900 else (if i<185 then 0xb else 0x88a))) else (if i<189 then (if i<187 then 0x11 else (if i<188 then 0xb else 0x1008308387820e30403064800a)) else (if i<190 then 0x1224490020c809041ce9f263019e3e0c900 else (if i<191 then 0x585 else 0x3e6572d480410c1a0112444897180020a85))))) else (if i<203 then (if i<197 then (if i<194 then (if i<193 then 0xe1928c18305ebd6a1325183060bd7ad44dd6a44e9172d488449302c18305ebd6a26eb522748b96a442241870648180 else 0x26242014888a8312102a444502820e4c2051e401840a3c803081479006d96aa489131a4874c8310302051e90e98200c900) else (if i<195 then 0xb else (if i<196 then 0x110e0420a else 0x11))) else (if i<200 then (if i<198 then 0xb else (if i<199 then 0x190e0420a else 0x1944c58b162dd3a36cb5a3468d97aa66dda325ab909c021c103240c016)) else (if i<201 then 0x16 else (if i<202 then 0xb else 0x1046460d0054805)))) else (if i<208 then (if i<205 then (if i<204 then 0x2a4c087040c9030000189 else 0x5) else (if i<206 then 0x2098b162d952362c58b656b58ac5ed992d6eb5aaa4c4c61832dda355a9d0b162c5b2b5ac562f6cc96b75ad55262e48005 else (if i<207 then 0x201061070f041c608060c900 else 0xb))) else (if i<211 then (if i<209 then 0x8a0 else (if i<210 then 0x11 else 0xb)) else (if i<212 then 0x201423c7225add8ac4e8411a0e30403064801b else (if i<213 then 0xd96 else 0x16)))))) else (if i<235 then (if i<224 then (if i<219 then (if i<216 then (if i<215 then 0xb else 0x1b) else (if i<217 then 0x585 else (if i<218 then 0x1b else 0x5))) else (if i<221 then (if i<220 then 0xd85 else 0x1b) else (if i<222 then 0xa else (if i<223 then 0x585 else 0xa85)))) else (if i<229 then (if i<226 then (if i<225 then 0xb else 0x283810864a1928891af54b908926051235ea9721120c383240c00a0e04211) else (if i<227 then 0x11 else (if i<228 then 0xb else 0x44b5bb1589d087021051b))) else (if i<232 then (if i<230 then 0x2d6ed58af5884e010e081920600d96 else (if i<231 then 0x16 else 0xb)) else (if i<233 then 0x68c5ad98b158a9300305481b else (if i<234 then 0x585 else 0xc49b))))) else (if i<246 then (if i<240 then (if i<237 then (if i<236 then 0x5 else 0x144284ead6ccd8b164b0e980020d85) else (if i<238 then 0xa0f0e0421b else (if i<239 then 0x1008308387820e30403064800a else 0x585))) else (if i<243 then (if i<241 then 0xa2e3260cad6ed58af58851170020082183402e5addab15eb11980020a85 else (if i<242 then 0xb else 0xa0e04215063131a000c49b)) else (if i<244 then 0x11 else (if i<245 then 0x15063131a000c49b else 0x1b)))) else (if i<251 then (if i<248 then (if i<247 then 0xd96 else 0x5) else (if i<249 then 0xd85 else (if i<250 then 0x1b else 0xb))) else (if i<254 then (if i<252 then 0xa0e04211 else (if i<253 then 0x11 else 0x201061070f041c608060c9005addab15eb10990e0420a)) else (if i<255 then 0x64d1c021c103240c016 else (if i<256 then 0xb else 0x13121009506242052814107268d31d320c40c08147ad6ccd8b164b0e98200c900))))))) else (if i<300 then (if i<278 then (if i<267 then (if i<262 then (if i<259 then (if i<258 then 0xa else 0x585) else (if i<260 then 0xa85 else (if i<261 then 0x2a0c6263400189 else 0x5))) else (if i<264 then (if i<263 then 0x1046898c5ac563266dda325ab8c1d326931a2e48005 else 0x4028478e44b5bb1589d082341c608060c900) else (if i<265 then 0xb else (if i<266 then 0xa0e04211 else 0x11)))) else (if i<272 then (if i<269 then (if i<268 then 0xb else 0x2c1008308387820e30403064801f6a84c9f0e0420a) else (if i<270 then 0x3268e010e081920600f96 else (if i<271 then 0x16 else 0xb))) else (if i<275 then (if i<273 then 0x9890804fb54888a83121029f2814107267419f3a64f8310302051e7ce98200c900 else (if i<274 then 0x3864a3060c17a1325183060bd13162c58b7469d22e488449302c18305e898b162c5ba34e9172442241870648180 else 0x5)) else (if i<276 then 0x82344c6273074c9a4c68b920020f85 else (if i<277 then 0x80508f1c9d102341c608060c900001c79f else 0x1312100ac62c18b162c58b05688a8312102ac62c18b162c58b05688a05041c9a3081479006998b162c58b05498e9906206040a3d9b15074c10064800b))))) else (if i<289 then (if i<283 then (if i<280 then (if i<279 then 0x507021100a0e04211 else 0x11) else (if i<281 then 0xb else (if i<282 then 0x4020c21f2a38520363c107088d5b15eb18b162c193762d552626284031860cb762d1a3462ddaa742ad8af58c58b160c9bb16aa93171410900 else 0x32080d96))) else (if i<286 then (if i<284 then 0x26043820648180000c496 else (if i<285 then 0xb else 0x1448db315ea98b362dda3468c5b3164b9087042060f2400820)) else (if i<287 then 0x585 else (if i<288 then 0x4a0 else 0x5)))) else (if i<294 then (if i<291 then (if i<290 then 0x80d85 else 0x101b) else (if i<292 then 0x100a else (if i<293 then 0x585 else 0x1005))) else (if i<297 then (if i<295 then 0x20 else (if i<296 then 0xb else 0xa0e042192864a2246d98af54c59b16ed1a3462d98b25c8449302891b662bd53166c5bb468d18b662c9721120c383240c00a0e04211)) else (if i<298 then 0x11 else (if i<299 then 0xb else 0x162a402992864a2246d98af54c59b16ed1a3462d98b25c8449302891b662bd53166c5bb468d18b662c9721120c383240c01b)))))) else (if i<321 then (if i<310 then (if i<305 then (if i<302 then (if i<301 then 0x22509d087021051b else 0x2f6acd8b160dd8b46edd8b65084e010e081920600d96) else (if i<303 then 0x16 else (if i<304 then 0xb else 0x3463154a1300305481b))) else (if i<307 then (if i<306 then 0xc49b else 0x5) else (if i<308 then 0x144284eb362a0e980020d85 else (if i<309 then 0xa0f0e0421b else 0x1008308387820e30403064800a)))) else (if i<315 then (if i<312 then (if i<311 then 0x585 else 0x1f280410c1a0171930657b566c58b06ec5a376ec5b284288b80100410c1a017285ed59b162c1bb168ddbb16ca11980020a85) else (if i<313 then 0xb else (if i<314 then 0xa0e04211 else 0x11))) else (if i<318 then (if i<316 then 0x201061070f041c608060c90062c13a25ed59b162c1bb168ddbb16ca10990e0420a else (if i<317 then 0x60c182f4264d1c021c103240c016 else 0xb)) else (if i<319 then 0xa else (if i<320 then 0x11 else 0xb))))) else (if i<332 then (if i<326 then (if i<323 then (if i<322 then 0x262420158c583162c58b160ad115062420558c583162c58b160ad1140a08393461028f200d33162c58b160a931d320c40c08147b362a0e98200c900 else 0xa) else (if i<324 then 0x40809020848746ad8af58c58b160c9bb16aa9313180cc196ec5a3468c5bb54e855b15eb18b162c193762d55262e0c900 else (if i<325 then 0x2a0c6263400189 else 0xb))) else (if i<329 then (if i<327 then 0x3864a3762d1a3462ddaa13251bb168d1a316ed512746917244224984020dbb168d1a316ed51274691724422420a1c28894041c20a100c604140c900 else (if i<328 then 0x2a009220049113021c103240c01e000c491 else 0xb)) else (if i<330 then 0xb04020c20e1e093a20e30403064801b326512354ad0a84e8521b0e0420a else (if i<331 then 0x346d1a432c5a3468c5ba446d50a246bd52e5684d1c021c103240c016 else 0x16)))) else (if i<337 then (if i<334 then (if i<333 then 0xb else 0x4c484026cd95062420536502820e4c2051e401aa46ad63664d5503369931a368d21954ad63664d55193a0c40c0815418328511758ad63664d55173c3cd98200c900) else (if i<335 then 0x585 else (if i<336 then 0xd99286cc94362498136241870648180 else 0x5))) else (if i<340 then (if i<338 then 0x2091a6344c61b3068da34864ea13c68d262e48005 else (if i<339 then 0x10083086c70f041c608060c900 else 0x1008308387820e30403064800a)) else (if i<341 then 0x585 else (if i<342 then 0x1f32b9201043068044917180020a85 else 0x98908052222a0c4840a911140a08393469131a4874c8310302051e90e98200c900)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def finalMask (out : ℕ) := (2^56-1) ||| (out <<< 56)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result (i : ℕ) := (SphinxGuided.run 56 options 56 (state i) (guide i)).1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checkRow (i : ℕ) :=
  List.insertionSort (· ≤ ·) (result i) == List.insertionSort (· ≤ ·) ((expected i).map (fun j => finalMask (state j)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem catalog_nodup : catalog.Nodup := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inputs_nodup : inputs.Nodup := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem options_test : (List.range 56).all
  (fun i => options i == catalog.filter (fun t => t.testBit i))=true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem options_eq (i : ℕ) (hi : i<56) : options i=catalog.filter (fun t => t.testBit i) :=
  beq_iff_eq.mp ((List.all_eq_true.mp options_test) i (List.mem_range.mpr hi))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem every_tile : catalog.all (fun t => (List.range 56).any t.testBit)=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result_count (i f : ℕ) (core : range 56⊆indices f) :
    (result i).count f=ways catalog.toFinset (state i) f := by
  apply SphinxGuided.complete catalog.toFinset 56 options _ _ _ f core 56
  · exact (card_le_card sdiff_subset).trans_eq (card_range 56)
  · intro t ht
    obtain ⟨p,hp,v⟩ := List.any_eq_true.mp ((List.all_eq_true.mp every_tile) t (List.mem_toFinset.mp ht))
    exact ⟨p,List.mem_range.mp hp,v⟩
  · intro p hp
    rw [options_eq p hp]
    exact catalog_nodup.filter _
  · intro p hp
    rw [options_eq p hp]
    ext t
    simp

end SphinxSmall1
end

section
namespace SphinxSmallTrace1
open SphinxSmall1 SphinxSparse SphinxIndexRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def T : Tab (Fin 343) := fun i => edges 343 (expected i.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weight (i j : Fin 343) : mat T i j=(expected i.val).count j.val :=
  entries (expected i.val) j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trace : Matrix.trace ((mat T)^3)=216 := by
  rw [show (mat T)^3=mat T*mat T*mat T by simp [pow_succ],trace_triple]
  decide

end SphinxSmallTrace1
end

section
namespace SphinxMaskProjection
open SphinxStrip

/- Partition masks on descending bit positions. At a leaf, duplicate masks
represent distinct families with the same projection. -/
def normalize : ℕ → List ℕ → List ℕ
  | 0,xs => xs.eraseDups
  | k+1,xs =>
    match xs with
    | [] => []
    | [a] => [a]
    | _::_::_ => normalize k (xs.filter fun x => !x.testBit k) ++
                   normalize k (xs.filter fun x => x.testBit k)
termination_by structural k _ => k

theorem mem_normalize (k m : ℕ) (xs : List ℕ) :
    m∈normalize k xs ↔ m∈xs := by
  induction k generalizing xs with
  | zero => simp [normalize]
  | succ k ih =>
    cases xs with
    | nil => simp [normalize]
    | cons a rest =>
      cases rest with
      | nil => simp [normalize]
      | cons b rest =>
        rw [normalize,List.mem_append,ih,ih]
        simp only [List.mem_filter,Bool.not_eq_true']
        cases m.testBit k <;> simp

def projected (width : ℕ) (ts : List ℕ) :=
  (unions (ts.filter fun t => t >>> width != 0)).map fun h => h >>> width

theorem exact {w : ℕ} {ts inputs : List ℕ}
    (test : normalize w (projected w ts)=inputs) (m : ℕ) :
    m∈inputs ↔ ∃ h, DisjointUnion (ts.filter fun t => t >>> w != 0) h ∧ h >>> w=m := by
  rw [←test,mem_normalize]
  simp [projected,mem_unions]

end SphinxMaskProjection
end

section
namespace SphinxSmallProjected1
open SphinxSmall1 SphinxMaskProjection SphinxStrip

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem census : normalize 56 (projected 56 catalog)=inputs := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_inputs (m : ℕ) : m∈inputs ↔
    ∃ h, DisjointUnion (catalog.filter fun t => t >>> 56 != 0) h ∧ h >>> 56=m :=
  SphinxMaskProjection.exact census m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem indices_exact : (List.range 343).map state=inputs := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code_injective : Function.Injective (fun i : Fin 343 => state i.val) := by
  intro i j h
  have nd : ((List.range 343).map state).Nodup := indices_exact ▸ inputs_nodup
  exact Fin.ext (List.inj_on_of_nodup_map nd (List.mem_range.mpr i.isLt) (List.mem_range.mpr j.isLt) h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state_exists (m : ℕ) : (∃ i : Fin 343, state i.val=m) ↔ m∈inputs := by
  rw [←indices_exact,List.mem_map]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i.val,List.mem_range.mpr i.isLt,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨i,List.mem_range.mp hi⟩,h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem physical (m : ℕ) : (∃ i : Fin 343, state i.val=m) ↔
    ∃ h, DisjointUnion (catalog.filter fun t => t >>> 56 != 0) h ∧ h >>> 56=m :=
  (state_exists m).trans (all_inputs m)

end SphinxSmallProjected1
end

section
namespace SphinxSmall1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch0 : ((List.range 16).map (fun j => 0+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch16 : ((List.range 16).map (fun j => 16+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch32 : ((List.range 16).map (fun j => 32+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch48 : ((List.range 16).map (fun j => 48+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch64 : ((List.range 16).map (fun j => 64+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch80 : ((List.range 16).map (fun j => 80+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch96 : ((List.range 16).map (fun j => 96+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch112 : ((List.range 16).map (fun j => 112+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch128 : ((List.range 16).map (fun j => 128+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch144 : ((List.range 16).map (fun j => 144+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch160 : ((List.range 16).map (fun j => 160+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch176 : ((List.range 16).map (fun j => 176+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch192 : ((List.range 16).map (fun j => 192+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch208 : ((List.range 16).map (fun j => 208+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch224 : ((List.range 16).map (fun j => 224+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch240 : ((List.range 16).map (fun j => 240+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch256 : ((List.range 16).map (fun j => 256+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch272 : ((List.range 16).map (fun j => 272+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch288 : ((List.range 16).map (fun j => 288+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch304 : ((List.range 16).map (fun j => 304+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch320 : ((List.range 16).map (fun j => 320+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch336 : ((List.range 7).map (fun j => 336+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_rows (i : ℕ) (hi : i<343) : checkRow i=true := by
  by_cases h0 : i<16
  · apply (List.all_eq_true.mp batch0) i
    exact List.mem_map.mpr ⟨i-0,List.mem_range.mpr (by omega),by omega⟩
  by_cases h16 : i<32
  · apply (List.all_eq_true.mp batch16) i
    exact List.mem_map.mpr ⟨i-16,List.mem_range.mpr (by omega),by omega⟩
  by_cases h32 : i<48
  · apply (List.all_eq_true.mp batch32) i
    exact List.mem_map.mpr ⟨i-32,List.mem_range.mpr (by omega),by omega⟩
  by_cases h48 : i<64
  · apply (List.all_eq_true.mp batch48) i
    exact List.mem_map.mpr ⟨i-48,List.mem_range.mpr (by omega),by omega⟩
  by_cases h64 : i<80
  · apply (List.all_eq_true.mp batch64) i
    exact List.mem_map.mpr ⟨i-64,List.mem_range.mpr (by omega),by omega⟩
  by_cases h80 : i<96
  · apply (List.all_eq_true.mp batch80) i
    exact List.mem_map.mpr ⟨i-80,List.mem_range.mpr (by omega),by omega⟩
  by_cases h96 : i<112
  · apply (List.all_eq_true.mp batch96) i
    exact List.mem_map.mpr ⟨i-96,List.mem_range.mpr (by omega),by omega⟩
  by_cases h112 : i<128
  · apply (List.all_eq_true.mp batch112) i
    exact List.mem_map.mpr ⟨i-112,List.mem_range.mpr (by omega),by omega⟩
  by_cases h128 : i<144
  · apply (List.all_eq_true.mp batch128) i
    exact List.mem_map.mpr ⟨i-128,List.mem_range.mpr (by omega),by omega⟩
  by_cases h144 : i<160
  · apply (List.all_eq_true.mp batch144) i
    exact List.mem_map.mpr ⟨i-144,List.mem_range.mpr (by omega),by omega⟩
  by_cases h160 : i<176
  · apply (List.all_eq_true.mp batch160) i
    exact List.mem_map.mpr ⟨i-160,List.mem_range.mpr (by omega),by omega⟩
  by_cases h176 : i<192
  · apply (List.all_eq_true.mp batch176) i
    exact List.mem_map.mpr ⟨i-176,List.mem_range.mpr (by omega),by omega⟩
  by_cases h192 : i<208
  · apply (List.all_eq_true.mp batch192) i
    exact List.mem_map.mpr ⟨i-192,List.mem_range.mpr (by omega),by omega⟩
  by_cases h208 : i<224
  · apply (List.all_eq_true.mp batch208) i
    exact List.mem_map.mpr ⟨i-208,List.mem_range.mpr (by omega),by omega⟩
  by_cases h224 : i<240
  · apply (List.all_eq_true.mp batch224) i
    exact List.mem_map.mpr ⟨i-224,List.mem_range.mpr (by omega),by omega⟩
  by_cases h240 : i<256
  · apply (List.all_eq_true.mp batch240) i
    exact List.mem_map.mpr ⟨i-240,List.mem_range.mpr (by omega),by omega⟩
  by_cases h256 : i<272
  · apply (List.all_eq_true.mp batch256) i
    exact List.mem_map.mpr ⟨i-256,List.mem_range.mpr (by omega),by omega⟩
  by_cases h272 : i<288
  · apply (List.all_eq_true.mp batch272) i
    exact List.mem_map.mpr ⟨i-272,List.mem_range.mpr (by omega),by omega⟩
  by_cases h288 : i<304
  · apply (List.all_eq_true.mp batch288) i
    exact List.mem_map.mpr ⟨i-288,List.mem_range.mpr (by omega),by omega⟩
  by_cases h304 : i<320
  · apply (List.all_eq_true.mp batch304) i
    exact List.mem_map.mpr ⟨i-304,List.mem_range.mpr (by omega),by omega⟩
  by_cases h320 : i<336
  · apply (List.all_eq_true.mp batch320) i
    exact List.mem_map.mpr ⟨i-320,List.mem_range.mpr (by omega),by omega⟩
  by_cases h336 : i<343
  · apply (List.all_eq_true.mp batch336) i
    exact List.mem_map.mpr ⟨i-336,List.mem_range.mpr (by omega),by omega⟩
  omega
end SphinxSmall1
end

section
namespace SphinxSmallWeights1
open SphinxSmall1 SphinxSparse SphinxMasks SphinxWeightedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bounds : (List.range 343).all (fun i=>
    (expected i).all (fun j=>decide (j<343)))=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ways_weight (i j : Fin 343) :
    SphinxMaskCount.ways catalog.toFinset (state i.val) (finalMask (state j.val))=
    mat SphinxSmallTrace1.T i j := by
  let f := finalMask (state j.val)
  have core : Finset.range 56 ⊆ indices f := by
    intro p hp
    simp only [f,mem_indices,finalMask,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact Or.inl (Finset.mem_range.mp hp)
  have eqn := beq_iff_eq.mp (all_rows i.val i.isLt)
  have inj : Function.Injective (fun a : Fin 343 => finalMask (state a.val)) := by
    intro a b ha
    apply SphinxSmallProjected1.code_injective
    change filled 56 (state a.val)=filled 56 (state b.val) at ha
    simpa only [shift_filled] using congrArg (fun x => x >>> 56) ha
  have ht : ∀ x∈expected i.val, x<343 := by
    intro x hx
    exact decide_eq_true_eq.mp (List.all_eq_true.mp
      ((List.all_eq_true.mp bounds) i.val (List.mem_range.mpr i.isLt)) x hx)
  exact (result_count i.val f core).symm.trans
    ((SphinxListCounts.sort_count _ _ f eqn).trans
    ((SphinxListCounts.mark_count (fun a=>finalMask (state a)) inj j _ ht).trans
      (SphinxSmallTrace1.weight i j).symm))

end SphinxSmallWeights1
end

section
namespace SphinxSmallDomain1
open SphinxSmall1 SphinxSmallProjected1 SphinxStrip SphinxMasks Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bounded : (List.range 343).all (fun j => state j >>> 56 == 0)=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fits (j : Fin 343) : indices (state j.val)⊆range 56 := by
  have zero := beq_iff_eq.mp ((List.all_eq_true.mp bounded) j.val (List.mem_range.mpr j.isLt))
  intro a ha
  apply mem_range.mpr
  by_contra! high
  have e : 56+(a-56)=a := by omega
  have out : a-56∈indices ((state j.val) >>> 56) :=
    (mem_shift _ _ _).mpr (by rw [e]; exact ha)
  simp [zero] at out

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allStates (h : ℕ) (legal : DisjointUnion (catalog.filter fun t => t >>> 56 != 0) h) :
    ∃ j : Fin 343, h >>> 56=state j.val := by
  obtain ⟨j,hj⟩ := (physical _).mpr ⟨h,legal,rfl⟩
  exact ⟨j,hj.symm⟩

end SphinxSmallDomain1
end

section
namespace SphinxAngular
open OMA.S_oeis_a366704 A366704Cut A366704Cycle A366704PortTrace SphinxSectors Finset

def mainWedge (n : ℕ) (p : Point) : Prop :=
  p.1≤third n p ∧ p.2<third n p
instance (n : ℕ) (p : Point) : Decidable (mainWedge n p) := by unfold mainWedge; infer_instance

def wedgeId (n : ℕ) (p : Point) : Fin 3 := if mainWedge n p then 0 else if mainWedge n (rotate n p) then 1 else 2

def region (n : ℕ) (i : Fin 3) := (frame n).filter fun p => wedgeId n p=i

theorem wedge_map {n : ℕ} {p : Point} (board : p∈frame n) (i : Fin 3) :
    wedgeId n p=i ↔ mainWedge n (normal n i p) := by
  have b := (A366704Placement.mem_frame n p).mp board
  have center : ¬(p.1=p.2 ∧ p.2=third n p) := by
    unfold third perimeterSum
    omega
  let A := mainWedge n p
  let B := mainWedge n (rotate n p)
  let C := mainWedge n (rotate n (rotate n p))
  have ha : A ↔ p.1≤third n p ∧ p.2<third n p := Iff.rfl
  have hb : B ↔ p.2≤p.1 ∧ third n p<p.1 := by
    change (p.2≤third n (rotate n p) ∧ third n p<third n (rotate n p)) ↔ _
    rw [rot_third]
  have hc : C ↔ third n p≤p.2 ∧ p.1<p.2 := by
    change (third n p ≤ third n (rotate n (rotate n p)) ∧ third n (rotate n p) < third n (rotate n (rotate n p))) ↔ _
    rw [rot_third n (rotate n p),rot_third n p]
    rfl
  have cases_ : (A ∨ B ∨ C) ∧ ¬(A∧B) ∧ ¬(A∧C) ∧ ¬(B∧C) := by
    rw [ha,hb,hc]
    clear * - center
    omega
  clear ha hb hc center b board
  fin_cases i
  · change (if A then (0:Fin 3) else if B then 1 else 2)=0 ↔ A
    split_ifs <;> simp_all only <;> decide
  · change (if A then (0:Fin 3) else if B then 1 else 2)=1 ↔ B
    by_cases a : A <;> by_cases b' : B <;> simp [a,b'] <;> tauto
  · change (if A then (0:Fin 3) else if B then 1 else 2)=2 ↔ C
    by_cases a : A <;> by_cases b' : B <;> simp [a,b'] <;> tauto

theorem region_cover (n : ℕ) : univ.biUnion (region n)=frame n := by
  ext p
  simp only [mem_biUnion,mem_univ,true_and,region,mem_filter]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩

theorem region_disjoint (n : ℕ) (i j : Fin 3) (ne : i≠j) : Disjoint (region n i) (region n j) := by
  apply Finset.disjoint_left.mpr
  intro p h k
  exact ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)

def meets (n : ℕ) (t : Finset Point) (i : Fin 3) := ∃ p∈t, wedgeId n p=i
instance (n : ℕ) (t : Finset Point) (i : Fin 3) : Decidable (meets n t i) := by unfold meets; infer_instance

def keeper (n : ℕ) (t : Finset Point) : Fin 3 :=
  if meets n t 0 ∧ ¬meets n t 2 then 0
  else if meets n t 1 ∧ ¬meets n t 0 then 1 else 2

def passes (n : ℕ) := ∀ t∈placements n, t⊆region n (keeper n t)∪region n (nextZone (keeper n t))

def layout (n : ℕ) (h : passes n) : Layout (Fin 3) Point where
  tiles := placements n
  block := region n
  owner := keeper n
  next := nextZone
  different := by decide
  disjoint := region_disjoint n
  fit := h

theorem count {n : ℕ} (h : passes n) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (ports : Ports (layout n h) σ) :
    a n=((Matrix.of (ports.weight 0))*(Matrix.of (ports.weight 1))*(Matrix.of (ports.weight 2))).trace := by
  have H := count_trace ports rfl
  have board : (layout n h).board=frame n := region_cover n
  rw [board] at H
  exact H

end SphinxAngular
end

section
namespace SphinxSmallUpper
open A366704Cut OMA.S_oeis_a366704 SphinxSectors SphinxStrips Finset

def localInside (n : ℕ) (p : Point) : Prop := Inside (n+12) p ∧
    (p.1<12 ∨ p.2<12 ∨ 3*((n:ℤ)+12)-p.1-p.2<12)
instance (n : ℕ) (p : Point) : Decidable (localInside n p) := by
  unfold localInside Inside
  infer_instance

def perAnchor (n : ℕ) (a : Point) :=
  (copiesAt a).filter (fun t => ∀p∈t, localInside n p)

def total (n : ℕ) := ∑ a∈frame n, (perAnchor n a).card

theorem bound (n : ℕ) : (placements n).card ≤ total n := by
  have sets : placements n=(frame n).biUnion (perAnchor n) := by
    ext t
    change (t∈((frame n).biUnion copiesAt).filter (fun t=>t⊆frame n)) ↔ _
    simp only [mem_filter,mem_biUnion,perAnchor]
    constructor
    · rintro ⟨⟨a,ha,point⟩,sub⟩
      exact ⟨a,ha,point,fun p hp => (SphinxStrips.mem_frame n p).mp (sub hp)⟩
    · rintro ⟨a,ha,point,sub⟩
      exact ⟨⟨a,ha,point⟩,fun p hp => (SphinxStrips.mem_frame n p).mpr (sub p hp)⟩
  rw [sets]
  exact Finset.card_biUnion_le

theorem membership {n : ℕ} {t : Finset Point} (shape : ∃ a∈t, t∈copiesAt a)
    (within : ∀p∈t, localInside n p) : t∈placements n := by
  obtain ⟨a,ha,ht⟩ := shape
  have sub : t⊆frame n := fun p hp => (SphinxStrips.mem_frame n p).mpr (within p hp)
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,sub ha,ht⟩,sub⟩

theorem exact_catalog {n count : ℕ} (parts : Fin 3→ Finset (Finset Point))
    (registered : ∀ i,∀t∈parts i, t∈placements n)
    (separate : ∀ i j : Fin 3, i≠j → Disjoint (parts i) (parts j))
    (size : ∀ i, (parts i).card=count)
    (upper : (placements n).card≤3*count) : placements n=univ.biUnion parts := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨i,_,be⟩ := mem_biUnion.mp ht
    exact registered i t be
  · have disj : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint parts :=
      fun i _ j _ ne => separate i j ne
    rw [card_biUnion disj]
    simpa [size] using upper

end SphinxSmallUpper
end

section
namespace SphinxUnionModel
open A366704Cut SphinxStrip Finset
variable {α : Type*} [DecidableEq α]

structure Decoder (α : Type*) [DecidableEq α] where
  cells : ℕ → Finset α
  zero : cells 0=∅
  union : ∀ a b,cells (a ||| b)=cells a∪cells b
  disjoint : ∀ a b,Disjoint (cells a) (cells b) ↔ (a &&& b)=0

theorem one_occ (t : Finset α) : occupied {t}=t := by ext p; simp [mem_occ]

theorem one_sep (t : Finset α) : Separate {t} := by
  intro u hu v hv ne
  exact False.elim (ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))

theorem realize (d : Decoder α) {l : List ℕ} {h : ℕ} (step : DisjointUnion l h) :
    ∃ F⊆l.toFinset.image d.cells, Separate F ∧ occupied F=d.cells h := by
  induction step with
  | nil =>
    exact ⟨∅,empty_subset _,by simp [Separate],by simp [occupied,d.zero]⟩
  | @skipTile l t a _ ih =>
    obtain ⟨F,sub,sep,eqn⟩ := ih
    refine ⟨F,?_,sep,eqn⟩
    simp only [List.toFinset_cons,image_insert]
    exact sub.trans (subset_insert _ _)
  | @useTile l t a _ dis ih =>
    obtain ⟨F,sub,sep,eqn⟩ := ih
    refine ⟨F∪{d.cells t},?_,?_,?_⟩
    · simp only [List.toFinset_cons,image_insert]
      exact union_subset (sub.trans (subset_insert _ _)) (singleton_subset_iff.mpr (mem_insert_self _ _))
    · apply sep_union sep (one_sep _)
      rw [one_occ,eqn]
      exact (d.disjoint _ _).mpr dis
    · rw [occ_union,one_occ,eqn,d.union]

theorem compress (d : Decoder α) (l : List ℕ) (F : Finset (Finset α))
    (sub : F ⊆ l.toFinset.image d.cells) (sep : Separate F) :
    ∃ h, DisjointUnion l h ∧ occupied F=d.cells h := by
  induction l generalizing F with
  | nil =>
    have empty : F=∅ := eq_empty_iff_forall_notMem.mpr (by intro t ht; simpa using sub ht)
    subst F
    exact ⟨0,.nil,by simp [occupied,d.zero]⟩
  | cons t ts ih =>
    simp only [List.toFinset_cons,image_insert] at sub
    by_cases use : d.cells t∈F
    · let G := F.erase (d.cells t)
      have subG : G⊆ts.toFinset.image d.cells := by
        intro q hq
        obtain ⟨ne,hF⟩ := mem_erase.mp hq
        exact (mem_insert.mp (sub hF)).resolve_left ne
      obtain ⟨h,valid,eqn⟩ := ih G subG (sep_mono (erase_subset _ _) sep)
      have dis : Disjoint (occupied G) (d.cells t) := by
        apply Finset.disjoint_left.mpr
        intro p pG pt
        obtain ⟨q,hq,pq⟩ := mem_occ.mp pG
        obtain ⟨ne,hF⟩ := mem_erase.mp hq
        exact Finset.disjoint_left.mp (sep q hF (d.cells t) use ne) pq pt
      refine ⟨h ||| t,.useTile valid ((d.disjoint _ _).mp (eqn ▸ dis)),?_⟩
      have reconstruct : G∪{d.cells t}=F := by
        rw [union_comm,singleton_union]
        exact insert_erase use
      rw [← reconstruct,occ_union,one_occ,eqn,d.union]
    · have subF : F⊆ts.toFinset.image d.cells := by
        intro q hq
        exact (mem_insert.mp (sub hq)).resolve_left (fun eqn => use (eqn ▸ hq))
      obtain ⟨h,valid,eqn⟩ := ih F subF sep
      exact ⟨h,.skipTile valid,eqn⟩

end SphinxUnionModel
end

section
namespace SphinxSmallCover
open OMA.S_oeis_a366704 A366704Cut A366704Embed SphinxMasks Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem solutions_emb (e : α ↪ β) (T : Finset (Finset α)) (B : Finset α) :
    solutions (T.map (lift e)) (B.map e)=(solutions T B).map (lift (lift e)) := by
  ext q
  have mem (s : Finset (Finset α)) :
      s.map (lift e) ∈ solutions (T.map (lift e)) (B.map e) ↔ s∈solutions T B := by
    rw [mem_solutions,mem_solutions,map_subset_map,occ_map,map_inj,sep_map]
  constructor
  · intro h
    have sub := (mem_solutions.mp h).1
    rw [map_eq_image] at sub
    obtain ⟨s,hs,eqn⟩ := subset_image_iff.mp sub
    rw [←map_eq_image] at eqn
    subst q
    exact mem_map.mpr ⟨s,(mem s).mp h,rfl⟩
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_map.mp h
    exact (mem s).mpr hs

def cells (e : ℕ ↪ α) (m : ℕ) := (indices m).map e

def decoder (e : ℕ ↪ α) : SphinxUnionModel.Decoder α where
  cells := cells e
  zero := by simp [cells]
  union a b := by simp only [cells,indices_or,map_union]
  disjoint a b := by rw [cells,cells,disjoint_map,disjoint_iff]

theorem indices_full (w : ℕ) : indices (2^w-1)=range w := by
  ext i
  simp only [mem_indices,mem_range,Nat.testBit_two_pow_sub_one]
  simp

theorem shifted_disjoint (w m : ℕ) : Disjoint (indices (m <<< w)) (range w) := by
  apply Finset.disjoint_left.mpr
  intro i seen before
  have ih := mem_range.mp before
  rw [mem_indices,Nat.testBit_shiftLeft] at seen
  simp [show ¬(w ≤ i) by omega] at seen

theorem clip_high (h w : ℕ) (fits : indices (h >>> w)⊆range w) :
    indices h ∩ indices ((2^w-1) <<< w)=indices ((h >>> w) <<< w) := by
  ext i
  simp only [mem_inter,mem_indices,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
  by_cases bound : w ≤ i
  · have add : w+(i-w)=i := by omega
    have condition : h.testBit i=true → i-w<w := by
      intro seen
      apply mem_range.mp
      apply fits
      simp only [mem_indices,Nat.testBit_shiftRight,add]
      exact seen
    simp only [ge_iff_le,bound,true_and,add]
    tauto
  · simp [bound]

theorem local_count (e : ℕ ↪ α) (T : Finset ℕ) (w u v : ℕ) (within : indices u⊆range w) :
    (solutions ((T.image indices).map (lift e))
      (((range w).map e \ cells e u) ∪ cells e (v <<< w))).card =
    SphinxMaskCount.ways T u ((2^w-1) ||| (v <<< w)) := by
  have fit : indices u⊆indices ((2^w-1) ||| (v <<< w)) := by
    rw [indices_or,indices_full]
    exact within.trans subset_union_left
  unfold SphinxMaskCount.ways SphinxPartialCount.count
  rw [if_pos fit,indices_or,indices_full]
  unfold cells
  rw [← Finset.map_sdiff,← map_union,solutions_emb,card_map]
  apply congrArg (fun B => (solutions (T.image indices) B).card)
  ext p
  have sep : p∈indices (v <<< w) → p∈indices u → False :=
    fun a b => Finset.disjoint_left.mp (shifted_disjoint _ _) a (within b)
  simp only [mem_union,mem_sdiff]
  tauto

theorem near_occ_inter (F : Finset (Finset α)) (B : Finset α) :
    occupied (near F B) ∩ B=occupied F∩B := by
  ext p
  simp only [mem_inter,mem_occ]
  constructor
  · rintro ⟨⟨t,ht,hp⟩,b⟩
    exact ⟨⟨t,(mem_filter.mp ht).1,hp⟩,b⟩
  · rintro ⟨⟨t,ht,hp⟩,b⟩
    exact ⟨⟨t,mem_filter.mpr ⟨ht,Finset.not_disjoint_iff.mpr ⟨p,hp,b⟩⟩,hp⟩,b⟩

end SphinxSmallCover
end

section
namespace SphinxSmallSlots
open OMA.S_oeis_a366704 SphinxSectors SphinxMasks SphinxSmallCover Finset

def locate (L : List Point) (i : ℕ) : Point := if h : i<L.length then L[i] else (-1,(i:ℤ))

theorem locate_inj (L : List Point) (distinct : L.Nodup) (positive : ∀ p∈L, 0≤p.1) :
    Function.Injective (locate L) := by
  intro i j eqn
  by_cases hi : i<L.length <;> by_cases hj : j<L.length
  · have hh : L[i]=L[j] := by simpa [locate,hi,hj] using eqn
    exact distinct.getElem_inj_iff.mp hh
  · have first := congrArg Prod.fst eqn
    have h := positive L[i] (List.getElem_mem hi)
    simp [locate,hi,hj] at first
    omega
  · have first := congrArg Prod.fst eqn
    have h := positive L[j] (List.getElem_mem hj)
    simp [locate,hi,hj] at first
    omega
  · have snd := congrArg Prod.snd eqn
    simpa [locate,hi,hj] using snd

def core (n : ℕ) (L : List Point) (i : Fin 3) := L.map (normal n i).symm

def patch (n : ℕ) (L : List Point) (i : Fin 3) := core n L i ++ core n L (nextZone i)

structure Checks (n : ℕ) (L : List Point) : Prop where
  distinct : ∀ i, (patch n L i).Nodup
  positive : ∀ i, ∀ p∈patch n L i, 0≤p.1

def slot (n : ℕ) (L : List Point) (checks : Checks n L) (i : Fin 3) : ℕ ↪ Point :=
  ⟨locate (patch n L i),locate_inj _ (checks.distinct i) (checks.positive i)⟩

theorem slot_pass {n : ℕ} {L : List Point} (checks : Checks n L) (i : Fin 3)
    {j : ℕ} (hj : j<L.length) : slot n L checks i (L.length+j)=slot n L checks (nextZone i) j := by
  change locate _ (L.length+j)=locate _ j
  have a : L.length+j<(patch n L i).length := by simp [patch,core]; omega
  have b : j<(patch n L (nextZone i)).length := by simp [patch,core]; omega
  rw [locate,dif_pos a,locate,dif_pos b]
  simp only [patch,List.length_map,core] at *
  rw [List.getElem_append_right (by simp),List.getElem_append_left (by simpa using hj)]
  simp

theorem cells_pass {n : ℕ} {L : List Point} (checks : Checks n L) (i : Fin 3)
    (m : ℕ) (bound : indices m⊆range L.length) :
    cells (slot n L checks i) (m <<< L.length)=cells (slot n L checks (nextZone i)) m := by
  ext p
  constructor
  · intro hp
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hp
    rw [mem_indices,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hu
    have bit : u-L.length∈indices m := (mem_indices _ _).mpr hu.2
    have b := mem_range.mp (bound bit)
    refine mem_map.mpr ⟨_,bit,?_⟩
    rw [←slot_pass checks i b]
    congr 1
    omega
  · intro hp
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hp
    have b := mem_range.mp (bound hj)
    refine mem_map.mpr ⟨L.length+j,?_,slot_pass checks i b⟩
    simp [mem_indices,Nat.testBit_shiftLeft] at hj ⊢
    exact hj

end SphinxSmallSlots
end

section
namespace SphinxSmallRecognize
open A366704Cut OMA.S_oeis_a366704 SphinxSmallSlots SphinxMasks SphinxSectors A366704Embed Finset

def eligible (n : ℕ) (p : Point) : Prop := SphinxStrips.Inside (n+12) p ∧
  (p.1<12 ∨ p.2<12 ∨ 3*((n:ℤ)+12)-p.1-p.2<12)
instance (n : ℕ) (p : Point) : Decidable (eligible n p) := by
  unfold eligible SphinxStrips.Inside
  infer_instance

def physical (n : ℕ) (L : List Point) (i : Fin 3) (m : ℕ) :=
  (indices m).image (locate (patch n L i))

def checked (n : ℕ) (L : List Point) (ts : List ℕ) : Prop :=
  ∀ i : Fin 3, ∀ m∈ts,
    (∀p∈physical n L i m, eligible n p) ∧
     ∃a∈physical n L i m, physical n L i m∈copiesAt a
instance (n : ℕ) (L : List Point) (ts : List ℕ) : Decidable (checked n L ts) := by
  unfold checked
  infer_instance

def pieces (n : ℕ) (L : List Point) (checks : Checks n L) (ts : List ℕ) (i : Fin 3) :=
  (ts.toFinset.image indices).map (lift (slot n L checks i))


end SphinxSmallRecognize
end

section
namespace SphinxSmallRecognize
open A366704Cut OMA.S_oeis_a366704 SphinxSmallSlots SphinxMasks SphinxSmallUpper SphinxSectors A366704Embed Finset

theorem registered {n : ℕ} {L : List Point} (checks : Checks n L) {ts : List ℕ}
    (ok : checked n L ts) (i : Fin 3) (t : Finset Point) (ht : t∈pieces n L checks ts i) :
    t∈placements n := by
  obtain ⟨_,hs,rfl⟩ := mem_map.mp ht
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hs
  have target : (indices m).map (slot n L checks i)=physical n L i m := by
    rw [map_eq_image]
    rfl
  change (indices m).map (slot n L checks i)∈placements n
  rw [target]
  obtain ⟨board,shape⟩ := ok i m (List.mem_toFinset.mp hm)
  exact membership shape board

theorem exhaustive {n : ℕ} {L : List Point} (checks : Checks n L) {ts : List ℕ}
    (nd : ts.Nodup) (ok : checked n L ts)
    (owner : ∀ i : Fin 3, ∀t∈pieces n L checks ts i, SphinxAngular.keeper n t=i)
    (budget : (placements n).card ≤ 3*ts.length) :
    placements n=univ.biUnion (pieces n L checks ts) := by
  apply exact_catalog (pieces n L checks ts) (registered checks ok)
  · intro i j ne
    exact disjoint_left.mpr (fun t ht hu => ne ((owner i t ht).symm.trans (owner j t hu)))
  · intro i
    simp only [pieces,card_map,card_image_of_injective _ (show Function.Injective indices from equivalence.injective)]
    exact List.toFinset_card_of_nodup nd
  · exact budget

end SphinxSmallRecognize
end

section
namespace SphinxSmallUpper
open A366704Cut
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem one : (placements 1).card≤630 := (bound 1).trans_eq (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem two : (placements 2).card≤714 := (bound 2).trans_eq (by decide)

end SphinxSmallUpper
end

section
namespace SphinxSmallWitness
open OMA.S_oeis_a366704 SphinxSmallSlots SphinxSmallRecognize A366704Placement Finset

def direction (code : ℕ) : Fin 6 × Bool := (⟨(code%12)/2,by omega⟩,code%2==1)

def anchor (n : ℕ) (L : List Point) (i : Fin 3) (m code : ℕ) : Point :=
  locate (patch n L i) (m.bitIndices.getD (code/12) 0)

def displacement (n : ℕ) (L : List Point) (i : Fin 3) (m code : ℕ) : Point :=
  anchor n L i m code - orient (direction code) (1,1)

def aligns (n : ℕ) (L : List Point) (i : Fin 3) (m code : ℕ) : Prop :=
  let v := displacement n L i m code
  let t := physical n L i m
  lattice v ∧ t=placed (direction code) v ∧ ∀p∈t, eligible n p

instance (n : ℕ) (L : List Point) (i : Fin 3) (m code : ℕ) : Decidable (aligns n L i m code) := by
  unfold aligns lattice
  infer_instance

theorem meets {n : ℕ} {L : List Point} {i : Fin 3} {m code : ℕ}
    (h : aligns n L i m code) :
    (∀p∈physical n L i m, eligible n p) ∧
    ∃a∈physical n L i m, physical n L i m∈copiesAt a := by
  obtain ⟨grid,shape,board⟩ := h
  refine ⟨board,?_⟩
  set d := direction code
  set v := displacement n L i m code
  refine ⟨v+orient d (1,1),?_,?_⟩
  · rw [shape]
    exact anchor_mem d v
  · exact (copiesAt_iff _ _).mpr ⟨d,v,grid,rfl,shape⟩

theorem via_words (n : ℕ) (L : List Point) (ts : List ℕ) (word : Fin 3 → ℕ)
    (ok : ∀ i : Fin 3,∀ j : Fin ts.length,
      aligns n L i (ts.get j) ((word i >>> (7*j.val))%128)) : checked n L ts := by
  intro i m hm
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
  exact meets (ok i j)

end SphinxSmallWitness
end

section
namespace SphinxSmallWitness1
open SphinxSmall1 SphinxSmallWitness SphinxSmallRecognize

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def words (i : Fin 3) : ℕ := if i.val=0 then 0x7443a045b6150cd4216007c588a408022d8580150d333842c7443a045b6009e10b00a1495410209500440018104a80670850b14820412a000a08104a800302095010d333842e1a667085b3842858a41040014102095000504082540018104a8086999c2170d33384285b3842858a00820412a000a08104a8002820412a000c082540434cce10b86999c2170d33384285b3842858a4104001410209500050408254001410209500060412a021a6869a1a640050014005001 else if i.val=1 then 0x93c42141ba051cf4606109bd78b42842ae8184051d5378c0c93c42141ba08ae30308b168d311228d085420589146846f1810304622451a1029889146840b1228d091d5378c0e3aa6f181b78c081823114205311228d0814c448a3420589146848ea9bc6071d5378c081b78c0818208622451a1029889146840a622451a102c48a3424754de3038ea9bc6071d5378c081b78c081823114205311228d0814c448a34205311228d08162451a123aa8eaa3aa3014c053014c05 else 0xb4032243b20cfd13e0e20bc180944881ac83880cfd73b7c1cb4032243b210bdf07109129138f1e91103440978f488876f83070c71e3d222049c78f488812f1e9110fd73b7c1dfae76f83bb7c1838638f440938f1e911024e3c7a4440978f48887eb9dbe0efd73b7c183bb7c183861071e3d222049c78f48881271e3d22204bc7a4443f5cedf077eb9dbe0efd73b7c183bb7c1838638f440938f1e911024e3c7a4440938f1e911025e3d2221fae7eb9fae3824e093824e09

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem verify : checked 1 cells catalog :=
  via_words 1 cells catalog words (by decide)

end SphinxSmallWitness1
end

section
namespace SphinxSmallRecognize1
open A366704Cut SphinxSmall1 SphinxSmallRecognize SphinxSmallSlots SphinxSmallUpper SphinxSectors Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified : checked 1 cells catalog := SphinxSmallWitness1.verify

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_tiles (checks : Checks 1 cells)
    (keeper : ∀ i : Fin 3, ∀ t∈pieces 1 cells checks catalog i, SphinxAngular.keeper 1 t=i) :
    placements 1=univ.biUnion (pieces 1 cells checks catalog) :=
  exhaustive checks catalog_nodup verified keeper ((SphinxSmallUpper.one).trans_eq (by decide))

end SphinxSmallRecognize1
end

section
namespace SphinxSmallOur1
open SphinxSmall1 SphinxSmallSlots SphinxSectors SphinxAngular SphinxMasks Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem width_eq : cells.length=56 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_slots : Checks 1 cells := by constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def E := slot 1 cells checked_slots

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blocks : ∀i : Fin 3, region 1 i=(range 56).map (E i) := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem passing (i : Fin 3) (m : ℕ) (h : indices m⊆range 56) :
    SphinxSmallCover.cells (E i) (m <<< 56)=SphinxSmallCover.cells (E (nextZone i)) m := by
  have b : indices m⊆range cells.length := width_eq.symm ▸ h
  simpa only [E,width_eq] using cells_pass checked_slots i m b

end SphinxSmallOur1
end

section
namespace SphinxSmallAngularOwner
open OMA.S_oeis_a366704 SphinxSmallSlots SphinxSmallRecognize SphinxSectors
open SphinxMasks SphinxAngular Finset

private theorem chooses {n : ℕ} {t : Finset Point} (i : Fin 3)
    (current : meets n t i) (previous : ¬meets n t (i+2)) : keeper n t=i := by
  fin_cases i <;> norm_num [keeper] at * <;> simp_all

theorem valid {n : ℕ} {L : List Point} (checks : Checks n L) (tiles : List ℕ)
    (blocks : ∀i, region n i=(range L.length).map (slot n L checks i))
    (bounded : ∀t∈tiles, indices t⊆range (2*L.length))
    (core : ∀t∈tiles, ∃p<L.length, t.testBit p=true)
    (i : Fin 3) (t : Finset Point) (ht : t∈pieces n L checks tiles i) :
    t⊆region n i ∪ region n (nextZone i) ∧ keeper n t=i := by
  obtain ⟨_,inset,rfl⟩ := mem_map.mp ht
  obtain ⟨m,hm,rfl⟩ := mem_image.mp inset
  have haveM := List.mem_toFinset.mp hm
  let e:=slot n L checks i
  change (indices m).map e ⊆ _ ∧ keeper n ((indices m).map e)=i
  have fitted : (indices m).map e ⊆ region n i ∪ region n (nextZone i) := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hq
    have bound := mem_range.mp (bounded m haveM ha)
    by_cases small : a<L.length
    · apply mem_union_left
      rw [blocks]
      exact mem_map.mpr ⟨a,mem_range.mpr small,rfl⟩
    · apply mem_union_right
      rw [blocks]
      have reduced : a-L.length<L.length := by omega
      refine mem_map.mpr ⟨a-L.length,mem_range.mpr reduced,?_⟩
      rw [←slot_pass checks i reduced]
      change e (L.length+(a-L.length))=e a
      congr 1
      omega
  refine ⟨fitted,chooses i ?_ ?_⟩
  · obtain ⟨p,hp,bit⟩ := core m haveM
    have inCore : e p ∈ region n i := by
      rw [blocks]
      exact mem_map.mpr ⟨p,mem_range.mpr hp,rfl⟩
    exact ⟨e p,mem_map.mpr ⟨p,(mem_indices _ _).mpr bit,rfl⟩,(mem_filter.mp inCore).2⟩
  · rintro ⟨p,hp,prev⟩
    have a : i≠i+2 := by fin_cases i <;> decide
    have b : nextZone i≠i+2 := by fin_cases i <;> decide
    rcases mem_union.mp (fitted hp) with lhs|rhs
    · exact a ((mem_filter.mp lhs).2.symm.trans prev)
    · exact b ((mem_filter.mp rhs).2.symm.trans prev)

end SphinxSmallAngularOwner
end

section
namespace SphinxSmallCrossFast
open Finset SphinxMasks SphinxSmallCover A366704Cut A366704Embed
variable {α : Type*} [DecidableEq α]

theorem upper_fits (m w : ℕ) (bound : (m >>> w) >>> w=0) :
    indices (m >>> w)⊆range w := by
  intro i hi
  apply mem_range.mpr
  by_contra! high
  have e : w+(i-w)=i := by omega
  have out : i-w∈indices ((m >>> w) >>> w) := (mem_shift _ _ _).mpr (by rw [e]; exact hi)
  simp [bound] at out

private theorem crosses {m w : ℕ} (fits : indices (m >>> w)⊆range w) :
    ¬Disjoint (indices m) (indices ((2^w-1) <<< w)) ↔ m >>> w≠0 := by
  rw [Finset.disjoint_iff_inter_eq_empty,clip_high m w fits]
  have empty (v : ℕ) : indices v=∅ ↔ v=0 := by
    rw [←indices_zero]
    exact equivalence.injective.eq_iff
  rw [empty]
  constructor
  · intro h e
    apply h
    simp [e]
  · intro h e
    apply h
    simpa using congrArg (fun a => a >>> w) e

/- Crossings follow from the group catalogue and the next-block coordinates.
This avoids enumerating the official global placement set a second time. -/
theorem from_group (e : ℕ ↪ α) (ts : List ℕ) (w : ℕ) (group : Finset (Finset α)) (next : Finset α)
    (cg : group=(ts.toFinset.image indices).map (lift e))
    (cb : next=cells e ((2^w-1) <<< w))
    (hf : ∀ t∈ts, indices (t >>> w)⊆range w) :
    near group next=(ts.filter (fun t => t >>> w != 0)).toFinset.image (cells e) := by
  rw [cg,cb]
  ext tile
  simp only [near,mem_filter,mem_map,mem_image,List.mem_toFinset,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨⟨_,⟨m,hm,rfl⟩,rfl⟩,hit⟩
    have hhit : ¬ Disjoint (indices m) (indices ((2^w-1) <<< w)) := by
      change ¬ Disjoint ((indices m).map e) ((indices ((2^w-1) <<< w)).map e) at hit
      simpa only [disjoint_map] using hit
    exact ⟨m,⟨hm,(crosses (hf m hm)).mp hhit⟩,rfl⟩
  · rintro ⟨m,⟨hm,hi⟩,rfl⟩
    refine ⟨⟨_,⟨m,hm,rfl⟩,rfl⟩,?_⟩
    change ¬ Disjoint ((indices m).map e) ((indices ((2^w-1) <<< w)).map e)
    rw [disjoint_map]
    exact (crosses (hf m hm)).mpr hi

theorem from_passing (e : ℕ ↪ α) (other : ℕ ↪ α) (ts : List ℕ) (w : ℕ)
    (group : Finset (Finset α)) (next : Finset α)
    (cg : group=(ts.toFinset.image indices).map (lift e))
    (cb : next=(range w).map other)
    (passing : ∀ m, indices m⊆range w → cells e (m <<< w)=cells other m)
    (hf : ∀ t∈ts, indices (t >>> w)⊆range w) :
    near group next=(ts.filter (fun t => t >>> w != 0)).toFinset.image (cells e) := by
  apply from_group e ts w group next cg _ hf
  rw [passing _ (by rw [indices_full]),cb,cells,indices_full]

end SphinxSmallCrossFast
end

section
namespace SphinxSmallAngularBits
open Finset SphinxMasks

theorem whole_bound {t w : ℕ} (h : indices (t >>> w)⊆range w) :
    indices t⊆range (2*w) := by
  intro a ha
  apply mem_range.mpr
  by_contra! high
  have eqn : w+(a-w)=a := by omega
  have shifted : a-w∈indices (t >>> w) := (mem_shift _ _ _).mpr (eqn.symm ▸ ha)
  have small := mem_range.mp (h shifted)
  omega

theorem lower_hit {ts : List ℕ} {w : ℕ}
    (h : ts.all (fun t => (List.range w).any t.testBit)=true) :
    ∀ t∈ts, ∃ i<w, t.testBit i=true := by
  intro t ht
  obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp h t ht)
  exact ⟨i,List.mem_range.mp hi,hit⟩

end SphinxSmallAngularBits
end

section
namespace SphinxSmallCrossBounds1
open SphinxSmall1 SphinxMasks
set_option maxRecDepth 100000 in
private theorem cache : catalog.all (fun m => (m >>> 56) >>> 56 == 0)=true := by decide
set_option maxRecDepth 100000 in
theorem fits (t : ℕ) (ht : t∈catalog) : indices (t >>> 56)⊆Finset.range 56 :=
  SphinxSmallCrossFast.upper_fits t 56 (beq_iff_eq.mp (List.all_eq_true.mp cache t ht))
end SphinxSmallCrossBounds1
end

section
namespace SphinxSmallFamilies
open OMA.S_oeis_a366704 A366704Cut SphinxAngular SphinxSectors A366704Cycle Finset

structure Families (n : ℕ) where
  tiles : Fin 3 → Finset (Finset Point)
  exhaustive : placements n=univ.biUnion tiles
  keep : ∀ i,∀ t∈tiles i, keeper n t=i
  localFit : ∀ i,∀ t∈tiles i,t⊆region n i∪region n (nextZone i)

theorem Families.valid {n : ℕ} (D : Families n) : passes n := by
  intro t ht
  rw [D.exhaustive] at ht
  obtain ⟨i,_,hit⟩ := mem_biUnion.mp ht
  rw [D.keep i t hit]
  exact D.localFit i t hit

theorem Families.group {n : ℕ} (D : Families n) (i : Fin 3) :
    (SphinxAngular.layout n D.valid).group (placements n) i=D.tiles i := by
  ext t
  change t∈(placements n).filter (fun v => keeper n v=i) ↔ _
  rw [D.exhaustive,mem_filter]
  constructor
  · rintro ⟨ht,own⟩
    obtain ⟨j,_,hit⟩ := mem_biUnion.mp ht
    have eqn := (D.keep j t hit).symm.trans own
    exact eqn ▸ hit
  · intro hit
    exact ⟨mem_biUnion.mpr ⟨i,mem_univ _,hit⟩,D.keep i t hit⟩

end SphinxSmallFamilies
end

section
namespace SphinxSmallPhysicalFamilies1
open SphinxSmall1 SphinxSmallRecognize SphinxSmallSlots SphinxSmallFamilies SphinxAngular SphinxSectors
open SphinxMasks Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def family (checks : Checks 1 cells)
    (blocks : ∀i, region 1 i=(range 56).map (slot 1 cells checks i))
    (all : (∀ i : Fin 3,∀ t∈pieces 1 cells checks catalog i, keeper 1 t=i) →
      A366704Cut.placements 1=univ.biUnion (pieces 1 cells checks catalog)) :
    Families 1 := by
  have length_eq : cells.length = 56 := by decide
  have core : ∀t∈catalog,∃i<56, t.testBit i=true := SphinxSmallAngularBits.lower_hit (by decide)
  have fit : ∀t∈catalog, indices t⊆range (2*56) :=
    fun t ht => SphinxSmallAngularBits.whole_bound (SphinxSmallCrossBounds1.fits t ht)
  have good := SphinxSmallAngularOwner.valid checks catalog (length_eq.symm ▸ blocks)
    (length_eq.symm ▸ fit) (length_eq.symm ▸ core)
  have keep := fun i t h => (good i t h).2
  exact ⟨pieces 1 cells checks catalog,all keep,
    keep,fun i t h => (good i t h).1⟩

end SphinxSmallPhysicalFamilies1
end

section
namespace SphinxSmallBridge
open A366704Cut A366704Embed A366704Cycle A366704PortTrace SphinxMasks SphinxSmallCover Finset
variable {α σ : Type*} [DecidableEq α] [Fintype σ] [DecidableEq σ]

structure Chart (G : Layout (Fin 3) α) (σ : Type*) where
  width : ℕ
  slot : Fin 3 → ℕ ↪ α
  state : σ → ℕ
  unique : Function.Injective state
  fits : ∀ j, indices (state j)⊆range width
  tileList : List ℕ
  crossList : List ℕ
  allStates : ∀ h, SphinxStrip.DisjointUnion crossList h → ∃ j, h >>> width=state j
  block : ∀ i, G.block i=(range width).map (slot i)
  pass : ∀ i m, indices m⊆range width →
    cells (slot i) (m <<< width)=cells (slot (G.next i)) m
  group : ∀ i, G.group G.tiles i=(tileList.toFinset.image indices).map (lift (slot i))
  crossing : ∀ i, near (G.group G.tiles i) (G.block (G.next i)) =
    crossList.toFinset.image (cells (slot i))

namespace Chart
variable {G : Layout (Fin 3) α} (D : Chart G σ)

theorem decode_in (i : Fin 3) (j : σ) : cells (D.slot i) (D.state j) ⊆ G.block i := by
  rw [D.block]
  exact map_subset_map.mpr (D.fits j)

theorem next_block (i : Fin 3) :
    G.block (G.next i)=cells (D.slot i) ((2^D.width-1) <<< D.width) := by
  have h := D.pass i (2^D.width-1) (by rw [indices_full])
  rw [h,D.block]
  unfold cells
  rw [indices_full]

theorem projected (i : Fin 3) (h : ℕ) (fits : indices (h >>> D.width)⊆range D.width) :
    cells (D.slot i) h∩G.block (G.next i)=cells (D.slot (G.next i)) (h >>> D.width) := by
  rw [D.next_block,← D.pass i _ fits]
  unfold cells
  rw [← Finset.map_inter,clip_high h D.width fits]

theorem all_masks (s : Cover G.tiles G.board) (i : Fin 3) :
    ∃ j, cells (D.slot (G.next i)) (D.state j)=G.mask s.val i := by
  let F := G.group s.val i
  let B := G.block (G.next i)
  have sub : F⊆G.group G.tiles i := by
    intro t ht
    obtain ⟨inS,owner⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_solutions.mp s.property).1 inS,owner⟩
  have subC : near F B⊆D.crossList.toFinset.image (cells (D.slot i)) := by
    rw [← D.crossing]
    intro t ht
    obtain ⟨hf,hit⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨sub hf,hit⟩
  have sep : Separate (near F B) :=
    sep_mono ((filter_subset _ _).trans (show F ⊆ s.val from filter_subset _ _)) (mem_solutions.mp s.property).2.2
  obtain ⟨h,legal,eqn⟩ := SphinxUnionModel.compress (decoder (D.slot i)) D.crossList (near F B) subC sep
  obtain ⟨j,mask⟩ := D.allStates h legal
  have bound := mask.symm ▸ D.fits j
  refine ⟨j,?_⟩
  change _=occupied F∩B
  rw [←near_occ_inter F B,eqn]
  change _=cells (D.slot i) h ∩ G.block (G.next i)
  rw [D.projected i h bound,mask]

def ports : Ports G σ where
  decode i j := cells (D.slot (G.next i)) (D.state j)
  into i j := D.decode_in _ j
  unique i a b h := D.unique (equivalence.injective ((map_injective (D.slot _)) h))
  allMasks := D.all_masks

theorem weight (i : Fin 3) (u v : σ) :
    D.ports.weight i u v = SphinxMaskCount.ways D.tileList.toFinset (D.state u)
      ((2^D.width-1) ||| ((D.state v) <<< D.width)) := by
  unfold Ports.weight
  change (solutions (G.group G.tiles i)
    ((G.block i \ cells (D.slot (G.next (G.next.symm i))) (D.state u)) ∪
       cells (D.slot (G.next i)) (D.state v))).card=_
  rw [Equiv.apply_symm_apply,D.block,D.group,←D.pass i _ (D.fits v)]
  exact local_count _ _ _ _ _ (D.fits u)

theorem total (cyc : G.next=Equiv.addRight 1) (W : Matrix σ σ ℕ)
    (entries : ∀ u v, SphinxMaskCount.ways D.tileList.toFinset (D.state u)
      ((2^D.width-1) ||| ((D.state v) <<< D.width))=W u v) :
    (solutions G.tiles G.board).card=(W^3).trace := by
  rw [count_trace D.ports cyc]
  have eqn (i : Fin 3) : Matrix.of (D.ports.weight i)=W := by
    ext u v
    exact (D.weight i u v).trans (entries u v)
  rw [eqn,eqn,eqn,pow_succ,pow_two]

end Chart
end SphinxSmallBridge
end

section
namespace SphinxSmallOur1
open SphinxSmall1
open OMA.S_oeis_a366704 SphinxSectors SphinxAngular SphinxSmallSlots SphinxSmallCover
open A366704Cut A366704Embed A366704Cycle SphinxSmallBridge SphinxMasks Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev Index := Fin 343

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def families := SphinxSmallPhysicalFamilies1.family checked_slots blocks
  (SphinxSmallRecognize1.all_tiles checked_slots)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossings (i : Fin 3) : near (families.tiles i) (region 1 (nextZone i)) =
    (catalog.filter (fun t => t >>> 56 != 0)).toFinset.image (SphinxSmallCover.cells (E i)) :=
  SphinxSmallCrossFast.from_passing (E i) (E (nextZone i)) catalog 56 (families.tiles i)
    (region 1 (nextZone i)) rfl (blocks _) (passing i) SphinxSmallCrossBounds1.fits

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev G := SphinxAngular.layout 1 families.valid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def chart : Chart G Index where
  width := 56
  slot := E
  state := fun i => state i.val
  unique := SphinxSmallProjected1.code_injective
  fits := SphinxSmallDomain1.fits
  tileList := catalog
  crossList := catalog.filter (fun t => t >>> 56 != 0)
  allStates := SphinxSmallDomain1.allStates
  block := blocks
  pass := passing
  group := families.group
  crossing i := by
    change near (G.group (placements _) i) (region _ (nextZone i))=_
    rw [families.group]
    exact crossings i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem official : a 1=216 := by
  have h := chart.total rfl (SphinxSparse.mat SphinxSmallTrace1.T) SphinxSmallWeights1.ways_weight
  have board : G.board=frame 1 := region_cover _
  change (solutions (placements 1) G.board).card=_ at h
  rw [board] at h
  exact (A366704Cut.official_count 1).trans (h.trans SphinxSmallTrace1.trace)

end SphinxSmallOur1
end

section
namespace SphinxSmall2
open OMA.S_oeis_a366704 SphinxMasks SphinxMaskCount Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cells : List Point := [(1,1), (1,4), (1,7), (1,10), (1,13), (1,16), (1,19), (2,2), (2,5), (2,8), (2,11), (2,14), (2,17), (4,1), (4,4), (4,7), (4,10), (4,13), (4,16), (5,2), (5,5), (5,8), (5,11), (5,14), (5,17), (7,1), (7,4), (7,7), (7,10), (7,13), (7,16), (8,2), (8,5), (8,8), (8,11), (8,14), (10,1), (10,4), (10,7), (10,10), (10,13), (11,2), (11,5), (11,8), (11,11), (11,14), (13,1), (13,4), (13,7), (13,10), (14,2), (14,5), (14,8), (14,11), (16,1), (16,4), (16,7), (16,10), (17,2), (17,5), (17,8), (19,1), (19,4), (20,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def catalog : List ℕ := [0x2187, 0x4187, 0x430e, 0x830e, 0x861c, 0x1061c, 0x10c38, 0x20c38, 0x21870, 0x41870, 0x38c100, 0x38c200, 0x718200, 0x718400, 0xe30400, 0xe30800, 0x1c60800, 0x1c61000, 0x2082083, 0x2084106, 0x2086081, 0x2086104, 0x218e000, 0x4104106, 0x410820c, 0x410c102, 0x410c208, 0x418e000, 0x431c000, 0x820820c, 0x8210418, 0x8218204, 0x8218410, 0x831c000, 0x8638000, 0x10410418, 0x10420830, 0x10430408, 0x10430820, 0x10638000, 0x10c70000, 0x20820830, 0x20841060, 0x20860810, 0x20861040, 0x20c70000, 0x41041060, 0x84308200, 0x104184100, 0x108610400, 0x184104100, 0x184108200, 0x208308200, 0x210c20800, 0x308208200, 0x308210400, 0x38c100000, 0x38c200000, 0x410610400, 0x421841000, 0x610410400, 0x610420800, 0x718200000, 0x718400000, 0x820c20800, 0xc20820800, 0xc20841000, 0xe30400000, 0xe30800000, 0x1082086000, 0x108410c000, 0x1086082000, 0x1086108000, 0x118e000000, 0x210410c000, 0x2108218000, 0x210c104000, 0x210c210000, 0x218e000000, 0x231c000000, 0x4208218000, 0x4210430000, 0x4218208000, 0x4218420000, 0x431c000000, 0x4638000000, 0x8410430000, 0x8420860000, 0x8430410000, 0x8430840000, 0x8638000000, 0x8c70000000, 0x10820860000, 0x10860820000, 0x10c70000000, 0x22308200000, 0x42184100000, 0x44610400000, 0x62104100000, 0x62108200000, 0x84308200000, 0x88c20800000, 0xc4208200000, 0xc4210400000, 0xe6100000000, 0xe6200000000, 0x108610400000, 0x188410400000, 0x188420800000, 0x1cc200000000, 0x1cc400000000, 0x210c20800000, 0x310820800000, 0x310841000000, 0x398400000000, 0x398800000000, 0x421086000000, 0x42210c000000, 0x423082000000, 0x423108000000, 0x467000000000, 0x84210c000000, 0x844218000000, 0x846104000000, 0x846210000000, 0x867000000000, 0x8ce000000000, 0x1084218000000, 0x1088430000000, 0x108c208000000, 0x108c420000000, 0x10ce000000000, 0x119c000000000, 0x2108430000000, 0x2110860000000, 0x2118410000000, 0x2118840000000, 0x219c000000000, 0x48c4200000000, 0x8862100000000, 0x9188400000000, 0xc842100000000, 0xc844200000000, 0x110c4200000000, 0x12310800000000, 0x19084200000000, 0x19088400000000, 0x1d840000000000, 0x1d880000000000, 0x22188400000000, 0x32108400000000, 0x32110800000000, 0x3b080000000000, 0x3b100000000000, 0x44423000000000, 0x44846000000000, 0x44c21000000000, 0x44c44000000000, 0x4dc00000000000, 0x88846000000000, 0x8908c000000000, 0x89842000000000, 0x89888000000000, 0x8dc00000000000, 0x9b800000000000, 0x11108c000000000, 0x112118000000000, 0x113084000000000, 0x113110000000000, 0x11b800000000000, 0x222118000000000, 0x499080000000000, 0x88c840000000000, 0x932100000000000, 0xc88840000000000, 0xc89080000000000, 0x1119080000000000, 0x1911080000000000, 0x1912100000000000, 0x1d88000000000000, 0x1d90000000000000, 0x2444c00000000000, 0x2489800000000000, 0x24c4400000000000, 0x24c9000000000000, 0x2dc0000000000000, 0x4889800000000000, 0x4913000000000000, 0x4988800000000000, 0x4992000000000000, 0x4dc0000000000000, 0x5b80000000000000, 0xd910000000000000, 0x40a4c0000000000000, 0x40c980000000000000, 0x40e440000000000000, 0x40e900000000000000, 0x1060e000000000000000, 0x41060a000000000000000, 0x10000004c88000000000000, 0x1000000c888000000000000, 0x1000000c910000000000000, 0x10400004980000000000000, 0x1840000c800000000000000, 0x18410004800000000000000, 0x218600004000000000000000, 0x400000001113000000000000, 0x400000001311000000000000, 0x400000001b80000000000000, 0x41000040e000000000000000, 0x410400001300000000000000, 0x410400004880000000000000, 0x410400005200000000000000, 0x41040000e000000000000000, 0x410410204000000000000000, 0x418410001000000000000000, 0x418600004000000000000000, 0x8400000001910000000000000, 0x8410000001110000000000000, 0x8410000001220000000000000, 0x841000000c800000000000000, 0x841000000d000000000000000, 0x8410410001000000000000000, 0x8600000001300000000000000, 0xc608000001000000000000000, 0xc610000001000000000000000, 0x108410400004000000000000000, 0x108600000001100000000000000, 0x108610000004000000000000000, 0x1108410000001000000000000000, 0x2000000000000232100000000000, 0x2000000000001222100000000000, 0x2000000000001b10000000000000, 0x2000000000001b20000000000000, 0x2000410000001220000000000000, 0x3100000000001220000000000000, 0x3108000000000220000000000000, 0x23180000000000200000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inputs : List ℕ := [0x0, 0x40, 0x1060, 0x41060, 0x1000000, 0x1040000, 0x1041060, 0x1840000, 0x1841000, 0x1841040, 0x21860000, 0x21860040, 0x40000000, 0x40000040, 0x40001060, 0x40041060, 0x41000000, 0x41000040, 0x41040000, 0x41040040, 0x41041020, 0x41041060, 0x41840000, 0x41841000, 0x41841040, 0x41860000, 0x41860040, 0x61860000, 0x61860040, 0x840000000, 0x840000040, 0x840001060, 0x840041060, 0x841000000, 0x841000040, 0x841001060, 0x841041000, 0x841041040, 0x841041060, 0x860000000, 0x860000040, 0x860001060, 0x860041060, 0x861000000, 0x861041060, 0x861840000, 0x861841000, 0x861841040, 0x861860000, 0x861860040, 0xc60800000, 0xc60800040, 0xc60801060, 0xc60841060, 0xc61000000, 0xc61000040, 0xc61001060, 0xc61041060, 0xc61800000, 0xc61840000, 0xc61841060, 0x10841040000, 0x10841040040, 0x10860000000, 0x10860000040, 0x10860001060, 0x10860041060, 0x10861000000, 0x10861000040, 0x10861041060, 0x10861840000, 0x10861841000, 0x10861841040, 0x110841000000, 0x110841000040, 0x110841001060, 0x110841041060, 0x200000000000, 0x200000000040, 0x200000001060, 0x200000041060, 0x200001000000, 0x200001040000, 0x200001041060, 0x200001840000, 0x200001841000, 0x200001841040, 0x200021860000, 0x200021860040, 0x200041000000, 0x200041000040, 0x200041001060, 0x200041040000, 0x200041041020, 0x200041041060, 0x200041841000, 0x200041841040, 0x200041860000, 0x200041860040, 0x200841000000, 0x200841041000, 0x200841041040, 0x200c60800000, 0x200c60800040, 0x200c60801060, 0x200c60841060, 0x200c61000000, 0x200c61000040, 0x200c61001060, 0x200c61041060, 0x200c61800000, 0x200c61840000, 0x200c61841060, 0x210841040000, 0x210841040040, 0x210860000000, 0x210860000040, 0x210860001060, 0x210860041060, 0x210861000000, 0x210861000040, 0x210861041060, 0x210861840000, 0x210861841000, 0x210861841040, 0x310000000000, 0x310000000040, 0x310000001060, 0x310000041060, 0x310001000000, 0x310001040000, 0x310001041060, 0x310001840000, 0x310001841000, 0x310001841040, 0x310021860000, 0x310021860040, 0x310041000040, 0x310041040000, 0x310041041020, 0x310041041060, 0x310041860000, 0x310041860040, 0x310800000000, 0x310800000040, 0x310800001060, 0x310800041060, 0x310801000000, 0x310801040000, 0x310801041060, 0x310801840000, 0x310801841000, 0x310801841040, 0x310821860000, 0x310821860040, 0x310840000000, 0x310840000040, 0x310840001060, 0x310840041060, 0x310841000000, 0x310841000040, 0x310841001060, 0x310841040000, 0x310841041020, 0x310841041060, 0x310841840000, 0x310841841000, 0x310841841040, 0x310841860000, 0x310841860040, 0x310861860000, 0x310861860040, 0x2318000000000, 0x2318000000040, 0x2318000001060, 0x2318000041060, 0x2318001000000, 0x2318001040000, 0x2318001041060, 0x2318001840000, 0x2318001841000, 0x2318001841040, 0x2318021860000, 0x2318021860040, 0x2318040000000, 0x2318040000040, 0x2318040001060, 0x2318040041060, 0x2318041000000, 0x2318041000040, 0x2318041040000, 0x2318041041020, 0x2318041041060, 0x2318041840000, 0x2318041841000, 0x2318041841040, 0x2318041860000, 0x2318041860040, 0x2318061860000, 0x2318061860040, 0x2318840000000, 0x2318840000040, 0x2318840001060, 0x2318840041060, 0x2318841000000, 0x2318841000040, 0x2318841001060, 0x2318841041000, 0x2318841041040, 0x2318841041060, 0x2318861860000, 0x2318861860040, 0x2318c60800000, 0x2318c60800040, 0x2318c60801060, 0x2318c60841060, 0x2318c61000000, 0x2318c61000040, 0x2318c61001060, 0x2318c61041060, 0x2318c61800000, 0x2318c61840000, 0x2318c61841060]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def state (i : ℕ) : ℕ := (if i<111 then (if i<55 then (if i<27 then (if i<13 then (if i<6 then (if i<3 then (if i<1 then 0x0 else (if i<2 then 0x40 else 0x1060)) else (if i<4 then 0x41060 else (if i<5 then 0x1000000 else 0x1040000))) else (if i<9 then (if i<7 then 0x1041060 else (if i<8 then 0x1840000 else 0x1841000)) else (if i<11 then (if i<10 then 0x1841040 else 0x21860000) else (if i<12 then 0x21860040 else 0x40000000)))) else (if i<20 then (if i<16 then (if i<14 then 0x40000040 else (if i<15 then 0x40001060 else 0x40041060)) else (if i<18 then (if i<17 then 0x41000000 else 0x41000040) else (if i<19 then 0x41040000 else 0x41040040))) else (if i<23 then (if i<21 then 0x41041020 else (if i<22 then 0x41041060 else 0x41840000)) else (if i<25 then (if i<24 then 0x41841000 else 0x41841040) else (if i<26 then 0x41860000 else 0x41860040))))) else (if i<41 then (if i<34 then (if i<30 then (if i<28 then 0x61860000 else (if i<29 then 0x61860040 else 0x840000000)) else (if i<32 then (if i<31 then 0x840000040 else 0x840001060) else (if i<33 then 0x840041060 else 0x841000000))) else (if i<37 then (if i<35 then 0x841000040 else (if i<36 then 0x841001060 else 0x841041000)) else (if i<39 then (if i<38 then 0x841041040 else 0x841041060) else (if i<40 then 0x860000000 else 0x860000040)))) else (if i<48 then (if i<44 then (if i<42 then 0x860001060 else (if i<43 then 0x860041060 else 0x861000000)) else (if i<46 then (if i<45 then 0x861041060 else 0x861840000) else (if i<47 then 0x861841000 else 0x861841040))) else (if i<51 then (if i<49 then 0x861860000 else (if i<50 then 0x861860040 else 0xc60800000)) else (if i<53 then (if i<52 then 0xc60800040 else 0xc60801060) else (if i<54 then 0xc60841060 else 0xc61000000)))))) else (if i<83 then (if i<69 then (if i<62 then (if i<58 then (if i<56 then 0xc61000040 else (if i<57 then 0xc61001060 else 0xc61041060)) else (if i<60 then (if i<59 then 0xc61800000 else 0xc61840000) else (if i<61 then 0xc61841060 else 0x10841040000))) else (if i<65 then (if i<63 then 0x10841040040 else (if i<64 then 0x10860000000 else 0x10860000040)) else (if i<67 then (if i<66 then 0x10860001060 else 0x10860041060) else (if i<68 then 0x10861000000 else 0x10861000040)))) else (if i<76 then (if i<72 then (if i<70 then 0x10861041060 else (if i<71 then 0x10861840000 else 0x10861841000)) else (if i<74 then (if i<73 then 0x10861841040 else 0x110841000000) else (if i<75 then 0x110841000040 else 0x110841001060))) else (if i<79 then (if i<77 then 0x110841041060 else (if i<78 then 0x200000000000 else 0x200000000040)) else (if i<81 then (if i<80 then 0x200000001060 else 0x200000041060) else (if i<82 then 0x200001000000 else 0x200001040000))))) else (if i<97 then (if i<90 then (if i<86 then (if i<84 then 0x200001041060 else (if i<85 then 0x200001840000 else 0x200001841000)) else (if i<88 then (if i<87 then 0x200001841040 else 0x200021860000) else (if i<89 then 0x200021860040 else 0x200041000000))) else (if i<93 then (if i<91 then 0x200041000040 else (if i<92 then 0x200041001060 else 0x200041040000)) else (if i<95 then (if i<94 then 0x200041041020 else 0x200041041060) else (if i<96 then 0x200041841000 else 0x200041841040)))) else (if i<104 then (if i<100 then (if i<98 then 0x200041860000 else (if i<99 then 0x200041860040 else 0x200841000000)) else (if i<102 then (if i<101 then 0x200841041000 else 0x200841041040) else (if i<103 then 0x200c60800000 else 0x200c60800040))) else (if i<107 then (if i<105 then 0x200c60801060 else (if i<106 then 0x200c60841060 else 0x200c61000000)) else (if i<109 then (if i<108 then 0x200c61000040 else 0x200c61001060) else (if i<110 then 0x200c61041060 else 0x200c61800000))))))) else (if i<167 then (if i<139 then (if i<125 then (if i<118 then (if i<114 then (if i<112 then 0x200c61840000 else (if i<113 then 0x200c61841060 else 0x210841040000)) else (if i<116 then (if i<115 then 0x210841040040 else 0x210860000000) else (if i<117 then 0x210860000040 else 0x210860001060))) else (if i<121 then (if i<119 then 0x210860041060 else (if i<120 then 0x210861000000 else 0x210861000040)) else (if i<123 then (if i<122 then 0x210861041060 else 0x210861840000) else (if i<124 then 0x210861841000 else 0x210861841040)))) else (if i<132 then (if i<128 then (if i<126 then 0x310000000000 else (if i<127 then 0x310000000040 else 0x310000001060)) else (if i<130 then (if i<129 then 0x310000041060 else 0x310001000000) else (if i<131 then 0x310001040000 else 0x310001041060))) else (if i<135 then (if i<133 then 0x310001840000 else (if i<134 then 0x310001841000 else 0x310001841040)) else (if i<137 then (if i<136 then 0x310021860000 else 0x310021860040) else (if i<138 then 0x310041000040 else 0x310041040000))))) else (if i<153 then (if i<146 then (if i<142 then (if i<140 then 0x310041041020 else (if i<141 then 0x310041041060 else 0x310041860000)) else (if i<144 then (if i<143 then 0x310041860040 else 0x310800000000) else (if i<145 then 0x310800000040 else 0x310800001060))) else (if i<149 then (if i<147 then 0x310800041060 else (if i<148 then 0x310801000000 else 0x310801040000)) else (if i<151 then (if i<150 then 0x310801041060 else 0x310801840000) else (if i<152 then 0x310801841000 else 0x310801841040)))) else (if i<160 then (if i<156 then (if i<154 then 0x310821860000 else (if i<155 then 0x310821860040 else 0x310840000000)) else (if i<158 then (if i<157 then 0x310840000040 else 0x310840001060) else (if i<159 then 0x310840041060 else 0x310841000000))) else (if i<163 then (if i<161 then 0x310841000040 else (if i<162 then 0x310841001060 else 0x310841040000)) else (if i<165 then (if i<164 then 0x310841041020 else 0x310841041060) else (if i<166 then 0x310841840000 else 0x310841841000)))))) else (if i<195 then (if i<181 then (if i<174 then (if i<170 then (if i<168 then 0x310841841040 else (if i<169 then 0x310841860000 else 0x310841860040)) else (if i<172 then (if i<171 then 0x310861860000 else 0x310861860040) else (if i<173 then 0x2318000000000 else 0x2318000000040))) else (if i<177 then (if i<175 then 0x2318000001060 else (if i<176 then 0x2318000041060 else 0x2318001000000)) else (if i<179 then (if i<178 then 0x2318001040000 else 0x2318001041060) else (if i<180 then 0x2318001840000 else 0x2318001841000)))) else (if i<188 then (if i<184 then (if i<182 then 0x2318001841040 else (if i<183 then 0x2318021860000 else 0x2318021860040)) else (if i<186 then (if i<185 then 0x2318040000000 else 0x2318040000040) else (if i<187 then 0x2318040001060 else 0x2318040041060))) else (if i<191 then (if i<189 then 0x2318041000000 else (if i<190 then 0x2318041000040 else 0x2318041040000)) else (if i<193 then (if i<192 then 0x2318041041020 else 0x2318041041060) else (if i<194 then 0x2318041840000 else 0x2318041841000))))) else (if i<209 then (if i<202 then (if i<198 then (if i<196 then 0x2318041841040 else (if i<197 then 0x2318041860000 else 0x2318041860040)) else (if i<200 then (if i<199 then 0x2318061860000 else 0x2318061860040) else (if i<201 then 0x2318840000000 else 0x2318840000040))) else (if i<205 then (if i<203 then 0x2318840001060 else (if i<204 then 0x2318840041060 else 0x2318841000000)) else (if i<207 then (if i<206 then 0x2318841000040 else 0x2318841001060) else (if i<208 then 0x2318841041000 else 0x2318841041040)))) else (if i<216 then (if i<212 then (if i<210 then 0x2318841041060 else (if i<211 then 0x2318861860000 else 0x2318861860040)) else (if i<214 then (if i<213 then 0x2318c60800000 else 0x2318c60800040) else (if i<215 then 0x2318c60801060 else 0x2318c60841060))) else (if i<219 then (if i<217 then 0x2318c61000000 else (if i<218 then 0x2318c61000040 else 0x2318c61001060)) else (if i<221 then (if i<220 then 0x2318c61041060 else 0x2318c61800000) else (if i<222 then 0x2318c61840000 else 0x2318c61841060))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def expected (i : ℕ) : List ℕ := (if i<111 then (if i<55 then (if i<27 then (if i<13 then (if i<6 then (if i<3 then (if i<1 then [131, 157, 157] else (if i<2 then [] else [])) else (if i<4 then [35, 45, 91, 127, 137, 138] else (if i<5 then [] else []))) else (if i<9 then (if i<7 then [] else (if i<8 then [] else [])) else (if i<11 then (if i<10 then [] else []) else (if i<12 then [] else [])))) else (if i<20 then (if i<16 then (if i<14 then [34, 34, 90, 90, 126, 126, 167, 167, 167, 167] else (if i<15 then [] else [])) else (if i<18 then (if i<17 then [19, 84, 99, 99, 105, 109, 124, 154, 164, 164, 164, 164, 164, 164, 169] else []) else (if i<19 then [] else []))) else (if i<23 then (if i<21 then [] else (if i<22 then [157, 157] else [])) else (if i<25 then (if i<24 then [] else [78, 78, 78, 165]) else (if i<26 then [] else []))))) else (if i<41 then (if i<34 then (if i<30 then (if i<28 then [] else (if i<29 then [] else [])) else (if i<32 then (if i<31 then [] else []) else (if i<33 then [] else []))) else (if i<37 then (if i<35 then [] else (if i<36 then [] else [])) else (if i<39 then (if i<38 then [] else []) else (if i<40 then [] else [156])))) else (if i<48 then (if i<44 then (if i<42 then [157] else (if i<43 then [] else [])) else (if i<46 then (if i<45 then [164] else []) else (if i<47 then [] else [34, 90, 126, 167, 167]))) else (if i<51 then (if i<49 then [] else (if i<50 then [] else [])) else (if i<53 then (if i<52 then [] else []) else (if i<54 then [] else [])))))) else (if i<83 then (if i<69 then (if i<62 then (if i<58 then (if i<56 then [] else (if i<57 then [] else [])) else (if i<60 then (if i<59 then [] else []) else (if i<61 then [] else []))) else (if i<65 then (if i<63 then [] else (if i<64 then [] else [])) else (if i<67 then (if i<66 then [] else []) else (if i<68 then [] else [])))) else (if i<76 then (if i<72 then (if i<70 then [] else (if i<71 then [] else [])) else (if i<74 then (if i<73 then [] else []) else (if i<75 then [] else []))) else (if i<79 then (if i<77 then [] else (if i<78 then [2, 2, 2, 17, 17, 17, 18, 18, 18, 30, 30, 69, 69, 69, 69] else [19, 84, 99, 99, 105, 109, 124, 129, 129, 129, 129, 129, 143, 143, 143, 154, 154, 154, 164, 164, 164, 164, 164, 169, 169, 169])) else (if i<81 then (if i<80 then [] else []) else (if i<82 then [34, 34, 34, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 126, 126, 126, 167, 167, 167] else []))))) else (if i<97 then (if i<90 then (if i<86 then (if i<84 then [117] else (if i<85 then [35, 35, 91, 91, 127, 127, 137, 137, 138, 138] else [])) else (if i<88 then (if i<87 then [81, 122, 204] else []) else (if i<89 then [] else []))) else (if i<93 then (if i<91 then [0, 0, 0, 11, 21, 26, 58, 58, 58, 62, 68, 132, 132, 132, 159, 159, 159] else (if i<92 then [44, 44, 44, 174, 174, 174, 189, 189, 189, 190, 190, 190] else [])) else (if i<95 then (if i<94 then [] else [2, 2, 2, 17, 17, 17, 18, 18, 18, 30, 30, 69, 69, 69, 69]) else (if i<96 then [] else [7, 33, 33, 53, 57, 72, 76])))) else (if i<104 then (if i<100 then (if i<98 then [] else (if i<99 then [] else [24, 24, 24, 35, 35, 35, 35, 35, 35, 37, 37, 37, 51, 51, 51, 55, 55, 55, 74, 74, 74, 91, 91, 91, 127, 127, 127, 137, 137, 137, 138, 138, 138])) else (if i<102 then (if i<101 then [] else [7, 7, 33, 33, 33, 33, 53, 53, 57, 57, 72, 72, 76, 76]) else (if i<103 then [] else []))) else (if i<107 then (if i<105 then [] else (if i<106 then [] else [131])) else (if i<109 then (if i<108 then [] else []) else (if i<110 then [24, 35, 35, 35, 35, 37, 51, 55, 74, 91, 91, 127, 127, 137, 137, 138, 138] else [2, 2, 2, 17, 17, 17, 18, 18, 18, 30, 30, 69, 69, 69, 69]))))))) else (if i<167 then (if i<139 then (if i<125 then (if i<118 then (if i<114 then (if i<112 then [] else (if i<113 then [] else [])) else (if i<116 then (if i<115 then [] else []) else (if i<117 then [13, 13, 13, 47, 47, 204, 204, 215, 215, 219, 219] else [14]))) else (if i<121 then (if i<119 then [] else (if i<120 then [44, 174, 189, 190] else [])) else (if i<123 then (if i<122 then [21, 21, 21, 41, 41] else [79, 79, 79, 79, 79, 90, 90, 90, 90, 90, 92, 92, 92, 92, 92, 121, 121, 121, 121, 121, 121, 121, 121]) else (if i<124 then [] else [24, 35, 45, 45, 45, 45, 91, 127, 137, 138])))) else (if i<132 then (if i<128 then (if i<126 then [] else (if i<127 then [132, 132, 132, 159, 159, 159, 159, 159] else [])) else (if i<130 then (if i<129 then [] else [35, 45, 91, 127, 137, 138]) else (if i<131 then [] else []))) else (if i<135 then (if i<133 then [] else (if i<134 then [] else [])) else (if i<137 then (if i<136 then [] else []) else (if i<138 then [] else []))))) else (if i<153 then (if i<146 then (if i<142 then (if i<140 then [] else (if i<141 then [] else [])) else (if i<144 then (if i<143 then [] else [35, 45, 91, 127, 137, 138]) else (if i<145 then [] else []))) else (if i<149 then (if i<147 then [] else (if i<148 then [] else [])) else (if i<151 then (if i<150 then [] else []) else (if i<152 then [] else [])))) else (if i<160 then (if i<156 then (if i<154 then [] else (if i<155 then [] else [])) else (if i<158 then (if i<157 then [134] else []) else (if i<159 then [] else [131]))) else (if i<163 then (if i<161 then [] else (if i<162 then [] else [])) else (if i<165 then (if i<164 then [] else [35, 45, 91, 127, 137, 138]) else (if i<166 then [] else [])))))) else (if i<195 then (if i<181 then (if i<174 then (if i<170 then (if i<168 then [132, 132, 132, 132, 132, 159, 159, 159, 159, 159, 159, 159, 159] else (if i<169 then [] else [])) else (if i<172 then (if i<171 then [] else []) else (if i<173 then [145, 145, 145, 160, 160, 160, 162, 162, 162] else []))) else (if i<177 then (if i<175 then [] else (if i<176 then [] else [])) else (if i<179 then (if i<178 then [] else []) else (if i<180 then [] else [])))) else (if i<188 then (if i<184 then (if i<182 then [] else (if i<183 then [] else [])) else (if i<186 then (if i<185 then [] else []) else (if i<187 then [] else []))) else (if i<191 then (if i<189 then [] else (if i<190 then [129, 129, 129, 143, 143, 143, 154, 164, 169] else [])) else (if i<193 then (if i<192 then [] else [145, 145, 145, 160, 160, 160, 162, 162, 162]) else (if i<194 then [] else []))))) else (if i<209 then (if i<202 then (if i<198 then (if i<196 then [38, 88, 94, 94, 98, 114, 120, 128, 150] else (if i<197 then [] else [])) else (if i<200 then (if i<199 then [] else []) else (if i<201 then [] else [129, 129, 129, 143, 143, 143, 154, 154, 164, 164, 169, 169]))) else (if i<205 then (if i<203 then [] else (if i<204 then [] else [34, 34, 34, 79, 79, 79, 90, 90, 90, 90, 90, 90, 92, 92, 92, 121, 121, 121, 126, 126, 126, 167, 167, 167])) else (if i<207 then (if i<206 then [] else [38, 38, 88, 88, 94, 94, 94, 94, 98, 98, 114, 114, 120, 120, 128, 128, 150, 150]) else (if i<208 then [] else [38, 38, 88, 88, 94, 94, 94, 94, 98, 98, 114, 114, 120, 120, 128, 128, 150, 150])))) else (if i<216 then (if i<212 then (if i<210 then [] else (if i<211 then [] else [])) else (if i<214 then (if i<213 then [] else []) else (if i<215 then [] else []))) else (if i<219 then (if i<217 then [] else (if i<218 then [] else [])) else (if i<221 then (if i<220 then [34, 79, 90, 90, 92, 121, 126, 167] else [145, 145, 145, 160, 160, 160, 162, 162, 162]) else (if i<222 then [] else []))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def options (i : ℕ) : List ℕ := (if i<32 then (if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then [0x2187, 0x4187, 0x2082083, 0x2086081] else [0x2187, 0x4187, 0x430e, 0x830e, 0x2082083, 0x2084106, 0x4104106, 0x410c102]) else (if i<3 then [0x2187, 0x4187, 0x430e, 0x830e, 0x861c, 0x1061c, 0x2084106, 0x2086104, 0x4104106, 0x410820c, 0x820820c, 0x8218204] else [0x430e, 0x830e, 0x861c, 0x1061c, 0x10c38, 0x20c38, 0x410820c, 0x410c208, 0x820820c, 0x8210418, 0x10410418, 0x10430408])) else (if i<6 then (if i<5 then [0x861c, 0x1061c, 0x10c38, 0x20c38, 0x21870, 0x41870, 0x8210418, 0x8218410, 0x10410418, 0x10420830, 0x20820830, 0x20860810] else [0x10c38, 0x20c38, 0x21870, 0x41870, 0x10420830, 0x10430820, 0x20820830, 0x20841060, 0x41041060]) else (if i<7 then [0x21870, 0x41870, 0x20841060, 0x20861040, 0x41041060] else [0x2187, 0x4187, 0x2082083, 0x2086081]))) else (if i<12 then (if i<10 then (if i<9 then [0x2187, 0x4187, 0x430e, 0x830e, 0x38c100, 0x2084106, 0x2086104, 0x4104106, 0x410c102, 0x104184100, 0x184104100] else [0x430e, 0x830e, 0x861c, 0x1061c, 0x38c200, 0x718200, 0x410820c, 0x410c208, 0x820820c, 0x8218204, 0x84308200, 0x184108200, 0x208308200, 0x308208200]) else (if i<11 then [0x861c, 0x1061c, 0x10c38, 0x20c38, 0x718400, 0xe30400, 0x8210418, 0x8218410, 0x10410418, 0x10430408, 0x108610400, 0x308210400, 0x410610400, 0x610410400] else [0x10c38, 0x20c38, 0x21870, 0x41870, 0xe30800, 0x1c60800, 0x10420830, 0x10430820, 0x20820830, 0x20860810, 0x210c20800, 0x610420800, 0x820c20800, 0xc20820800])) else (if i<14 then (if i<13 then [0x21870, 0x41870, 0x1c61000, 0x20841060, 0x20861040, 0x41041060, 0x421841000, 0xc20841000] else [0x2187, 0x2082083, 0x2086081, 0x2086104, 0x218e000, 0x418e000, 0x1082086000, 0x1086082000]) else (if i<15 then [0x4187, 0x430e, 0x38c100, 0x38c200, 0x2084106, 0x2086081, 0x2086104, 0x218e000, 0x4104106, 0x410c102, 0x410c208, 0x418e000, 0x431c000, 0x831c000, 0x104184100, 0x184104100, 0x1082086000, 0x108410c000, 0x210410c000, 0x210c104000] else [0x830e, 0x861c, 0x38c100, 0x38c200, 0x718200, 0x718400, 0x218e000, 0x410820c, 0x410c102, 0x410c208, 0x418e000, 0x431c000, 0x820820c, 0x8218204, 0x8218410, 0x831c000, 0x8638000, 0x10638000, 0x84308200, 0x184108200, 0x208308200, 0x308208200, 0x108410c000, 0x1086108000, 0x210410c000, 0x2108218000, 0x4208218000, 0x4218208000])))) else (if i<24 then (if i<20 then (if i<18 then (if i<17 then [0x1061c, 0x10c38, 0x718200, 0x718400, 0xe30400, 0xe30800, 0x431c000, 0x8210418, 0x8218204, 0x8218410, 0x831c000, 0x8638000, 0x10410418, 0x10430408, 0x10430820, 0x10638000, 0x10c70000, 0x20c70000, 0x108610400, 0x308210400, 0x410610400, 0x610410400, 0x2108218000, 0x210c210000, 0x4208218000, 0x4210430000, 0x8410430000, 0x8430410000] else [0x20c38, 0x21870, 0xe30400, 0xe30800, 0x1c60800, 0x1c61000, 0x8638000, 0x10420830, 0x10430408, 0x10430820, 0x10638000, 0x10c70000, 0x20820830, 0x20860810, 0x20861040, 0x20c70000, 0x210c20800, 0x610420800, 0x820c20800, 0xc20820800, 0x4210430000, 0x4218420000, 0x8410430000, 0x8420860000, 0x10820860000, 0x10860820000]) else (if i<19 then [0x41870, 0x1c60800, 0x1c61000, 0x10c70000, 0x20841060, 0x20860810, 0x20861040, 0x20c70000, 0x41041060, 0x421841000, 0xc20841000, 0x8420860000, 0x8430840000, 0x10820860000] else [0x38c100, 0x38c200, 0x2082083, 0x2084106, 0x2086081, 0x2086104, 0x218e000, 0x418e000, 0x104184100, 0x1082086000, 0x1086082000])) else (if i<22 then (if i<21 then [0x38c100, 0x38c200, 0x718200, 0x718400, 0x218e000, 0x4104106, 0x410820c, 0x410c102, 0x410c208, 0x418e000, 0x431c000, 0x831c000, 0x84308200, 0x104184100, 0x184104100, 0x184108200, 0x208308200, 0x38c100000, 0x108410c000, 0x1086108000, 0x210410c000, 0x210c104000, 0x42184100000, 0x62104100000] else [0x38c100, 0x38c200, 0x718200, 0x718400, 0xe30400, 0xe30800, 0x431c000, 0x820820c, 0x8210418, 0x8218204, 0x8218410, 0x831c000, 0x8638000, 0x10638000, 0x84308200, 0x108610400, 0x208308200, 0x308208200, 0x308210400, 0x38c200000, 0x410610400, 0x718200000, 0x2108218000, 0x210c210000, 0x4208218000, 0x4218208000, 0x22308200000, 0x62108200000, 0x84308200000, 0xc4208200000]) else (if i<23 then [0x718200, 0x718400, 0xe30400, 0xe30800, 0x1c60800, 0x1c61000, 0x8638000, 0x10410418, 0x10420830, 0x10430408, 0x10430820, 0x10638000, 0x10c70000, 0x20c70000, 0x108610400, 0x210c20800, 0x410610400, 0x610410400, 0x610420800, 0x718400000, 0x820c20800, 0xe30400000, 0x4210430000, 0x4218420000, 0x8410430000, 0x8430410000, 0x44610400000, 0xc4210400000, 0x108610400000, 0x188410400000] else [0xe30400, 0xe30800, 0x1c60800, 0x1c61000, 0x10c70000, 0x20820830, 0x20841060, 0x20860810, 0x20861040, 0x20c70000, 0x210c20800, 0x421841000, 0x820c20800, 0xc20820800, 0xc20841000, 0xe30800000, 0x8420860000, 0x8430840000, 0x10820860000, 0x10860820000, 0x88c20800000, 0x188420800000, 0x210c20800000, 0x310820800000]))) else (if i<28 then (if i<26 then (if i<25 then [0x1c60800, 0x1c61000, 0x41041060, 0x421841000, 0x310841000000] else [0x2082083, 0x2084106, 0x2086081, 0x2086104, 0x218e000, 0x1082086000, 0x1086082000, 0x1086108000, 0x118e000000, 0x218e000000, 0x421086000000, 0x423082000000]) else (if i<27 then [0x4104106, 0x410820c, 0x410c102, 0x410c208, 0x418e000, 0x431c000, 0x84308200, 0x104184100, 0x184104100, 0x184108200, 0x38c100000, 0x38c200000, 0x108410c000, 0x1086082000, 0x1086108000, 0x118e000000, 0x210410c000, 0x210c104000, 0x210c210000, 0x218e000000, 0x231c000000, 0x431c000000, 0x42184100000, 0x62104100000, 0x421086000000, 0x42210c000000, 0x84210c000000, 0x846104000000] else [0x820820c, 0x8210418, 0x8218204, 0x8218410, 0x831c000, 0x8638000, 0x108610400, 0x208308200, 0x308208200, 0x308210400, 0x38c100000, 0x38c200000, 0x718200000, 0x718400000, 0x118e000000, 0x2108218000, 0x210c104000, 0x210c210000, 0x218e000000, 0x231c000000, 0x4208218000, 0x4218208000, 0x4218420000, 0x431c000000, 0x4638000000, 0x8638000000, 0x22308200000, 0x62108200000, 0x84308200000, 0xc4208200000, 0x42210c000000, 0x423108000000, 0x84210c000000, 0x844218000000, 0x1084218000000, 0x108c208000000])) else (if i<30 then (if i<29 then [0x10410418, 0x10420830, 0x10430408, 0x10430820, 0x10638000, 0x10c70000, 0x210c20800, 0x410610400, 0x610410400, 0x610420800, 0x718200000, 0x718400000, 0xe30400000, 0xe30800000, 0x231c000000, 0x4210430000, 0x4218208000, 0x4218420000, 0x431c000000, 0x4638000000, 0x8410430000, 0x8430410000, 0x8430840000, 0x8638000000, 0x8c70000000, 0x10c70000000, 0x44610400000, 0xc4210400000, 0x108610400000, 0x188410400000, 0x844218000000, 0x846210000000, 0x1084218000000, 0x1088430000000, 0x2108430000000, 0x2118410000000] else [0x20820830, 0x20841060, 0x20860810, 0x20861040, 0x20c70000, 0x421841000, 0x820c20800, 0xc20820800, 0xc20841000, 0xe30400000, 0xe30800000, 0x4638000000, 0x8420860000, 0x8430410000, 0x8430840000, 0x8638000000, 0x8c70000000, 0x10820860000, 0x10860820000, 0x10c70000000, 0x88c20800000, 0x188420800000, 0x210c20800000, 0x310820800000, 0x1088430000000, 0x108c420000000, 0x2108430000000, 0x2110860000000]) else (if i<31 then [0x41041060, 0x8c70000000, 0x10860820000, 0x10c70000000, 0x310841000000, 0x2110860000000, 0x2118840000000] else [0x84308200, 0x184104100, 0x184108200, 0x38c100000, 0x38c200000, 0x1082086000, 0x108410c000, 0x1086082000, 0x1086108000, 0x118e000000, 0x218e000000, 0x42184100000, 0x421086000000, 0x423082000000]))))) else (if i<48 then (if i<40 then (if i<36 then (if i<34 then (if i<33 then [0x104184100, 0x108610400, 0x184104100, 0x184108200, 0x308208200, 0x308210400, 0x38c100000, 0x38c200000, 0x718200000, 0x718400000, 0x118e000000, 0x210410c000, 0x2108218000, 0x210c104000, 0x210c210000, 0x218e000000, 0x231c000000, 0x431c000000, 0x22308200000, 0x42184100000, 0x62104100000, 0x62108200000, 0x84308200000, 0xe6100000000, 0x42210c000000, 0x423108000000, 0x84210c000000, 0x846104000000, 0x8862100000000, 0xc842100000000] else [0x208308200, 0x210c20800, 0x308208200, 0x308210400, 0x38c100000, 0x38c200000, 0x610410400, 0x610420800, 0x718200000, 0x718400000, 0xe30400000, 0xe30800000, 0x231c000000, 0x4208218000, 0x4210430000, 0x4218208000, 0x4218420000, 0x431c000000, 0x4638000000, 0x8638000000, 0x22308200000, 0x44610400000, 0x84308200000, 0xc4208200000, 0xc4210400000, 0xe6200000000, 0x108610400000, 0x1cc200000000, 0x844218000000, 0x846210000000, 0x1084218000000, 0x108c208000000, 0x48c4200000000, 0xc844200000000, 0x110c4200000000, 0x19084200000000]) else (if i<35 then [0x410610400, 0x421841000, 0x610410400, 0x610420800, 0x718200000, 0x718400000, 0xc20820800, 0xc20841000, 0xe30400000, 0xe30800000, 0x4638000000, 0x8410430000, 0x8420860000, 0x8430410000, 0x8430840000, 0x8638000000, 0x8c70000000, 0x10c70000000, 0x44610400000, 0x88c20800000, 0x108610400000, 0x188410400000, 0x188420800000, 0x1cc400000000, 0x210c20800000, 0x398400000000, 0x1088430000000, 0x108c420000000, 0x2108430000000, 0x2118410000000, 0x9188400000000, 0x19088400000000, 0x22188400000000, 0x32108400000000] else [0x820c20800, 0xc20820800, 0xc20841000, 0xe30400000, 0xe30800000, 0x8c70000000, 0x10820860000, 0x10860820000, 0x10c70000000, 0x88c20800000, 0x210c20800000, 0x310820800000, 0x310841000000, 0x398800000000, 0x2110860000000, 0x2118840000000, 0x12310800000000, 0x32110800000000])) else (if i<38 then (if i<37 then [0x1082086000, 0x108410c000, 0x1086082000, 0x1086108000, 0x118e000000, 0x421086000000, 0x423082000000, 0x423108000000, 0x467000000000, 0x867000000000, 0x44423000000000, 0x44c21000000000] else [0x210410c000, 0x2108218000, 0x210c104000, 0x210c210000, 0x218e000000, 0x231c000000, 0x22308200000, 0x42184100000, 0x62104100000, 0x62108200000, 0xe6100000000, 0xe6200000000, 0x42210c000000, 0x423082000000, 0x423108000000, 0x467000000000, 0x84210c000000, 0x846104000000, 0x846210000000, 0x867000000000, 0x8ce000000000, 0x10ce000000000, 0x8862100000000, 0xc842100000000, 0x44423000000000, 0x44846000000000, 0x88846000000000, 0x89842000000000]) else (if i<39 then [0x4208218000, 0x4210430000, 0x4218208000, 0x4218420000, 0x431c000000, 0x4638000000, 0x44610400000, 0x84308200000, 0xc4208200000, 0xc4210400000, 0xe6100000000, 0xe6200000000, 0x1cc200000000, 0x1cc400000000, 0x467000000000, 0x844218000000, 0x846104000000, 0x846210000000, 0x867000000000, 0x8ce000000000, 0x1084218000000, 0x108c208000000, 0x108c420000000, 0x10ce000000000, 0x119c000000000, 0x219c000000000, 0x48c4200000000, 0xc844200000000, 0x110c4200000000, 0x19084200000000, 0x44846000000000, 0x44c44000000000, 0x88846000000000, 0x8908c000000000, 0x11108c000000000, 0x113084000000000] else [0x8410430000, 0x8420860000, 0x8430410000, 0x8430840000, 0x8638000000, 0x8c70000000, 0x88c20800000, 0x108610400000, 0x188410400000, 0x188420800000, 0x1cc200000000, 0x1cc400000000, 0x398400000000, 0x398800000000, 0x8ce000000000, 0x1088430000000, 0x108c208000000, 0x108c420000000, 0x10ce000000000, 0x119c000000000, 0x2108430000000, 0x2118410000000, 0x2118840000000, 0x219c000000000, 0x9188400000000, 0x19088400000000, 0x22188400000000, 0x32108400000000, 0x8908c000000000, 0x89888000000000, 0x11108c000000000, 0x112118000000000, 0x222118000000000]))) else (if i<44 then (if i<42 then (if i<41 then [0x10820860000, 0x10860820000, 0x10c70000000, 0x210c20800000, 0x310820800000, 0x310841000000, 0x398400000000, 0x398800000000, 0x119c000000000, 0x2110860000000, 0x2118410000000, 0x2118840000000, 0x219c000000000, 0x12310800000000, 0x32110800000000, 0x112118000000000, 0x113110000000000, 0x222118000000000] else [0x22308200000, 0x62104100000, 0x62108200000, 0xe6100000000, 0xe6200000000, 0x421086000000, 0x42210c000000, 0x423082000000, 0x423108000000, 0x467000000000, 0x867000000000, 0x8862100000000, 0x44423000000000, 0x44c21000000000]) else (if i<43 then [0x42184100000, 0x44610400000, 0x62104100000, 0x62108200000, 0xc4208200000, 0xc4210400000, 0xe6100000000, 0xe6200000000, 0x1cc200000000, 0x1cc400000000, 0x467000000000, 0x84210c000000, 0x844218000000, 0x846104000000, 0x846210000000, 0x867000000000, 0x8ce000000000, 0x10ce000000000, 0x48c4200000000, 0x8862100000000, 0xc842100000000, 0xc844200000000, 0x110c4200000000, 0x1d840000000000, 0x44846000000000, 0x44c44000000000, 0x88846000000000, 0x89842000000000, 0x88c840000000000, 0xc88840000000000] else [0x84308200000, 0x88c20800000, 0xc4208200000, 0xc4210400000, 0xe6100000000, 0xe6200000000, 0x188410400000, 0x188420800000, 0x1cc200000000, 0x1cc400000000, 0x398400000000, 0x398800000000, 0x8ce000000000, 0x1084218000000, 0x1088430000000, 0x108c208000000, 0x108c420000000, 0x10ce000000000, 0x119c000000000, 0x219c000000000, 0x48c4200000000, 0x9188400000000, 0x110c4200000000, 0x19084200000000, 0x19088400000000, 0x1d880000000000, 0x22188400000000, 0x3b080000000000, 0x8908c000000000, 0x89888000000000, 0x11108c000000000, 0x113084000000000, 0x499080000000000, 0xc89080000000000, 0x1119080000000000, 0x1911080000000000])) else (if i<46 then (if i<45 then [0x108610400000, 0x188410400000, 0x188420800000, 0x1cc200000000, 0x1cc400000000, 0x310820800000, 0x310841000000, 0x398400000000, 0x398800000000, 0x119c000000000, 0x2108430000000, 0x2110860000000, 0x2118410000000, 0x2118840000000, 0x219c000000000, 0x9188400000000, 0x12310800000000, 0x22188400000000, 0x32108400000000, 0x32110800000000, 0x3b100000000000, 0x112118000000000, 0x113110000000000, 0x222118000000000, 0x932100000000000, 0x1912100000000000, 0x2000000000000232100000000000, 0x2000000000001222100000000000] else [0x210c20800000, 0x310820800000, 0x310841000000, 0x398400000000, 0x398800000000, 0x12310800000000]) else (if i<47 then [0x421086000000, 0x42210c000000, 0x423082000000, 0x423108000000, 0x467000000000, 0x44423000000000, 0x44c21000000000, 0x44c44000000000, 0x4dc00000000000, 0x8dc00000000000, 0x2444c00000000000, 0x24c4400000000000] else [0x84210c000000, 0x844218000000, 0x846104000000, 0x846210000000, 0x867000000000, 0x8ce000000000, 0x48c4200000000, 0x8862100000000, 0xc842100000000, 0xc844200000000, 0x1d840000000000, 0x1d880000000000, 0x44846000000000, 0x44c21000000000, 0x44c44000000000, 0x4dc00000000000, 0x88846000000000, 0x89842000000000, 0x89888000000000, 0x8dc00000000000, 0x9b800000000000, 0x11b800000000000, 0x88c840000000000, 0xc88840000000000, 0x2444c00000000000, 0x2489800000000000, 0x4889800000000000, 0x4988800000000000])))) else (if i<56 then (if i<52 then (if i<50 then (if i<49 then [0x1084218000000, 0x1088430000000, 0x108c208000000, 0x108c420000000, 0x10ce000000000, 0x119c000000000, 0x9188400000000, 0x110c4200000000, 0x19084200000000, 0x19088400000000, 0x1d840000000000, 0x1d880000000000, 0x3b080000000000, 0x3b100000000000, 0x4dc00000000000, 0x8908c000000000, 0x89842000000000, 0x89888000000000, 0x8dc00000000000, 0x9b800000000000, 0x11108c000000000, 0x113084000000000, 0x113110000000000, 0x11b800000000000, 0x499080000000000, 0xc89080000000000, 0x1119080000000000, 0x1911080000000000, 0x2489800000000000, 0x24c9000000000000, 0x4889800000000000, 0x4913000000000000, 0x400000001113000000000000, 0x400000001311000000000000] else [0x2108430000000, 0x2110860000000, 0x2118410000000, 0x2118840000000, 0x219c000000000, 0x12310800000000, 0x22188400000000, 0x32108400000000, 0x32110800000000, 0x3b080000000000, 0x3b100000000000, 0x9b800000000000, 0x112118000000000, 0x113084000000000, 0x113110000000000, 0x11b800000000000, 0x222118000000000, 0x932100000000000, 0x1912100000000000, 0x4913000000000000, 0x4992000000000000, 0x400000001113000000000000, 0x2000000000000232100000000000, 0x2000000000001222100000000000]) else (if i<51 then [0x48c4200000000, 0xc842100000000, 0xc844200000000, 0x1d840000000000, 0x1d880000000000, 0x44423000000000, 0x44846000000000, 0x44c21000000000, 0x44c44000000000, 0x4dc00000000000, 0x8dc00000000000, 0x88c840000000000, 0x2444c00000000000, 0x24c4400000000000] else [0x8862100000000, 0x9188400000000, 0xc842100000000, 0xc844200000000, 0x19084200000000, 0x19088400000000, 0x1d840000000000, 0x1d880000000000, 0x3b080000000000, 0x3b100000000000, 0x4dc00000000000, 0x88846000000000, 0x8908c000000000, 0x89842000000000, 0x89888000000000, 0x8dc00000000000, 0x9b800000000000, 0x11b800000000000, 0x499080000000000, 0x88c840000000000, 0xc88840000000000, 0xc89080000000000, 0x1119080000000000, 0x1d88000000000000, 0x2489800000000000, 0x24c9000000000000, 0x4889800000000000, 0x4988800000000000, 0x10000004c88000000000000, 0x1000000c888000000000000])) else (if i<54 then (if i<53 then [0x110c4200000000, 0x12310800000000, 0x19084200000000, 0x19088400000000, 0x1d840000000000, 0x1d880000000000, 0x32108400000000, 0x32110800000000, 0x3b080000000000, 0x3b100000000000, 0x9b800000000000, 0x11108c000000000, 0x112118000000000, 0x113084000000000, 0x113110000000000, 0x11b800000000000, 0x499080000000000, 0x932100000000000, 0x1119080000000000, 0x1911080000000000, 0x1912100000000000, 0x1d90000000000000, 0x4913000000000000, 0x4992000000000000, 0xd910000000000000, 0x1000000c910000000000000, 0x400000001113000000000000, 0x400000001311000000000000, 0x8400000001910000000000000, 0x8410000001110000000000000, 0x2000000000000232100000000000, 0x2000000000001b10000000000000] else [0x22188400000000, 0x32108400000000, 0x32110800000000, 0x3b080000000000, 0x3b100000000000, 0x222118000000000, 0x932100000000000, 0x8410000001220000000000000, 0x2000000000000232100000000000, 0x2000000000001222100000000000, 0x2000000000001b20000000000000, 0x2000410000001220000000000000, 0x3100000000001220000000000000, 0x3108000000000220000000000000]) else (if i<55 then [0x44423000000000, 0x44846000000000, 0x44c21000000000, 0x44c44000000000, 0x4dc00000000000, 0x2444c00000000000, 0x24c4400000000000, 0x24c9000000000000, 0x2dc0000000000000, 0x4dc0000000000000, 0x40a4c0000000000000, 0x40e440000000000000] else [0x88846000000000, 0x8908c000000000, 0x89842000000000, 0x89888000000000, 0x8dc00000000000, 0x9b800000000000, 0x499080000000000, 0x88c840000000000, 0xc88840000000000, 0xc89080000000000, 0x1d88000000000000, 0x1d90000000000000, 0x2489800000000000, 0x24c4400000000000, 0x24c9000000000000, 0x2dc0000000000000, 0x4889800000000000, 0x4988800000000000, 0x4992000000000000, 0x4dc0000000000000, 0x5b80000000000000, 0x40a4c0000000000000, 0x40c980000000000000, 0x10000004c88000000000000, 0x1000000c888000000000000, 0x10400004980000000000000, 0x400000001b80000000000000, 0x410400004880000000000000]))) else (if i<60 then (if i<58 then (if i<57 then [0x11108c000000000, 0x112118000000000, 0x113084000000000, 0x113110000000000, 0x11b800000000000, 0x932100000000000, 0x1119080000000000, 0x1911080000000000, 0x1912100000000000, 0x1d88000000000000, 0x1d90000000000000, 0x2dc0000000000000, 0x4913000000000000, 0x4988800000000000, 0x4992000000000000, 0x4dc0000000000000, 0x5b80000000000000, 0xd910000000000000, 0x40c980000000000000, 0x40e900000000000000, 0x1000000c910000000000000, 0x10400004980000000000000, 0x400000001113000000000000, 0x400000001311000000000000, 0x400000001b80000000000000, 0x410400001300000000000000, 0x8400000001910000000000000, 0x8410000001110000000000000, 0x8600000001300000000000000, 0x108600000001100000000000000, 0x2000000000001b10000000000000, 0x2000000000001b20000000000000] else [0x222118000000000, 0x5b80000000000000, 0x400000001311000000000000, 0x400000001b80000000000000, 0x410400001300000000000000, 0x410400005200000000000000, 0x8410000001220000000000000, 0x8600000001300000000000000, 0x2000000000000232100000000000, 0x2000000000001222100000000000, 0x2000000000001b10000000000000, 0x2000000000001b20000000000000, 0x2000410000001220000000000000, 0x3100000000001220000000000000, 0x3108000000000220000000000000, 0x23180000000000200000000000000]) else (if i<59 then [0x499080000000000, 0xc88840000000000, 0xc89080000000000, 0x1d88000000000000, 0x1d90000000000000, 0x2444c00000000000, 0x2489800000000000, 0x24c4400000000000, 0x24c9000000000000, 0x2dc0000000000000, 0x4dc0000000000000, 0x40a4c0000000000000, 0x40e440000000000000, 0x10000004c88000000000000] else [0x88c840000000000, 0x932100000000000, 0xc88840000000000, 0xc89080000000000, 0x1911080000000000, 0x1912100000000000, 0x1d88000000000000, 0x1d90000000000000, 0x2dc0000000000000, 0x4889800000000000, 0x4913000000000000, 0x4988800000000000, 0x4992000000000000, 0x4dc0000000000000, 0x5b80000000000000, 0xd910000000000000, 0x40c980000000000000, 0x40e900000000000000, 0x10000004c88000000000000, 0x1000000c888000000000000, 0x1000000c910000000000000, 0x10400004980000000000000, 0x1840000c800000000000000, 0x18410004800000000000000, 0x400000001b80000000000000, 0x410400004880000000000000, 0x8400000001910000000000000, 0x841000000c800000000000000, 0x2000000000001b10000000000000, 0x2000000000001b20000000000000])) else (if i<62 then (if i<61 then [0x1119080000000000, 0x1911080000000000, 0x1912100000000000, 0x1d88000000000000, 0x1d90000000000000, 0x5b80000000000000, 0xd910000000000000, 0x400000001113000000000000, 0x400000001311000000000000, 0x400000001b80000000000000, 0x410400001300000000000000, 0x410400005200000000000000, 0x418410001000000000000000, 0x8400000001910000000000000, 0x8410000001110000000000000, 0x8410000001220000000000000, 0x841000000d000000000000000, 0x8410410001000000000000000, 0x8600000001300000000000000, 0xc608000001000000000000000, 0xc610000001000000000000000, 0x108600000001100000000000000, 0x1108410000001000000000000000, 0x2000000000001222100000000000, 0x2000000000001b10000000000000, 0x2000000000001b20000000000000, 0x2000410000001220000000000000, 0x3100000000001220000000000000] else [0x2444c00000000000, 0x2489800000000000, 0x24c4400000000000, 0x24c9000000000000, 0x2dc0000000000000, 0x40a4c0000000000000, 0x40e440000000000000, 0x40e900000000000000, 0x1060e000000000000000, 0x41060a000000000000000, 0x41000040e000000000000000, 0x41040000e000000000000000]) else (if i<63 then [0x4889800000000000, 0x4913000000000000, 0x4988800000000000, 0x4992000000000000, 0x4dc0000000000000, 0x5b80000000000000, 0xd910000000000000, 0x40c980000000000000, 0x40e440000000000000, 0x40e900000000000000, 0x1060e000000000000000, 0x10000004c88000000000000, 0x1000000c888000000000000, 0x1000000c910000000000000, 0x10400004980000000000000, 0x1840000c800000000000000, 0x18410004800000000000000, 0x218600004000000000000000, 0x41000040e000000000000000, 0x410400004880000000000000, 0x410400005200000000000000, 0x41040000e000000000000000, 0x410410204000000000000000, 0x418600004000000000000000, 0x841000000c800000000000000, 0x841000000d000000000000000, 0x108410400004000000000000000, 0x108610000004000000000000000] else [0xd910000000000000, 0x40a4c0000000000000, 0x40c980000000000000, 0x40e440000000000000, 0x40e900000000000000, 0x1060e000000000000000, 0x41060a000000000000000, 0x1000000c888000000000000, 0x1000000c910000000000000, 0x1840000c800000000000000, 0x41000040e000000000000000, 0x41040000e000000000000000, 0x841000000c800000000000000, 0x841000000d000000000000000]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def guide (i : ℕ) : ℕ := (if i<111 then (if i<55 then (if i<27 then (if i<13 then (if i<6 then (if i<3 then (if i<1 then 0x7cab36210c1b3875e357ae9327366020a4814311241021866c4e180828a010c0c286224820430292be7ad58aa48b4b0b0a3c810162c3054ab4d9b6ad5ab856a92273a95f3d6ac55243a8c2950420a1730116851618c160c0d71730116851618b0606a43031234b9808b428b0c898a74a9d2a56468b180c0c980 else (if i<2 then 0xc2d3c78f1d3ab428c else 0xf9b2acd8a436559b14ac53aa4ec53a4145020106cd8a5629d527629d20a082c78b2454108082c4831a105832600f1e3a75698)) else (if i<4 then 0x2ecdd313a6cda57af1f3d7cf9aaa4cc5cbf76e19ae62c922a489ce880210598 else (if i<5 then 0x3e549115a10f1b3c78d9b5a105245a488ad0878f1c3871684145008606b49115a10f0a1e2c29016182821050b973c105850c78b0606b8f1e0648f0324b548606246972e7820b0a1969e0c0c980 else 0x78d972a78d972a78b8a2804f17140c403260c006))) else (if i<9 then (if i<7 then 0x8041843c58790202d29e3c74e9b5a541080878a0b120c69e1610980 else (if i<8 then 0x3c0018a3a75686 else 0x6)) else (if i<11 then (if i<10 then 0x78f162274ead else 0x305) else (if i<12 then 0x605 else 0x60c14298)))) else (if i<20 then (if i<16 then (if i<14 then 0xc1414100a74a5818a08153a52a1410828993a9389d01b06246840a413a034441930050504025818a0814a850420a265280d83123420520c5db76af1ab66080d11064c02d5a041265270a0d3a68e1d4c9cda04884e1c52649802a9122062edbb578d5b3040680093a8c28c else (if i<15 then 0x2d08041843a3c8021034483064c0002a404010875198 else 0x18)) else (if i<18 then (if i<17 then 0x1f2ae1c357a143112411aba244569b5ae1c357a70ea64e6daa74ce98bd74d59b0368c20a48143112410286224821222b4ea34a999ae64bd22d381051402181850c449040a1889208488ad143c585202c3050420a227eb13a34c5c20b0a191960c0d717082c2862c181a2064938324b548606246a14469b346eedc3c7afdb3e6ed5e3c78f9cb75880da762f5d3566c15244ea4ca342b54212e105850cb4cb24e953b23488d1b62f5d3566c122532c98bd74d59b04c68b230c0c980 else 0x168c) else (if i<19 then 0x7cd972acd8a4365cab362958a7549d8a7485c51402cd8a5629d527629d217140c403260c006 else 0xc))) else (if i<23 then (if i<21 then 0x6 else (if i<22 then 0x20106112be7ad58aa48b4b0f20405a55a6cdb56ad5c2b549139d4af9eb562a921d465410808b4a0b120c6ad1610980 else 0x1d3654e9b2a745140274503100c983000018a3a75686)) else (if i<25 then (if i<24 then 0x6 else 0x28282013a74b03141029d2a1410828d5c3570e1abf5c997b076d9d2e06754a96ae1ab870d5fae5ec1db674b8da006246840aadab86ae1c357ec17b076d9d2e328481d344419300386bf6afd8ae5200d162274ead) else (if i<26 then 0x305 else 0x605))))) else (if i<41 then (if i<34 then (if i<30 then (if i<28 then 0x305 else (if i<29 then 0x605 else 0x60a14c2d)) else (if i<32 then (if i<31 then 0x3a1462d else 0x75698) else (if i<33 then 0x18 else 0x14287420a021818a16142950420a2652181891a5c20b0a18b06064c02d))) else (if i<37 then (if i<35 then 0xc else (if i<36 then 0x5880210b031aa4e000628ead else 0x6)) else (if i<39 then (if i<38 then 0xb031aa4e000628ead else 0xead) else (if i<40 then 0x182e4832d else 0x8238506b66ac58b23480d9c5270c9300b428c)))) else (if i<48 then (if i<44 then (if i<42 then 0x100a4203d2be7ad58aa4808e081a241832601698 else (if i<43 then 0x18 else 0xd9c3e04402064c1802e4832d)) else (if i<46 then (if i<45 then 0x10083083c8021034483064c0317ae9ab36090d8802105ad else 0xb031aa4e000629686) else (if i<47 then 0x6 else 0x50504025818a0814a850420a265280d83123420520c5db76af1ab66080d11064c02d))) else (if i<51 then (if i<49 then 0x305 else (if i<50 then 0x605 else 0xc12)) else (if i<53 then (if i<52 then 0xc else 0xb) else (if i<54 then 0xb else 0x2d)))))) else (if i<83 then (if i<69 then (if i<62 then (if i<58 then (if i<56 then 0xc else (if i<57 then 0xb1004212 else 0x2d)) else (if i<60 then (if i<59 then 0x1692 else 0x1686) else (if i<61 then 0xb else 0xb4b86))) else (if i<65 then (if i<63 then 0xc else (if i<64 then 0x2d else 0xb428c)) else (if i<67 then (if i<66 then 0x1698 else 0x18) else (if i<68 then 0x2d else 0xc)))) else (if i<76 then (if i<72 then (if i<70 then 0x2d else (if i<71 then 0x1686 else 0x6)) else (if i<74 then (if i<73 then 0x2d else 0x2d) else (if i<75 then 0xc else 0x2d))) else (if i<79 then (if i<77 then 0x2d else (if i<78 then 0x1f2a10c180829204306020a2804303086052550ad5242c2c28f204058b0c1529b36e52a65cbd23e4a9972f48f5c2b549139d4614a821050c044ea1ab0629828b0c60b0606b8b845ec1db67cf5d2e5ec1db674dd7270a2c3160c0d4860624698086942036f5c3e7ae93a854917b076d9f3d74b97b076d9d375c9d4990a2c3180c0c980 else 0x18282820160d5a356ad5e356ad17a52c0c5040ac1ab46ad5abc6ad5a2f4a5428210513040a4088352d5ab578d5ab45ca501b06246840a41f376aad01a220c9803c0411c38fd6275098f2e3a793bc6acd7a838a4a0d5488e9a6cd1bbb70f1ebf6cf9bb578f1e3e72dd61c4474f3e6ed559e368151c6ad5c3d3a793a83871aba62f5d3566c0e214874f2778d59af5071499260028c)) else (if i<81 then (if i<80 then 0x1008308a92a23a3c8021034483064c018 else 0x18) else (if i<82 then 0x3e5491174e1a3d70d1f3d58cc21e36e9c347ae1a3e7ab199c4474f3374ddab568f1c3870f9eb86aacf1b08292050c449042445d3868f5c347cf56334af9eac4ea93b24e9021e3871d3868f5c347cf56334af9eac4ea93b24e915a83c1051402181850c449042445d3868f5c347cf56334af9eac4ea93b24e9021e143c585202c3050420a1e3c5c20b0a18f160c0d717082c2862c181a90c0c48d3c78b84161431a36cdd376ad5a3c70e1c3e7ae1aab4894cb256cdd376ad5a3c70e1c3e7ae1aab4c6911e0c0c980 else 0x1e3c78b86))))) else (if i<97 then (if i<90 then (if i<86 then (if i<84 then 0x8041843c58790202d2a556a921d7490da268f9c2c5494d9b3c541080878a0b120c69e1610980 else (if i<85 then 0x1f3a6cab468d19a43a6cab468d19a57af1f3d7cf9aa6549d927487451402d1a346695ebc7cf5f3e6a99527649d21d140c403260c006 else 0x6)) else (if i<88 then (if i<87 then 0x50504027513a4e94b162c7818a081511d2a14108281029e20441ae0814f10220d4a968fdc3f6ae5fac3888e9e7ed559e36b8f1b400c48d0814f104480e9a220c980 else 0x305) else (if i<89 then 0x605 else 0x1f2ae428622482387a143112411cba088cdb9387532736e1e9c3a9939b729d33a46105240a1889208111a54ccd7325e90e230828a010c0c2862248204462878b0a405860a084144698b8416143232c181ae2e105850c5830352181891a8d0b7346d22532f1db65084b841614319649d2a764691230c0c980))) else (if i<93 then (if i<91 then 0x5050402e9a3b7ef9e3460e9abf78f1daf4e94b0314102ba68edfbe78d183a6afde3c76bd3a52a141082810290220d7040a408830814811069d49c76fdf3c68d5fbc78ed3ae5280d83123420520f9ba75680d11064c00c else (if i<92 then 0x1f3655cb87af9eb97490d9572e1ebe7ae5d2554993b24e90514461008372e1ebe7ae5d2554993b24e9118a0848b0f20405a5245410808485890634212160c980 else 0x8cb031aa4e0006294140220103260c0000628b86)) else (if i<95 then (if i<94 then 0x6 else 0x4020c22550ad5242c3c8101694d9b729532e5e91f254cb97a47ae15aa489cea32a084044ea1ab0629972f60edb3e7ae972f60edb3a6eb93a9282c4831a6942036f5c3e7ae93a854917b076d9f3d74b97b076d9d375c9d4991610980) else (if i<96 then 0x6 else 0x14141009d3a5818a0814e950a084147210290220dfbb70b932f60edb3a5c0cea952e4e1d4c9cdbf76e172f60edb3a5c6d003123420556e4d1b4894cbf76e182f60edb3a5c650903a6888326000a84a9d43560c532a7ecd5a75cdddb878f5fb64ec9208042469026008a3)))) else (if i<104 then (if i<100 then (if i<98 then 0x305 else (if i<99 then 0x605 else 0xf95506ce1d50999ba6ef9a3d7aede3856f5e3e7af9f35569cd841490286224821d50a0e0414500860614311241050f161480b0c141082898b8416143262c181ae2e105850c5830352181891aa1097082c2862c68d9b2c959ba6ef9a3d7aede3856f5e3e7af9f35569d2a564810a84ca113374ddf347af5dbc70adebc7cf5f3e6aad39648594990c0c980)) else (if i<102 then (if i<101 then 0x6 else 0x3e6caa8486caa84a9d43560c532a7ecd5a75cdddb878f5fb64ec920a28505040258b8350953a86ac18a654fd9ab4eb9bbb70f1ebf6c9d92408282972a1410828a0197406cb831235403065c980) else (if i<103 then 0xc12 else 0xc))) else (if i<107 then (if i<105 then 0xb else (if i<106 then 0xb else 0xd1a3466f1abd749d21c387c088040c983005c906)) else (if i<109 then (if i<108 then 0xc else 0xb1004212) else (if i<110 then 0x4020c20f200840d120c1930071f347af1f3d7cf9aa754959ba6ef9a3d7aede3856f5e3e7af9f35569d21b100420b else 0x11222808214213a86ac18a65cbd83b6cf9eba5cbd83b6ce9bae4ea4a0d066942036f5c3e7ae93a854917b076d9f3d74b97b076d9d375c9d499064c012))))))) else (if i<167 then (if i<139 then (if i<125 then (if i<118 then (if i<114 then (if i<112 then 0x16063549c000c506 else (if i<113 then 0xb else 0xb031aa4e000628b86)) else (if i<116 then (if i<115 then 0xc else 0x305c906) else (if i<117 then 0x10470a0d64c15b660adbb970ede3d72e5fb644a8d3772e1dbc7ae5cbf6c88e2038a4e19260028c else 0x20106112be7ac15aa483c8021034483064c018))) else (if i<121 then (if i<119 then 0x18 else (if i<120 then 0x1cb87af9eb9749111c387c088040c983005c906 else 0xc)) else (if i<123 then (if i<122 then 0xb84020c20f200840d120c1930071cbe7ae152544e5f3d70adeba60e963a628921b100420b else 0x7cd9574e1a3d70d1f3d58cd21b2ae9c347ae1a3e7ab19a57cf5627549d9274828a0174e1a3d70d1f3d58cd2be7ab13aa4ec93a4140c403260c006) else (if i<124 then 0x6 else 0x5050402910a57af1f3d7cf9aaa4cc5cbf76e19ae62c923a72fddb8609513a4e94b0314102ba72fddb860951150a0841406891265c10290220c1a25271cbf76e17294480d83123420520addb7608901a220c980)))) else (if i<132 then (if i<128 then (if i<126 then 0x305c906080418454951161e4080b4a8ca8210118ae4e9d494162418d34d98a0369d5244ea4c8b084c01e else (if i<127 then 0x826afde3c76b93357ef1e3b5ed58b362e98ae525069a36c55246afde3c76bdab166c5d315ca4c93001461e else 0x8041841e401081a241832600f18)) else (if i<130 then (if i<129 then 0x18 else 0x3695ebc7cf5f3e6aa933172fddb866b98b2487c088040c983005c91e) else (if i<131 then 0x5cf06 else 0xd88021059e))) else (if i<135 then (if i<133 then 0xb140220103260c0000628f06 else (if i<134 then 0x6 else 0x8236347002c4429e)) else (if i<137 then (if i<136 then 0x305 else 0x605) else (if i<138 then 0x1414100a74a5818a08153a52a1410828c57274ea4e27406c1891a102904e80d11064c00c else 0x16063549c000c5140220103260c0000628b86))))) else (if i<153 then (if i<146 then (if i<142 then (if i<140 then 0x6 else (if i<141 then 0x1008308a92a22c3c810169519504202315c9d3a9282c4831a69b31406d3aa489d4991610980 else 0x305)) else (if i<144 then (if i<143 then 0x605 else 0x2ecdd313a6cda57af1f3d7cf9aaa4cc5cbf76e19ae62c922a489ce88021059e) else (if i<145 then 0x1e else 0xf18))) else (if i<149 then (if i<147 then 0x18 else (if i<148 then 0x1e else 0xb86)) else (if i<151 then (if i<150 then 0x1e else 0xf06) else (if i<152 then 0x6 else 0x1e)))) else (if i<160 then (if i<156 then (if i<154 then 0x305 else (if i<155 then 0x605 else 0x60c14298)) else (if i<158 then (if i<157 then 0x1414100a74a5818a08153a52a1410828c57274ea4e27406c1891a102904e80d11064c001049949c2834e9a3875bbc76d932736812213871499260028c else 0x8041843a3c8021034483064c018) else (if i<159 then 0x18 else 0x1f2acd89b3875e357ae932736105240a1889208cd89c0828a010c0c286224820a1e2c29016182821050b8416143160c0dabf785c20b0a18b0606f1da2065d32e2e105850c5830352181891a5c20b0a191314e953a54ac8d160c0c980))) else (if i<163 then (if i<161 then 0xc else (if i<162 then 0x3e6cab36290d9566c52b14ea93b14e9051408041b362958a7549d8a7482820b1e2c915042020b120c684160c980 else 0xb86)) else (if i<165 then (if i<164 then 0x6 else 0x5d9ba6274d9b4af5e3e7af9f3554998b97eedc335cc5924549139d100420b) else (if i<166 then 0x74d953a6ca9d145009d140c403260c006 else 0x6)))))) else (if i<195 then (if i<181 then (if i<174 then (if i<170 then (if i<168 then 0x14141009d3a5818a0814e950a0841462448357ef1e3b4c0ceae6afde3c76bdab166c5d315c0cea9529d3274cd5fbc78ecdb15cd5fbc78ed7b562cd8ba62b8da006246840a68db15491abf78f1daf6ac59b174c57293240e9a220c980 else (if i<169 then 0x305 else 0x605)) else (if i<172 then (if i<171 then 0x305 else 0x605) else (if i<173 then 0x804184445878b4674802101132f6acd8356ad5a367cf5aba5ca4a0b120c69a36e1c357af9eb574a922f6acd8356ad5a367cf5aba5ca4c8b084c01e else 0x1e))) else (if i<177 then (if i<175 then 0x78e98 else (if i<176 then 0x18 else 0x1e)) else (if i<179 then (if i<178 then 0x78b86 else 0x1e) else (if i<180 then 0xf06 else 0x6)))) else (if i<188 then (if i<184 then (if i<182 then 0x1e else (if i<183 then 0x305 else 0x605)) else (if i<186 then (if i<185 then 0x60c14298 else 0xc23467428c) else (if i<187 then 0x8ce98 else 0x18))) else (if i<191 then (if i<189 then 0xf95368ce84149119c0828a010c0d18a1e2c2901618282105030506883031234b8416143230c0c980 else (if i<190 then 0x1414100b06ad1ab56af1ab568bd296062820560d5a356ad5e356ad17a52a14108289820520441a96ad5abc6ad5a2e5280d83123420520f9bb55680d11064c00c else 0x140220103260c0000628b86)) else (if i<193 then (if i<192 then 0x6 else 0x100830888b0f168ce9004202265ed59b06ad5ab46cf9eb574b9494162418d346dc386af5f3d6ae95245ed59b06ad5ab46cf9eb574b94991610980) else (if i<194 then 0x29186 else 0x6))))) else (if i<209 then (if i<202 then (if i<198 then (if i<196 then 0x52a67ed59ae6addf3870d5dbc6af5abf6cc9208042469026008a3 else (if i<197 then 0x305 else 0x605)) else (if i<200 then (if i<199 then 0x305 else 0x605) else (if i<201 then 0x60c14298 else 0x5050402c1ab46ad5abc6ad5a2f4a5818a081583568d5ab578d5ab45e94a850420a26081481106a5ab56af1ab568b94a0360c48d081483e6ed55a03444193005522440f9bb55680d00127428c))) else (if i<205 then (if i<203 then 0x548080210e98 else (if i<204 then 0x18 else 0xf9536cdd376ad5a3c70e1c3e7ae1aab3a105240a188920888a010c0c286224820a1e2c290161828210511060624697082c286346d9ba6ed5ab478e1c387cf5c35569129964ad9ba6ed5ab478e1c387cf5c355698d220c0c980)) else (if i<207 then (if i<206 then 0xc else 0xb100421b2a6caa54cfdab35cd5bbe70e1abb78d5eb57ed992414500a54cfdab35cd5bbe70e1abb78d5eb57ed9924140c403260c00b1004212) else (if i<208 then 0x6 else 0x172c4429b2a6caa54cfdab35cd5bbe70e1abb78d5eb57ed992414500a54cfdab35cd5bbe70e1abb78d5eb57ed9924140c403260c01d)))) else (if i<216 then (if i<212 then (if i<210 then 0x2556a9208021059d else (if i<211 then 0x305 else 0x605)) else (if i<214 then (if i<213 then 0xc12 else 0xc) else (if i<215 then 0xb else 0xb))) else (if i<219 then (if i<217 then 0x1a3468cd21b387c088040c983005c906 else (if i<218 then 0xc else 0xb1004212)) else (if i<221 then (if i<220 then 0x10083083c8021034483064c03568a92b374ddab568f1c3870f9eb86aad21b100420b else 0x891140410a10997b566c1ab56ad1b3e7ad5d2e5250683346dc386af5f3d6ae95245ed59b06ad5ab46cf9eb574b9499064c012) else (if i<222 then 0x16063549c000c506 else 0xb))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def finalMask (out : ℕ) := (2^64-1) ||| (out <<< 64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result (i : ℕ) := (SphinxGuided.run 64 options 64 (state i) (guide i)).1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checkRow (i : ℕ) :=
  List.insertionSort (· ≤ ·) (result i) == List.insertionSort (· ≤ ·) ((expected i).map (fun j => finalMask (state j)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem catalog_nodup : catalog.Nodup := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inputs_nodup : inputs.Nodup := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem options_test : (List.range 64).all
  (fun i => options i == catalog.filter (fun t => t.testBit i))=true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem options_eq (i : ℕ) (hi : i<64) : options i=catalog.filter (fun t => t.testBit i) :=
  beq_iff_eq.mp ((List.all_eq_true.mp options_test) i (List.mem_range.mpr hi))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem every_tile : catalog.all (fun t => (List.range 64).any t.testBit)=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result_count (i f : ℕ) (core : range 64⊆indices f) :
    (result i).count f=ways catalog.toFinset (state i) f := by
  apply SphinxGuided.complete catalog.toFinset 64 options _ _ _ f core 64
  · exact (card_le_card sdiff_subset).trans_eq (card_range 64)
  · intro t ht
    obtain ⟨p,hp,v⟩ := List.any_eq_true.mp ((List.all_eq_true.mp every_tile) t (List.mem_toFinset.mp ht))
    exact ⟨p,List.mem_range.mp hp,v⟩
  · intro p hp
    rw [options_eq p hp]
    exact catalog_nodup.filter _
  · intro p hp
    rw [options_eq p hp]
    ext t
    simp

end SphinxSmall2
end

section
namespace SphinxSmallTrace2
open SphinxSmall2 SphinxSparse SphinxIndexRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def T : Tab (Fin 223) := fun i => edges 223 (expected i.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weight (i j : Fin 223) : mat T i j=(expected i.val).count j.val :=
  entries (expected i.val) j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trace : Matrix.trace ((mat T)^3)=144 := by
  rw [show (mat T)^3=mat T*mat T*mat T by simp [pow_succ],trace_triple]
  decide

end SphinxSmallTrace2
end

section
namespace SphinxSmallProjected2
open SphinxSmall2 SphinxMaskProjection SphinxStrip

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem census : normalize 64 (projected 64 catalog)=inputs := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_inputs (m : ℕ) : m∈inputs ↔
    ∃ h, DisjointUnion (catalog.filter fun t => t >>> 64 != 0) h ∧ h >>> 64=m :=
  SphinxMaskProjection.exact census m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem indices_exact : (List.range 223).map state=inputs := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code_injective : Function.Injective (fun i : Fin 223 => state i.val) := by
  intro i j h
  have nd : ((List.range 223).map state).Nodup := indices_exact ▸ inputs_nodup
  exact Fin.ext (List.inj_on_of_nodup_map nd (List.mem_range.mpr i.isLt) (List.mem_range.mpr j.isLt) h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state_exists (m : ℕ) : (∃ i : Fin 223, state i.val=m) ↔ m∈inputs := by
  rw [←indices_exact,List.mem_map]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i.val,List.mem_range.mpr i.isLt,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨i,List.mem_range.mp hi⟩,h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem physical (m : ℕ) : (∃ i : Fin 223, state i.val=m) ↔
    ∃ h, DisjointUnion (catalog.filter fun t => t >>> 64 != 0) h ∧ h >>> 64=m :=
  (state_exists m).trans (all_inputs m)

end SphinxSmallProjected2
end

section
namespace SphinxSmall2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch0 : ((List.range 16).map (fun j => 0+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch16 : ((List.range 16).map (fun j => 16+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch32 : ((List.range 16).map (fun j => 32+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch48 : ((List.range 16).map (fun j => 48+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch64 : ((List.range 16).map (fun j => 64+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch80 : ((List.range 16).map (fun j => 80+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch96 : ((List.range 16).map (fun j => 96+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch112 : ((List.range 16).map (fun j => 112+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch128 : ((List.range 16).map (fun j => 128+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch144 : ((List.range 16).map (fun j => 144+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch160 : ((List.range 16).map (fun j => 160+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch176 : ((List.range 16).map (fun j => 176+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch192 : ((List.range 16).map (fun j => 192+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch208 : ((List.range 15).map (fun j => 208+j)).all checkRow = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_rows (i : ℕ) (hi : i<223) : checkRow i=true := by
  by_cases h0 : i<16
  · apply (List.all_eq_true.mp batch0) i
    exact List.mem_map.mpr ⟨i-0,List.mem_range.mpr (by omega),by omega⟩
  by_cases h16 : i<32
  · apply (List.all_eq_true.mp batch16) i
    exact List.mem_map.mpr ⟨i-16,List.mem_range.mpr (by omega),by omega⟩
  by_cases h32 : i<48
  · apply (List.all_eq_true.mp batch32) i
    exact List.mem_map.mpr ⟨i-32,List.mem_range.mpr (by omega),by omega⟩
  by_cases h48 : i<64
  · apply (List.all_eq_true.mp batch48) i
    exact List.mem_map.mpr ⟨i-48,List.mem_range.mpr (by omega),by omega⟩
  by_cases h64 : i<80
  · apply (List.all_eq_true.mp batch64) i
    exact List.mem_map.mpr ⟨i-64,List.mem_range.mpr (by omega),by omega⟩
  by_cases h80 : i<96
  · apply (List.all_eq_true.mp batch80) i
    exact List.mem_map.mpr ⟨i-80,List.mem_range.mpr (by omega),by omega⟩
  by_cases h96 : i<112
  · apply (List.all_eq_true.mp batch96) i
    exact List.mem_map.mpr ⟨i-96,List.mem_range.mpr (by omega),by omega⟩
  by_cases h112 : i<128
  · apply (List.all_eq_true.mp batch112) i
    exact List.mem_map.mpr ⟨i-112,List.mem_range.mpr (by omega),by omega⟩
  by_cases h128 : i<144
  · apply (List.all_eq_true.mp batch128) i
    exact List.mem_map.mpr ⟨i-128,List.mem_range.mpr (by omega),by omega⟩
  by_cases h144 : i<160
  · apply (List.all_eq_true.mp batch144) i
    exact List.mem_map.mpr ⟨i-144,List.mem_range.mpr (by omega),by omega⟩
  by_cases h160 : i<176
  · apply (List.all_eq_true.mp batch160) i
    exact List.mem_map.mpr ⟨i-160,List.mem_range.mpr (by omega),by omega⟩
  by_cases h176 : i<192
  · apply (List.all_eq_true.mp batch176) i
    exact List.mem_map.mpr ⟨i-176,List.mem_range.mpr (by omega),by omega⟩
  by_cases h192 : i<208
  · apply (List.all_eq_true.mp batch192) i
    exact List.mem_map.mpr ⟨i-192,List.mem_range.mpr (by omega),by omega⟩
  by_cases h208 : i<223
  · apply (List.all_eq_true.mp batch208) i
    exact List.mem_map.mpr ⟨i-208,List.mem_range.mpr (by omega),by omega⟩
  omega
end SphinxSmall2
end

section
namespace SphinxSmallWeights2
open SphinxSmall2 SphinxSparse SphinxMasks SphinxWeightedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bounds : (List.range 223).all (fun i=>
    (expected i).all (fun j=>decide (j<223)))=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ways_weight (i j : Fin 223) :
    SphinxMaskCount.ways catalog.toFinset (state i.val) (finalMask (state j.val))=
    mat SphinxSmallTrace2.T i j := by
  let f := finalMask (state j.val)
  have core : Finset.range 64 ⊆ indices f := by
    intro p hp
    simp only [f,mem_indices,finalMask,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact Or.inl (Finset.mem_range.mp hp)
  have eqn := beq_iff_eq.mp (all_rows i.val i.isLt)
  have inj : Function.Injective (fun a : Fin 223 => finalMask (state a.val)) := by
    intro a b ha
    apply SphinxSmallProjected2.code_injective
    change filled 64 (state a.val)=filled 64 (state b.val) at ha
    simpa only [shift_filled] using congrArg (fun x => x >>> 64) ha
  have ht : ∀ x∈expected i.val, x<223 := by
    intro x hx
    exact decide_eq_true_eq.mp (List.all_eq_true.mp
      ((List.all_eq_true.mp bounds) i.val (List.mem_range.mpr i.isLt)) x hx)
  exact (result_count i.val f core).symm.trans
    ((SphinxListCounts.sort_count _ _ f eqn).trans
    ((SphinxListCounts.mark_count (fun a=>finalMask (state a)) inj j _ ht).trans
      (SphinxSmallTrace2.weight i j).symm))

end SphinxSmallWeights2
end

section
namespace SphinxSmallDomain2
open SphinxSmall2 SphinxSmallProjected2 SphinxStrip SphinxMasks Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bounded : (List.range 223).all (fun j => state j >>> 64 == 0)=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fits (j : Fin 223) : indices (state j.val)⊆range 64 := by
  have zero := beq_iff_eq.mp ((List.all_eq_true.mp bounded) j.val (List.mem_range.mpr j.isLt))
  intro a ha
  apply mem_range.mpr
  by_contra! high
  have e : 64+(a-64)=a := by omega
  have out : a-64∈indices ((state j.val) >>> 64) :=
    (mem_shift _ _ _).mpr (by rw [e]; exact ha)
  simp [zero] at out

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allStates (h : ℕ) (legal : DisjointUnion (catalog.filter fun t => t >>> 64 != 0) h) :
    ∃ j : Fin 223, h >>> 64=state j.val := by
  obtain ⟨j,hj⟩ := (physical _).mpr ⟨h,legal,rfl⟩
  exact ⟨j,hj.symm⟩

end SphinxSmallDomain2
end

section
namespace SphinxSmallWitness2
open SphinxSmall2 SphinxSmallWitness SphinxSmallRecognize

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def words (i : Fin 3) : ℕ := if i.val=0 then 0x8b6162a1a6842c7443a045b6002a19a4f085801f1622852540a082008b616019c21674040825400a02820412a000c082540434cce10b670850b14010408254001410209500060412a021a667085c34cce10a16ce10a162904082540014102095000504082540018104a8086999c2170d333842e1a6670850b670850b148208002820412a000a08104a8002820412a000c082540434cce10b86999c2142e1a6670850b670850b14010408254001410209500050408254001410209500060412a021a6869a1a6869900140050014005001 else if i.val=1 then 0xaba060a3aa8c0c93c42141ba080a39e571818426f5e2c5a342988a10aba0611bc606842448a342020a622451a102c48a3424754de3036f181030410c448a34205311228d08162451a123aa6f181c754de30206de3020608c448a34205311228d0814c448a3420589146848ea9bc6071d5378c0e3aa6f181036f1810304622840a622451a1029889146840a622451a102c48a3424754de3038ea9bc6040e3aa6f181036f181030410c448a34205311228d0814c448a34205311228d08162451a123aa8eaa3aa8ea8c053014c053014c05 else 0x6b20e19fae7c1cb4032243b21019fa25ef83882f060244a4449c7a206b20e21dbe0e6443c7a444061271e3d22204bc7a4443f5cedf0776f83070c20e3c7a4440938f1e911025e3d2221fae76f83bf5cedf060eedf060e18e3c7a4440938f1e911024e3c7a4440978f48887eb9dbe0efd73b7c1dfae76f830776f83070c71e881271e3d222049c78f48881271e3d22204bc7a4443f5cedf077eb9dbe0c1dfae76f830776f83070c20e3c7a4440938f1e911024e3c7a4440938f1e911025e3d2221fae7eb9fae7eb8e093824e093824e09

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem verify : checked 2 cells catalog :=
  via_words 2 cells catalog words (by decide)

end SphinxSmallWitness2
end

section
namespace SphinxSmallRecognize2
open A366704Cut SphinxSmall2 SphinxSmallRecognize SphinxSmallSlots SphinxSmallUpper SphinxSectors Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified : checked 2 cells catalog := SphinxSmallWitness2.verify

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_tiles (checks : Checks 2 cells)
    (keeper : ∀ i : Fin 3, ∀ t∈pieces 2 cells checks catalog i, SphinxAngular.keeper 2 t=i) :
    placements 2=univ.biUnion (pieces 2 cells checks catalog) :=
  exhaustive checks catalog_nodup verified keeper ((SphinxSmallUpper.two).trans_eq (by decide))

end SphinxSmallRecognize2
end

section
namespace SphinxSmallOur2
open SphinxSmall2 SphinxSmallSlots SphinxSectors SphinxAngular SphinxMasks Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem width_eq : cells.length=64 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_slots : Checks 2 cells := by constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def E := slot 2 cells checked_slots

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blocks : ∀i : Fin 3, region 2 i=(range 64).map (E i) := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem passing (i : Fin 3) (m : ℕ) (h : indices m⊆range 64) :
    SphinxSmallCover.cells (E i) (m <<< 64)=SphinxSmallCover.cells (E (nextZone i)) m := by
  have b : indices m⊆range cells.length := width_eq.symm ▸ h
  simpa only [E,width_eq] using cells_pass checked_slots i m b

end SphinxSmallOur2
end

section
namespace SphinxSmallCrossBounds2
open SphinxSmall2 SphinxMasks
set_option maxRecDepth 100000 in
private theorem cache : catalog.all (fun m => (m >>> 64) >>> 64 == 0)=true := by decide
set_option maxRecDepth 100000 in
theorem fits (t : ℕ) (ht : t∈catalog) : indices (t >>> 64)⊆Finset.range 64 :=
  SphinxSmallCrossFast.upper_fits t 64 (beq_iff_eq.mp (List.all_eq_true.mp cache t ht))
end SphinxSmallCrossBounds2
end

section
namespace SphinxSmallPhysicalFamilies2
open SphinxSmall2 SphinxSmallRecognize SphinxSmallSlots SphinxSmallFamilies SphinxAngular SphinxSectors
open SphinxMasks Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def family (checks : Checks 2 cells)
    (blocks : ∀i, region 2 i=(range 64).map (slot 2 cells checks i))
    (all : (∀ i : Fin 3,∀ t∈pieces 2 cells checks catalog i, keeper 2 t=i) →
      A366704Cut.placements 2=univ.biUnion (pieces 2 cells checks catalog)) :
    Families 2 := by
  have length_eq : cells.length = 64 := by decide
  have core : ∀t∈catalog,∃i<64, t.testBit i=true := SphinxSmallAngularBits.lower_hit (by decide)
  have fit : ∀t∈catalog, indices t⊆range (2*64) :=
    fun t ht => SphinxSmallAngularBits.whole_bound (SphinxSmallCrossBounds2.fits t ht)
  have good := SphinxSmallAngularOwner.valid checks catalog (length_eq.symm ▸ blocks)
    (length_eq.symm ▸ fit) (length_eq.symm ▸ core)
  have keep := fun i t h => (good i t h).2
  exact ⟨pieces 2 cells checks catalog,all keep,
    keep,fun i t h => (good i t h).1⟩

end SphinxSmallPhysicalFamilies2
end

section
namespace SphinxSmallOur2
open SphinxSmall2
open OMA.S_oeis_a366704 SphinxSectors SphinxAngular SphinxSmallSlots SphinxSmallCover
open A366704Cut A366704Embed A366704Cycle SphinxSmallBridge SphinxMasks Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev Index := Fin 223

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def families := SphinxSmallPhysicalFamilies2.family checked_slots blocks
  (SphinxSmallRecognize2.all_tiles checked_slots)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossings (i : Fin 3) : near (families.tiles i) (region 2 (nextZone i)) =
    (catalog.filter (fun t => t >>> 64 != 0)).toFinset.image (SphinxSmallCover.cells (E i)) :=
  SphinxSmallCrossFast.from_passing (E i) (E (nextZone i)) catalog 64 (families.tiles i)
    (region 2 (nextZone i)) rfl (blocks _) (passing i) SphinxSmallCrossBounds2.fits

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev G := SphinxAngular.layout 2 families.valid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def chart : Chart G Index where
  width := 64
  slot := E
  state := fun i => state i.val
  unique := SphinxSmallProjected2.code_injective
  fits := SphinxSmallDomain2.fits
  tileList := catalog
  crossList := catalog.filter (fun t => t >>> 64 != 0)
  allStates := SphinxSmallDomain2.allStates
  block := blocks
  pass := passing
  group := families.group
  crossing i := by
    change near (G.group (placements _) i) (region _ (nextZone i))=_
    rw [families.group]
    exact crossings i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem official : a 2=144 := by
  have h := chart.total rfl (SphinxSparse.mat SphinxSmallTrace2.T) SphinxSmallWeights2.ways_weight
  have board : G.board=frame 2 := region_cover _
  change (solutions (placements 2) G.board).card=_ at h
  rw [board] at h
  exact (A366704Cut.official_count 2).trans (h.trans SphinxSmallTrace2.trace)

end SphinxSmallOur2
end

section
namespace SphinxIndependentRoot
open OMA.S_oeis_a366704

theorem registered : (∀ k : ℕ, a (3*k+2)=144) ∧ (∀ k : ℕ, a (3*k+1)=180*k+216) :=
  A366704ExceptSmall.of_small SphinxSmallOur1.official SphinxSmallOur2.official

end SphinxIndependentRoot
end

theorem OMA.solution : type_of% @OMA.S_oeis_a366704.main :=
  SphinxIndependentRoot.registered
