import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6
import Mathlib

/-!
Common neighbours of marked anchors with a history-dependent forbidden set.
The intended incidence relates two points when they share a four-point line.
-/

namespace KoaOkano.MarkedIncidences

open Finset
open scoped Classical
noncomputable section

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (R : α → β → Prop) [DecidableRel R]

omit [DecidableEq α] [DecidableEq β] in
private theorem transpose (A : Finset α) (W : Finset β) :
    (∑ w ∈ W, (A.filter (fun a => R a w)).card) =
      ∑ a ∈ A, (W.filter (R a)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- Even after excluding B, some admissible anchor keeps a 1/(2k)
    fraction of W. The bound for B concerns the ambient marked set. -/
theorem select_anchor (T B : Finset α) (W : Finset β) (k : ℕ)
    (hT : T.Nonempty) (hW : W.Nonempty)
    (hrow : ∀ w ∈ W, T.card ≤ k*(T.filter fun a => R a w).card)
    (hbad : 2*k*B.card ≤ T.card) :
    ∃ a ∈ T, a ∉ B ∧ W.card ≤ 2*k*(W.filter (R a)).card := by
  let A := T \ B
  have each (w) (hw : w ∈ W) : T.card ≤ 2*k*(A.filter fun a => R a w).card := by
    have hsub : (T.filter fun a => R a w) ⊆ B ∪ (A.filter fun a => R a w) := by
      intro a ha
      obtain ⟨ht,hr⟩ := mem_filter.mp ha
      by_cases hb : a ∈ B
      · exact mem_union_left _ hb
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,hb⟩,hr⟩)
    have hi := Nat.mul_le_mul_left (2*k) ((card_le_card hsub).trans (card_union_le _ _))
    have orig := hrow w hw
    nlinarith only [hi,orig,hbad]
  obtain ⟨w,hw⟩ := hW
  have hA : A.Nonempty := by
    by_contra! hn
    have small := each w hw
    simp [hn] at small
    exact hT.ne_empty small
  by_contra! no
  have upper (a) (ha : a ∈ A) : 2*k*(W.filter (R a)).card < W.card := by
    obtain ⟨ht,hb⟩ := mem_sdiff.mp ha
    exact no a ht hb
  have contrad : W.card*T.card < W.card*T.card := by
    calc W.card*T.card = ∑ _w ∈ W, T.card := by simp
         _ ≤ ∑ v ∈ W, 2*k*(A.filter fun a => R a v).card := sum_le_sum each
         _ = ∑ a ∈ A, 2*k*(W.filter (R a)).card := by
           rw [← mul_sum, transpose, mul_sum]
         _ < ∑ _a ∈ A, W.card := sum_lt_sum_of_nonempty hA upper
         _ = A.card*W.card := by simp
         _ ≤ T.card*W.card := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
         _ = W.card*T.card := Nat.mul_comm _ _
  exact (Nat.lt_irrefl _) contrad

/-- The last anchor selected is stored at the head of the history. -/
def Admissible (T : Finset α) (bad : List α → Finset α) : List α → Prop
  | [] => True
  | a::as => a ∈ T ∧ a ∉ bad as ∧ Admissible T bad as

/-- Select any prescribed number of anchors with a common set of neighbours,
    avoiding a new small forbidden set at each selection. -/
theorem common_anchors (T : Finset α) (S : Finset β) (k r : ℕ)
    (bad : List α → Finset α) (hT : T.Nonempty) (hS : S.Nonempty)
    (hrow : ∀ w ∈ S, T.card ≤ k*(T.filter fun a => R a w).card)
    (hbad : ∀ as, as.length < r → 2*k*(bad as).card ≤ T.card) :
    ∃ as : List α, as.length = r ∧ Admissible T bad as ∧
      ∃ W ⊆ S, S.card ≤ (2*k)^r * W.card ∧ ∀ a ∈ as, ∀ w ∈ W, R a w := by
  induction r with
  | zero => exact ⟨[],rfl,trivial,S,Subset.rfl,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨as,hr,ha,W,hWS,hs,hedge⟩ := ih (fun bs hb => hbad bs (by omega))
    have hW : W.Nonempty := by
      by_contra! hn
      simp [hn] at hs
      exact hS.ne_empty hs
    obtain ⟨a,hat,hgood,keep⟩ := select_anchor R T (bad as) W k hT hW
      (fun w hw => hrow w (hWS hw)) (hbad as (by omega))
    refine ⟨a::as,by simp [hr],⟨hat,hgood,ha⟩,W.filter (R a),(filter_subset _ _).trans hWS,?_,?_⟩
    · exact hs.trans ((Nat.mul_le_mul_left ((2*k)^r) keep).trans_eq (by rw [pow_succ]; ring))
    · intro x hx w hw
      obtain ⟨hwW,hrw⟩ := mem_filter.mp hw
      rcases List.mem_cons.mp hx with rfl | old
      · exact hrw
      · exact hedge x old w hwW

section Evaluation

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Vectors annihilated by every evaluation in the current history. -/
def invisible (E : α → V →ₗ[ℝ] ℝ) : List α → Submodule ℝ V
  | [] => ⊤
  | a::as => invisible E as ⊓ (E a).ker

/-- Either a nonzero vector has many zero evaluations on the marked set, or
    a determining sample of dimension-many marked anchors has a common
    neighbourhood of explicit positive density. -/
theorem determining_anchors (T : Finset α) (S : Finset β) (k : ℕ)
    (E : α → V →ₗ[ℝ] ℝ) (hT : T.Nonempty) (hS : S.Nonempty)
    (hrow : ∀ w ∈ S, T.card ≤ k*(T.filter fun a => R a w).card) :
    (∃ v : V, v ≠ 0 ∧ T.card < 2*k*(T.filter fun a => E a v = 0).card) ∨
    (∃ as : List α, as.length = Module.finrank ℝ V ∧ (∀ a ∈ as, a ∈ T) ∧
      (∀ v : V, (∀ a ∈ as, E a v = 0) → v = 0) ∧
      ∃ W ⊆ S, S.card ≤ (2*k)^(Module.finrank ℝ V) * W.card ∧
        ∀ a ∈ as, ∀ w ∈ W, R a w) := by
  classical
  by_cases capture : ∃ v : V, v ≠ 0 ∧ T.card < 2*k*(T.filter fun a => E a v = 0).card
  · exact Or.inl capture
  right
  push Not at capture
  let K := invisible E
  have witness (as : List α) (h : K as ≠ ⊥) := Submodule.exists_mem_ne_zero_of_ne_bot h
  let test (as : List α) := if h : K as ≠ ⊥ then Classical.choose (witness as h) else 0
  have spec (as : List α) (h : K as ≠ ⊥) : test as ∈ K as ∧ test as ≠ 0 := by
    simpa [test,h] using Classical.choose_spec (witness as h)
  let bad (as : List α) := if K as = ⊥ then ∅ else T.filter (fun a => E a (test as) = 0)
  have cap (as : List α) : 2*k*(bad as).card ≤ T.card := by
    by_cases h : K as = ⊥
    · simp [bad,h]
    · simpa [bad,h] using capture (test as) (spec as h).2
  have descend (as : List α) (ha : Admissible T bad as) :
      Module.finrank ℝ (K as) ≤ Module.finrank ℝ V - as.length := by
    induction as with
    | nil => exact Submodule.finrank_le _
    | cons a as ih =>
      obtain ⟨hat,avoid,prev⟩ := ha
      have level := ih prev
      by_cases h : K as = ⊥
      · have hz : K (a::as) = ⊥ := by change K as ⊓ (E a).ker = ⊥; rw [h,bot_inf_eq]
        rw [hz,finrank_bot]
        exact Nat.zero_le _
      · have nonzero : E a (test as) ≠ 0 := by
          intro z
          exact avoid (by simpa [bad,h,hat] using z)
        have strict : K (a::as) < K as := by
          apply lt_of_le_of_ne inf_le_left
          intro eq
          change K (a::as) = K as at eq
          have hm : test as ∈ K (a::as) := by rw [eq]; exact (spec as h).1
          exact nonzero hm.2
        have drop := Submodule.finrank_lt_finrank_of_lt strict
        simp only [List.length_cons]
        omega
  obtain ⟨as,hr,ha,W,hWS,hcard,hedges⟩ :=
    common_anchors R T S k (Module.finrank ℝ V) bad hT hS hrow (fun as _ => cap as)
  have empty : K as = ⊥ := by
    by_contra h
    have positive := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h)
    rw [finrank_bot] at positive
    have upper := descend as ha
    rw [hr,Nat.sub_self] at upper
    omega
  have marked (bs : List α) (hb : Admissible T bad bs) : ∀ a ∈ bs, a ∈ T := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      obtain ⟨ht,_,hprev⟩ := hb
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hm
      · exact ht
      · exact ih hprev a hm
  refine ⟨as,hr,marked as ha,?_,W,hWS,hcard,hedges⟩
  intro v zeros
  have mem (bs : List α) (hs : ∀ a ∈ bs, E a v = 0) : v ∈ K bs := by
    induction bs with
    | nil => exact Submodule.mem_top
    | cons b bs ih => exact ⟨ih (fun a h => hs a (List.mem_cons_of_mem _ h)),hs b (by simp)⟩
  have hv := mem as zeros
  simpa [empty] using hv

end Evaluation

/-- Discard unpopular points on the unmarked side, with a numerical lower
    bound on the number that survive. -/
theorem popular_points (T : Finset α) (S : Finset β) (k : ℕ) (hT : T.Nonempty)
    (rows : ∀ a ∈ T, S.card ≤ k*(S.filter (R a)).card) :
    ∃ W ⊆ S, S.card ≤ 2*k*W.card ∧
      ∀ w ∈ W, T.card ≤ 2*k*(T.filter fun a => R a w).card := by
  classical
  let deg (w : β) := (T.filter fun a => R a w).card
  let W := S.filter fun w => T.card ≤ 2*k*deg w
  refine ⟨W,filter_subset _ _,?_,fun w hw => (mem_filter.mp hw).2⟩
  have lower : T.card*S.card ≤ k*∑ w ∈ S, deg w := by
    calc T.card*S.card = ∑ _a ∈ T, S.card := by simp
         _ ≤ ∑ a ∈ T, k*(S.filter (R a)).card := sum_le_sum rows
         _ = _ := by rw [← mul_sum, ← transpose]
  have pointwise (w : β) (hw : w ∈ S) :
      2*k*deg w ≤ T.card + (if w ∈ W then 2*k*T.card else 0) := by
    by_cases hg : w ∈ W
    · rw [if_pos hg]
      exact (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans (Nat.le_add_left _ _)
    · rw [if_neg hg,add_zero]
      have h : ¬ T.card ≤ 2*k*deg w := fun h => hg (mem_filter.mpr ⟨hw,h⟩)
      omega
  have ident : (∑ w ∈ S, if w ∈ W then 2*k*T.card else 0) = W.card*(2*k*T.card) := by
    rw [← Finset.sum_filter]
    have eq : S.filter (fun w => w ∈ W) = W := by ext w; simp [W]
    rw [eq]
    simp
  have upper := sum_le_sum pointwise
  rw [← mul_sum,sum_add_distrib,ident] at upper
  simp only [sum_const, nsmul_eq_mul] at upper
  have prod : S.card*T.card ≤ (2*k*W.card)*T.card := by nlinarith only [upper,lower]
  exact Nat.le_of_mul_le_mul_right prod hT.card_pos

open MvPolynomial

/-- In particular the marked anchors can determine every bivariate
    polynomial of a prescribed degree, while keeping common neighbours. -/
theorem curve_or_determining (xy : α → Fin 2 → ℝ) (T : Finset α) (S : Finset β) (k d : ℕ)
    (hT : T.Nonempty) (hS : S.Nonempty) (rows : ∀ a ∈ T, S.card ≤ k*(S.filter (R a)).card) :
    (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
       T.card < 4*k*(T.filter fun a => eval (xy a) F = 0).card) ∨
    (∃ as : List α, as.length = Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) ∧
      (∀ a ∈ as, a ∈ T) ∧
      (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
        (∀ a ∈ as, eval (xy a) F = 0) → F = 0) ∧
      ∃ W ⊆ S, S.card ≤ (2*k)*(4*k)^as.length * W.card ∧ ∀ a ∈ as, ∀ w ∈ W, R a w) := by
  classical
  let V := restrictTotalDegree (Fin 2) ℝ d
  let E (a : α) : V →ₗ[ℝ] ℝ := (aeval (xy a)).toLinearMap.comp V.subtype
  have ev (a : α) (v : V) : E a v = eval (xy a) v.val := by simp [E]
  obtain ⟨U,hUS,hs,dg⟩ := popular_points R T S k hT rows
  have hU : U.Nonempty := by
    by_contra! he
    simp [he] at hs
    exact hS.ne_empty hs
  have coeff : 2*(2*k) = 4*k := by omega
  rcases determining_anchors R T U (2*k) E hT hU dg with ⟨v,hv,cap⟩ | ⟨as,len,ht,det,W,hWU,hw,rel⟩
  · refine Or.inl ⟨v.val,fun eq => hv (Subtype.ext eq),(mem_restrictTotalDegree _ _ _).mp v.property,?_⟩
    simpa only [ev,coeff] using cap
  · refine Or.inr ⟨as,len,ht,?_,W,hWU.trans hUS,?_,rel⟩
    · intro F hF vanish
      let v : V := ⟨F,(mem_restrictTotalDegree _ _ _).mpr hF⟩
      have eq := det v (fun a ha => (ev a v).trans (vanish a ha))
      exact congrArg Subtype.val eq
    · rw [coeff] at hw
      exact hs.trans ((Nat.mul_le_mul_left _ hw).trans_eq (by rw [len]; ring))

end
end KoaOkano.MarkedIncidences
/-!
A consequence for the four-point line relation in Erdős 101. All selected
anchors lie in the marked set T. Their common neighbours lie in the ambient
set S. The two sets play different roles in the size estimates.
-/

namespace KoaOkano.MarkedFourPointLines

open EuclideanGeometry MvPolynomial Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1

def adjacent (S : Finset ℝ²) (p q : ℝ²) : Prop :=
  p ≠ q ∧ line[ℝ,p,q] ∈ linesWithPointsFor 4 (S : Set ℝ²)

/-- Each four-point line through a marked point supplies three distinct
    neighbours, and different lines through that point supply disjoint triples. -/
theorem neighbors_in_pencil {S : Finset ℝ²} {p : ℝ²} (hp : p ∈ S)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (ha : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    3*A.card ≤ (S.filter (adjacent S p)).card := by
  classical
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have dis : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM neq
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hne,h⟩ := mem_erase.mp hqL
    have m := (mem_erase.mp hqM).2
    exact neq ((line_through (ha L hL).2 (ha L hL).1 (mem_filter.mp h).2 hne.symm).symm.trans
      (line_through (ha M hM).2 (ha M hM).1 (mem_filter.mp m).2 hne.symm))
  have num (L) (hL : L ∈ A) : (others L).card = 3 := by
    dsimp [others]
    rw [card_erase_of_mem (mem_filter.mpr ⟨hp,(ha L hL).1⟩),four_points (ha L hL).2]
  have sub : A.biUnion others ⊆ S.filter (adjacent S p) := by
    intro q hq
    obtain ⟨L,hL,hq'⟩ := mem_biUnion.mp hq
    obtain ⟨hne,h⟩ := mem_erase.mp hq'
    obtain ⟨hs,hm⟩ := mem_filter.mp h
    obtain ⟨hpL,hfour⟩ := ha L hL
    exact mem_filter.mpr ⟨hs,hne.symm,(line_through hfour hpL hm hne.symm).symm ▸ hfour⟩
  have total := card_le_card sub
  rw [card_biUnion dis,Finset.sum_congr rfl (fun L hL => num L hL)] at total
  simpa [Nat.mul_comm] using total

/-- A curve or a determining marked sample with many common four-point neighbours.
    Degree d is chosen before looking at the configuration. -/
theorem marked_curve_or_anchors (S T : Finset ℝ²) (k d : ℕ)
    (hT : T.Nonempty) (hS : S.Nonempty) (sub : T ⊆ S)
    (rich : ∀ a ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), S.card ≤ k*A.card ∧
      ∀ L ∈ A, a ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      T.card < 4*k*(T.filter fun a => eval (fun i => a i) F = 0).card) ∨
    (∃ as : List ℝ², as.length = Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) ∧
      (∀ a ∈ as, a ∈ T) ∧
      (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
        (∀ a ∈ as, eval (fun i => a i) F = 0) → F = 0) ∧
      ∃ W ⊆ S, S.card ≤ (2*k)*(4*k)^as.length * W.card ∧
        ∀ a ∈ as, ∀ w ∈ W, adjacent S a w) := by
  apply KoaOkano.MarkedIncidences.curve_or_determining (adjacent S) (fun a i => a i) T S k d hT hS
  intro a ha
  obtain ⟨A,quota,lines⟩ := rich a ha
  have count := neighbors_in_pencil (sub ha) A lines
  exact quota.trans (Nat.mul_le_mul_left k (by omega))

end KoaOkano.MarkedFourPointLines

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6.H1 := by
  intro S T k d hT hS hTS rich
  exact KoaOkano.MarkedFourPointLines.marked_curve_or_anchors S T k d hT hS hTS rich
