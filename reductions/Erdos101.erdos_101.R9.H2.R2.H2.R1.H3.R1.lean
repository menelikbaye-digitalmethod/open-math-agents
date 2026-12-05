import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
A cross consists of all marked points on the row or column of its center.
A maximal disjoint packing loses at most a factor 36 in the number of centers.
After thinning this packing, each center still has many four-point lines on which
all three remaining points lie outside every selected cross. A center is an endpoint of
its four collinear points, or it is an interior point. The two residual density problems
concern blue triples on one side and blue triples straddling the center, respectively.
-/
-- Credit: @sabinad2016
namespace OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R1
open Finset
open scoped Classical

/-- One-sided blue triples. The marked endpoint lies outside the convex hull of the three
blue points on each of its retained four-point lines. -/
def H1 : Prop :=
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1 + l.2
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ P L A T : Finset (ℝ × ℝ),
    let F := fun p : ℝ × ℝ => P.filter fun q => q.1 = p.1 ∨ q.2 = p.2
    let red := A.biUnion F
    let endpoint := fun (l p : ℝ × ℝ) =>
      (∀ q ∈ P, J l q → q.1 ≤ p.1) ∨ (∀ q ∈ P, J l q → p.1 ≤ q.1)
    N ≤ P.card → A ⊆ P → T ⊆ A →
    (∀ b : ℝ, (P.filter (fun p => p.1 = b)).card ≤ 3) →
    (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
    (∀ l, (P.filter (J l)).card ≤ 4) →
    (∀ l ∈ L, (P.filter (J l)).card = 4) →
    (∀ p ∈ A, (P.filter (fun q => q.1 = p.1)).card = 3 ∧
      (P.filter (fun q => q.2 = p.2)).card = 3) →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → Disjoint (F p) (F q)) →
    (∀ p ∈ T, η * P.card ≤
      ((L.filter (fun l => J l p ∧ (∀ q ∈ red, J l q → q = p) ∧ endpoint l p)).card : ℝ)) →
    (T.card : ℝ) ≤ η * P.card

/-- Straddling blue triples. At least one blue point lies on each side of the center
on every retained line. -/
def H2 : Prop :=
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1 + l.2
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ P L A T : Finset (ℝ × ℝ),
    let F := fun p : ℝ × ℝ => P.filter fun q => q.1 = p.1 ∨ q.2 = p.2
    let red := A.biUnion F
    let endpoint := fun (l p : ℝ × ℝ) =>
      (∀ q ∈ P, J l q → q.1 ≤ p.1) ∨ (∀ q ∈ P, J l q → p.1 ≤ q.1)
    N ≤ P.card → A ⊆ P → T ⊆ A →
    (∀ b : ℝ, (P.filter (fun p => p.1 = b)).card ≤ 3) →
    (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
    (∀ l, (P.filter (J l)).card ≤ 4) →
    (∀ l ∈ L, (P.filter (J l)).card = 4) →
    (∀ p ∈ A, (P.filter (fun q => q.1 = p.1)).card = 3 ∧
      (P.filter (fun q => q.2 = p.2)).card = 3) →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → Disjoint (F p) (F q)) →
    (∀ p ∈ T, η * P.card ≤
      ((L.filter (fun l => J l p ∧ (∀ q ∈ red, J l q → q = p) ∧ ¬ endpoint l p)).card : ℝ)) →
    (T.card : ℝ) ≤ η * P.card

/-- A maximal packing covers all centers by second neighborhoods. -/
theorem packing :
  ∀ {α : Type} [DecidableEq α] (P T : Finset α) (F : α → Finset α),
    T ⊆ P → (∀ p ∈ P, p ∈ F p ∧ F p ⊆ P ∧ (F p).card ≤ 6) →
    (∀ x ∈ P, ∀ y ∈ P, y ∈ F x → x ∈ F y) →
    ∃ A ⊆ T, T.card ≤ 36*A.card ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (F x) (F y) := by
  classical
  intro α _ P T F incl bounded sym
  let separated := fun A : Finset α => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (F x) (F y)
  let packs := T.powerset.filter separated
  obtain ⟨A,hA,maximal⟩ := packs.exists_max_image Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [separated]⟩⟩
  obtain ⟨asub,asep⟩ := mem_filter.mp hA
  have aT := mem_powerset.mp asub
  refine ⟨A,aT,?_,asep⟩
  let halo := fun x => (F x).biUnion F
  have cover : T ⊆ A.biUnion halo := by
    intro t ht
    have htP := incl ht
    by_contra outside
    have dis (x) (hx : x ∈ A) : Disjoint (F t) (F x) := by
      apply disjoint_left.mpr
      intro y hty hxy
      apply outside
      have hyP := (bounded t htP).2.1 hty
      exact mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨y,hxy,sym t htP y hyP hty⟩⟩
    have notin : t ∉ A := fun h => (disjoint_left.mp (dis t h)) (bounded t htP).1 (bounded t htP).1
    have enlarged : insert t A ∈ packs := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht aT),?_⟩
      intro x hx y hy ne
      rcases mem_insert.mp hx with rfl | hxA
      · rcases mem_insert.mp hy with rfl | hyA
        · exact (ne rfl).elim
        · exact dis _ hyA
      · rcases mem_insert.mp hy with rfl | hyA
        · exact (dis _ hxA).symm
        · exact asep _ hxA _ hyA ne
    have impossible := maximal _ enlarged
    rw [card_insert_of_notMem notin] at impossible
    omega
  have halo_size (x) (hx : x ∈ A) : (halo x).card ≤ 36 := by
    have hxP := incl (aT hx)
    have bound := card_biUnion_le_card_mul (F x) F 6 (fun y hy => (bounded y ((bounded x hxP).2.1 hy)).2.2)
    change ((F x).biUnion F).card ≤ 36
    exact bound.trans (Nat.mul_le_mul_right 6 (bounded x hxP).2.2)
  have final := (card_le_card cover).trans (card_biUnion_le_card_mul A halo 36 halo_size)
  simpa [Nat.mul_comm] using final

/-- All contaminated lines through a center inject into the remaining red points. -/
theorem pencil (L red : Finset (ℝ × ℝ)) (p : ℝ × ℝ) :
    let J := fun (l q : ℝ × ℝ) => q.2 = l.1*q.1 + l.2
    (L.filter (fun l => J l p)).card ≤
      (L.filter (fun l => J l p ∧ ∀ q ∈ red, J l q → q = p)).card + red.card := by
  classical
  let J := fun (l q : ℝ × ℝ) => q.2 = l.1*q.1 + l.2
  let slope := fun q : ℝ × ℝ => (q.2-p.2) / (q.1-p.1)
  let join := fun q => (slope q, p.2 - slope q*p.1)
  let clean := L.filter (fun l => J l p ∧ ∀ q ∈ red, J l q → q = p)
  have cover : L.filter (fun l => J l p) ⊆ clean ∪ red.image join := by
    intro l hl
    obtain ⟨hlL,hp⟩ := mem_filter.mp hl
    by_cases good : ∀ q ∈ red, J l q → q = p
    · exact mem_union_left _ (mem_filter.mpr ⟨hlL,hp,good⟩)
    · push Not at good
      obtain ⟨q,hq,hline,ne⟩ := good
      change p.2 = l.1*p.1 + l.2 at hp
      change q.2 = l.1*q.1 + l.2 at hline
      have diff : q.1 ≠ p.1 := fun e => ne (Prod.ext e (by simpa [e,hp] using hline))
      have m : slope q = l.1 := by
        apply (div_eq_iff (sub_ne_zero.mpr diff)).mpr
        rw [hline,hp]
        ring
      apply mem_union_right _ (mem_image.mpr ⟨q,hq,?_⟩)
      apply Prod.ext m
      change p.2 - slope q * p.1 = l.2
      rw [m,hp]
      ring
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))


/-- Disjoint crosses with clean blue triples suffice for the unrestricted question. -/
theorem reduce_to_clean (sparse : let J := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1 + l.2
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ P L A : Finset (ℝ × ℝ),
    let F := fun p : ℝ × ℝ => P.filter fun q => q.1 = p.1 ∨ q.2 = p.2
    let red := A.biUnion F
    N ≤ P.card → A ⊆ P →
    (∀ b : ℝ, (P.filter (fun p => p.1 = b)).card ≤ 3) →
    (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
    (∀ l, (P.filter (J l)).card ≤ 4) →
    (∀ l ∈ L, (P.filter (J l)).card = 4) →
    (∀ p ∈ A, (P.filter (fun q => q.1 = p.1)).card = 3 ∧
      (P.filter (fun q => q.2 = p.2)).card = 3) →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → Disjoint (F p) (F q)) →
    (∀ p ∈ A, η * P.card ≤
      ((L.filter (fun l => J l p ∧ ∀ q ∈ red, J l q → q = p)).card : ℝ)) →
    (A.card : ℝ) ≤ η * P.card) :
    OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1.H3 := by
  classical
  intro a ha
  let eta := a / 200
  have ep : 0 < eta := by dsimp [eta]; positivity
  obtain ⟨N,hsparse⟩ := sparse eta ep
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / eta)
  refine ⟨max N M,?_⟩
  intro P L T large sub cols rows graphs four rich
  by_contra! dense
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1 + l.2
  let F := fun p : ℝ × ℝ => P.filter fun q => q.1 = p.1 ∨ q.2 = p.2
  have finfo (p) (hp : p ∈ P) : p ∈ F p ∧ F p ⊆ P ∧ (F p).card ≤ 6 := by
    refine ⟨mem_filter.mpr ⟨hp,Or.inl rfl⟩,filter_subset ..,?_⟩
    have split : F p = (P.filter (fun q => q.1=p.1)) ∪ (P.filter (fun q => q.2=p.2)) := by
      ext q
      simp [F,and_or_left]
    rw [split]
    exact (card_union_le ..).trans (Nat.add_le_add (cols _) (rows _))
  obtain ⟨U,uT,uSize,sep⟩ := packing P T F sub finfo (by
    intro x hx y hy he
    obtain ⟨_,he⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hx,he.imp Eq.symm Eq.symm⟩)
  have largeM : (M : ℝ) ≤ P.card := by exact_mod_cast (le_max_right N M).trans large
  have enough : 1 < eta * P.card := by
    have h := (div_lt_iff₀ ep).mp (hM.trans_le largeM)
    linarith
  let k := ⌊2 * eta * P.card⌋₊
  have upper : (k : ℝ) ≤ 2 * eta * P.card := Nat.floor_le (by positivity)
  have lower : 2 * eta * P.card < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have ua : (T.card : ℝ) ≤ 36 * U.card := by exact_mod_cast uSize
  have eta200 : 200*eta = a := by dsimp [eta]; ring
  have d : 200*(eta * P.card) < T.card := by nlinarith only [dense,congrArg (fun x : ℝ => x * P.card) eta200]
  have fit : k ≤ U.card := by
    exact_mod_cast (show (k : ℝ) ≤ U.card by linarith)
  obtain ⟨A,aU,ak⟩ := exists_subset_card_eq fit
  have aT : A ⊆ T := fun _ hx => uT (aU hx)
  have bound (p) (hp : p ∈ A) : (F p).card ≤ 6 := (finfo p (sub (aT hp))).2.2
  have rednat := card_biUnion_le_card_mul A F 6 bound
  have redsize : ((A.biUnion F).card : ℝ) ≤ (A.card : ℝ)*6 := by exact_mod_cast rednat
  have small := hsparse P L A ((le_max_left ..).trans large) (fun _ hp => sub (aT hp))
    cols rows graphs four (fun p hp => ⟨(rich p (aT hp)).1,(rich p (aT hp)).2.1⟩)
    (fun x hx y hy => sep x (aU hx) y (aU hy)) (by
      intro p hp
      have keep := pencil L (A.biUnion F) p
      change (L.filter (fun l => J l p)).card ≤
        (L.filter (fun l => J l p ∧ ∀ q ∈ A.biUnion F, J l q → q = p)).card + _ at keep
      have keepR : ((L.filter (fun l => J l p)).card : ℝ) ≤
        (L.filter (fun l => J l p ∧ ∀ q ∈ A.biUnion F, J l q → q = p)).card + ((A.biUnion F).card : ℝ) := by exact_mod_cast keep
      have degree := (rich p (aT hp)).2.2
      change a * P.card ≤ ((L.filter (fun l => J l p)).card : ℝ) at degree
      change eta * P.card ≤ ((L.filter (fun l => J l p ∧ ∀ q ∈ A.biUnion F, J l q → q = p)).card : ℝ)
      rw [ak] at redsize
      have fact : a * P.card = 200 * (eta * P.card) := by rw [← eta200]; ring
      rw [fact] at degree
      linarith)
  rw [ak] at small
  linarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1.H3 := by
  classical
  intro ends mids
  apply reduce_to_clean
  dsimp only
  intro eta ep
  let b := eta / 2
  have bp : 0 < b := by dsimp [b]; positivity
  obtain ⟨N,hN⟩ := ends b bp
  obtain ⟨M,hM⟩ := mids b bp
  refine ⟨max N M,?_⟩
  intro P L A large sub cols rows graphs four triples sep rich
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1 + l.2
  let F := fun p : ℝ × ℝ => P.filter fun q => q.1 = p.1 ∨ q.2 = p.2
  let red := A.biUnion F
  let good := fun (l p : ℝ × ℝ) => J l p ∧ ∀ q ∈ red, J l q → q = p
  let endpoint := fun (l p : ℝ × ℝ) =>
    (∀ q ∈ P, J l q → q.1 ≤ p.1) ∨ (∀ q ∈ P, J l q → p.1 ≤ q.1)
  let E := fun p => L.filter (fun l => J l p ∧ (∀ q ∈ red, J l q → q = p) ∧ endpoint l p)
  let I := fun p => L.filter (fun l => J l p ∧ (∀ q ∈ red, J l q → q = p) ∧ ¬ endpoint l p)
  let many := fun p => b * P.card ≤ ((E p).card : ℝ)
  have left := hN P L A (A.filter many) ((le_max_left ..).trans large) sub (filter_subset ..)
    cols rows graphs four triples sep (fun p hp => (mem_filter.mp hp).2)
  have right := hM P L A (A.filter (fun p => ¬ many p)) ((le_max_right ..).trans large) sub
    (filter_subset ..) cols rows graphs four triples sep (by
      intro p hp
      obtain ⟨hpA,hs⟩ := mem_filter.mp hp
      have all := rich p hpA
      change eta * P.card ≤ ((L.filter (fun l => good l p)).card : ℝ) at all
      have parts : (E p).card + (I p).card = (L.filter (fun l => good l p)).card := by
        have h := card_filter_add_card_filter_not (s := L.filter (fun l => good l p)) (p := fun l => endpoint l p)
        simpa only [E,I,filter_filter,good,and_assoc] using h
      have count : ((E p).card : ℝ) + ((I p).card : ℝ) = ((L.filter (fun l => good l p)).card : ℝ) := by
        exact_mod_cast parts
      change ¬ b * P.card ≤ ((E p).card : ℝ) at hs
      change b * P.card ≤ ((I p).card : ℝ)
      have fact : eta * P.card = 2 * (b * P.card) := by dsimp [b]; ring
      linarith)
  have partition := card_filter_add_card_filter_not (s := A) (p := many)
  have count : ((A.filter many).card : ℝ) + ((A.filter (fun p => ¬ many p)).card : ℝ) = A.card := by
    exact_mod_cast partition
  have fact : eta * P.card = 2 * (b * P.card) := by dsimp [b]; ring
  linarith

end OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R1
