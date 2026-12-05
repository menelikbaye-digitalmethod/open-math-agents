import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4
-- Credit: @deetilya

/-! Normalize the four shared-triple eight- and nine-pair layouts across heavy, exterior, one-secant, and triple-secant lines, then split by pattern. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

open Finset
open scoped BigOperators

private abbrev Columns (n : Nat) := Fin n → Finset (Fin 6)

private def shared {n : Nat} (C : Columns n) : Finset (Fin n) :=
  univ.filter fun p => 2 ≤ (C p).card

private def layoutOf {n : Nat} (C : Columns n) : Finset (Finset (Fin 6)) :=
  (shared C).image C

private def fiber {n : Nat} (C : Columns n) (s : Finset (Fin 6)) : Finset (Fin n) :=
  univ.filter fun p => C p = s

private lemma mem_fiber {n : Nat} (C : Columns n) (s : Finset (Fin 6)) (p : Fin n) :
    p ∈ fiber C s ↔ C p = s := by simp [fiber]

private lemma injective_shared {n : Nat} (C : Columns n)
    (overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1) :
    (shared C : Set (Fin n)).InjOn C := by
  intro p hp q hq same
  by_contra different
  have small := overlap p q different
  rw [same, Finset.inter_self] at small
  have many := (mem_filter.mp (mem_coe.mp hq)).2
  omega

private lemma high_fiber {n : Nat} (C : Columns n)
    (overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (s : Finset (Fin 6)) (many : 2 ≤ s.card) :
    (fiber C s).card = if s ∈ layoutOf C then 1 else 0 := by
  by_cases yes : s ∈ layoutOf C
  · rw [if_pos yes]
    obtain ⟨p, hp, eq⟩ := mem_image.mp yes
    apply card_eq_one.mpr
    refine ⟨p, ?_⟩
    ext q
    rw [mem_fiber, mem_singleton]
    constructor
    · intro hs
      have hq : q ∈ shared C := mem_filter.mpr ⟨mem_univ _, hs.symm ▸ many⟩
      exact injective_shared C overlap hq hp (hs.trans eq.symm)
    · rintro rfl
      exact eq
  · rw [if_neg yes]
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro p hp
    have hs := (mem_fiber C s p).mp hp
    have here : p ∈ shared C := mem_filter.mpr ⟨mem_univ _, hs.symm ▸ many⟩
    exact yes (hs ▸ mem_image_of_mem C here)

private lemma single_fiber {n : Nat} (C : Columns n)
    (overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (a : Fin 6) :
    (fiber C {a}).card + ((layoutOf C).filter fun s => a ∈ s).card =
      (univ.filter fun p => a ∈ C p).card := by
  let high := (shared C).filter fun p => a ∈ C p
  have image_high : high.image C = (layoutOf C).filter fun s => a ∈ s := by
    ext s
    constructor
    · rintro hs
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
      obtain ⟨sharedp, one⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_image_of_mem _ sharedp, one⟩
    · rintro hs
      obtain ⟨in_layout, one⟩ := mem_filter.mp hs
      obtain ⟨p, hp, rfl⟩ := mem_image.mp in_layout
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, one⟩, rfl⟩
  have inj : (high : Set (Fin n)).InjOn C := fun p hp q hq same =>
    injective_shared C overlap (filter_subset _ _ hp) (filter_subset _ _ hq) same
  have high_count := card_image_of_injOn inj
  rw [image_high] at high_count
  have apart : Disjoint (fiber C {a}) high := by
    rw [disjoint_left]
    intro p hf hp
    have hs := (mem_fiber C {a} p).mp hf
    have many := (mem_filter.mp ((mem_filter.mp hp).1)).2
    rw [hs, card_singleton] at many
    omega
  have cover : fiber C {a} ∪ high = univ.filter fun p => a ∈ C p := by
    ext p
    rw [mem_union, mem_fiber]
    have hit : p ∈ (univ.filter fun p => a ∈ C p) ↔ a ∈ C p := by simp
    rw [hit]
    constructor
    · rintro (one | above)
      · rw [one]; simp
      · exact (mem_filter.mp above).2
    · intro on_a
      by_cases many : 2 ≤ (C p).card
      · exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ p, many⟩, on_a⟩)
      · apply Or.inl
        symm
        apply eq_of_subset_of_card_le (singleton_subset_iff.mpr on_a)
        rw [card_singleton]
        omega
  rw [high_count, ← card_union_of_disjoint apart, cover]

private lemma sum_fibers {n : Nat} (C : Columns n) :
    (∑ s : Finset (Fin 6), (fiber C s).card) = n := by
  calc
    _ = ∑ s : Finset (Fin 6), ∑ p : Fin n, if C p = s then (1 : Nat) else 0 := by
      apply sum_congr rfl
      intro s _
      rw [← sum_filter]
      simp [fiber]
    _ = ∑ p : Fin n, ∑ s : Finset (Fin 6), if C p = s then (1 : Nat) else 0 := sum_comm
    _ = n := by simp [eq_comm]

private theorem relabel_columns {n k : Nat} (C D : Columns n)
    (c_overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (d_overlap : ∀ p q, p ≠ q → (D p ∩ D q).card ≤ 1)
    (c_row : ∀ a, (univ.filter fun p => a ∈ C p).card = k)
    (d_row : ∀ a, (univ.filter fun p => a ∈ D p).card = k)
    (same : layoutOf C = layoutOf D) :
    ∃ e : Equiv.Perm (Fin n), ∀ p, D (e p) = C p := by
  classical
  have counts_ne (s : Finset (Fin 6)) (nonzero : s ≠ ∅) : (fiber C s).card = (fiber D s).card := by
    by_cases large : 2 ≤ s.card
    · rw [high_fiber C c_overlap s large, high_fiber D d_overlap s large, same]
    · have pos : 0 < s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr nonzero)
      obtain ⟨a, rfl⟩ := card_eq_one.mp (by omega : s.card = 1)
      have left := single_fiber C c_overlap a
      have right := single_fiber D d_overlap a
      rw [same, c_row] at left
      rw [d_row] at right
      omega
  have all_counts (s : Finset (Fin 6)) : (fiber C s).card = (fiber D s).card := by
    by_cases zero : s = ∅
    · subst s
      let nonempty := (univ : Finset (Finset (Fin 6))).erase ∅
      have agree : (∑ s ∈ nonempty, (fiber C s).card) = ∑ s ∈ nonempty, (fiber D s).card :=
        sum_congr rfl fun s hs => counts_ne s (ne_of_mem_erase hs)
      have hc := sum_erase_add univ (fun s => (fiber C s).card) (mem_univ ∅)
      have hd := sum_erase_add univ (fun s => (fiber D s).card) (mem_univ ∅)
      rw [sum_fibers] at hc hd
      change (∑ s ∈ nonempty, (fiber C s).card) + (fiber C ∅).card = n at hc
      change (∑ s ∈ nonempty, (fiber D s).card) + (fiber D ∅).card = n at hd
      omega
    · exact counts_ne s zero
  let match_card (s : Finset (Fin 6)) : Fintype.card ↥(fiber C s) = Fintype.card ↥(fiber D s) := by
    rw [Fintype.card_coe, Fintype.card_coe, all_counts]
  let fibers (s : Finset (Fin 6)) : ↥(fiber C s) ≃ ↥(fiber D s) :=
    Fintype.equivOfCardEq (match_card s)
  let as_fiber (W : Columns n) (s : Finset (Fin 6)) : {p // W p = s} ≃ ↥(fiber W s) :=
    Equiv.subtypeEquivProp (funext fun p => propext (mem_fiber W s p).symm)
  let mapped (s : Finset (Fin 6)) : {p // C p = s} ≃ {p // D p = s} :=
    ((as_fiber C s).trans (fibers s)).trans (as_fiber D s).symm
  let e : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv C).symm.trans
      ((Equiv.sigmaCongrRight mapped).trans (Equiv.sigmaFiberEquiv D))
  exact ⟨e, fun p => (mapped (C p) ⟨p, rfl⟩).property⟩

private def moveRows (C : Columns 19) (e : Equiv.Perm (Fin 6)) : Columns 19 :=
  fun p => (C p).map e.toEmbedding

private lemma row_bounds_after_permutation (C : Columns 19)
    (rows : ∀ a, (univ.filter fun p => a ∈ C p).card = 5)
    (e : Equiv.Perm (Fin 6)) (a : Fin 6) :
    (univ.filter fun p => a ∈ moveRows C e p).card = 5 := by
  have same : (univ.filter fun p => a ∈ moveRows C e p) =
      univ.filter fun p => e.symm a ∈ C p := by
    ext p
    simp only [moveRows, mem_filter, mem_map_equiv]
  rw [same, rows]

private lemma overlap_after_permutation (C : Columns 19)
    (pairwise : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (e : Equiv.Perm (Fin 6)) (p q : Fin 19) (ne : p ≠ q) :
    (moveRows C e p ∩ moveRows C e q).card ≤ 1 := by
  have same : moveRows C e p ∩ moveRows C e q = (C p ∩ C q).map e.toEmbedding := by
    ext a
    simp only [moveRows, mem_inter, mem_map_equiv]
  rw [same, card_map]
  exact pairwise p q ne

private lemma layout_after_permutation (C : Columns 19) (e : Equiv.Perm (Fin 6)) :
    layoutOf (moveRows C e) = (layoutOf C).image (Finset.map e.toEmbedding) := by
  have same : shared (moveRows C e) = shared C := by
    ext p
    simp only [shared, mem_filter, moveRows, card_map]
  unfold layoutOf
  rw [same, image_image]
  rfl

private def mask (s : Finset (Fin 6)) : Nat := ∑ a ∈ s, 2 ^ a.val

private def decode (n : Nat) : Finset (Fin 6) := univ.filter fun a => n.testBit a.val

set_option maxRecDepth 4096 in
private theorem decode_mask : ∀ s, decode (mask s) = s := by decide +kernel

private def dMasks : List (List Nat) :=
  [[3,5,6,9,10,17,20,24,44,50,1,2,4,8,16,32,32,32,0],[3,5,6,9,10,17,20,33,44,50,2,4,8,8,16,16,32,32,0],[3,5,6,9,10,17,28,36,40,50,1,2,4,8,16,16,32,32,0],[3,5,6,9,10,17,20,24,33,44,50,2,4,8,16,32,32,0,0]]

private def canonical (i : Fin 4) (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a : Fin 6 => ((dMasks[i.val]!)[p.val]!).testBit a.val

private def patterns : List (List Nat) :=
  [[3,5,6,9,10,17,20,24,44,50],[3,5,6,9,10,17,20,33,44,50],[3,5,6,9,10,17,28,36,40,50],[3,5,6,9,10,17,20,24,33,44,50]]

set_option maxRecDepth 4096 in
private theorem canonical_rows (i : Fin 4) :
    ∀ a : Fin 6, (univ.filter fun p => a ∈ canonical i p).card = 5 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem canonical_overlap (i : Fin 4) :
    ∀ p q : Fin 19, p ≠ q → (canonical i p ∩ canonical i q).card ≤ 1 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem canonical_masks (i : Fin 4) :
    (layoutOf (canonical i)).image mask = (patterns[i.val]!).toFinset := by
  fin_cases i <;> decide +kernel

private theorem match_columns (C : Columns 19) (e : Equiv.Perm (Fin 6)) (i : Fin 4)
    (rows : ∀ a, (univ.filter fun p => a ∈ C p).card = 5)
    (overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (coded : (layoutOf C).image (fun X => mask (X.map e.toEmbedding)) =
      (patterns[i.val]!).toFinset) :
    ∃ π : Equiv.Perm (Fin 19), ∀ p, (C (π p)).map e.toEmbedding = canonical i p := by
  have images : (layoutOf (moveRows C e)).image mask = (layoutOf (canonical i)).image mask := by
    rw [layout_after_permutation, image_image, canonical_masks]
    exact coded
  have same : layoutOf (moveRows C e) = layoutOf (canonical i) := by
    have recover (s : Finset (Finset (Fin 6))) : (s.image mask).image decode = s := by
      rw [image_image]
      calc
        _ = s.image id := image_congr (fun a _ => decode_mask a)
        _ = s := image_id
    simpa only [recover] using congrArg (Finset.image decode) images
  obtain ⟨π, matched⟩ := relabel_columns (moveRows C e) (canonical i)
    (overlap_after_permutation C overlap e) (canonical_overlap i)
    (row_bounds_after_permutation C rows e) (canonical_rows i) same
  exact ⟨π.symm, fun p => by simpa only [Equiv.apply_symm_apply, moveRows] using (matched (π.symm p)).symm⟩

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Incidence := Rows → Points → Bool

private def heavyInside (M : Incidence) (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) (.inl p) = true

private def heavyOutside (M : Incidence) (q : Fin 92) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) (.inr q) = true

private def mediumDegree (M : Incidence) (p : Points) : Nat :=
  (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card

private def Valid (M : Incidence) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, mediumDegree M (.inl p) + 2 * (heavyInside M p).card = 9) ∧
  (∀ p : Fin 92, mediumDegree M (.inr p) + 2 * (heavyOutside M p).card = 4)

private def relabel (M : Incidence) (e : Equiv.Perm (Fin 6)) (f : Equiv.Perm (Fin 37))
    (r : Equiv.Perm (Fin 68)) (π : Equiv.Perm (Fin 19)) (ε : Equiv.Perm (Fin 92)) : Incidence :=
  fun l p => M (Equiv.sumCongr e (Equiv.sumCongr f r) l) (Equiv.sumCongr π ε p)

private lemma card_relabel {α : Type} [Fintype α] (e : Equiv.Perm α)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun x => P (e x)).card = (univ.filter P).card := by
  have mapped := filter_map (s := univ) (p := P) (f := e.toEmbedding)
  rw [map_univ_equiv] at mapped
  rw [mapped, card_map]
  rfl

private lemma unique_relabel {α : Type} (e : Equiv.Perm α) {P : α → Prop}
    (h : ∃! x, P x) : ∃! x, P (e x) := by
  obtain ⟨x, hx, hu⟩ := h
  refine ⟨e.symm x, by simpa only [Equiv.apply_symm_apply] using hx, ?_⟩
  intro y hy
  apply e.injective
  simpa only [Equiv.apply_symm_apply] using hu (e y) hy

private theorem relabel_valid {M : Incidence} (h : Valid M)
    (e : Equiv.Perm (Fin 6)) (f : Equiv.Perm (Fin 37)) (r : Equiv.Perm (Fin 68))
    (π : Equiv.Perm (Fin 19)) (ε : Equiv.Perm (Fin 92)) :
    Valid (relabel M e f r π ε) := by
  rcases h with ⟨rows, cols, rowPairs, colPairs, five, three, one, inside, outside⟩
  let row := Equiv.sumCongr e (Equiv.sumCongr f r)
  let col := Equiv.sumCongr π ε
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; exact (card_relabel col (fun p => M (row l) p = true)).trans (rows (row l))
  · intro p; exact (card_relabel row (fun l => M l (col p) = true)).trans (cols (col p))
  · intro l m ne; exact unique_relabel col (rowPairs (row l) (row m) (row.injective.ne ne))
  · intro p q ne; exact unique_relabel row (colPairs (col p) (col q) (col.injective.ne ne))
  · intro a; exact (card_relabel π (fun p => M (.inl (e a)) (.inl p) = true)).trans (five (e a))
  · intro b; exact (card_relabel π (fun p => M (.inr (.inl (f b))) (.inl p) = true)).trans (three (f b))
  · intro c; exact (card_relabel π (fun p => M (.inr (.inr (r c))) (.inl p) = true)).trans (one (r c))
  · intro p
    have hB : mediumDegree (relabel M e f r π ε) (.inl p) = mediumDegree M (.inl (π p)) :=
      card_relabel f (fun b => M (.inr (.inl b)) (.inl (π p)) = true)
    have hA : (heavyInside (relabel M e f r π ε) p).card = (heavyInside M (π p)).card :=
      card_relabel e (fun a => M (.inl a) (.inl (π p)) = true)
    rw [hB, hA]
    exact inside (π p)
  · intro q
    have hB : mediumDegree (relabel M e f r π ε) (.inr q) = mediumDegree M (.inr (ε q)) :=
      card_relabel f (fun b => M (.inr (.inl b)) (.inr (ε q)) = true)
    have hA : (heavyOutside (relabel M e f r π ε) q).card = (heavyOutside M (ε q)).card :=
      card_relabel e (fun a => M (.inl a) (.inr (ε q)) = true)
    rw [hB, hA]
    exact outside (ε q)

private theorem heavyInside_relabel {M : Incidence} (e : Equiv.Perm (Fin 6))
    (f : Equiv.Perm (Fin 37)) (r : Equiv.Perm (Fin 68)) (π : Equiv.Perm (Fin 19))
    (ε : Equiv.Perm (Fin 92)) (p : Fin 19) :
    heavyInside (relabel M e.symm f r π ε) p = (heavyInside M (π p)).map e.toEmbedding := by
  ext a
  rw [mem_map_equiv]
  simp only [heavyInside, relabel, mem_filter, mem_univ, true_and, Equiv.sumCongr_apply, Sum.map_inl]

private theorem column_overlap {M : Incidence} (h : Valid M) :
    ∀ p q : Fin 19, p ≠ q → (heavyInside M p ∩ heavyInside M q).card ≤ 1 := by
  intro p q ne
  apply card_le_one.mpr
  intro a ha b hb
  have hits (x : Fin 6) (hx : x ∈ heavyInside M p ∩ heavyInside M q) :
      M (.inl x) (.inl p) = true ∧ M (.inl x) (.inl q) = true := by
    obtain ⟨hp, hq⟩ := mem_inter.mp hx
    exact ⟨(mem_filter.mp hp).2, (mem_filter.mp hq).2⟩
  have unique := h.2.2.2.1 (.inl p) (.inl q) (Sum.inl_injective.ne ne)
  exact Sum.inl.inj (unique.unique (hits a ha) (hits b hb))

private lemma card_filter_sum {X Y : Type} [Fintype X] [Fintype Y]
    (P : X ⊕ Y → Prop) [DecidablePred P] :
    (univ.filter P).card = (univ.filter fun x => P (.inl x)).card +
      (univ.filter fun y => P (.inr y)).card := by
  have parts : univ.filter P = (univ.filter fun x => P (.inl x)).disjSum
      (univ.filter fun y => P (.inr y)) := by
    ext l
    cases l <;> simp [mem_filter]
  rw [parts, card_disjSum]

private theorem exterior_layout (C : Columns 19) (D : Columns 92)
    (maxTwo : ∀ q, (D q).card ≤ 2)
    (rowMeet : ∀ a b : Fin 6, a ≠ b → ∃! x : Fin 19 ⊕ Fin 92,
      Sum.elim (fun p => a ∈ C p ∧ b ∈ C p) (fun q => a ∈ D q ∧ b ∈ D q) x) :
    layoutOf D = ((univ : Finset (Fin 6)).powersetCard 2).filter
      (fun T => ∀ p : Fin 19, ¬ T ⊆ C p) := by
  ext T
  constructor
  · intro on
    obtain ⟨q, hq, rfl⟩ := mem_image.mp on
    have isPair : (D q).card = 2 := le_antisymm (maxTwo q) (mem_filter.mp hq).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, isPair⟩, ?_⟩
    intro p cover
    obtain ⟨a, b, diff, form⟩ := card_eq_two.mp isPair
    have in_a : a ∈ D q := form ▸ mem_insert_self _ _
    have in_b : b ∈ D q := form ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨_, _, only⟩ := rowMeet a b diff
    have same := (only (.inl p) ⟨cover in_a, cover in_b⟩).trans (only (.inr q) ⟨in_a, in_b⟩).symm
    cases same
  · intro on
    obtain ⟨allowed, noAlready⟩ := mem_filter.mp on
    have pair := (mem_powersetCard.mp allowed).2
    obtain ⟨a, b, diff, rfl⟩ := card_eq_two.mp pair
    obtain ⟨point, seen, _⟩ := rowMeet a b diff
    cases point with
    | inl p =>
      exact False.elim (noAlready p (insert_subset_iff.mpr
        ⟨seen.1, singleton_subset_iff.mpr seen.2⟩))
    | inr q =>
      have inside : {a, b} ⊆ D q := insert_subset_iff.mpr
        ⟨seen.1, singleton_subset_iff.mpr seen.2⟩
      have exactPair : {a, b} = D q := eq_of_subset_of_card_le inside ((maxTwo q).trans_eq pair.symm)
      exact mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, by
        rw [← exactPair, pair]⟩, exactPair.symm⟩

private theorem exterior_relabel (C : Columns 19) (D E : Columns 92)
    (maxTwo : ∀ q, (D q).card ≤ 2)
    (rowMeet : ∀ a b : Fin 6, a ≠ b → ∃! x : Fin 19 ⊕ Fin 92,
      Sum.elim (fun p => a ∈ C p ∧ b ∈ C p) (fun q => a ∈ D q ∧ b ∈ D q) x)
    (d_overlap : ∀ p q, p ≠ q → (D p ∩ D q).card ≤ 1)
    (e_overlap : ∀ p q, p ≠ q → (E p ∩ E q).card ≤ 1)
    (d_row : ∀ a, (univ.filter fun p => a ∈ D p).card = 6)
    (e_row : ∀ a, (univ.filter fun p => a ∈ E p).card = 6)
    (chosen : layoutOf E = ((univ : Finset (Fin 6)).powersetCard 2).filter
      (fun T => ∀ p : Fin 19, ¬ T ⊆ C p)) :
    ∃ e : Equiv.Perm (Fin 92), ∀ p, D (e p) = E p := by
  obtain ⟨e, aligned⟩ := relabel_columns D E d_overlap e_overlap d_row e_row
    ((exterior_layout C D maxTwo rowMeet).trans chosen.symm)
  exact ⟨e.symm, fun p => by simpa only [Equiv.apply_symm_apply] using (aligned (e.symm p)).symm⟩

private theorem align_colors {n k : Nat} (f g : Fin n → Fin k)
    (counts : ∀ a, (univ.filter fun i => f i = a).card =
      (univ.filter fun i => g i = a).card) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, f (e i) = g i := by
  classical
  let fFib (h : Fin n → Fin k) (a : Fin k) : {i // h i = a} ≃ ↥(univ.filter fun i => h i = a) :=
    Equiv.subtypeEquivProp (funext fun i => propext (by simp))
  let matched (a : Fin k) : {i // g i = a} ≃ {i // f i = a} :=
    (fFib g a).trans ((Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe, counts])).trans (fFib f a).symm)
  let e := (Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight matched).trans (Equiv.sigmaFiberEquiv f))
  exact ⟨e, fun i => (matched (g i) ⟨i, rfl⟩).property⟩

private theorem normalize_one_hits {n k : Nat} (M : Fin n → Fin k → Bool)
    (g : Fin n → Fin k)
    (one : ∀ i, (univ.filter fun a => M i a = true).card = 1)
    (counts : ∀ a, (univ.filter fun i => M i a = true).card =
      (univ.filter fun i => g i = a).card) :
    ∃ e : Equiv.Perm (Fin n), ∀ i a, M (e i) a = decide (g i = a) := by
  classical
  let f (i : Fin n) := (card_eq_one.mp (one i)).choose
  have chosen (i : Fin n) : (univ.filter fun a => M i a = true) = {f i} :=
    (card_eq_one.mp (one i)).choose_spec
  have hit (i : Fin n) (a : Fin k) : M i a = true ↔ f i = a := by
    have share : a ∈ univ.filter (fun a => M i a = true) ↔ M i a = true := by simp
    rw [← share, chosen, mem_singleton, eq_comm]
  have together (a : Fin k) : (univ.filter fun i => f i = a).card =
      (univ.filter fun i => g i = a).card := by
    have same : (univ.filter fun i => f i = a) = (univ.filter fun i => M i a = true) := by
      ext i; simp only [mem_filter, hit]
    rw [same, counts]
  obtain ⟨e, h⟩ := align_colors f g together
  refine ⟨e, fun i a => Bool.eq_iff_iff.mpr ?_⟩
  simp only [hit, h, decide_eq_true_eq]

private theorem reorder_outer_matrices (M : Incidence)
    (E : Columns 92) (g : Fin 68 → Fin 19)
    (h : Valid M)
    (eOverlap : ∀ p q, p ≠ q → (E p ∩ E q).card ≤ 1)
    (eSizes : ∀ a, (univ.filter fun p => a ∈ E p).card = 6)
    (eForm : layoutOf E = ((univ : Finset (Fin 6)).powersetCard 2).filter
      (fun T => ∀ p : Fin 19, ¬ T ⊆ heavyInside M p))
    (gSizes : ∀ p, (univ.filter fun c => g c = p).card = (heavyInside M p).card + 2) :
    ∃ (ε : Equiv.Perm (Fin 92)) (ρ : Equiv.Perm (Fin 68)),
      (∀ q, heavyOutside M (ε q) = E q) ∧
      (∀ c p, M (.inr (.inr (ρ c))) (.inl p) = decide (g c = p)) := by
  rcases h with ⟨rows, cols, rowPairs, colPairs, five, _, one, inner, outer⟩
  have maxTwo (q : Fin 92) : (heavyOutside M q).card ≤ 2 := by
    have hq := outer q; omega
  have heavyMeet (a b : Fin 6) (ne : a ≠ b) : ∃! x : Points, Sum.elim
      (fun p => a ∈ heavyInside M p ∧ b ∈ heavyInside M p)
      (fun q => a ∈ heavyOutside M q ∧ b ∈ heavyOutside M q) x := by
    have form (x : Points) : Sum.elim
        (fun p => a ∈ heavyInside M p ∧ b ∈ heavyInside M p)
        (fun q => a ∈ heavyOutside M q ∧ b ∈ heavyOutside M q) x ↔
        M (.inl a) x = true ∧ M (.inl b) x = true := by
      cases x <;> simp [heavyInside, heavyOutside]
    simp_rw [form]
    exact rowPairs (.inl a) (.inl b) (fun eq => ne (Sum.inl.inj eq))
  have extOverlap (p q : Fin 92) (ne : p ≠ q) : (heavyOutside M p ∩ heavyOutside M q).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have both (c : Fin 6) (hc : c ∈ heavyOutside M p ∩ heavyOutside M q) :
        M (.inl c) (.inr p) = true ∧ M (.inl c) (.inr q) = true := by
      simpa [heavyOutside] using hc
    obtain ⟨_, _, unique⟩ := colPairs (.inr p) (.inr q) (fun eq => ne (Sum.inr.inj eq))
    exact Sum.inl.inj ((unique (.inl a) (both a ha)).trans (unique (.inl b) (both b hb)).symm)
  have outsideSix (a : Fin 6) : (univ.filter fun q => a ∈ heavyOutside M q).card = 6 := by
    have total := rows (.inl a)
    rw [card_filter_sum, five a] at total
    simpa [heavyOutside] using
      (show (univ.filter fun q : Fin 92 => M (.inl a) (.inr q) = true).card = 6 by omega)
  have shortLabels (p : Fin 19) :
      (univ.filter fun c : Fin 68 => M (.inr (.inr c)) (.inl p) = true).card =
        (univ.filter fun c => g c = p).card := by
    rw [gSizes]
    have total := cols (.inl p)
    rw [card_filter_sum] at total
    have split : (univ.filter fun d : Fin 37 ⊕ Fin 68 => M (.inr d) (.inl p) = true).card =
        mediumDegree M (.inl p) +
          (univ.filter fun c : Fin 68 => M (.inr (.inr c)) (.inl p) = true).card :=
      card_filter_sum (fun d => M (.inr d) (.inl p) = true)
    rw [split] at total
    have balanced := inner p
    dsimp only [heavyInside, mediumDegree] at *
    omega
  obtain ⟨ε, extForm⟩ := exterior_relabel (heavyInside M) (heavyOutside M) E
    maxTwo heavyMeet extOverlap eOverlap outsideSix eSizes eForm
  obtain ⟨ρ, oneForm⟩ := normalize_one_hits (fun c p => M (.inr (.inr c)) (.inl p)) g one shortLabels
  exact ⟨ε, ρ, extForm, oneForm⟩

private def extMissing : List (List Nat) :=
  [[33],[24],[33],[]]

private def extCounts : List (List Nat) :=
  [[5,6,6,6,6,5],[6,6,6,5,5,6],[5,6,6,6,6,5],[6,6,6,6,6,6]]

private def eMaskList (i : Fin 4) : List Nat :=
  extMissing[i.val]! ++ (List.finRange 6).flatMap fun a =>
    List.replicate ((extCounts[i.val]!).getD a.val 0) (2 ^ a.val)

private def canonicalExt (i : Fin 4) (q : Fin 92) : Finset (Fin 6) :=
  univ.filter fun a : Fin 6 => ((eMaskList i).getD q.val 0).testBit a.val

private def canonicalG (i : Fin 4) (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((canonical i p).card + 2) p)[c.val]!

private lemma canonicalExt_card_le_one (i : Fin 4) (q : Fin 92) (hq : 1 ≤ q.val) :
    (canonicalExt i q).card ≤ 1 := by
  revert q hq
  fin_cases i <;> decide +kernel

private lemma canonicalExt_overlap (i : Fin 4) (p q : Fin 92) (hpq : p ≠ q) :
    (canonicalExt i p ∩ canonicalExt i q).card ≤ 1 := by
  by_cases hp : 1 ≤ p.val
  · exact (card_le_card inter_subset_left).trans (canonicalExt_card_le_one i p hp)
  · have hq : 1 ≤ q.val := by
      by_contra hq0
      exact hpq (Fin.ext (by omega))
    exact (card_le_card inter_subset_right).trans (canonicalExt_card_le_one i q hq)

set_option maxRecDepth 4096 in
private lemma canonicalExt_rows (i : Fin 4) :
    ∀ a : Fin 6, (univ.filter fun q => a ∈ canonicalExt i q).card = 6 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma canonicalExt_layout (i : Fin 4) :
    layoutOf (canonicalExt i) = ((univ : Finset (Fin 6)).powersetCard 2).filter
      (fun T => ∀ p : Fin 19, ¬ T ⊆ canonical i p) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma canonicalG_cards (i : Fin 4) :
    ∀ p : Fin 19, (univ.filter fun c => canonicalG i c = p).card = (canonical i p).card + 2 := by
  fin_cases i <;> decide +kernel

private lemma triple_medium_lines {M : Incidence} {i : Fin 4} (h : Valid M)
    (hc : ∀ p, heavyInside M p = canonical i p) (t : Fin 19) (ht3 : (canonical i t).card = 3) :
    ∃ (b0 b1 b2 : Fin 37) (P : Fin 37 → Finset (Fin 19)),
      b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧
      (∀ b, P b = (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase t) ∧
      (∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), M (.inr (.inl b)) (.inl t) = true ∧ (P b).card = 2) ∧
      (∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), ∀ p ∈ P b,
        p ≠ t ∧ Disjoint (canonical i t) (canonical i p)) ∧
      (∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), ∀ u ∈ P b, ∀ v ∈ P b, u ≠ v →
        Disjoint (canonical i u) (canonical i v)) ∧
      Disjoint (P b0) (P b1) ∧ Disjoint (P b0) (P b2) ∧ Disjoint (P b1) (P b2) := by
  rcases h with ⟨_, _, rowPairs, _, _, three, _, inside, _⟩
  let Bt := univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl t) = true
  have hBtCard : Bt.card = 3 := by
    have ht := inside t
    change Bt.card + 2 * (heavyInside M t).card = 9 at ht
    rw [hc t, ht3] at ht
    omega
  obtain ⟨b0, b1, b2, h01, h02, h12, hBeq⟩ := card_eq_three.mp hBtCard
  let P (b : Fin 37) : Finset (Fin 19) :=
    (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase t
  have hmem : ∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), M (.inr (.inl b)) (.inl t) = true := by
    intro b hb; rw [← hBeq, mem_filter] at hb; exact hb.2
  have hdisjPts (b : Fin 37) (u v : Fin 19) (huv : u ≠ v)
      (hbu : M (.inr (.inl b)) (.inl u) = true) (hbv : M (.inr (.inl b)) (.inl v) = true) :
      Disjoint (canonical i u) (canonical i v) := by
    rw [disjoint_left]
    intro a hau hav
    have haU : M (.inl a) (.inl u) = true := by rw [← hc u] at hau; exact (mem_filter.mp hau).2
    have haV : M (.inl a) (.inl v) = true := by rw [← hc v] at hav; exact (mem_filter.mp hav).2
    have heq := (rowPairs (.inl a) (.inr (.inl b)) (by simp)).unique ⟨haU, hbu⟩ ⟨haV, hbv⟩
    exact huv (Sum.inl.inj heq)
  have hdisjPair (b b' : Fin 37) (hb : b ∈ ({b0, b1, b2} : Finset (Fin 37)))
      (hb' : b' ∈ ({b0, b1, b2} : Finset (Fin 37))) (hne : b ≠ b') : Disjoint (P b) (P b') := by
    rw [disjoint_left]
    intro p hp hp'
    have hpt : p ≠ t := (mem_erase.mp hp).1
    have hbp : M (.inr (.inl b)) (.inl p) = true := (mem_filter.mp (mem_erase.mp hp).2).2
    have hb'p : M (.inr (.inl b')) (.inl p) = true := (mem_filter.mp (mem_erase.mp hp').2).2
    have heq := (rowPairs (.inr (.inl b)) (.inr (.inl b')) (by simp [hne])).unique
      ⟨hmem b hb, hmem b' hb'⟩ ⟨hbp, hb'p⟩
    exact hpt (Sum.inl.inj heq).symm
  refine ⟨b0, b1, b2, P, h01, h02, h12, fun _ => rfl, ?_, ?_, ?_,
    hdisjPair b0 b1 (by simp) (by simp) h01,
    hdisjPair b0 b2 (by simp) (by simp) h02,
    hdisjPair b1 b2 (by simp) (by simp) h12⟩
  · intro b hb
    have hbt := hmem b hb
    have htm : t ∈ univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true :=
      mem_filter.mpr ⟨mem_univ _, hbt⟩
    refine ⟨hbt, ?_⟩
    dsimp only [P]
    rw [card_erase_of_mem htm, three b]
  · intro b hb p hp
    have hpt : p ≠ t := (mem_erase.mp hp).1
    have hbp : M (.inr (.inl b)) (.inl p) = true := (mem_filter.mp (mem_erase.mp hp).2).2
    exact ⟨hpt, hdisjPts b t p hpt.symm (hmem b hb) hbp⟩
  · intro b hb u hu v hv huv
    exact hdisjPts b u v huv (mem_filter.mp (mem_erase.mp hu).2).2 (mem_filter.mp (mem_erase.mp hv).2).2

private lemma triple_cover_nbrs {i : Fin 4} {t : Fin 19} {P0 P1 P2 : Finset (Fin 19)}
    (nbrs : Finset (Fin 19)) (hnbr : nbrs.card = 6)
    (h0 : P0.card = 2) (h1 : P1.card = 2) (h2 : P2.card = 2)
    (d01 : Disjoint P0 P1) (d02 : Disjoint P0 P2) (d12 : Disjoint P1 P2)
    (s0 : ∀ p ∈ P0, p ≠ t ∧ Disjoint (canonical i t) (canonical i p))
    (s1 : ∀ p ∈ P1, p ≠ t ∧ Disjoint (canonical i t) (canonical i p))
    (s2 : ∀ p ∈ P2, p ≠ t ∧ Disjoint (canonical i t) (canonical i p))
    (hdef : nbrs = univ.filter fun p : Fin 19 => p ≠ t ∧ Disjoint (canonical i t) (canonical i p)) :
    P0 ∪ P1 ∪ P2 = nbrs := by
  have sub : P0 ∪ P1 ∪ P2 ⊆ nbrs := by
    intro p hp
    rw [hdef, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hp with hp01 | hp2
    · rcases mem_union.mp hp01 with hp0 | hp1
      · exact s0 p hp0
      · exact s1 p hp1
    · exact s2 p hp2
  apply eq_of_subset_of_card_le sub
  have d012 : Disjoint (P0 ∪ P1) P2 := disjoint_union_left.mpr ⟨d02, d12⟩
  rw [card_union_of_disjoint d012, card_union_of_disjoint d01, h0, h1, h2, hnbr]

private lemma norm_triple_setup {M : Incidence} {i : Fin 4} (h : Valid M)
    (hc : ∀ p, heavyInside M p = canonical i p) (t : Fin 19) (ht3 : (canonical i t).card = 3)
    (nbrs : Finset (Fin 19)) (hnbr : nbrs.card = 6)
    (hdef : nbrs = univ.filter fun p : Fin 19 => p ≠ t ∧ Disjoint (canonical i t) (canonical i p)) :
    ∃ b0 b1 b2 : Fin 37, b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧
      M (.inr (.inl b0)) (.inl t) = true ∧
      M (.inr (.inl b1)) (.inl t) = true ∧
      M (.inr (.inl b2)) (.inl t) = true ∧
      let P := fun b : Fin 37 => (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase t
      P b0 ∪ P b1 ∪ P b2 = nbrs ∧
      (∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), (P b).card = 2) ∧
      (∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), ∀ u ∈ P b, ∀ v ∈ P b, u ≠ v →
        Disjoint (canonical i u) (canonical i v)) ∧
      Disjoint (P b0) (P b1) ∧ Disjoint (P b0) (P b2) ∧ Disjoint (P b1) (P b2) := by
  obtain ⟨b0, b1, b2, P, h01, h02, h12, hPeq, hmem, hsub, hdisj, d01, d02, d12⟩ :=
    triple_medium_lines h hc t ht3
  have hPfn : P = fun b : Fin 37 => (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase t :=
    funext hPeq
  subst hPfn
  have hcov := triple_cover_nbrs nbrs hnbr
    (hmem b0 (by simp)).2 (hmem b1 (by simp)).2 (hmem b2 (by simp)).2
    d01 d02 d12 (hsub b0 (by simp)) (hsub b1 (by simp)) (hsub b2 (by simp)) hdef
  exact ⟨b0, b1, b2, h01, h02, h12, (hmem b0 (by simp)).1, (hmem b1 (by simp)).1, (hmem b2 (by simp)).1,
    hcov, fun b hb => (hmem b hb).2, hdisj, d01, d02, d12⟩

private lemma line_eq_triple {M : Incidence}
    (_h3 : ∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3)
    (b : Fin 37) {t u v : Fin 19}
    (ht : M (.inr (.inl b)) (.inl t) = true)
    (hP : (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase t = {u, v}) :
    ∀ p : Fin 19, M (.inr (.inl b)) (.inl p) = decide (p = t ∨ p = u ∨ p = v) := by
  let S := univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true
  have htm : t ∈ S := mem_filter.mpr ⟨mem_univ _, ht⟩
  have hSeq : S = {t, u, v} := by
    rw [← insert_erase htm]
    exact congrArg (insert t) hP
  intro p
  apply Bool.eq_iff_iff.mpr
  have hpS : M (.inr (.inl b)) (.inl p) = true ↔ p ∈ S := by simp [S]
  rw [hpS, hSeq]
  simp [decide_eq_true_eq]

private lemma lines_disjoint_at_shared_triple {M : Incidence} {i : Fin 4} (h : Valid M)
    (hc : ∀ p, heavyInside M p = canonical i p) {t1 t2 : Fin 19}
    (hne : t1 ≠ t2) (hshare : ¬ Disjoint (canonical i t1) (canonical i t2)) :
    ∀ b : Fin 37, ¬ (M (.inr (.inl b)) (.inl t1) = true ∧ M (.inr (.inl b)) (.inl t2) = true) := by
  intro b ⟨hb1, hb2⟩
  rw [not_disjoint_iff] at hshare
  obtain ⟨a, ha1, ha2⟩ := hshare
  have hM1 : M (.inl a) (.inl t1) = true := by rw [← hc t1] at ha1; exact (mem_filter.mp ha1).2
  have hM2 : M (.inl a) (.inl t2) = true := by rw [← hc t2] at ha2; exact (mem_filter.mp ha2).2
  have heq := (h.2.2.1 (.inl a) (.inr (.inl b)) (by simp)).unique ⟨hM1, hb1⟩ ⟨hM2, hb2⟩
  exact hne (Sum.inl.inj heq)

private lemma exists_perm_prefix {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (f : Fin k → Fin n), Function.Injective f →
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin k, σ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ = f i
  | 0, _, _, _ => ⟨1, fun i => i.elim0⟩
  | k + 1, hk, f, hf => by
    have hk' : k ≤ n := Nat.le_of_lt hk
    let f' : Fin k → Fin n := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hf' : Function.Injective f' := fun a b hab =>
      Fin.ext (Fin.mk.inj (hf hab))
    obtain ⟨σ0, hσ0⟩ := exists_perm_prefix k hk' f' hf'
    let x : Fin n := ⟨k, hk⟩
    let y : Fin n := f ⟨k, Nat.lt_succ_self k⟩
    let z : Fin n := σ0.symm y
    let σ : Equiv.Perm (Fin n) := (Equiv.swap x z).trans σ0
    refine ⟨σ, fun i => ?_⟩
    by_cases hik : i.val < k
    · let i' : Fin k := ⟨i.val, hik⟩
      have hneX : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin n) ≠ x := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only [x] at hv
        omega
      have hneZ : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin n) ≠ z := by
        intro h
        have hEq := congrArg σ0 h
        rw [hσ0 i', Equiv.apply_symm_apply] at hEq
        have heqIdx : i'.val = k := Fin.mk.inj (hf hEq)
        have hlt : i'.val < k := i'.isLt
        omega
      change σ0 (Equiv.swap x z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) = f i
      rw [Equiv.swap_apply_of_ne_of_ne hneX hneZ]
      exact hσ0 i'
    · have hikv : i.val = k := by omega
      have hik' : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hikv
      subst hik'
      change σ0 (Equiv.swap x z x) = y
      rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]

private lemma relabel_row37_after (M : Incidence) (e0 : Equiv.Perm (Fin 6))
    (f : Equiv.Perm (Fin 37)) (π : Equiv.Perm (Fin 19)) :
    relabel (relabel M e0 1 1 π 1) 1 f 1 1 1 = relabel M e0 f 1 π 1 := by
  funext l p
  rcases l with a | (b | c) <;> rcases p with p | q <;> simp [relabel]

private def triplePt (i : Fin 4) (w : Fin 2) : Fin 19 :=
  ((([[8,9],[8,9],[6,9],[9,10]] : List (List (Fin 19)))[i.val]!)[w.val]!)

private def tripleNbrsList (i : Fin 4) (w : Fin 2) : List (Fin 19) :=
  ((([[[0,5,10,11,14,18],[1,3,10,12,13,18]],[[0,5,10,14,15,18],[1,3,11,12,13,18]],[[0,10,11,16,17,18],[1,3,10,12,13,18]],[[0,5,11,14,17,18],[1,3,12,13,17,18]]] : List (List (List (Fin 19))))[i.val]!)[w.val]!)

private def tripleNbrs (i : Fin 4) (w : Fin 2) : Finset (Fin 19) :=
  (tripleNbrsList i w).toFinset

private def tripleEdgesList (i : Fin 4) (w : Fin 2) : List (Fin 19 × Fin 19) :=
  ((([[[(0,14),(0,18),(5,11),(5,18),(10,11),(10,14),(10,18),(11,14),(11,18),(14,18),(0,14),(0,14)],[(1,13),(1,18),(3,12),(3,18),(10,12),(10,13),(10,18),(12,13),(12,18),(13,18),(1,13),(1,13)]],[[(0,14),(0,15),(0,18),(5,10),(5,18),(10,14),(10,15),(10,18),(14,18),(15,18),(0,14),(0,14)],[(1,12),(1,13),(1,18),(3,11),(3,18),(11,12),(11,13),(11,18),(12,18),(13,18),(1,12),(1,12)]],[[(0,16),(0,17),(0,18),(10,11),(10,16),(10,17),(10,18),(11,16),(11,17),(11,18),(16,18),(17,18)],[(1,13),(1,18),(3,12),(3,18),(10,12),(10,13),(10,18),(12,13),(12,18),(13,18),(1,13),(1,13)]],[[(0,14),(0,17),(0,18),(5,11),(5,17),(5,18),(11,14),(11,17),(11,18),(14,17),(14,18),(17,18)],[(1,13),(1,17),(1,18),(3,12),(3,17),(3,18),(12,13),(12,17),(12,18),(13,17),(13,18),(17,18)]]] : List (List (List (Fin 19 × Fin 19))))[i.val]!)[w.val]!)

private def edgePair (i : Fin 4) (w : Fin 2) (k : Fin 12) : Fin 19 × Fin 19 :=
  (tripleEdgesList i w).getD k.val (0, 0)

private def edgeSet (i : Fin 4) (w : Fin 2) (k : Fin 12) : Finset (Fin 19) :=
  let e := edgePair i w k
  {e.1, e.2}

private def edgeMask (i : Fin 4) (w : Fin 2) (k : Fin 12) : Nat :=
  let e := edgePair i w k
  (1 <<< e.1.val) ||| (1 <<< e.2.val)

private def tripleNbrMask (i : Fin 4) (w : Fin 2) : Nat :=
  (tripleNbrsList i w).foldl (fun acc p => acc ||| (1 <<< p.val)) 0

private def matchingsList (i : Fin 4) (w : Fin 2) :
    List ((Fin 19 × Fin 19) × (Fin 19 × Fin 19) × (Fin 19 × Fin 19)) :=
  ((([[[(((0,14)),((5,11)),((10,18))),(((0,14)),((5,18)),((10,11))),(((0,18)),((5,11)),((10,14)))],[(((1,13)),((3,12)),((10,18))),(((1,13)),((3,18)),((10,12))),(((1,18)),((3,12)),((10,13)))]],
   [[(((0,14)),((5,10)),((15,18))),(((0,14)),((5,18)),((10,15))),(((0,15)),((5,10)),((14,18))),(((0,15)),((5,18)),((10,14)))],[(((1,12)),((3,11)),((13,18))),(((1,12)),((3,18)),((11,13))),(((1,13)),((3,11)),((12,18))),(((1,13)),((3,18)),((11,12)))]],
   [[(((0,16)),((10,11)),((17,18))),(((0,16)),((10,17)),((11,18))),(((0,16)),((10,18)),((11,17))),(((0,17)),((10,11)),((16,18))),(((0,17)),((10,16)),((11,18))),(((0,17)),((10,18)),((11,16))),(((0,18)),((10,16)),((11,17))),(((0,18)),((10,17)),((11,16)))],[(((1,13)),((3,12)),((10,18))),(((1,13)),((3,18)),((10,12))),(((1,18)),((3,12)),((10,13)))]],
   [[(((0,14)),((5,11)),((17,18))),(((0,14)),((5,17)),((11,18))),(((0,14)),((5,18)),((11,17))),(((0,17)),((5,11)),((14,18))),(((0,17)),((5,18)),((11,14))),(((0,18)),((5,11)),((14,17))),(((0,18)),((5,17)),((11,14)))],[(((1,13)),((3,12)),((17,18))),(((1,13)),((3,17)),((12,18))),(((1,13)),((3,18)),((12,17))),(((1,17)),((3,12)),((13,18))),(((1,17)),((3,18)),((12,13))),(((1,18)),((3,12)),((13,17))),(((1,18)),((3,17)),((12,13)))]]] : List (List (List ((Fin 19 × Fin 19) × (Fin 19 × Fin 19) × (Fin 19 × Fin 19)))))[i.val]!)[w.val]!)

private def tripleOfPairs (i : Fin 4) (w : Fin 2) (m : Fin 8) :
    (Fin 19 × Fin 19) × (Fin 19 × Fin 19) × (Fin 19 × Fin 19) :=
  (matchingsList i w).getD m.val ((0,0),(0,0),(0,0))

private def perm3 {α : Type} (x0 x1 x2 : α) : Fin 6 → α × α × α
  | 0 => (x0, x1, x2)
  | 1 => (x0, x2, x1)
  | 2 => (x1, x0, x2)
  | 3 => (x1, x2, x0)
  | 4 => (x2, x0, x1)
  | _ => (x2, x1, x0)

private def pairEq (a b : Fin 19 × Fin 19) : Bool :=
  (a.1 == b.1 && a.2 == b.2) || (a.1 == b.2 && a.2 == b.1)

private def validTriple (i : Fin 4) (w : Fin 2) (k0 k1 k2 : Fin 12) : Bool :=
  let m0 := edgeMask i w k0
  let m1 := edgeMask i w k1
  let m2 := edgeMask i w k2
  (m0 &&& m1 == 0) && (m0 &&& m2 == 0) && (m1 &&& m2 == 0) &&
    ((m0 ||| m1 ||| m2) == tripleNbrMask i w)

private def matchingApplies (i : Fin 4) (w : Fin 2) (k0 k1 k2 : Fin 12)
    (m : Fin 8) (perm : Fin 6) : Bool :=
  let js := perm3 k0 k1 k2 perm
  let ts := tripleOfPairs i w m
  decide (m.val < (matchingsList i w).length) &&
  pairEq (edgePair i w js.1) ts.1 &&
  pairEq (edgePair i w js.2.1) ts.2.1 &&
  pairEq (edgePair i w js.2.2) ts.2.2

private def findMatching (i : Fin 4) (w : Fin 2) (k0 k1 k2 : Fin 12) : Fin 8 × Fin 6 :=
  ((List.finRange 8).findSome? fun m =>
    (List.finRange 6).findSome? fun perm =>
      if matchingApplies i w k0 k1 k2 m perm then some (m, perm) else none).getD (0, 0)

private def symBankList : List (List (List (Fin 6) × List (Fin 19))) :=
  [[([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]),
    ([0,1,3,2,4,5],[0,3,4,1,2,5,7,6,8,9,10,11,13,12,14,15,16,17,18]),
    ([0,3,1,4,2,5],[3,0,4,5,7,1,2,6,9,8,10,13,11,14,12,15,16,17,18]),
    ([0,2,1,4,3,5],[1,0,2,5,6,3,4,7,9,8,10,12,11,14,13,15,16,17,18]),
    ([0,3,4,1,2,5],[3,5,7,0,4,1,6,2,9,8,10,13,14,11,12,15,16,17,18])],
   [([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]),
    ([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,14,16,17,18]),
    ([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9,10,11,13,12,14,15,16,17,18]),
    ([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9,10,11,13,12,15,14,16,17,18]),
    ([0,2,1,4,3,5],[1,0,2,5,6,3,4,7,9,8,11,10,14,15,12,13,16,17,18]),
    ([0,2,1,4,3,5],[1,0,2,5,6,3,4,7,9,8,11,10,14,15,13,12,16,17,18]),
    ([0,2,1,4,3,5],[1,0,2,5,6,3,4,7,9,8,11,10,15,14,12,13,16,17,18]),
    ([0,2,1,4,3,5],[1,0,2,5,6,3,4,7,9,8,11,10,15,14,13,12,16,17,18])],
   [([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]),
    ([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,16,18]),
    ([0,1,3,2,4,5],[0,3,4,1,2,5,6,8,7,9,10,11,13,12,14,15,16,17,18]),
    ([0,1,3,2,4,5],[0,3,4,1,2,5,6,8,7,9,10,11,13,12,14,15,17,16,18])],
   [([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]),
    ([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,17]),
    ([0,2,4,1,3,5],[1,5,6,0,2,3,7,4,8,10,9,12,14,11,13,15,16,17,18]),
    ([0,2,4,1,3,5],[1,5,6,0,2,3,7,4,8,10,9,12,14,11,13,15,16,18,17]),
    ([0,3,1,4,2,5],[3,0,4,5,7,1,2,6,8,10,9,13,11,14,12,15,16,17,18]),
    ([0,3,1,4,2,5],[3,0,4,5,7,1,2,6,8,10,9,13,11,14,12,15,16,18,17]),
    ([0,4,3,2,1,5],[5,3,7,1,6,0,4,2,8,9,10,14,13,12,11,15,16,17,18]),
    ([0,4,3,2,1,5],[5,3,7,1,6,0,4,2,8,9,10,14,13,12,11,15,16,18,17]),
    ([0,1,3,2,4,5],[0,3,4,1,2,5,7,6,8,9,10,11,13,12,14,15,16,17,18]),
    ([0,1,3,2,4,5],[0,3,4,1,2,5,7,6,8,9,10,11,13,12,14,15,16,18,17]),
    ([0,2,1,4,3,5],[1,0,2,5,6,3,4,7,8,10,9,12,11,14,13,15,16,17,18]),
    ([0,2,1,4,3,5],[1,0,2,5,6,3,4,7,8,10,9,12,11,14,13,15,16,18,17]),
    ([0,3,4,1,2,5],[3,5,7,0,4,1,6,2,8,10,9,13,14,11,12,15,16,17,18]),
    ([0,3,4,1,2,5],[3,5,7,0,4,1,6,2,8,10,9,13,14,11,12,15,16,18,17]),
    ([0,4,2,3,1,5],[5,1,6,3,7,0,2,4,8,9,10,14,12,13,11,15,16,17,18]),
    ([0,4,2,3,1,5],[5,1,6,3,7,0,2,4,8,9,10,14,12,13,11,15,16,18,17])]]

private def symBank (i : Fin 4) : List (List (Fin 6) × List (Fin 19)) :=
  symBankList[i.val]!

private def targetPairsList : List (List (List (Fin 19 × Fin 19))) :=
  [[[(0,14),(5,11),(10,18),(1,13),(3,18),(10,12)],[(0,14),(5,18),(10,11),(1,13),(3,18),(10,12)]],
   [[(0,14),(5,10),(15,18),(1,12),(3,11),(13,18)],[(0,14),(5,10),(15,18),(1,12),(3,18),(11,13)],[(0,14),(5,18),(10,15),(1,12),(3,18),(11,13)]],
   [[(0,16),(10,11),(17,18),(1,13),(3,12),(10,18)],[(0,16),(10,11),(17,18),(1,13),(3,18),(10,12)],[(0,16),(10,17),(11,18),(1,13),(3,12),(10,18)],[(0,16),(10,17),(11,18),(1,13),(3,18),(10,12)],[(0,16),(10,18),(11,17),(1,13),(3,18),(10,12)],[(0,18),(10,16),(11,17),(1,13),(3,12),(10,18)],[(0,18),(10,16),(11,17),(1,13),(3,18),(10,12)]],
   [[(0,14),(5,11),(17,18),(1,13),(3,17),(12,18)],[(0,14),(5,11),(17,18),(1,17),(3,18),(12,13)],[(0,14),(5,17),(11,18),(1,13),(3,17),(12,18)],[(0,14),(5,17),(11,18),(1,13),(3,18),(12,17)],[(0,14),(5,17),(11,18),(1,17),(3,18),(12,13)],[(0,17),(5,18),(11,14),(1,17),(3,18),(12,13)]]]

private def targetPairs (i : Fin 4) (s : Fin 7) : List (Fin 19 × Fin 19) :=
  (targetPairsList[i.val]!).getD s.val []

private def applyPerm6 (p : List (Fin 6)) (a : Fin 6) : Fin 6 := p.getD a.val 0
private def isPerm6 (p : List (Fin 6)) : Bool :=
  (List.finRange 6).all fun y => (List.finRange 6).any fun x => applyPerm6 p x == y

private def applyPerm19 (p : List (Fin 19)) (x : Fin 19) : Fin 19 := p.getD x.val 0
private def isPerm19 (p : List (Fin 19)) : Bool :=
  (List.finRange 19).all fun y => (List.finRange 19).any fun x => applyPerm19 p x == y

private def validSym (i : Fin 4) (entry : List (Fin 6) × List (Fin 19)) : Bool :=
  isPerm6 entry.1 && isPerm19 entry.2 &&
  (List.finRange 19).all fun p =>
    (List.finRange 6).all fun a =>
      ((dMasks[i.val]!).getD p.val 0).testBit a.val ==
        ((dMasks[i.val]!).getD (applyPerm19 entry.2 p).val 0).testBit (applyPerm6 entry.1 a).val

private def disjointMatchings (i : Fin 4) (m0 m1 : Fin 8) : Bool :=
  let ts0 := tripleOfPairs i 0 m0
  let ts1 := tripleOfPairs i 1 m1
  let l0 := [ts0.1, ts0.2.1, ts0.2.2]
  let l1 := [ts1.1, ts1.2.1, ts1.2.2]
  l0.all fun a => l1.all fun b => !pairEq a b

private def samePairSet (xs ys : List (Fin 19 × Fin 19)) : Bool :=
  xs.all (fun a => ys.any fun b => pairEq a b) &&
  ys.all (fun b => xs.any fun a => pairEq a b)

private def symMatchesSet (i : Fin 4) (m0 m1 : Fin 8) (symIdx : Fin 16) (s : Fin 7) : Bool :=
  (symIdx.val < (symBank i).length) && (s.val < (targetPairsList[i.val]!).length) &&
  let entry := (symBank i).getD symIdx.val ([], [])
  let p19 := entry.2
  let mp (pr : Fin 19 × Fin 19) : Fin 19 × Fin 19 := (applyPerm19 p19 pr.1, applyPerm19 p19 pr.2)
  let ts0 := tripleOfPairs i 0 m0
  let ts1 := tripleOfPairs i 1 m1
  let l0 := [mp ts0.1, mp ts0.2.1, mp ts0.2.2]
  let l1 := [mp ts1.1, mp ts1.2.1, mp ts1.2.2]
  let tgt := targetPairs i s
  let tA := [tgt.getD 0 (0,0), tgt.getD 1 (0,0), tgt.getD 2 (0,0)]
  let tB := [tgt.getD 3 (0,0), tgt.getD 4 (0,0), tgt.getD 5 (0,0)]
  let img0 := applyPerm19 p19 (triplePt i 0)
  let img1 := applyPerm19 p19 (triplePt i 1)
  if img0 == triplePt i 0 && img1 == triplePt i 1 then
    samePairSet l0 tA && samePairSet l1 tB
  else if img0 == triplePt i 1 && img1 == triplePt i 0 then
    samePairSet l1 tA && samePairSet l0 tB
  else false

private def permMatches (xs tgt : List (Fin 19 × Fin 19)) (perm : Fin 6) : Bool :=
  let p := perm3 (xs.getD 0 (0,0)) (xs.getD 1 (0,0)) (xs.getD 2 (0,0)) perm
  pairEq p.1 (tgt.getD 0 (0,0)) &&
  pairEq p.2.1 (tgt.getD 1 (0,0)) &&
  pairEq p.2.2 (tgt.getD 2 (0,0))

private def symApplies (i : Fin 4) (m0 m1 : Fin 8) (res : Fin 16 × Fin 7 × Fin 6 × Fin 6) : Bool :=
  let symIdx := res.1
  let s := res.2.1
  let permA := res.2.2.1
  let permB := res.2.2.2
  (symIdx.val < (symBank i).length) && (s.val < (targetPairsList[i.val]!).length) &&
  let entry := (symBank i).getD symIdx.val ([], [])
  let p19 := entry.2
  let mp (pr : Fin 19 × Fin 19) : Fin 19 × Fin 19 := (applyPerm19 p19 pr.1, applyPerm19 p19 pr.2)
  let ts0 := tripleOfPairs i 0 m0
  let ts1 := tripleOfPairs i 1 m1
  let l0 := [mp ts0.1, mp ts0.2.1, mp ts0.2.2]
  let l1 := [mp ts1.1, mp ts1.2.1, mp ts1.2.2]
  let tgt := targetPairs i s
  let tA := [tgt.getD 0 (0,0), tgt.getD 1 (0,0), tgt.getD 2 (0,0)]
  let tB := [tgt.getD 3 (0,0), tgt.getD 4 (0,0), tgt.getD 5 (0,0)]
  let img0 := applyPerm19 p19 (triplePt i 0)
  let img1 := applyPerm19 p19 (triplePt i 1)
  if img0 == triplePt i 0 && img1 == triplePt i 1 then
    permMatches l0 tA permA && permMatches l1 tB permB
  else if img0 == triplePt i 1 && img1 == triplePt i 0 then
    permMatches l1 tA permA && permMatches l0 tB permB
  else false

private def findSym (i : Fin 4) (m0 m1 : Fin 8) : Fin 16 × Fin 7 × Fin 6 × Fin 6 :=
  let (symIdx, s) := ((List.finRange 16).findSome? fun symIdx =>
    (List.finRange 7).findSome? fun s =>
      if symMatchesSet i m0 m1 symIdx s then some (symIdx, s) else none).getD (0, 0)
  let entry := (symBank i).getD symIdx.val ([], [])
  let p19 := entry.2
  let mp (pr : Fin 19 × Fin 19) : Fin 19 × Fin 19 := (applyPerm19 p19 pr.1, applyPerm19 p19 pr.2)
  let ts0 := tripleOfPairs i 0 m0
  let ts1 := tripleOfPairs i 1 m1
  let l0 := [mp ts0.1, mp ts0.2.1, mp ts0.2.2]
  let l1 := [mp ts1.1, mp ts1.2.1, mp ts1.2.2]
  let tgt := targetPairs i s
  let tA := [tgt.getD 0 (0,0), tgt.getD 1 (0,0), tgt.getD 2 (0,0)]
  let tB := [tgt.getD 3 (0,0), tgt.getD 4 (0,0), tgt.getD 5 (0,0)]
  let flip := applyPerm19 p19 (triplePt i 0) == triplePt i 1
  let xsA := if flip then l1 else l0
  let xsB := if flip then l0 else l1
  let permA := ((List.finRange 6).find? fun perm => permMatches xsA tA perm).getD 0
  let permB := ((List.finRange 6).find? fun perm => permMatches xsB tB perm).getD 0
  (symIdx, s, permA, permB)

set_option maxRecDepth 4096 in
private lemma triplePt_card (i : Fin 4) (w : Fin 2) :
    (canonical i (triplePt i w)).card = 3 := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma tripleNbrs_card (i : Fin 4) (w : Fin 2) :
    (tripleNbrs i w).card = 6 := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma tripleNbrs_eq (i : Fin 4) (w : Fin 2) :
    tripleNbrs i w = univ.filter fun p : Fin 19 =>
      p ≠ triplePt i w ∧ Disjoint (canonical i (triplePt i w)) (canonical i p) := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma pair_in_edgeSet (i : Fin 4) (w : Fin 2) :
    ∀ u ∈ tripleNbrs i w, ∀ v ∈ tripleNbrs i w, u ≠ v →
      Disjoint (canonical i u) (canonical i v) →
      ∃ k : Fin 12, ({u, v} : Finset (Fin 19)) = edgeSet i w k := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma mem_edgeSet_iff (i : Fin 4) (w : Fin 2) :
    ∀ (k : Fin 12) (p : Fin 19), p ∈ edgeSet i w k ↔ (edgeMask i w k).testBit p.val = true := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma mem_tripleNbrs_iff (i : Fin 4) (w : Fin 2) :
    ∀ p : Fin 19, p ∈ tripleNbrs i w ↔ (tripleNbrMask i w).testBit p.val = true := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma edgeMask_lt (i : Fin 4) (w : Fin 2) (k : Fin 12) :
    edgeMask i w k < 2 ^ 19 := by
  fin_cases i <;> fin_cases w <;> decide +revert +kernel

set_option maxRecDepth 4096 in
private lemma tripleNbrMask_lt (i : Fin 4) (w : Fin 2) :
    tripleNbrMask i w < 2 ^ 19 := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 8192 in
private lemma findMatching_ok (i : Fin 4) (w : Fin 2) :
    ∀ k0 k1 k2 : Fin 12, validTriple i w k0 k1 k2 = true →
      let res := findMatching i w k0 k1 k2
      matchingApplies i w k0 k1 k2 res.1 res.2 = true := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 8192 in
private lemma symBank_ok (i : Fin 4) :
    (symBank i).all (validSym i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
private lemma findSym_ok (i : Fin 4) :
    ∀ m0 m1 : Fin 8,
      m0.val < (matchingsList i 0).length →
      m1.val < (matchingsList i 1).length →
      disjointMatchings i m0 m1 = true →
      symApplies i m0 m1 (findSym i m0 m1) = true := by
  fin_cases i <;> decide +kernel

private lemma triple_pts_ne_and_share (i : Fin 4) :
    triplePt i 0 ≠ triplePt i 1 ∧ ¬ Disjoint (canonical i (triplePt i 0)) (canonical i (triplePt i 1)) := by
  fin_cases i <;> decide +kernel

private lemma validTriple_of_edges (i : Fin 4) (w : Fin 2) (k0 k1 k2 : Fin 12)
    (d01 : Disjoint (edgeSet i w k0) (edgeSet i w k1))
    (d02 : Disjoint (edgeSet i w k0) (edgeSet i w k2))
    (d12 : Disjoint (edgeSet i w k1) (edgeSet i w k2))
    (hcov : edgeSet i w k0 ∪ edgeSet i w k1 ∪ edgeSet i w k2 = tripleNbrs i w) :
    validTriple i w k0 k1 k2 = true := by
  have land_zero : ∀ a b : Fin 12, Disjoint (edgeSet i w a) (edgeSet i w b) →
      (edgeMask i w a &&& edgeMask i w b == 0) = true := by
    intro a b hab
    rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro m
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hm : m < 19
    · by_cases ha : (edgeMask i w a).testBit m = true
      · have hb : (edgeMask i w b).testBit m = false := by
          by_contra hnb
          have hbt : (edgeMask i w b).testBit m = true := Bool.eq_true_of_not_eq_false hnb
          exact disjoint_left.mp hab ((mem_edgeSet_iff i w a ⟨m, hm⟩).mpr ha)
            ((mem_edgeSet_iff i w b ⟨m, hm⟩).mpr hbt)
        simp [ha, hb]
      · have haf : (edgeMask i w a).testBit m = false := Bool.eq_false_of_not_eq_true ha
        simp [haf]
    · have hge : 19 ≤ m := Nat.not_lt.mp hm
      have hlt : edgeMask i w a < 2 ^ m := lt_of_lt_of_le (edgeMask_lt i w a) (Nat.pow_le_pow_right (by omega) hge)
      rw [Nat.testBit_lt_two_pow hlt, Bool.false_and]
  have hor_eq : ((edgeMask i w k0 ||| edgeMask i w k1 ||| edgeMask i w k2) == tripleNbrMask i w) = true := by
    rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro m
    simp only [Nat.testBit_or]
    by_cases hm : m < 19
    · apply Bool.eq_iff_iff.mpr
      rw [← mem_tripleNbrs_iff i w ⟨m, hm⟩, ← hcov]
      simp only [mem_union, mem_edgeSet_iff, Bool.or_eq_true]
    · have hge : 19 ≤ m := Nat.not_lt.mp hm
      have h0 : (edgeMask i w k0).testBit m = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (edgeMask_lt i w k0) (Nat.pow_le_pow_right (by omega) hge))
      have h1 : (edgeMask i w k1).testBit m = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (edgeMask_lt i w k1) (Nat.pow_le_pow_right (by omega) hge))
      have h2 : (edgeMask i w k2).testBit m = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (edgeMask_lt i w k2) (Nat.pow_le_pow_right (by omega) hge))
      have hn : (tripleNbrMask i w).testBit m = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (tripleNbrMask_lt i w) (Nat.pow_le_pow_right (by omega) hge))
      simp [h0, h1, h2, hn]
  simp only [validTriple, Bool.and_eq_true]
  exact ⟨⟨⟨land_zero k0 k1 d01, land_zero k0 k2 d02⟩, land_zero k1 k2 d12⟩, hor_eq⟩

private lemma isPerm6_bijective (p : List (Fin 6)) (h : isPerm6 p = true) :
    Function.Bijective (applyPerm6 p) := by
  have hsurj : Function.Surjective (applyPerm6 p) := by
    intro y
    have hy : y ∈ List.finRange 6 := List.mem_finRange y
    simp only [isPerm6, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨x, _, hx⟩ := h y hy
    exact ⟨x, hx⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private lemma isPerm19_bijective (p : List (Fin 19)) (h : isPerm19 p = true) :
    Function.Bijective (applyPerm19 p) := by
  have hsurj : Function.Surjective (applyPerm19 p) := by
    intro y
    have hy : y ∈ List.finRange 19 := List.mem_finRange y
    simp only [isPerm19, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨x, _, hx⟩ := h y hy
    exact ⟨x, hx⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private lemma validSym_canonical (i : Fin 4) (entry : List (Fin 6) × List (Fin 19))
    (hv : validSym i entry = true) :
    let hp6 : isPerm6 entry.1 = true := by
      simp only [validSym, Bool.and_eq_true] at hv; exact hv.1.1
    let hp19 : isPerm19 entry.2 = true := by
      simp only [validSym, Bool.and_eq_true] at hv; exact hv.1.2
    let e0 : Equiv.Perm (Fin 6) := Equiv.ofBijective (applyPerm6 entry.1) (isPerm6_bijective entry.1 hp6)
    let σ : Equiv.Perm (Fin 19) := Equiv.ofBijective (applyPerm19 entry.2) (isPerm19_bijective entry.2 hp19)
    ∀ p : Fin 19, (canonical i p).map e0.toEmbedding = canonical i (σ p) := by
  intro hp6 hp19 e0 σ p
  have hbits : ∀ q : Fin 19, ∀ a : Fin 6,
      ((dMasks[i.val]!).getD q.val 0).testBit a.val =
      ((dMasks[i.val]!).getD (applyPerm19 entry.2 q).val 0).testBit (applyPerm6 entry.1 a).val := by
    simp only [validSym, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hv
    exact hv.2
  ext x
  rw [mem_map_equiv]
  have hx0 : e0 (e0.symm x) = x := e0.apply_symm_apply x
  have hq := hbits p (e0.symm x)
  have he0 : applyPerm6 entry.1 (e0.symm x) = x := by
    change e0 (e0.symm x) = x; exact hx0
  have hσ : applyPerm19 entry.2 p = σ p := rfl
  rw [he0, hσ] at hq
  simp only [canonical, mem_filter, mem_univ, true_and]
  have hget : ∀ q : Fin 19, (dMasks[i.val]!).getD q.val 0 = (dMasks[i.val]!)[q.val]! := by
    intro q
    induction (dMasks[i.val]!) generalizing q with
    | nil => rfl
    | cons _ _ ih =>
      rcases q with ⟨_ | k, hk⟩ <;> simp [List.getD]
  rw [hget p, hget (σ p)] at hq
  rw [hq]

private lemma line_matching_setup (i : Fin 4) (w : Fin 2) (M : Incidence)
    (h : Valid M) (hc : ∀ p, heavyInside M p = canonical i p) :
    ∃ (b0 b1 b2 : Fin 37) (m : Fin 8),
      b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧
      m.val < (matchingsList i w).length ∧
      let t := triplePt i w
      let ts := tripleOfPairs i w m
      M (.inr (.inl b0)) (.inl t) = true ∧
      M (.inr (.inl b1)) (.inl t) = true ∧
      M (.inr (.inl b2)) (.inl t) = true ∧
      (univ.filter fun p : Fin 19 => M (.inr (.inl b0)) (.inl p) = true).erase t = {ts.1.1, ts.1.2} ∧
      (univ.filter fun p : Fin 19 => M (.inr (.inl b1)) (.inl p) = true).erase t = {ts.2.1.1, ts.2.1.2} ∧
      (univ.filter fun p : Fin 19 => M (.inr (.inl b2)) (.inl p) = true).erase t = {ts.2.2.1, ts.2.2.2} := by
  let t := triplePt i w
  let nbrs := tripleNbrs i w
  obtain ⟨c0, c1, c2, h01, h02, h12, ht0, ht1, ht2, hcov, hcards, hdisj, d01, d02, d12⟩ :=
    norm_triple_setup h hc t (triplePt_card i w) nbrs (tripleNbrs_card i w) (tripleNbrs_eq i w)
  let P : Fin 37 → Finset (Fin 19) := fun b =>
    (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase t
  change P c0 ∪ P c1 ∪ P c2 = nbrs at hcov
  change ∀ b ∈ ({c0, c1, c2} : Finset (Fin 37)), (P b).card = 2 at hcards
  change ∀ b ∈ ({c0, c1, c2} : Finset (Fin 37)), ∀ u ∈ P b, ∀ v ∈ P b, u ≠ v →
    Disjoint (canonical i u) (canonical i v) at hdisj
  change Disjoint (P c0) (P c1) at d01
  change Disjoint (P c0) (P c2) at d02
  change Disjoint (P c1) (P c2) at d12
  have find_k : ∀ b ∈ ({c0, c1, c2} : Finset (Fin 37)), ∃ k : Fin 12, P b = edgeSet i w k := by
    intro b hb
    obtain ⟨u, v, huv, hPeq⟩ := card_eq_two.mp (hcards b hb)
    have hsub : P b ⊆ nbrs := by
      rw [← hcov]
      intro z hz
      rcases by simpa using hb with rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ hz)
      · exact mem_union_left _ (mem_union_right _ hz)
      · exact mem_union_right _ hz
    have huN : u ∈ nbrs := hsub (hPeq ▸ mem_insert_self u _)
    have hvN : v ∈ nbrs := hsub (hPeq ▸ mem_insert_of_mem (mem_singleton_self v))
    have huvD := hdisj b hb u (hPeq ▸ mem_insert_self u _) v (hPeq ▸ mem_insert_of_mem (mem_singleton_self v)) huv
    obtain ⟨k, hk⟩ := pair_in_edgeSet i w u huN v hvN huv huvD
    exact ⟨k, hPeq.trans hk⟩
  obtain ⟨k0, hk0⟩ := find_k c0 (by simp)
  obtain ⟨k1, hk1⟩ := find_k c1 (by simp)
  obtain ⟨k2, hk2⟩ := find_k c2 (by simp)
  rw [hk0] at d01 d02 hcov
  rw [hk1] at d01 d12 hcov
  rw [hk2] at d02 d12 hcov
  have hval := validTriple_of_edges i w k0 k1 k2 d01 d02 d12 hcov
  let res := findMatching i w k0 k1 k2
  have hmatch := findMatching_ok i w k0 k1 k2 hval
  let m := res.1
  let perm := res.2
  have hAnd4 : ∀ {a b c d : Bool}, (a && b && c && d) = true → a = true ∧ b = true ∧ c = true ∧ d = true := by
    intro a b c d habcd; cases a <;> cases b <;> cases c <;> cases d <;> simp_all
  obtain ⟨hmLenD, hp0, hp1, hp2⟩ := hAnd4 hmatch
  have hmLen : m.val < (matchingsList i w).length := of_decide_eq_true hmLenD
  have pairEq_set : ∀ (a b : Fin 19 × Fin 19), pairEq a b = true → ({a.1, a.2} : Finset (Fin 19)) = {b.1, b.2} := by
    intro a b hab
    simp only [pairEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, pair_comm]
  let cs := perm3 c0 c1 c2 perm
  let js := perm3 k0 k1 k2 perm
  have hperm_all : ∀ q : Fin 6,
      let c := perm3 c0 c1 c2 q
      let j := perm3 k0 k1 k2 q
      c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2 ∧
      M (.inr (.inl c.1)) (.inl t) = true ∧
      M (.inr (.inl c.2.1)) (.inl t) = true ∧
      M (.inr (.inl c.2.2)) (.inl t) = true ∧
      P c.1 = edgeSet i w j.1 ∧ P c.2.1 = edgeSet i w j.2.1 ∧ P c.2.2 = edgeSet i w j.2.2 := by
    intro q
    fin_cases q <;>
      exact ⟨by first | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm,
        by first | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm,
        by first | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm,
        by first | exact ht0 | exact ht1 | exact ht2,
        by first | exact ht0 | exact ht1 | exact ht2,
        by first | exact ht0 | exact ht1 | exact ht2,
        by first | exact hk0 | exact hk1 | exact hk2,
        by first | exact hk0 | exact hk1 | exact hk2,
        by first | exact hk0 | exact hk1 | exact hk2⟩
  obtain ⟨hc01, hc02, hc12, hct0, hct1, hct2, hP0, hP1, hP2⟩ := hperm_all perm
  refine ⟨cs.1, cs.2.1, cs.2.2, m, hc01, hc02, hc12, hmLen, hct0, hct1, hct2, ?_, ?_, ?_⟩
  · exact hP0.trans (pairEq_set _ _ hp0)
  · exact hP1.trans (pairEq_set _ _ hp1)
  · exact hP2.trans (pairEq_set _ _ hp2)

private lemma apply_six_lines {M : Incidence} {i : Fin 4} (_h : Valid M)
    (hc : ∀ p, heavyInside M p = canonical i p)
    (e0 : Equiv.Perm (Fin 6)) (π : Equiv.Perm (Fin 19))
    (hPres : ∀ p, (canonical i (π p)).map e0.toEmbedding = canonical i p)
    (N : Incidence) (hNeq : N = relabel M e0.symm 1 1 π 1)
    (hNV : Valid N)
    (b0 b1 b2 b3 b4 b5 : Fin 37)
    (h01 : b0 ≠ b1) (h02 : b0 ≠ b2) (h12 : b1 ≠ b2)
    (h34 : b3 ≠ b4) (h35 : b3 ≠ b5) (h45 : b4 ≠ b5)
    (hdisj : ∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), ∀ c ∈ ({b3, b4, b5} : Finset (Fin 37)), b ≠ c)
    (tA tB : Fin 19)
    (ts : List (Fin 19 × Fin 19))
    (hl0 : ∀ p : Fin 19, N (.inr (.inl b0)) (.inl p) = decide (p = tA ∨ p = (ts.getD 0 (0,0)).1 ∨ p = (ts.getD 0 (0,0)).2))
    (hl1 : ∀ p : Fin 19, N (.inr (.inl b1)) (.inl p) = decide (p = tA ∨ p = (ts.getD 1 (0,0)).1 ∨ p = (ts.getD 1 (0,0)).2))
    (hl2 : ∀ p : Fin 19, N (.inr (.inl b2)) (.inl p) = decide (p = tA ∨ p = (ts.getD 2 (0,0)).1 ∨ p = (ts.getD 2 (0,0)).2))
    (hl3 : ∀ p : Fin 19, N (.inr (.inl b3)) (.inl p) = decide (p = tB ∨ p = (ts.getD 3 (0,0)).1 ∨ p = (ts.getD 3 (0,0)).2))
    (hl4 : ∀ p : Fin 19, N (.inr (.inl b4)) (.inl p) = decide (p = tB ∨ p = (ts.getD 4 (0,0)).1 ∨ p = (ts.getD 4 (0,0)).2))
    (hl5 : ∀ p : Fin 19, N (.inr (.inl b5)) (.inl p) = decide (p = tB ∨ p = (ts.getD 5 (0,0)).1 ∨ p = (ts.getD 5 (0,0)).2)) :
    ∃ (f : Equiv.Perm (Fin 37)),
      Valid (relabel M e0.symm f 1 π 1) ∧
      (∀ p, heavyInside (relabel M e0.symm f 1 π 1) p = canonical i p) ∧
      ∀ b : Fin 6, ∀ p : Fin 19,
        let t := if b.val < 3 then tA else tB
        let u := ts.getD b.val (0,0)
        (relabel M e0.symm f 1 π 1) (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) =
          decide (p = t ∨ p = u.1 ∨ p = u.2) := by
  let L : Fin 6 → Fin 37
    | 0 => b0
    | 1 => b1
    | 2 => b2
    | 3 => b3
    | 4 => b4
    | _ => b5
  have h0 : L 0 = b0 := rfl
  have h1 : L 1 = b1 := rfl
  have h2 : L 2 = b2 := rfl
  have h3 : L 3 = b3 := rfl
  have h4 : L 4 = b4 := rfl
  have h5 : L 5 = b5 := rfl
  have h03 : b0 ≠ b3 := hdisj b0 (by simp) b3 (by simp)
  have h04 : b0 ≠ b4 := hdisj b0 (by simp) b4 (by simp)
  have h05 : b0 ≠ b5 := hdisj b0 (by simp) b5 (by simp)
  have h13 : b1 ≠ b3 := hdisj b1 (by simp) b3 (by simp)
  have h14 : b1 ≠ b4 := hdisj b1 (by simp) b4 (by simp)
  have h15 : b1 ≠ b5 := hdisj b1 (by simp) b5 (by simp)
  have h23 : b2 ≠ b3 := hdisj b2 (by simp) b3 (by simp)
  have h24 : b2 ≠ b4 := hdisj b2 (by simp) b4 (by simp)
  have h25 : b2 ≠ b5 := hdisj b2 (by simp) b5 (by simp)
  have hLinj : Function.Injective L := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.reduceFinMk, h0, h1, h2, h3, h4, h5] at hab ⊢
    all_goals first
      | rfl
      | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h12
      | exact absurd hab h01.symm | exact absurd hab h02.symm | exact absurd hab h12.symm
      | exact absurd hab h34 | exact absurd hab h35 | exact absurd hab h45
      | exact absurd hab h34.symm | exact absurd hab h35.symm | exact absurd hab h45.symm
      | exact absurd hab h03 | exact absurd hab h04 | exact absurd hab h05
      | exact absurd hab h13 | exact absurd hab h14 | exact absurd hab h15
      | exact absurd hab h23 | exact absurd hab h24 | exact absurd hab h25
      | exact absurd hab h03.symm | exact absurd hab h04.symm | exact absurd hab h05.symm
      | exact absurd hab h13.symm | exact absurd hab h14.symm | exact absurd hab h15.symm
      | exact absurd hab h23.symm | exact absurd hab h24.symm | exact absurd hab h25.symm
  obtain ⟨f, hf⟩ := exists_perm_prefix 6 (by decide : 6 ≤ 37) L hLinj
  have hEq : relabel M e0.symm f 1 π 1 = relabel N 1 f 1 1 1 := by
    rw [hNeq, relabel_row37_after]
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [hEq]; exact relabel_valid hNV 1 f 1 1 1
  · intro p
    have : heavyInside (relabel M e0.symm f 1 π 1) p = (heavyInside M (π p)).map e0.toEmbedding :=
      heavyInside_relabel e0 f 1 π 1 p
    rw [this, hc (π p)]
    exact hPres p
  · intro b p
    rw [hEq]
    change N (.inr (.inl (f ⟨b.val, by omega⟩))) (.inl p) = _
    rw [hf b]
    fin_cases b
    · change N (.inr (.inl (L 0))) (.inl p) = decide (p = tA ∨ p = (ts.getD 0 (0,0)).1 ∨ p = (ts.getD 0 (0,0)).2)
      rw [h0]; exact hl0 p
    · change N (.inr (.inl (L 1))) (.inl p) = decide (p = tA ∨ p = (ts.getD 1 (0,0)).1 ∨ p = (ts.getD 1 (0,0)).2)
      rw [h1]; exact hl1 p
    · change N (.inr (.inl (L 2))) (.inl p) = decide (p = tA ∨ p = (ts.getD 2 (0,0)).1 ∨ p = (ts.getD 2 (0,0)).2)
      rw [h2]; exact hl2 p
    · change N (.inr (.inl (L 3))) (.inl p) = decide (p = tB ∨ p = (ts.getD 3 (0,0)).1 ∨ p = (ts.getD 3 (0,0)).2)
      rw [h3]; exact hl3 p
    · change N (.inr (.inl (L 4))) (.inl p) = decide (p = tB ∨ p = (ts.getD 4 (0,0)).1 ∨ p = (ts.getD 4 (0,0)).2)
      rw [h4]; exact hl4 p
    · change N (.inr (.inl (L 5))) (.inl p) = decide (p = tB ∨ p = (ts.getD 5 (0,0)).1 ∨ p = (ts.getD 5 (0,0)).2)
      rw [h5]; exact hl5 p

private lemma map_line_eq {M : Incidence} (h3 : ∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3)
    (b : Fin 37) (t : Fin 19) (pr tgt : Fin 19 × Fin 19)
    (ht : M (.inr (.inl b)) (.inl t) = true)
    (hP : (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase t = {pr.1, pr.2})
    (e0 : Equiv.Perm (Fin 6)) (σ : Equiv.Perm (Fin 19))
    (hpair : pairEq (σ pr.1, σ pr.2) tgt = true) :
    ∀ p : Fin 19, (relabel M e0.symm 1 1 σ.symm 1) (.inr (.inl b)) (.inl p) =
      decide (p = σ t ∨ p = tgt.1 ∨ p = tgt.2) := by
  have hOrig := line_eq_triple h3 b ht hP
  have hPairSet : ({σ pr.1, σ pr.2} : Finset (Fin 19)) = {tgt.1, tgt.2} := by
    simp only [pairEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, pair_comm]
  intro p
  change M (.inr (.inl b)) (.inl (σ.symm p)) = _
  rw [hOrig (σ.symm p)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have hmem : p = tgt.1 ∨ p = tgt.2 ↔ p = σ pr.1 ∨ p = σ pr.2 := by
    have h1 : p ∈ ({tgt.1, tgt.2} : Finset (Fin 19)) ↔ p ∈ ({σ pr.1, σ pr.2} : Finset (Fin 19)) := by
      rw [hPairSet]
    simpa [mem_insert, mem_singleton] using h1
  rw [hmem]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (by rw [← h, Equiv.apply_symm_apply])
    · exact Or.inr (Or.inl (by rw [← h, Equiv.apply_symm_apply]))
    · exact Or.inr (Or.inr (by rw [← h, Equiv.apply_symm_apply]))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Equiv.symm_apply_apply σ t)
    · exact Or.inr (Or.inl (Equiv.symm_apply_apply σ pr.1))
    · exact Or.inr (Or.inr (Equiv.symm_apply_apply σ pr.2))

private lemma list_getD_mem {α : Type} (xs : List α) (k : Nat) (d : α) (hk : k < xs.length) :
    xs.getD k d ∈ xs := by
  induction xs generalizing k with
  | nil => cases hk
  | cons x xs ih =>
    cases k with
    | zero => simp [List.getD]
    | succ k =>
      simp only [List.getD, List.getElem?_cons_succ, List.mem_cons]
      exact Or.inr (ih k (Nat.lt_of_succ_lt_succ hk))

private lemma permMatches_elim {N : Incidence} {t : Fin 19}
    {x0 x1 x2 : Fin 37} {u0 u1 u2 t0 t1 t2 : Fin 19 × Fin 19}
    (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx12 : x1 ≠ x2)
    (hl0 : ∀ pr : Fin 19 × Fin 19, pairEq u0 pr = true → ∀ p, N (.inr (.inl x0)) (.inl p) = decide (p = t ∨ p = pr.1 ∨ p = pr.2))
    (hl1 : ∀ pr : Fin 19 × Fin 19, pairEq u1 pr = true → ∀ p, N (.inr (.inl x1)) (.inl p) = decide (p = t ∨ p = pr.1 ∨ p = pr.2))
    (hl2 : ∀ pr : Fin 19 × Fin 19, pairEq u2 pr = true → ∀ p, N (.inr (.inl x2)) (.inl p) = decide (p = t ∨ p = pr.1 ∨ p = pr.2))
    (q : Fin 6) (hq : permMatches [u0, u1, u2] [t0, t1, t2] q = true) :
    let c := perm3 x0 x1 x2 q
    (∀ p, N (.inr (.inl c.1)) (.inl p) = decide (p = t ∨ p = t0.1 ∨ p = t0.2)) ∧
    (∀ p, N (.inr (.inl c.2.1)) (.inl p) = decide (p = t ∨ p = t1.1 ∨ p = t1.2)) ∧
    (∀ p, N (.inr (.inl c.2.2)) (.inl p) = decide (p = t ∨ p = t2.1 ∨ p = t2.2)) ∧
    c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2 ∧ ({c.1, c.2.1, c.2.2} : Finset (Fin 37)) = {x0, x1, x2} := by
  dsimp only [permMatches] at hq
  rw [Bool.and_eq_true, Bool.and_eq_true] at hq
  fin_cases q <;> dsimp only [perm3] at hq ⊢ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by ext z; simp only [mem_insert, mem_singleton]; tauto⟩
  · exact hl0 t0 hq.1.1
  · exact hl1 t1 hq.1.2
  · exact hl2 t2 hq.2
  · exact hx01
  · exact hx02
  · exact hx12
  · exact hl0 t0 hq.1.1
  · exact hl2 t1 hq.1.2
  · exact hl1 t2 hq.2
  · exact hx02
  · exact hx01
  · exact hx12.symm
  · exact hl1 t0 hq.1.1
  · exact hl0 t1 hq.1.2
  · exact hl2 t2 hq.2
  · exact hx01.symm
  · exact hx12
  · exact hx02
  · exact hl1 t0 hq.1.1
  · exact hl2 t1 hq.1.2
  · exact hl0 t2 hq.2
  · exact hx12
  · exact hx01.symm
  · exact hx02.symm
  · exact hl2 t0 hq.1.1
  · exact hl0 t1 hq.1.2
  · exact hl1 t2 hq.2
  · exact hx02.symm
  · exact hx12.symm
  · exact hx01
  · exact hl2 t0 hq.1.1
  · exact hl1 t1 hq.1.2
  · exact hl0 t2 hq.2
  · exact hx12.symm
  · exact hx02.symm
  · exact hx01.symm

private lemma normalize_triple_pairs (i : Fin 4) (M : Incidence)
    (h : Valid M) (hc : ∀ p, heavyInside M p = canonical i p) :
    ∃ (e0 : Equiv.Perm (Fin 6)) (f : Equiv.Perm (Fin 37)) (π : Equiv.Perm (Fin 19)) (s : Fin 7),
      s.val < (targetPairsList[i.val]!).length ∧
      Valid (relabel M e0.symm f 1 π 1) ∧
      (∀ p, heavyInside (relabel M e0.symm f 1 π 1) p = canonical i p) ∧
      ∀ b : Fin 6, ∀ p : Fin 19,
        let t := if b.val < 3 then triplePt i 0 else triplePt i 1
        let u := (targetPairs i s).getD b.val (0,0)
        (relabel M e0.symm f 1 π 1) (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) =
          decide (p = t ∨ p = u.1 ∨ p = u.2) := by
  obtain ⟨b0, b1, b2, m0, h01, h02, h12, hm0Len, ht0, ht1, ht2, hP0, hP1, hP2⟩ :=
    line_matching_setup i 0 M h hc
  obtain ⟨b3, b4, b5, m1, h34, h35, h45, hm1Len, ht3, ht4, ht5, hP3, hP4, hP5⟩ :=
    line_matching_setup i 1 M h hc
  have hdisj : ∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), ∀ c ∈ ({b3, b4, b5} : Finset (Fin 37)), b ≠ c := by
    intro b hb c hc' heq
    subst heq
    have ⟨hne, hsh⟩ := triple_pts_ne_and_share i
    have hbt0 : M (.inr (.inl b)) (.inl (triplePt i 0)) = true := by
      rcases by simpa using hb with rfl | rfl | rfl <;> assumption
    have hbt1 : M (.inr (.inl b)) (.inl (triplePt i 1)) = true := by
      rcases by simpa using hc' with rfl | rfl | rfl <;> assumption
    exact lines_disjoint_at_shared_triple h hc hne hsh b ⟨hbt0, hbt1⟩
  have hDisjMatch : disjointMatchings i m0 m1 = true := by
    dsimp only [disjointMatchings]
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true']
    have noEq : ∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), ∀ c ∈ ({b3, b4, b5} : Finset (Fin 37)),
        ∀ pr0 pr1 : Fin 19 × Fin 19,
        (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase (triplePt i 0) = {pr0.1, pr0.2} →
        (univ.filter fun p : Fin 19 => M (.inr (.inl c)) (.inl p) = true).erase (triplePt i 1) = {pr1.1, pr1.2} →
        pairEq pr0 pr1 = false := by
      intro b hb c hc' pr0 pr1 hPb hPc
      by_contra hneF
      have hpeq : pairEq pr0 pr1 = true := Bool.eq_true_of_not_eq_false hneF
      have hSetEq : ({pr0.1, pr0.2} : Finset (Fin 19)) = {pr1.1, pr1.2} := by
        simp only [pairEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpeq
        rcases hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, pair_comm]
      have hbc : b ≠ c := hdisj b hb c hc'
      have h1in : pr0.1 ∈ (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase (triplePt i 0) := by
        rw [hPb]; exact mem_insert_self _ _
      have h2in : pr0.2 ∈ (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase (triplePt i 0) := by
        rw [hPb]; exact mem_insert_of_mem (mem_singleton_self _)
      have h1in' : pr0.1 ∈ (univ.filter fun p : Fin 19 => M (.inr (.inl c)) (.inl p) = true).erase (triplePt i 1) := by
        rw [hPc, ← hSetEq]; exact mem_insert_self _ _
      have h2in' : pr0.2 ∈ (univ.filter fun p : Fin 19 => M (.inr (.inl c)) (.inl p) = true).erase (triplePt i 1) := by
        rw [hPc, ← hSetEq]; exact mem_insert_of_mem (mem_singleton_self _)
      have h1ne2 : pr0.1 ≠ pr0.2 := by
        have hCard : ({pr0.1, pr0.2} : Finset (Fin 19)).card = 2 := by
          rw [← hPb]
          have htm : triplePt i 0 ∈ univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true := by
            rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
            rcases by simpa using hb with rfl | rfl | rfl <;> assumption
          rw [card_erase_of_mem htm, h.2.2.2.2.2.1 b]
        intro eq12; rw [eq12, pair_eq_singleton, card_singleton] at hCard; omega
      have hb1 : M (.inr (.inl b)) (.inl pr0.1) = true := (mem_filter.mp (mem_erase.mp h1in).2).2
      have hb2 : M (.inr (.inl b)) (.inl pr0.2) = true := (mem_filter.mp (mem_erase.mp h2in).2).2
      have hc1 : M (.inr (.inl c)) (.inl pr0.1) = true := (mem_filter.mp (mem_erase.mp h1in').2).2
      have hc2 : M (.inr (.inl c)) (.inl pr0.2) = true := (mem_filter.mp (mem_erase.mp h2in').2).2
      have heq := (h.2.2.1 (.inr (.inl b)) (.inr (.inl c)) (by simp [hbc])).unique ⟨hb1, hc1⟩ ⟨hb2, hc2⟩
      exact h1ne2 (Sum.inl.inj heq)
    intro pr0 hpr0 pr1 hpr1
    rcases hpr0 with rfl | rfl | rfl <;> rcases hpr1 with rfl | rfl | rfl
    · exact noEq b0 (by simp) b3 (by simp) _ _ hP0 hP3
    · exact noEq b0 (by simp) b4 (by simp) _ _ hP0 hP4
    · exact noEq b0 (by simp) b5 (by simp) _ _ hP0 hP5
    · exact noEq b1 (by simp) b3 (by simp) _ _ hP1 hP3
    · exact noEq b1 (by simp) b4 (by simp) _ _ hP1 hP4
    · exact noEq b1 (by simp) b5 (by simp) _ _ hP1 hP5
    · exact noEq b2 (by simp) b3 (by simp) _ _ hP2 hP3
    · exact noEq b2 (by simp) b4 (by simp) _ _ hP2 hP4
    · exact noEq b2 (by simp) b5 (by simp) _ _ hP2 hP5
  let res := findSym i m0 m1
  have hSymApp := findSym_ok i m0 m1 hm0Len hm1Len hDisjMatch
  let symIdx := res.1
  let s := res.2.1
  let permA := res.2.2.1
  let permB := res.2.2.2
  dsimp only [symApplies] at hSymApp
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hSymApp
  rcases hSymApp with ⟨⟨hSymLen, hsLen⟩, hPermMatch⟩
  let entry := (symBank i).getD symIdx.val ([], [])
  have hEntryMem : entry ∈ symBank i := list_getD_mem (symBank i) symIdx.val ([], []) hSymLen
  have hEntryValid : validSym i entry = true :=
    List.all_eq_true.mp (symBank_ok i) entry hEntryMem
  have hEntryValid' := hEntryValid
  simp only [validSym, Bool.and_eq_true] at hEntryValid'
  let hp6 : isPerm6 entry.1 = true := hEntryValid'.1.1
  let hp19 : isPerm19 entry.2 = true := hEntryValid'.1.2
  let e0 : Equiv.Perm (Fin 6) := Equiv.ofBijective (applyPerm6 entry.1) (isPerm6_bijective entry.1 hp6)
  let σ : Equiv.Perm (Fin 19) := Equiv.ofBijective (applyPerm19 entry.2) (isPerm19_bijective entry.2 hp19)
  have hσ_canon : ∀ p : Fin 19, (canonical i p).map e0.toEmbedding = canonical i (σ p) :=
    validSym_canonical i entry hEntryValid
  have hπ_canon : ∀ p : Fin 19, (canonical i (σ.symm p)).map e0.toEmbedding = canonical i p := by
    intro p
    simpa [Equiv.apply_symm_apply] using hσ_canon (σ.symm p)
  let N := relabel M e0.symm 1 1 σ.symm 1
  have hNV : Valid N := relabel_valid h e0.symm 1 1 σ.symm 1
  let tgt := targetPairs i s
  let ts0 := tripleOfPairs i 0 m0
  let ts1 := tripleOfPairs i 1 m1
  have hN_line0 : ∀ (b : Fin 37) (t : Fin 19) (pr tgtp : Fin 19 × Fin 19),
      M (.inr (.inl b)) (.inl t) = true →
      (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase t = {pr.1, pr.2} →
      pairEq (σ pr.1, σ pr.2) tgtp = true →
      ∀ p : Fin 19, N (.inr (.inl b)) (.inl p) = decide (p = σ t ∨ p = tgtp.1 ∨ p = tgtp.2) :=
    fun b t pr tgtp hbt hP hpr p => map_line_eq h.2.2.2.2.2.1 b t pr tgtp hbt hP e0 σ hpr p
  by_cases hFlip : applyPerm19 entry.2 (triplePt i 0) == triplePt i 0 &&
      applyPerm19 entry.2 (triplePt i 1) == triplePt i 1
  · rw [if_pos hFlip] at hPermMatch
    rw [Bool.and_eq_true] at hPermMatch
    rcases hPermMatch with ⟨hPA, hPB⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hFlip
    have hσt0 : σ (triplePt i 0) = triplePt i 0 := hFlip.1
    have hσt1 : σ (triplePt i 1) = triplePt i 1 := hFlip.2
    obtain ⟨hl0, hl1, hl2, hc01, hc02, hc12, hSetA⟩ := permMatches_elim h01 h02 h12
      (fun pr hpr => hσt0 ▸ hN_line0 b0 (triplePt i 0) ts0.1 pr ht0 hP0 hpr)
      (fun pr hpr => hσt0 ▸ hN_line0 b1 (triplePt i 0) ts0.2.1 pr ht1 hP1 hpr)
      (fun pr hpr => hσt0 ▸ hN_line0 b2 (triplePt i 0) ts0.2.2 pr ht2 hP2 hpr)
      permA hPA
    obtain ⟨hl3, hl4, hl5, hc34, hc35, hc45, hSetB⟩ := permMatches_elim h34 h35 h45
      (fun pr hpr => hσt1 ▸ hN_line0 b3 (triplePt i 1) ts1.1 pr ht3 hP3 hpr)
      (fun pr hpr => hσt1 ▸ hN_line0 b4 (triplePt i 1) ts1.2.1 pr ht4 hP4 hpr)
      (fun pr hpr => hσt1 ▸ hN_line0 b5 (triplePt i 1) ts1.2.2 pr ht5 hP5 hpr)
      permB hPB
    let cA := perm3 b0 b1 b2 permA
    let cB := perm3 b3 b4 b5 permB
    have hdisjAB : ∀ b ∈ ({cA.1, cA.2.1, cA.2.2} : Finset (Fin 37)), ∀ c ∈ ({cB.1, cB.2.1, cB.2.2} : Finset (Fin 37)), b ≠ c := by
      intro b hb c hc'; rw [hSetA] at hb; rw [hSetB] at hc'; exact hdisj b hb c hc'
    obtain ⟨f, hFV, hFc, hFts⟩ := apply_six_lines h hc e0 σ.symm hπ_canon N rfl hNV
      cA.1 cA.2.1 cA.2.2 cB.1 cB.2.1 cB.2.2 hc01 hc02 hc12 hc34 hc35 hc45 hdisjAB
      (triplePt i 0) (triplePt i 1) tgt hl0 hl1 hl2 hl3 hl4 hl5
    exact ⟨e0, f, σ.symm, s, hsLen, hFV, hFc, hFts⟩
  · rw [if_neg hFlip] at hPermMatch
    by_cases hFlip2 : applyPerm19 entry.2 (triplePt i 0) == triplePt i 1 &&
        applyPerm19 entry.2 (triplePt i 1) == triplePt i 0
    · rw [if_pos hFlip2] at hPermMatch
      rw [Bool.and_eq_true] at hPermMatch
      rcases hPermMatch with ⟨hPA, hPB⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hFlip2
      have hσt0 : σ (triplePt i 0) = triplePt i 1 := hFlip2.1
      have hσt1 : σ (triplePt i 1) = triplePt i 0 := hFlip2.2
      obtain ⟨hl0, hl1, hl2, hc34, hc35, hc45, hSetA⟩ := permMatches_elim h34 h35 h45
        (fun pr hpr => hσt1 ▸ hN_line0 b3 (triplePt i 1) ts1.1 pr ht3 hP3 hpr)
        (fun pr hpr => hσt1 ▸ hN_line0 b4 (triplePt i 1) ts1.2.1 pr ht4 hP4 hpr)
        (fun pr hpr => hσt1 ▸ hN_line0 b5 (triplePt i 1) ts1.2.2 pr ht5 hP5 hpr)
        permA hPA
      obtain ⟨hl3, hl4, hl5, hc01, hc02, hc12, hSetB⟩ := permMatches_elim h01 h02 h12
        (fun pr hpr => hσt0 ▸ hN_line0 b0 (triplePt i 0) ts0.1 pr ht0 hP0 hpr)
        (fun pr hpr => hσt0 ▸ hN_line0 b1 (triplePt i 0) ts0.2.1 pr ht1 hP1 hpr)
        (fun pr hpr => hσt0 ▸ hN_line0 b2 (triplePt i 0) ts0.2.2 pr ht2 hP2 hpr)
        permB hPB
      let cA := perm3 b3 b4 b5 permA
      let cB := perm3 b0 b1 b2 permB
      have hdisjAB : ∀ b ∈ ({cA.1, cA.2.1, cA.2.2} : Finset (Fin 37)), ∀ c ∈ ({cB.1, cB.2.1, cB.2.2} : Finset (Fin 37)), b ≠ c := by
        intro b hb c hc'; rw [hSetA] at hb; rw [hSetB] at hc'; exact (hdisj c hc' b hb).symm
      obtain ⟨f, hFV, hFc, hFts⟩ := apply_six_lines h hc e0 σ.symm hπ_canon N rfl hNV
        cA.1 cA.2.1 cA.2.2 cB.1 cB.2.1 cB.2.2 hc34 hc35 hc45 hc01 hc02 hc12 hdisjAB
        (triplePt i 0) (triplePt i 1) tgt hl0 hl1 hl2 hl3 hl4 hl5
      exact ⟨e0, f, σ.symm, s, hsLen, hFV, hFc, hFts⟩
    · rw [if_neg hFlip2] at hPermMatch
      simp at hPermMatch

private lemma normalize_all (i : Fin 4) (M : Incidence)
    (h : Valid M) (hc : ∀ p, heavyInside M p = canonical i p) :
    ∃ (e0 : Equiv.Perm (Fin 6)) (f : Equiv.Perm (Fin 37)) (r : Equiv.Perm (Fin 68))
      (π : Equiv.Perm (Fin 19)) (ε : Equiv.Perm (Fin 92)) (s : Fin 7),
      s.val < (targetPairsList[i.val]!).length ∧
      let N := relabel M e0.symm f r π ε
      Valid N ∧
      (∀ p, heavyInside N p = canonical i p) ∧
      (∀ q, heavyOutside N q = canonicalExt i q) ∧
      (∀ c p, N (.inr (.inr c)) (.inl p) = decide (canonicalG i c = p)) ∧
      ∀ b : Fin 6, ∀ p : Fin 19,
        let t := if b.val < 3 then triplePt i 0 else triplePt i 1
        let u := (targetPairs i s).getD b.val (0,0)
        N (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) =
          decide (p = t ∨ p = u.1 ∨ p = u.2) := by
  obtain ⟨e0, f, π, s, hsLen, h2V, h2c, h2ts⟩ := normalize_triple_pairs i M h hc
  let M2 := relabel M e0.symm f 1 π 1
  have hForm : layoutOf (canonicalExt i) = ((univ : Finset (Fin 6)).powersetCard 2).filter
      (fun T => ∀ p : Fin 19, ¬ T ⊆ heavyInside M2 p) := by
    dsimp only [M2]
    simp_rw [h2c]
    exact canonicalExt_layout i
  have hGcards : ∀ p : Fin 19, (univ.filter fun c => canonicalG i c = p).card = (heavyInside M2 p).card + 2 := by
    dsimp only [M2]
    simp_rw [h2c]
    exact canonicalG_cards i
  obtain ⟨ε, ρ, hExt, hOne⟩ := reorder_outer_matrices M2 (canonicalExt i) (canonicalG i) h2V
    (canonicalExt_overlap i) (canonicalExt_rows i) hForm hGcards
  have hNeq : relabel M e0.symm f ρ π ε = relabel M2 1 1 ρ 1 ε := by
    funext l p; rcases l with a | (b | c) <;> rcases p with p | q <;> simp [M2, relabel]
  refine ⟨e0, f, ρ, π, ε, s, hsLen, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hNeq]; exact relabel_valid h2V 1 1 ρ 1 ε
  · intro p
    have he : heavyInside (relabel M e0.symm f ρ π ε) p = heavyInside M2 p := by
      ext a; simp [M2, heavyInside, relabel]
    exact he.trans (h2c p)
  · intro q
    have he : heavyOutside (relabel M e0.symm f ρ π ε) q = heavyOutside M2 (ε q) := by
      ext a; simp [M2, heavyOutside, relabel]
    exact he.trans (hExt q)
  · intro c p
    simpa [M2, relabel] using hOne c p
  · intro b p
    simpa [M2, relabel] using h2ts b p

private lemma list_getD_eq_getElem! {α : Type} [Inhabited α] (xs : List α) (k : Nat) :
    xs.getD k default = xs[k]! := by
  induction xs generalizing k with
  | nil => rfl
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k => simp [List.getD]

private lemma dMasks_getD_eq (i : Fin 4) (p : Fin 19) :
    (dMasks[i.val]!).getD p.val 0 = (dMasks[i.val]!)[p.val]! :=
  list_getD_eq_getElem! (dMasks[i.val]!) p.val

private lemma canonical_card_eq_dMask (i : Fin 4) (p : Fin 19) :
    (univ.filter fun a : Fin 6 => ((dMasks[i.val]!).getD p.val 0).testBit a.val).card =
      (canonical i p).card := by
  congr 1; ext a
  simp only [canonical, dMasks_getD_eq, mem_filter, mem_univ, true_and]

private lemma g_getD_eq (i : Fin 4) (c : Fin 68) :
    ((List.finRange 19).flatMap fun p =>
      List.replicate ((univ.filter fun a : Fin 6 => ((dMasks[i.val]!).getD p.val 0).testBit a.val).card + 2) p).getD c.val 0 =
      canonicalG i c := by
  simp only [canonical_card_eq_dMask]
  exact list_getD_eq_getElem! _ c.val

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68); let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) p := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) p := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ (M : R → P → Bool) (s : Fin 2),
  let D := [3,5,6,9,10,17,20,24,44,50,1,2,4,8,16,32,32,32,0]; let E := ([33] ++ (List.finRange 6).flatMap fun a => List.replicate ([5,6,6,6,6,5].getD a.val 0) (2^a.val))
  let g := (List.finRange 19).flatMap fun p => List.replicate ((univ.filter fun a : Fin 6 => (D.getD p.val 0).testBit a.val).card + 2) p
  let T : List (Fin 19 × Fin 19) := ([[(0,14),(5,11),(10,18),(1,13),(3,18),(10,12)],[(0,14),(5,18),(10,11),(1,13),(3,18),(10,12)]]).getD s.val []
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧ (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧ (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p, B M (.inl p) + 2*A M (.inl p) = 9) ∧ (∀ q, B M (.inr q) + 2*A M (.inr q) = 4) ∧
  (∀ a p, M (.inl a) (.inl p) = (D.getD p.val 0).testBit a.val) ∧ (∀ a q, M (.inl a) (.inr q) = (E.getD q.val 0).testBit a.val) ∧
  (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g.getD c.val 0 = p)) ∧
  ∀ (b : Fin 6) p, let t : Fin 19 := if b.val < 3 then 8 else 9; let u := T.getD b.val (0,0); M (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) = decide (p = t ∨ p = u.1 ∨ p = u.2)

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68); let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) p := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) p := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ (M : R → P → Bool) (s : Fin 3),
  let D := [3,5,6,9,10,17,20,33,44,50,2,4,8,8,16,16,32,32,0]; let E := ([24] ++ (List.finRange 6).flatMap fun a => List.replicate ([6,6,6,5,5,6].getD a.val 0) (2^a.val))
  let g := (List.finRange 19).flatMap fun p => List.replicate ((univ.filter fun a : Fin 6 => (D.getD p.val 0).testBit a.val).card + 2) p
  let T : List (Fin 19 × Fin 19) := ([[(0,14),(5,10),(15,18),(1,12),(3,11),(13,18)],[(0,14),(5,10),(15,18),(1,12),(3,18),(11,13)],[(0,14),(5,18),(10,15),(1,12),(3,18),(11,13)]]).getD s.val []
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧ (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧ (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p, B M (.inl p) + 2*A M (.inl p) = 9) ∧ (∀ q, B M (.inr q) + 2*A M (.inr q) = 4) ∧
  (∀ a p, M (.inl a) (.inl p) = (D.getD p.val 0).testBit a.val) ∧ (∀ a q, M (.inl a) (.inr q) = (E.getD q.val 0).testBit a.val) ∧
  (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g.getD c.val 0 = p)) ∧
  ∀ (b : Fin 6) p, let t : Fin 19 := if b.val < 3 then 8 else 9; let u := T.getD b.val (0,0); M (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) = decide (p = t ∨ p = u.1 ∨ p = u.2)

def H3 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68); let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) p := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) p := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ (M : R → P → Bool) (s : Fin 7),
  let D := [3,5,6,9,10,17,28,36,40,50,1,2,4,8,16,16,32,32,0]; let E := ([33] ++ (List.finRange 6).flatMap fun a => List.replicate ([5,6,6,6,6,5].getD a.val 0) (2^a.val))
  let g := (List.finRange 19).flatMap fun p => List.replicate ((univ.filter fun a : Fin 6 => (D.getD p.val 0).testBit a.val).card + 2) p
  let T : List (Fin 19 × Fin 19) := ([[(0,16),(10,11),(17,18),(1,13),(3,12),(10,18)],[(0,16),(10,11),(17,18),(1,13),(3,18),(10,12)],[(0,16),(10,17),(11,18),(1,13),(3,12),(10,18)],[(0,16),(10,17),(11,18),(1,13),(3,18),(10,12)],[(0,16),(10,18),(11,17),(1,13),(3,18),(10,12)],[(0,18),(10,16),(11,17),(1,13),(3,12),(10,18)],[(0,18),(10,16),(11,17),(1,13),(3,18),(10,12)]]).getD s.val []
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧ (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧ (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p, B M (.inl p) + 2*A M (.inl p) = 9) ∧ (∀ q, B M (.inr q) + 2*A M (.inr q) = 4) ∧
  (∀ a p, M (.inl a) (.inl p) = (D.getD p.val 0).testBit a.val) ∧ (∀ a q, M (.inl a) (.inr q) = (E.getD q.val 0).testBit a.val) ∧
  (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g.getD c.val 0 = p)) ∧
  ∀ (b : Fin 6) p, let t : Fin 19 := if b.val < 3 then 6 else 9; let u := T.getD b.val (0,0); M (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) = decide (p = t ∨ p = u.1 ∨ p = u.2)

def H4 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68); let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) p := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) p := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ (M : R → P → Bool) (s : Fin 6),
  let D := [3,5,6,9,10,17,20,24,33,44,50,2,4,8,16,32,32,0,0]; let E := ((List.finRange 6).flatMap fun a => List.replicate ([6,6,6,6,6,6].getD a.val 0) (2^a.val))
  let g := (List.finRange 19).flatMap fun p => List.replicate ((univ.filter fun a : Fin 6 => (D.getD p.val 0).testBit a.val).card + 2) p
  let T : List (Fin 19 × Fin 19) := ([[(0,14),(5,11),(17,18),(1,13),(3,17),(12,18)],[(0,14),(5,11),(17,18),(1,17),(3,18),(12,13)],[(0,14),(5,17),(11,18),(1,13),(3,17),(12,18)],[(0,14),(5,17),(11,18),(1,13),(3,18),(12,17)],[(0,14),(5,17),(11,18),(1,17),(3,18),(12,13)],[(0,17),(5,18),(11,14),(1,17),(3,18),(12,13)]]).getD s.val []
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧ (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧ (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p, B M (.inl p) + 2*A M (.inl p) = 9) ∧ (∀ q, B M (.inr q) + 2*A M (.inr q) = 4) ∧
  (∀ a p, M (.inl a) (.inl p) = (D.getD p.val 0).testBit a.val) ∧ (∀ a q, M (.inl a) (.inr q) = (E.getD q.val 0).testBit a.val) ∧
  (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g.getD c.val 0 = p)) ∧
  ∀ (b : Fin 6) p, let t : Fin 19 := if b.val < 3 then 9 else 10; let u := T.getD b.val (0,0); M (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) = decide (p = t ∨ p = u.1 ∨ p = u.2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro noP0 noP1 noP2 noP3
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4
  dsimp only
  rintro ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, _, e, i, hi⟩
  have hV : Valid M := ⟨rows, cols, rowPairs, colPairs, five, three, one, inside, outside⟩
  have rowsC : ∀ a : Fin 6, (univ.filter fun p : Fin 19 => a ∈ heavyInside M p).card = 5 := by
    intro a; simpa [heavyInside] using five a
  have hc_fn : (fun p : Fin 19 => univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = heavyInside M := rfl
  have hi' : (layoutOf (heavyInside M)).image (fun X => mask (X.map e.toEmbedding)) = (patterns[i.val]!).toFinset := by
    rw [← hc_fn]
    simpa [layoutOf, shared, mask, patterns] using hi
  obtain ⟨π0, hπ0⟩ := match_columns (heavyInside M) e i rowsC (column_overlap hV) hi'
  let M1 := relabel M e.symm 1 1 π0 1
  have hV1 : Valid M1 := relabel_valid hV e.symm 1 1 π0 1
  have hc1 : ∀ p, heavyInside M1 p = canonical i p := by
    intro p; rw [heavyInside_relabel e 1 1 π0 1 p]; exact hπ0 p
  obtain ⟨e0, f, r, π, ε, s, hsLen, hVN, hcN, hExtN, hOneN, htsN⟩ := normalize_all i M1 hV1 hc1
  let N := relabel M1 e0.symm f r π ε
  have hD_fin : ∀ a : Fin 6, ∀ p : Fin 19, N (.inl a) (.inl p) = ((dMasks[i.val]!).getD p.val 0).testBit a.val := by
    intro a p
    apply Bool.eq_iff_iff.mpr
    have ha : N (.inl a) (.inl p) = true ↔ a ∈ canonical i p := by
      rw [← hcN p]; simp [N, heavyInside]
    rw [ha]
    have hidx : (dMasks[i.val]!).getD p.val 0 = (dMasks[i.val]!)[p.val]! := dMasks_getD_eq i p
    rw [hidx]
    simp [canonical]
  have hE_fin : ∀ a : Fin 6, ∀ q : Fin 92, N (.inl a) (.inr q) = ((eMaskList i).getD q.val 0).testBit a.val := by
    intro a q
    apply Bool.eq_iff_iff.mpr
    have ha : N (.inl a) (.inr q) = true ↔ a ∈ canonicalExt i q := by
      rw [← hExtN q]; simp [N, heavyOutside]
    rw [ha]
    simp [canonicalExt]
  have hG_fin : ∀ c : Fin 68, ∀ p : Fin 19, N (.inr (.inr c)) (.inl p) =
      decide (((List.finRange 19).flatMap fun q =>
        List.replicate ((univ.filter fun a : Fin 6 => ((dMasks[i.val]!).getD q.val 0).testBit a.val).card + 2) q).getD c.val 0 = p) := by
    intro c p
    rw [g_getD_eq i c]
    exact hOneN c p
  have hts_fin : ∀ b : Fin 6, ∀ p : Fin 19,
      let t := if b.val < 3 then triplePt i 0 else triplePt i 1
      let u := (targetPairs i s).getD b.val (0,0)
      N (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) = decide (p = t ∨ p = u.1 ∨ p = u.2) := by
    intro b p
    exact htsN b p
  rcases hVN with ⟨Nrows, Ncols, Nrp, Ncp, Nfive, Nthree, None, Ninside, Noutside⟩
  fin_cases i
  · exact noP0 ⟨N, ⟨s.val, hsLen⟩, Nrows, Ncols, Nrp, Ncp, Nfive, Nthree, None, Ninside, Noutside,
      by simpa [dMasks] using hD_fin,
      by simpa [eMaskList, extMissing, extCounts] using hE_fin,
      by simpa [dMasks] using hG_fin,
      by simpa [targetPairs, targetPairsList, triplePt] using hts_fin⟩
  · exact noP1 ⟨N, ⟨s.val, hsLen⟩, Nrows, Ncols, Nrp, Ncp, Nfive, Nthree, None, Ninside, Noutside,
      by simpa [dMasks] using hD_fin,
      by simpa [eMaskList, extMissing, extCounts] using hE_fin,
      by simpa [dMasks] using hG_fin,
      by simpa [targetPairs, targetPairsList, triplePt] using hts_fin⟩
  · exact noP2 ⟨N, ⟨s.val, hsLen⟩, Nrows, Ncols, Nrp, Ncp, Nfive, Nthree, None, Ninside, Noutside,
      by simpa [dMasks] using hD_fin,
      by simpa [eMaskList, extMissing, extCounts] using hE_fin,
      by simpa [dMasks] using hG_fin,
      by simpa [targetPairs, targetPairsList, triplePt] using hts_fin⟩
  · exact noP3 ⟨N, ⟨s.val, hsLen⟩, Nrows, Ncols, Nrp, Ncp, Nfive, Nthree, None, Ninside, Noutside,
      by simpa [dMasks] using hD_fin,
      by simpa [eMaskList, extMissing, extCounts] using hE_fin,
      by simpa [dMasks] using hG_fin,
      by simpa [targetPairs, targetPairsList, triplePt] using hts_fin⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
