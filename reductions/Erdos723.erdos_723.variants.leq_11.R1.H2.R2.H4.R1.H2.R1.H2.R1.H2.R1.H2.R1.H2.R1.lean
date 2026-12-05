import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-! Fix the heavy supports and the medium row joining the two complementary triple points. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

-- The fiber counts and relabeling follow the one-triple normalization proof by @VashaTS.
private abbrev Columns := Fin 19 → Finset (Fin 6)

private def shared (C : Columns) : Finset (Fin 19) :=
  Finset.univ.filter fun p => 2 ≤ (C p).card

private def layout (C : Columns) : Finset (Finset (Fin 6)) :=
  (shared C).image C

private def fiber (C : Columns) (s : Finset (Fin 6)) : Finset (Fin 19) :=
  Finset.univ.filter fun p => C p = s

private lemma mem_fiber (C : Columns) (s : Finset (Fin 6)) (p : Fin 19) :
    p ∈ fiber C s ↔ C p = s := by simp [fiber]

private lemma injective_shared (C : Columns)
    (overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1) :
    (shared C : Set (Fin 19)).InjOn C := by
  intro p hp q hq same
  by_contra different
  have small := overlap p q different
  rw [same,Finset.inter_self] at small
  have many := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
  omega

private lemma high_fiber (C : Columns)
    (overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (s : Finset (Fin 6)) (many : 2 ≤ s.card) :
    (fiber C s).card = if s ∈ layout C then 1 else 0 := by
  by_cases yes : s ∈ layout C
  · rw [if_pos yes]
    obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp yes
    apply Finset.card_eq_one.mpr
    refine ⟨p,?_⟩
    ext q
    rw [mem_fiber,Finset.mem_singleton]
    constructor
    · intro hs
      have hq : q ∈ shared C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs.symm ▸ many⟩
      exact injective_shared C overlap hq hp (hs.trans eq.symm)
    · rintro rfl
      exact eq
  · rw [if_neg yes]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    have hs := (mem_fiber C s p).mp hp
    have here : p ∈ shared C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs.symm ▸ many⟩
    exact yes (hs ▸ Finset.mem_image_of_mem C here)

private lemma single_fiber (C : Columns)
    (overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (a : Fin 6) :
    (fiber C {a}).card + ((layout C).filter fun s => a ∈ s).card =
      (Finset.univ.filter fun p => a ∈ C p).card := by
  let high := (shared C).filter fun p => a ∈ C p
  have image_high : high.image C = (layout C).filter fun s => a ∈ s := by
    ext s
    constructor
    · rintro hs
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨sharedp,one⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ sharedp,one⟩
    · rintro hs
      obtain ⟨in_layout,one⟩ := Finset.mem_filter.mp hs
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp in_layout
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,one⟩,rfl⟩
  have inj : (high : Set (Fin 19)).InjOn C := by
    intro p hp q hq same
    exact injective_shared C overlap (Finset.filter_subset _ _ hp) (Finset.filter_subset _ _ hq) same
  have high_count := Finset.card_image_of_injOn inj
  rw [image_high] at high_count
  have apart : Disjoint (fiber C {a}) high := by
    rw [Finset.disjoint_left]
    intro p hf hp
    have hs := (mem_fiber C {a} p).mp hf
    have many := (Finset.mem_filter.mp ((Finset.mem_filter.mp hp).1)).2
    rw [hs,Finset.card_singleton] at many
    omega
  have cover : fiber C {a} ∪ high = Finset.univ.filter fun p => a ∈ C p := by
    ext p
    rw [Finset.mem_union, mem_fiber]
    have hit : p ∈ (Finset.univ.filter fun p => a ∈ C p) ↔ a ∈ C p := by simp
    rw [hit]
    constructor
    · rintro (one | above)
      · rw [one]
        simp
      · exact (Finset.mem_filter.mp above).2
    · intro on_a
      by_cases many : 2 ≤ (C p).card
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p,many⟩,on_a⟩)
      · apply Or.inl
        symm
        apply Finset.eq_of_subset_of_card_le ((Finset.singleton_subset_iff).mpr on_a)
        rw [Finset.card_singleton]
        omega
  rw [high_count,← Finset.card_union_of_disjoint apart,cover]

private lemma sum_fibers (C : Columns) : (∑ s : Finset (Fin 6), (fiber C s).card) = 19 := by
  calc
    _ = ∑ s : Finset (Fin 6), ∑ p : Fin 19, if C p = s then (1 : Nat) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_filter]
      simp [fiber]
    _ = ∑ p : Fin 19, ∑ s : Finset (Fin 6), if C p = s then (1 : Nat) else 0 := Finset.sum_comm
    _ = 19 := by simp [eq_comm]

private theorem relabel_columns (C D : Columns)
    (c_overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (d_overlap : ∀ p q, p ≠ q → (D p ∩ D q).card ≤ 1)
    (c_row : ∀ a, (Finset.univ.filter fun p => a ∈ C p).card = 5)
    (d_row : ∀ a, (Finset.univ.filter fun p => a ∈ D p).card = 5)
    (same : layout C = layout D) :
    ∃ e : Equiv.Perm (Fin 19), ∀ p, D (e p) = C p := by
  classical
  have counts_ne (s : Finset (Fin 6)) (nonzero : s ≠ ∅) : (fiber C s).card = (fiber D s).card := by
    by_cases large : 2 ≤ s.card
    · rw [high_fiber C c_overlap s large,high_fiber D d_overlap s large,same]
    · have pos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr nonzero)
      obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
      have left := single_fiber C c_overlap a
      have right := single_fiber D d_overlap a
      rw [same,c_row] at left
      rw [d_row] at right
      omega
  have all_counts (s : Finset (Fin 6)) : (fiber C s).card = (fiber D s).card := by
    by_cases zero : s = ∅
    · subst s
      let nonempty := (Finset.univ : Finset (Finset (Fin 6))).erase ∅
      have agree : (∑ s ∈ nonempty, (fiber C s).card) = ∑ s ∈ nonempty, (fiber D s).card := by
        apply Finset.sum_congr rfl
        intro s hs
        exact counts_ne s (Finset.ne_of_mem_erase hs)
      have hc := Finset.sum_erase_add Finset.univ (fun s => (fiber C s).card) (Finset.mem_univ ∅)
      have hd := Finset.sum_erase_add Finset.univ (fun s => (fiber D s).card) (Finset.mem_univ ∅)
      rw [sum_fibers] at hc hd
      change (∑ s ∈ nonempty, (fiber C s).card) + (fiber C ∅).card = 19 at hc
      change (∑ s ∈ nonempty, (fiber D s).card) + (fiber D ∅).card = 19 at hd
      omega
    · exact counts_ne s zero
  let match_card (s : Finset (Fin 6)) : Fintype.card ↥(fiber C s) = Fintype.card ↥(fiber D s) := by
    rw [Fintype.card_coe,Fintype.card_coe,all_counts]
  let fibers (s : Finset (Fin 6)) : ↥(fiber C s) ≃ ↥(fiber D s) :=
    (Fintype.equivOfCardEq (match_card s))
  let as_fiber (W : Columns) (s : Finset (Fin 6)) : {p // W p = s} ≃ ↥(fiber W s) :=
    Equiv.subtypeEquivProp (funext fun p => propext (mem_fiber W s p).symm)
  let mapped (s : Finset (Fin 6)) : {p // C p = s} ≃ {p // D p = s} :=
    ((as_fiber C s).trans (fibers s)).trans (as_fiber D s).symm
  let e : Equiv.Perm (Fin 19) :=
    (Equiv.sigmaFiberEquiv C).symm.trans
      ((Equiv.sigmaCongrRight mapped).trans (Equiv.sigmaFiberEquiv D))
  exact ⟨e,fun p => (mapped (C p) ⟨p,rfl⟩).property⟩

private def moveRows (C : Columns) (e : Equiv.Perm (Fin 6)) : Columns :=
  fun p => (C p).map e.toEmbedding

private lemma row_bounds_after_permutation (C : Columns)
    (rows : ∀ a, (Finset.univ.filter fun p => a ∈ C p).card = 5)
    (e : Equiv.Perm (Fin 6)) (a : Fin 6) :
    (Finset.univ.filter fun p => a ∈ moveRows C e p).card = 5 := by
  have same : (Finset.univ.filter fun p => a ∈ moveRows C e p) =
      Finset.univ.filter fun p => e.symm a ∈ C p := by
    ext p
    simp only [moveRows,Finset.mem_filter,Finset.mem_map_equiv]
  rw [same,rows]

private lemma overlap_after_permutation (C : Columns)
    (pairwise : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (e : Equiv.Perm (Fin 6)) (p q : Fin 19) (ne : p ≠ q) :
    (moveRows C e p ∩ moveRows C e q).card ≤ 1 := by
  have same : moveRows C e p ∩ moveRows C e q = (C p ∩ C q).map e.toEmbedding := by
    ext a
    simp only [moveRows,Finset.mem_inter,Finset.mem_map_equiv]
  rw [same,Finset.card_map]
  exact pairwise p q ne

private lemma layout_after_permutation (C : Columns) (e : Equiv.Perm (Fin 6)) :
    layout (moveRows C e) = (layout C).image (Finset.map e.toEmbedding) := by
  have same : shared (moveRows C e) = shared C := by
    ext p
    simp only [shared,Finset.mem_filter,moveRows,Finset.card_map]
  unfold layout
  rw [same,Finset.image_image]
  rfl


private def mask (s : Finset (Fin 6)) : Nat := ∑ a ∈ s, 2 ^ a.val

private def decode (n : Nat) : Finset (Fin 6) := univ.filter fun a => n.testBit a.val

set_option maxRecDepth 4096 in
private theorem decode_mask : ∀ s, decode (mask s) = s := by decide +kernel

private def canonical (i : Fin 2) (p : Fin 19) : Finset (Fin 6) :=
  ((([[[1,2,3], [0,4,5], [0,1], [0,2], [0,3], [1,4], [2,4], [3,4], [1,5], [2,5],
       [0], [1], [2], [3], [3], [4], [5], [5], []],
      [[1,2,3], [0,4,5], [0,1], [0,2], [0,3], [1,4], [2,4], [3,4], [1,5], [2,5],
       [3,5], [0], [1], [2], [3], [4], [5], [], []]] :
      List (List (List (Fin 6))))[i.val]!)[p.val]!).toFinset

private def patterns : List (List Nat) :=
  [[3,5,9,14,18,20,24,34,36,49],[3,5,9,14,18,20,24,34,36,40,49]]

set_option maxRecDepth 4096 in
private theorem canonical_rows (i : Fin 2) :
    ∀ a : Fin 6, (univ.filter fun p => a ∈ canonical i p).card = 5 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem canonical_overlap (i : Fin 2) :
    ∀ p q : Fin 19, p ≠ q → (canonical i p ∩ canonical i q).card ≤ 1 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem canonical_masks (i : Fin 2) :
    (layout (canonical i)).image mask = (patterns[i.val]!).toFinset := by
  fin_cases i <;> decide +kernel

private theorem match_columns (C : Columns) (e : Equiv.Perm (Fin 6)) (i : Fin 2)
    (rows : ∀ a, (univ.filter fun p => a ∈ C p).card = 5)
    (overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (coded : (layout C).image (fun X => mask (X.map e.toEmbedding)) =
      (patterns[i.val]!).toFinset) :
    ∃ π : Equiv.Perm (Fin 19), ∀ p, (C (π p)).map e.toEmbedding = canonical i p := by
  have images : (layout (moveRows C e)).image mask = (layout (canonical i)).image mask := by
    rw [layout_after_permutation, Finset.image_image, canonical_masks]
    exact coded
  have same : layout (moveRows C e) = layout (canonical i) := by
    have recover (s : Finset (Finset (Fin 6))) : (s.image mask).image decode = s := by
      rw [Finset.image_image]
      calc
        _ = s.image id := Finset.image_congr (fun a _ => decode_mask a)
        _ = s := Finset.image_id
    simpa only [recover] using congrArg (Finset.image decode) images
  obtain ⟨π, matched⟩ := relabel_columns (moveRows C e) (canonical i)
    (overlap_after_permutation C overlap e) (canonical_overlap i)
    (row_bounds_after_permutation C rows e) (canonical_rows i) same
  exact ⟨π.symm, fun p => by simpa only [Equiv.apply_symm_apply, moveRows] using (matched (π.symm p)).symm⟩

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Incidence := Rows → Points → Bool

private def column (M : Incidence) (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) (.inl p) = true

private def Valid (M : Incidence) : Prop :=
  let A (p : Points) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (p : Points) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, B (.inl p) + 2 * A (.inl p) = 9) ∧
  (∀ p : Fin 92, B (.inr p) + 2 * A (.inr p) = 4)

private def relabel (M : Incidence) (e : Equiv.Perm (Fin 6)) (f : Equiv.Perm (Fin 37))
    (π : Equiv.Perm (Fin 19)) : Incidence :=
  fun l p => M (Equiv.sumCongr e (Equiv.sumCongr f (Equiv.refl _)) l)
    (Equiv.sumCongr π (Equiv.refl _) p)

private theorem card_relabel {α : Type} [Fintype α] (e : Equiv.Perm α)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun x => P (e x)).card = (univ.filter P).card := by
  have mapped := Finset.filter_map (s := Finset.univ) (p := P) (f := e.toEmbedding)
  rw [Finset.map_univ_equiv] at mapped
  rw [mapped, Finset.card_map]
  rfl

private theorem unique_relabel {α : Type} (e : Equiv.Perm α) {P : α → Prop}
    (h : ∃! x, P x) : ∃! x, P (e x) := by
  obtain ⟨x, hx, hu⟩ := h
  refine ⟨e.symm x, by simpa only [Equiv.apply_symm_apply] using hx, ?_⟩
  intro y hy
  apply e.injective
  simpa only [Equiv.apply_symm_apply] using hu (e y) hy

private theorem relabel_valid {M : Incidence} (h : Valid M)
    (e : Equiv.Perm (Fin 6)) (f : Equiv.Perm (Fin 37)) (π : Equiv.Perm (Fin 19)) :
    Valid (relabel M e f π) := by
  rcases h with ⟨rows, cols, rowPairs, colPairs, five, three, one, inside, outside⟩
  let r := Equiv.sumCongr e (Equiv.sumCongr f (Equiv.refl (Fin 68)))
  let c := Equiv.sumCongr π (Equiv.refl (Fin 92))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (card_relabel c (fun p => M (r l) p = true)).trans (rows (r l))
  · intro p
    exact (card_relabel r (fun l => M l (c p) = true)).trans (cols (c p))
  · intro l m ne
    exact unique_relabel c (rowPairs (r l) (r m) (r.injective.ne ne))
  · intro p q ne
    exact unique_relabel r (colPairs (c p) (c q) (c.injective.ne ne))
  · intro a
    exact (card_relabel π (fun p => M (.inl (e a)) (.inl p) = true)).trans (five (e a))
  · intro b
    exact (card_relabel π (fun p => M (.inr (.inl (f b))) (.inl p) = true)).trans (three (f b))
  · intro d
    exact (card_relabel π (fun p => M (.inr (.inr d)) (.inl p) = true)).trans (one d)
  · intro p
    change (univ.filter fun b : Fin 37 => M (.inr (.inl (f b))) (.inl (π p)) = true).card +
      2 * (univ.filter fun a : Fin 6 => M (.inl (e a)) (.inl (π p)) = true).card = 9
    rw [card_relabel f (fun b => M (.inr (.inl b)) (.inl (π p)) = true),
      card_relabel e (fun a => M (.inl a) (.inl (π p)) = true)]
    exact inside (π p)
  · intro p
    change (univ.filter fun b : Fin 37 => M (.inr (.inl (f b))) (.inr p) = true).card +
      2 * (univ.filter fun a : Fin 6 => M (.inl (e a)) (.inr p) = true).card = 4
    rw [card_relabel f (fun b => M (.inr (.inl b)) (.inr p) = true),
      card_relabel e (fun a => M (.inl a) (.inr p) = true)]
    exact outside p

private theorem column_relabel {M : Incidence} (e : Equiv.Perm (Fin 6))
    (f : Equiv.Perm (Fin 37)) (π : Equiv.Perm (Fin 19)) (p : Fin 19) :
    column (relabel M e.symm f π) p = (column M (π p)).map e.toEmbedding := by
  ext a
  rw [Finset.mem_map_equiv]
  simp only [column, mem_filter, mem_univ, true_and]; rfl

private theorem column_overlap {M : Incidence} (h : Valid M) :
    ∀ p q : Fin 19, p ≠ q → (column M p ∩ column M q).card ≤ 1 := by
  intro p q ne
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have hits (x : Fin 6) (hx : x ∈ column M p ∩ column M q) :
      M (.inl x) (.inl p) = true ∧ M (.inl x) (.inl q) = true := by
    obtain ⟨hp, hq⟩ := mem_inter.mp hx
    exact ⟨(mem_filter.mp hp).2, (mem_filter.mp hq).2⟩
  have unique := h.2.2.2.1 (.inl p) (.inl q) (Sum.inl_injective.ne ne)
  exact Sum.inl.inj (unique.unique (hits a ha) (hits b hb))


private theorem through_triples {M : Incidence} {i : Fin 2}
    (h : Valid M) (hc : ∀ p, column M p = canonical i p) :
    ∃ (b : Fin 37) (q : Fin 19), canonical i q = ∅ ∧
      M (.inr (.inl b)) (.inl 0) = true ∧ M (.inr (.inl b)) (.inl 1) = true ∧
      M (.inr (.inl b)) (.inl q) = true := by
  rcases h with ⟨_, _, rowPairs, colPairs, _, three, one, _, _⟩
  have cover : canonical i 0 ∪ canonical i 1 = univ := by
    fin_cases i <;> decide
  have apart : Disjoint (canonical i 0) (canonical i 1) := by
    fin_cases i <;> decide
  have incident (p : Fin 19) (a : Fin 6) :
      a ∈ canonical i p ↔ M (.inl a) (.inl p) = true := by
    rw [← hc p]
    simp [column]
  obtain ⟨l, ⟨hit0, hit1⟩, _⟩ := colPairs (.inl 0) (.inl 1) (by decide)
  cases l with
  | inl a =>
    exact (Finset.disjoint_left.mp apart ((incident 0 a).mpr hit0) ((incident 1 a).mpr hit1)).elim
  | inr l =>
    cases l with
    | inr c =>
      let s := univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true
      have hs : s.card ≤ 1 := (one c).le
      have eq : (0 : Fin 19) = 1 :=
        Finset.card_le_one.mp hs 0 (mem_filter.mpr ⟨mem_univ _, hit0⟩)
          1 (mem_filter.mpr ⟨mem_univ _, hit1⟩)
      exact ((by decide : (0 : Fin 19) ≠ 1) eq).elim
    | inl b =>
      let s := univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true
      have hs : s.card = 3 := three b
      have more : ({0, 1} : Finset (Fin 19)).card < s.card := by rw [hs]; decide
      obtain ⟨q, hq, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card more
      have hitq := (mem_filter.mp hq).2
      have different : q ≠ 0 ∧ q ≠ 1 := by simpa using hne
      refine ⟨b, q, ?_, hit0, hit1, hitq⟩
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      have hpair := rowPairs (.inl a) (.inr (.inl b)) (by simp)
      have haBoth : a ∈ canonical i 0 ∪ canonical i 1 := by rw [cover]; exact mem_univ a
      rcases mem_union.mp haBoth with ha0 | ha1
      · exact different.1 (Sum.inl.inj (hpair.unique
          ⟨(incident q a).mp ha, hitq⟩ ⟨(incident 0 a).mp ha0, hit0⟩))
      · exact different.2 (Sum.inl.inj (hpair.unique
          ⟨(incident q a).mp ha, hitq⟩ ⟨(incident 1 a).mp ha1, hit1⟩))

private theorem normalize_medium {M : Incidence} {i : Fin 2}
    (h : Valid M) (hc : ∀ p, column M p = canonical i p) :
    ∃ N : Incidence, Valid N ∧ (∀ p, column N p = canonical i p) ∧
      N (.inr (.inl 0)) (.inl 0) = true ∧ N (.inr (.inl 0)) (.inl 1) = true ∧
      N (.inr (.inl 0)) (.inl 18) = true := by
  obtain ⟨b, q, empty, hit0, hit1, hitq⟩ := through_triples h hc
  have empty18 : canonical i 18 = ∅ := by fin_cases i <;> decide
  have different : q ≠ 0 ∧ q ≠ 1 := by
    constructor
    · rintro rfl
      exact (by fin_cases i <;> decide : canonical i 0 ≠ ∅) empty
    · rintro rfl
      exact (by fin_cases i <;> decide : canonical i 1 ≠ ∅) empty
  let π := Equiv.swap (18 : Fin 19) q
  let f := Equiv.swap (0 : Fin 37) b
  refine ⟨relabel M (Equiv.refl _) f π, relabel_valid h _ _ _, ?_, ?_, ?_, ?_⟩
  · intro p
    have hcol : column (relabel M (Equiv.refl _) f π) p = column M (π p) := rfl
    rw [hcol, hc]
    by_cases hp : p = 18
    · subst p
      rw [show π 18 = q from Equiv.swap_apply_left _ _, empty, empty18]
    by_cases hq : p = q
    · subst p
      rw [show π q = 18 from Equiv.swap_apply_right _ _, empty, empty18]
    rw [show π p = p from Equiv.swap_apply_of_ne_of_ne hp hq]
  · change M (.inr (.inl (f 0))) (.inl (π 0)) = true
    rw [show f 0 = b from Equiv.swap_apply_left _ _,
      show π 0 = 0 from Equiv.swap_apply_of_ne_of_ne (by decide) different.1.symm]
    exact hit0
  · change M (.inr (.inl (f 0))) (.inl (π 1)) = true
    rw [show f 0 = b from Equiv.swap_apply_left _ _,
      show π 1 = 1 from Equiv.swap_apply_of_ne_of_ne (by decide) different.2.symm]
    exact hit1
  · change M (.inr (.inl (f 0))) (.inl (π 18)) = true
    rw [show f 0 = b from Equiv.swap_apply_left _ _,
      show π 18 = q from Equiv.swap_apply_left _ _]
    exact hitq

private def Excludes (i : Fin 2) : Prop :=
  ¬ ∃ M : Incidence, Valid M ∧ (∀ p, column M p = canonical i p) ∧
    M (.inr (.inl 0)) (.inl 0) = true ∧ M (.inr (.inl 0)) (.inl 1) = true ∧
    M (.inr (.inl 0)) (.inl 18) = true

def H1 : Prop := Excludes 0

def H2 : Prop := Excludes 1

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro first second
  rintro ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, _, e, i, coded⟩
  have valid : Valid M := ⟨rows, cols, rowPairs, colPairs, five, three, one, inside, outside⟩
  have five' (a : Fin 6) : (univ.filter fun p => a ∈ column M p).card = 5 := by
    simpa only [column, mem_filter, mem_univ, true_and] using five a
  obtain ⟨π, matched⟩ := match_columns (column M) e i five' (column_overlap valid) coded
  let N := relabel M e.symm (Equiv.refl _) π
  have hN : Valid N := relabel_valid valid _ _ _
  have colsN (p : Fin 19) : column N p = canonical i p :=
    (column_relabel e _ π p).trans (matched p)
  fin_cases i
  · exact first (normalize_medium hN colsN)
  · exact second (normalize_medium hN colsN)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
