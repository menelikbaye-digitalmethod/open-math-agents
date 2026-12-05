import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-! Eliminate Case 52 (pattern 0, via the pigeonhole bound on one-secants through the empty
interior column to the three external double points on row 5) and split the remaining four
twelve-edge pair-only heavy-line graphs into individual steps. -/
-- Credit: @tarunag

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    ∃ e : Equiv.Perm (Fin 6),
      (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) =
        ([3,5,6,9,10,12,17,18,20,33,34,36] : List Nat).toFinset

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    ∃ e : Equiv.Perm (Fin 6),
      (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) =
        ([3,5,6,9,10,12,17,18,20,33,34,40] : List Nat).toFinset

def H3 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    ∃ e : Equiv.Perm (Fin 6),
      (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) =
        ([3,5,6,9,10,12,17,18,20,33,40,48] : List Nat).toFinset

def H4 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    ∃ e : Equiv.Perm (Fin 6),
      (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) =
        ([3,5,6,9,10,17,20,24,34,36,40,48] : List Nat).toFinset

lemma bitmask_testBit (S : Finset (Fin 6)) (a : Fin 6) :
    (∑ x ∈ S, (2 : Nat)^x.val).testBit a.val = decide (a ∈ S) := by
  revert S a
  decide

private lemma bitmask_inj {S T : Finset (Fin 6)}
    (h : (∑ x ∈ S, (2 : Nat)^x.val) = (∑ x ∈ T, (2 : Nat)^x.val)) : S = T := by
  ext a
  have hb := congrArg (fun n => n.testBit a.val) h
  rw [bitmask_testBit, bitmask_testBit] at hb
  simpa using hb

private lemma case52_no_bit5_j (n : Nat) (hn : n ∈ ([3,5,6,9,10,12,17,18,20,24,33,34] : List Nat).toFinset)
    (j : Fin 6) (hj : j ∈ ({2, 3, 4} : Finset (Fin 6))) :
    ¬ (n.testBit 5 = true ∧ n.testBit j.val = true) := by
  revert n hn j hj
  decide

private lemma card_case52_list :
    (([3,5,6,9,10,12,17,18,20,24,33,34] : List Nat).toFinset).card = 12 := by
  decide

private lemma card_filter_sum {α β : Type} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    (univ.filter P).card =
      (univ.filter fun a : α => P (.inl a)).card +
      (univ.filter fun b : β => P (.inr b)).card := by
  classical
  have h1 : (univ.filter P).card =
      ((univ.filter fun a : α => P (.inl a)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
       (univ.filter fun b : β => P (.inr b)).map ⟨Sum.inr, Sum.inr_injective⟩).card := by
    congr 1
    ext x
    cases x <;> simp
  rw [h1, card_union_of_disjoint, card_map, card_map]
  rw [disjoint_left]
  intro x hx hy
  simp at hx hy
  rcases hx with ⟨a, _, rfl⟩
  rcases hy with ⟨b, _, hb⟩
  cases hb

private lemma eliminate_case52 :
    let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
    let P := Fin 19 ⊕ Fin 92
    let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
    let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
    ¬ ∃ M : R → P → Bool,
      (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
      (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
      (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
      (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
      (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
      (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
      (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
      (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
      (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
      let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
      let F := (univ.filter fun p => 2 ≤ (C p).card).image C
      ∃ e : Equiv.Perm (Fin 6),
        (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) =
          ([3,5,6,9,10,12,17,18,20,24,33,34] : List Nat).toFinset := by
  classical
  dsimp only
  rintro ⟨M, _, cols, rowPairs, colPairs, five, _, _, inside, outside, maxPair, e, hpat⟩
  let C (p : Fin 19) : Finset (Fin 6) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
  let U2 : Finset (Fin 19) := univ.filter fun p => 2 ≤ (C p).card
  let F : Finset (Finset (Fin 6)) := U2.image C
  have hcode_inj : Function.Injective (fun X : Finset (Fin 6) => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) := by
    intro X Y hXY
    have hmap : X.map e.toEmbedding = Y.map e.toEmbedding := bitmask_inj hXY
    ext a
    have ha : e a ∈ X.map e.toEmbedding ↔ e a ∈ Y.map e.toEmbedding := by rw [hmap]
    simpa only [mem_map_equiv, Equiv.symm_apply_apply] using ha
  have hFcard : F.card = 12 := by
    have := card_image_of_injective F hcode_inj
    rw [hpat, card_case52_list] at this
    exact this.symm
  have hCinj : Set.InjOn C (U2 : Set (Fin 19)) := by
    intro p hp q hq heq
    have hp2 : 1 < (C p).card := by
      have := (mem_filter.mp hp).2
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hp2
    have hqa : a ∈ C q := heq ▸ ha
    have hqb : b ∈ C q := heq ▸ hb
    have huniq := rowPairs (.inl a) (.inl b) (fun h => hab (Sum.inl.inj h))
    have hpe : (Sum.inl p : Fin 19 ⊕ Fin 92) = huniq.choose :=
      huniq.choose_spec.2 (.inl p) ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
    have hqe : (Sum.inl q : Fin 19 ⊕ Fin 92) = huniq.choose :=
      huniq.choose_spec.2 (.inl q) ⟨(mem_filter.mp hqa).2, (mem_filter.mp hqb).2⟩
    exact Sum.inl.inj (hpe.trans hqe.symm)
  have hU2card : U2.card = 12 := by
    have := card_image_of_injOn hCinj
    change F.card = U2.card at this
    omega
  have hsumC : ∑ p : Fin 19, (C p).card = 30 := by
    have h1 : ∑ p : Fin 19, (C p).card =
        ∑ p : Fin 19, ∑ a : Fin 6, if M (.inl a) (.inl p) = true then 1 else 0 := by
      refine sum_congr rfl fun p _ => ?_
      simp [C]
    rw [h1, sum_comm]
    have h2 : ∑ a : Fin 6, ∑ p : Fin 19, (if M (.inl a) (.inl p) = true then 1 else 0) =
        ∑ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card := by
      refine sum_congr rfl fun a _ => ?_
      simp
    rw [h2]
    simp [five]
  let U1 : Finset (Fin 19) := univ.filter fun p => (C p).card = 1
  let U0 : Finset (Fin 19) := univ.filter fun p => (C p).card = 0
  have hpart : ∑ p : Fin 19, (C p).card = 2 * U2.card + U1.card := by
    have h2 : ∑ p ∈ U2, (C p).card = 2 * U2.card := by
      calc ∑ p ∈ U2, (C p).card = ∑ _p ∈ U2, 2 := by
            refine sum_congr rfl fun p hp => ?_
            have hge := (mem_filter.mp hp).2
            have hle : (C p).card ≤ 2 := maxPair p
            omega
        _ = 2 * U2.card := by simp [mul_comm]
    have h1 : ∑ p ∈ U1, (C p).card = U1.card := by
      calc ∑ p ∈ U1, (C p).card = ∑ _p ∈ U1, 1 := sum_congr rfl fun p hp => (mem_filter.mp hp).2
        _ = U1.card := by simp
    have h0 : ∑ p ∈ U0, (C p).card = 0 := sum_eq_zero fun p hp => (mem_filter.mp hp).2
    have hunion : (univ : Finset (Fin 19)) = U2 ∪ (U1 ∪ U0) := by
      ext p
      simp only [mem_univ, mem_union, mem_filter, true_and, U2, U1, U0, true_iff]
      have hle : (C p).card ≤ 2 := maxPair p
      omega
    have hd1 : Disjoint U1 U0 := disjoint_left.mpr fun p hp hq => by
      have h1' := (mem_filter.mp hp).2; have h0' := (mem_filter.mp hq).2; omega
    have hd2 : Disjoint U2 (U1 ∪ U0) := disjoint_left.mpr fun p hp hq => by
      have h2' := (mem_filter.mp hp).2
      rcases mem_union.mp hq with hq | hq
      · have := (mem_filter.mp hq).2; omega
      · have := (mem_filter.mp hq).2; omega
    rw [hunion, sum_union hd2, sum_union hd1, h2, h1, h0, add_zero]
  have hU1card : U1.card = 6 := by omega
  have htot : U2.card + U1.card + U0.card = 19 := by
    have hunion : (univ : Finset (Fin 19)) = U2 ∪ (U1 ∪ U0) := by
      ext p
      simp only [mem_univ, mem_union, mem_filter, true_and, U2, U1, U0, true_iff]
      have hle : (C p).card ≤ 2 := maxPair p
      omega
    have hd1 : Disjoint U1 U0 := disjoint_left.mpr fun p hp hq => by
      have h1' := (mem_filter.mp hp).2; have h0' := (mem_filter.mp hq).2; omega
    have hd2 : Disjoint U2 (U1 ∪ U0) := disjoint_left.mpr fun p hp hq => by
      have h2' := (mem_filter.mp hp).2
      rcases mem_union.mp hq with hq | hq
      · have := (mem_filter.mp hq).2; omega
      · have := (mem_filter.mp hq).2; omega
    have hcard := congrArg Finset.card hunion
    rw [card_univ, Fintype.card_fin, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hcard
    omega
  have hU0pos : 0 < U0.card := by omega
  obtain ⟨p0, hp0⟩ := card_pos.mp hU0pos
  have hp0A : (univ.filter fun a : Fin 6 => M (.inl a) (.inl p0) = true).card = 0 :=
    (mem_filter.mp hp0).2
  have hp0B : (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p0) = true).card = 9 := by
    have h := inside p0
    omega
  have hp0C : (univ.filter fun c : Fin 68 => M (.inr (.inr c)) (.inl p0) = true).card = 2 := by
    have hc := cols (.inl p0)
    rw [card_filter_sum, card_filter_sum] at hc
    omega
  -- Now construct three distinct exterior double points on row a5 = e.symm 5
  let a5 : Fin 6 := e.symm 5
  have hdisj : ∀ j : Fin 6, j ∈ ({2, 3, 4} : Finset (Fin 6)) →
      ∃ q : Fin 92, M (.inl a5) (.inr q) = true ∧ M (.inl (e.symm j)) (.inr q) = true := by
    intro j hj
    have hj5 : j ≠ 5 := by
      fin_cases j <;> simp at hj ⊢
    have hne : a5 ≠ e.symm j := fun h => hj5 (e.symm.injective h).symm
    obtain ⟨pt, ⟨hpt5, hptj⟩, _⟩ := rowPairs (.inl a5) (.inl (e.symm j)) (fun h => hne (Sum.inl.inj h))
    cases pt with
    | inr q => exact ⟨q, hpt5, hptj⟩
    | inl p =>
      exfalso
      have ha5p : a5 ∈ C p := mem_filter.mpr ⟨mem_univ _, hpt5⟩
      have hjp : e.symm j ∈ C p := mem_filter.mpr ⟨mem_univ _, hptj⟩
      have hp2 : 2 ≤ (C p).card := by
        have hsub : ({a5, e.symm j} : Finset (Fin 6)) ⊆ C p := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact ha5p
          · rw [mem_singleton.mp hx]; exact hjp
        have hcp := card_le_card hsub
        rw [card_pair hne] at hcp
        exact hcp
      have hCpF : C p ∈ F := mem_image_of_mem C (mem_filter.mpr ⟨mem_univ _, hp2⟩)
      have hcode_mem : (∑ a ∈ (C p).map e.toEmbedding, (2 : Nat)^a.val) ∈
          ([3,5,6,9,10,12,17,18,20,24,33,34] : List Nat).toFinset := by
        rw [← hpat]
        exact mem_image_of_mem _ hCpF
      have h5m : (5 : Fin 6) ∈ (C p).map e.toEmbedding := by
        rw [mem_map_equiv]
        exact ha5p
      have hjm : j ∈ (C p).map e.toEmbedding := by
        rw [mem_map_equiv]
        exact hjp
      have hbit5 : (∑ a ∈ (C p).map e.toEmbedding, (2 : Nat)^a.val).testBit 5 = true :=
        (bitmask_testBit ((C p).map e.toEmbedding) (5 : Fin 6)).trans (decide_eq_true h5m)
      have hbitj : (∑ a ∈ (C p).map e.toEmbedding, (2 : Nat)^a.val).testBit j.val = true :=
        (bitmask_testBit ((C p).map e.toEmbedding) j).trans (decide_eq_true hjm)
      exact case52_no_bit5_j _ hcode_mem j hj ⟨hbit5, hbitj⟩
  choose q hq using hdisj
  have hqB : ∀ j (hj : j ∈ ({2, 3, 4} : Finset (Fin 6))),
      (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr (q j hj)) = true).card = 0 := by
    intro j hj
    have hj5 : j ≠ 5 := by fin_cases j <;> simp at hj ⊢
    have hne : a5 ≠ e.symm j := fun h => hj5 (e.symm.injective h).symm
    have hA2 : 2 ≤ (univ.filter fun a : Fin 6 => M (.inl a) (.inr (q j hj)) = true).card := by
      have hsub : ({a5, e.symm j} : Finset (Fin 6)) ⊆
          univ.filter fun a : Fin 6 => M (.inl a) (.inr (q j hj)) = true := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨mem_univ _, (hq j hj).1⟩
        · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, (hq j hj).2⟩
      have hc := card_le_card hsub
      rw [card_pair hne] at hc
      exact hc
    have hout := outside (q j hj)
    omega
  have hqA2 : ∀ j (hj : j ∈ ({2, 3, 4} : Finset (Fin 6))),
      (univ.filter fun a : Fin 6 => M (.inl a) (.inr (q j hj)) = true).card = 2 := by
    intro j hj
    have hout := outside (q j hj)
    have hB0 := hqB j hj
    omega
  have hq_inj : ∀ j (hj : j ∈ ({2, 3, 4} : Finset (Fin 6))) k (hk : k ∈ ({2, 3, 4} : Finset (Fin 6))),
      q j hj = q k hk → j = k := by
    intro j hj k hk heq
    by_contra hjk
    have hj5 : j ≠ 5 := by fin_cases j <;> simp at hj ⊢
    have hk5 : k ≠ 5 := by fin_cases k <;> simp at hk ⊢
    have hsub : ({a5, e.symm j, e.symm k} : Finset (Fin 6)) ⊆
        univ.filter fun a : Fin 6 => M (.inl a) (.inr (q j hj)) = true := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_univ _, (hq j hj).1⟩
      · rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨mem_univ _, (hq j hj).2⟩
        · rw [mem_singleton.mp hx]
          exact mem_filter.mpr ⟨mem_univ _, heq ▸ (hq k hk).2⟩
    have h3 : ({a5, e.symm j, e.symm k} : Finset (Fin 6)).card = 3 := by
      rw [card_insert_of_notMem, card_pair]
      · exact fun h => hjk (e.symm.injective h)
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => hj5 (e.symm.injective h).symm, fun h => hk5 (e.symm.injective h).symm⟩
    have hc := card_le_card hsub
    rw [h3, hqA2 j hj] at hc
    omega
  -- For each j in {2,3,4}, the unique line joining p0 and q j must be a 1-secant
  have h1sec : ∀ j (hj : j ∈ ({2, 3, 4} : Finset (Fin 6))),
      ∃ c : Fin 68, M (.inr (.inr c)) (.inl p0) = true ∧ M (.inr (.inr c)) (.inr (q j hj)) = true := by
    intro j hj
    obtain ⟨l, ⟨hl0, hlq⟩, _⟩ := colPairs (.inl p0) (.inr (q j hj)) (by simp)
    cases l with
    | inl a =>
      have ha : a ∈ univ.filter fun a : Fin 6 => M (.inl a) (.inl p0) = true :=
        mem_filter.mpr ⟨mem_univ _, hl0⟩
      have hpos : 0 < (univ.filter fun a : Fin 6 => M (.inl a) (.inl p0) = true).card :=
        card_pos.mpr ⟨a, ha⟩
      omega
    | inr l' =>
      cases l' with
      | inl b =>
        have hb : b ∈ univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr (q j hj)) = true :=
          mem_filter.mpr ⟨mem_univ _, hlq⟩
        have hpos : 0 < (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr (q j hj)) = true).card :=
          card_pos.mpr ⟨b, hb⟩
        have := hqB j hj
        omega
      | inr c => exact ⟨c, hl0, hlq⟩
  choose c hc using h1sec
  have hc_inj : ∀ j (hj : j ∈ ({2, 3, 4} : Finset (Fin 6))) k (hk : k ∈ ({2, 3, 4} : Finset (Fin 6))),
      c j hj = c k hk → j = k := by
    intro j hj k hk heq
    by_contra hjk
    have hqne : (Sum.inr (q j hj) : Fin 19 ⊕ Fin 92) ≠ Sum.inr (q k hk) :=
      fun h => hjk (hq_inj j hj k hk (Sum.inr.inj h))
    have huniq := colPairs (.inr (q j hj)) (.inr (q k hk)) hqne
    have h1 : (Sum.inl a5 : Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) = huniq.choose :=
      huniq.choose_spec.2 (.inl a5) ⟨(hq j hj).1, (hq k hk).1⟩
    have h2 : (Sum.inr (.inr (c j hj)) : Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) = huniq.choose :=
      huniq.choose_spec.2 (.inr (.inr (c j hj))) ⟨(hc j hj).2, heq ▸ (hc k hk).2⟩
    have h3 : (Sum.inl a5 : Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) = Sum.inr (.inr (c j hj)) := h1.trans h2.symm
    cases h3
  have hle : ({2, 3, 4} : Finset (Fin 6)).card ≤
      (univ.filter fun c0 : Fin 68 => M (.inr (.inr c0)) (.inl p0) = true).card := by
    apply card_le_card_of_injOn (fun j => if hj : j ∈ ({2, 3, 4} : Finset (Fin 6)) then c j hj else 0)
    · intro j hj
      simp only [mem_coe] at hj
      simp only [mem_coe, dif_pos hj, mem_filter, mem_univ, true_and]
      exact (hc j hj).1
    · intro j hj k hk heq
      simp only [mem_coe] at hj hk
      simp only [dif_pos hj, dif_pos hk] at heq
      exact hc_inj j hj k hk heq
  have h3 : ({2, 3, 4} : Finset (Fin 6)).card = 3 := by decide
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro no1 no2 no3 no4
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3
  dsimp only
  rintro ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxPair, e, i, hi⟩
  fin_cases i
  · exact eliminate_case52 ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxPair, e, hi⟩
  · exact no1 ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxPair, e, hi⟩
  · exact no2 ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxPair, e, hi⟩
  · exact no3 ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxPair, e, hi⟩
  · exact no4 ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, maxPair, e, hi⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
