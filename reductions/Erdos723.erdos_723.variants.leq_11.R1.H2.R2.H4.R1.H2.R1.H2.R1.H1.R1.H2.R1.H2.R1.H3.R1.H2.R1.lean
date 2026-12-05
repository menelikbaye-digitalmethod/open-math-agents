import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Data.Fintype.Powerset

/-! Relabel layout five and classify its disjoint support triples. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

open Finset

lemma count_equiv {α : Type} [Fintype α] (e : α ≃ α)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun a => P (e a)).card = (univ.filter P).card := by
  classical
  simpa only [Fintype.card_subtype] using
    Fintype.card_congr (e.subtypeEquivOfSubtype (p := P))

set_option maxHeartbeats 1000000 in
lemma symmetry_transfer :
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [0, 5], [3, 5], [1, 4, 5], [1], [2], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  let column : (Rows → Points → Bool) → Fin 19 → Finset (Fin 6) := fun N p =>
    univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true
  let Valid : (Rows → Points → Bool) → Prop := fun N =>
    let A (p : Points) := (univ.filter fun a : Fin 6 => N (.inl a) p = true).card
    let B (p : Points) := (univ.filter fun b : Fin 37 => N (.inr (.inl b)) p = true).card
    (∀ l, (univ.filter fun p => N l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => N l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, N l p = true ∧ N m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, N l p = true ∧ N l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => N (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => N (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => N (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B (.inl p) + 2 * A (.inl p) = 9) ∧
    (∀ p : Fin 92, B (.inr p) + 2 * A (.inr p) = 4)
  ∀ M : Rows → Points → Bool, Valid M → (∀ p, column M p = layout p) →
    ∀ b : Fin 37,
      (M (.inr (.inl b)) (.inl (4 : Fin 19)) = true ∧
       M (.inr (.inl b)) (.inl (6 : Fin 19)) = true ∧
       M (.inr (.inl b)) (.inl (7 : Fin 19)) = true) →
      ∃ N : Rows → Points → Bool, Valid N ∧ (∀ p, column N p = layout p) ∧
        ∃ b : Fin 37,
          N (.inr (.inl b)) (.inl (2 : Fin 19)) = true ∧
          N (.inr (.inl b)) (.inl (5 : Fin 19)) = true ∧
          N (.inr (.inl b)) (.inl (8 : Fin 19)) = true := by
  intro Rows Points layout column Valid M hv hc b hb
  let r : Equiv.Perm (Fin 6) :=
    { toFun := fun a => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[a.val]!
      invFun := fun a => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[a.val]!
      left_inv := by decide
      right_inv := by decide }
  let c : Equiv.Perm (Fin 19) :=
    { toFun := fun p =>
        ([0, 3, 4, 1, 2, 7, 8, 5, 6, 9, 10, 13, 14, 11, 12, 17, 18, 15, 16] : List (Fin 19))[p.val]!
      invFun := fun p =>
        ([0, 3, 4, 1, 2, 7, 8, 5, 6, 9, 10, 13, 14, 11, 12, 17, 18, 15, 16] : List (Fin 19))[p.val]!
      left_inv := by decide
      right_inv := by decide }
  let er : Rows ≃ Rows := Equiv.sumCongr r (Equiv.refl _)
  let ec : Points ≃ Points := Equiv.sumCongr c (Equiv.refl _)
  let N : Rows → Points → Bool := fun l p => M (er l) (ec p)
  have hsym : ∀ p a, r a ∈ layout (c p) ↔ a ∈ layout p := by decide
  refine ⟨N, ?_, ?_, b, ?_⟩
  · change
      (∀ l, (univ.filter fun p => N l p = true).card = 11) ∧
      (∀ p, (univ.filter fun l => N l p = true).card = 11) ∧
      (∀ l m, l ≠ m → ∃! p, N l p = true ∧ N m p = true) ∧
      (∀ p q, p ≠ q → ∃! l, N l p = true ∧ N l q = true) ∧
      (∀ a : Fin 6, (univ.filter fun p : Fin 19 => N (.inl a) (.inl p) = true).card = 5) ∧
      (∀ b : Fin 37, (univ.filter fun p : Fin 19 => N (.inr (.inl b)) (.inl p) = true).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : Fin 19 => N (.inr (.inr c)) (.inl p) = true).card = 1) ∧
      (∀ p : Fin 19,
        (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card +
          2 * (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true).card = 9) ∧
      (∀ p : Fin 92,
        (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr p) = true).card +
          2 * (univ.filter fun a : Fin 6 => N (.inl a) (.inr p) = true).card = 4)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      change (univ.filter fun p => M (er l) (ec p) = true).card = 11
      rw [count_equiv ec (fun p => M (er l) p = true)]
      exact hv.1 (er l)
    · intro p
      change (univ.filter fun l => M (er l) (ec p) = true).card = 11
      rw [count_equiv er (fun l => M l (ec p) = true)]
      exact hv.2.1 (ec p)
    · intro l m hlm
      obtain ⟨p, hp, hu⟩ := hv.2.2.1 (er l) (er m) (fun h => hlm (er.injective h))
      refine ⟨ec.symm p, ?_, ?_⟩
      · change M (er l) (ec (ec.symm p)) = true ∧ M (er m) (ec (ec.symm p)) = true
        simpa only [Equiv.apply_symm_apply] using hp
      · intro q hq
        apply ec.injective
        rw [Equiv.apply_symm_apply]
        exact hu (ec q) hq
    · intro p q hpq
      obtain ⟨l, hl, hu⟩ := hv.2.2.2.1 (ec p) (ec q) (fun h => hpq (ec.injective h))
      refine ⟨er.symm l, ?_, ?_⟩
      · change M (er (er.symm l)) (ec p) = true ∧ M (er (er.symm l)) (ec q) = true
        simpa only [Equiv.apply_symm_apply] using hl
      · intro m hm
        apply er.injective
        rw [Equiv.apply_symm_apply]
        exact hu (er m) hm
    · intro a
      change (univ.filter fun p : Fin 19 => M (.inl (r a)) (.inl (c p)) = true).card = 5
      rw [count_equiv c (fun p => M (.inl (r a)) (.inl p) = true)]
      exact hv.2.2.2.2.1 (r a)
    · intro b
      change (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl (c p)) = true).card = 3
      rw [count_equiv c (fun p => M (.inr (.inl b)) (.inl p) = true)]
      exact hv.2.2.2.2.2.1 b
    · intro k
      change (univ.filter fun p : Fin 19 => M (.inr (.inr k)) (.inl (c p)) = true).card = 1
      rw [count_equiv c (fun p => M (.inr (.inr k)) (.inl p) = true)]
      exact hv.2.2.2.2.2.2.1 k
    · intro p
      change (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl (c p)) = true).card +
          2 * (univ.filter fun a : Fin 6 => M (.inl (r a)) (.inl (c p)) = true).card = 9
      rw [count_equiv r (fun a => M (.inl a) (.inl (c p)) = true)]
      exact hv.2.2.2.2.2.2.2.1 (c p)
    · intro p
      change (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr p) = true).card +
          2 * (univ.filter fun a : Fin 6 => M (.inl (r a)) (.inr p) = true).card = 4
      rw [count_equiv r (fun a => M (.inl a) (.inr p) = true)]
      exact hv.2.2.2.2.2.2.2.2 p
  · intro p
    apply Finset.ext
    intro a
    change a ∈ (univ.filter fun a => M (.inl (r a)) (.inl (c p)) = true) ↔ a ∈ layout p
    have hm : M (.inl (r a)) (.inl (c p)) = true ↔ r a ∈ layout (c p) := by
      have hh := congrArg (fun s : Finset (Fin 6) => r a ∈ s) (hc (c p))
      simpa only [column, mem_filter, mem_univ, true_and] using Iff.of_eq hh
    simpa only [mem_filter, mem_univ, true_and] using hm.trans (hsym p a)
  · change M (.inr (.inl b)) (.inl (4 : Fin 19)) = true ∧
      M (.inr (.inl b)) (.inl (7 : Fin 19)) = true ∧
      M (.inr (.inl b)) (.inl (6 : Fin 19)) = true
    exact ⟨hb.1, hb.2.2, hb.2.1⟩



def H1 : Prop :=
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [0, 5], [3, 5], [1, 4, 5], [1], [2], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  let column : (Rows → Points → Bool) → Fin 19 → Finset (Fin 6) := fun N p =>
    univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true
  let Valid : (Rows → Points → Bool) → Prop := fun N =>
    let A (p : Points) := (univ.filter fun a : Fin 6 => N (.inl a) p = true).card
    let B (p : Points) := (univ.filter fun b : Fin 37 => N (.inr (.inl b)) p = true).card
    (∀ l, (univ.filter fun p => N l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => N l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, N l p = true ∧ N m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, N l p = true ∧ N l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => N (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => N (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => N (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B (.inl p) + 2 * A (.inl p) = 9) ∧
    (∀ p : Fin 92, B (.inr p) + 2 * A (.inr p) = 4)
  ¬ ∃ N : Rows → Points → Bool, Valid N ∧ (∀ p : Fin 19, column N p = layout p) ∧
    ∃ b : Fin 37,
      N (.inr (.inl b)) (.inl (0 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (6 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (8 : Fin 19)) = true

def H2 : Prop :=
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [0, 5], [3, 5], [1, 4, 5], [1], [2], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  let column : (Rows → Points → Bool) → Fin 19 → Finset (Fin 6) := fun N p =>
    univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true
  let Valid : (Rows → Points → Bool) → Prop := fun N =>
    let A (p : Points) := (univ.filter fun a : Fin 6 => N (.inl a) p = true).card
    let B (p : Points) := (univ.filter fun b : Fin 37 => N (.inr (.inl b)) p = true).card
    (∀ l, (univ.filter fun p => N l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => N l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, N l p = true ∧ N m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, N l p = true ∧ N l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => N (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => N (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => N (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B (.inl p) + 2 * A (.inl p) = 9) ∧
    (∀ p : Fin 92, B (.inr p) + 2 * A (.inr p) = 4)
  ¬ ∃ N : Rows → Points → Bool, Valid N ∧ (∀ p : Fin 19, column N p = layout p) ∧
    ∃ b : Fin 37,
      N (.inr (.inl b)) (.inl (2 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (5 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (8 : Fin 19)) = true

def H3 : Prop :=
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [0, 5], [3, 5], [1, 4, 5], [1], [2], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  let column : (Rows → Points → Bool) → Fin 19 → Finset (Fin 6) := fun N p =>
    univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true
  let Valid : (Rows → Points → Bool) → Prop := fun N =>
    let A (p : Points) := (univ.filter fun a : Fin 6 => N (.inl a) p = true).card
    let B (p : Points) := (univ.filter fun b : Fin 37 => N (.inr (.inl b)) p = true).card
    (∀ l, (univ.filter fun p => N l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => N l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, N l p = true ∧ N m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, N l p = true ∧ N l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => N (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => N (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => N (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B (.inl p) + 2 * A (.inl p) = 9) ∧
    (∀ p : Fin 92, B (.inr p) + 2 * A (.inr p) = 4)
  ¬ ∃ N : Rows → Points → Bool, Valid N ∧ (∀ p : Fin 19, column N p = layout p) ∧
    ∀ b : Fin 37,
      (univ.filter fun p : Fin 9 =>
        N (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true).card ≤ 2

def H4 : Prop :=
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [0, 5], [3, 5], [1, 4, 5], [1], [2], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  ∀ s : Finset (Fin 9),
    (∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      Disjoint (layout ⟨p.val, by omega⟩) (layout ⟨q.val, by omega⟩)) →
    3 ≤ s.card → s = {0, 6, 8} ∨ s = {2, 5, 8} ∨ s = {4, 6, 7}

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  rw [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2]
  intro i hi hlt w
  have ival : i.val = 5 := by omega
  have ieq : i = (5 : Fin 18) := Fin.ext ival
  subst i
  rcases w with ⟨M, hValid, hCols⟩
  by_cases low : ∀ b : Fin 37,
      (univ.filter fun p : Fin 9 =>
        M (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true).card ≤ 2
  · exact h3 ⟨M, hValid, hCols, low⟩
  · push Not at low
    obtain ⟨b, hb⟩ := low
    let s : Finset (Fin 9) := univ.filter fun p : Fin 9 =>
      M (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true
    have hs : 3 ≤ s.card := by
      dsimp only [s]
      omega
    have compat : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
        Disjoint
          (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [0, 5], [3, 5], [1, 4, 5], [1], [2], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
          (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [0, 5], [3, 5], [1, 4, 5], [1], [2], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[q.val]!).toFinset := by
      intro p hp q hq hpq
      apply Finset.disjoint_left.mpr
      intro a hap haq
      have hpM : M (.inl a) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true := by
        have hc := hCols (⟨p.val, by omega⟩ : Fin 19)
        change (univ.filter fun a : Fin 6 =>
          M (.inl a) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true) = _ at hc
        have hm : a ∈ univ.filter (fun a : Fin 6 =>
            M (.inl a) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true) := by
          rw [hc]
          exact hap
        exact (mem_filter.mp hm).2
      have hqM : M (.inl a) (.inl (⟨q.val, by omega⟩ : Fin 19)) = true := by
        have hc := hCols (⟨q.val, by omega⟩ : Fin 19)
        change (univ.filter fun a : Fin 6 =>
          M (.inl a) (.inl (⟨q.val, by omega⟩ : Fin 19)) = true) = _ at hc
        have hm : a ∈ univ.filter (fun a : Fin 6 =>
            M (.inl a) (.inl (⟨q.val, by omega⟩ : Fin 19)) = true) := by
          rw [hc]
          exact haq
        exact (mem_filter.mp hm).2
      have hpb : M (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true :=
        (mem_filter.mp hp).2
      have hqb : M (.inr (.inl b)) (.inl (⟨q.val, by omega⟩ : Fin 19)) = true :=
        (mem_filter.mp hq).2
      obtain ⟨x, hx, hu⟩ := hValid.2.2.1 (.inl a) (.inr (.inl b)) (by simp)
      have heq := (hu _ ⟨hpM, hpb⟩).trans (hu _ ⟨hqM, hqb⟩).symm
      apply hpq
      apply Fin.ext
      exact congrArg (fun x : Fin 19 => x.val) (Sum.inl.inj heq)
    rcases h4 s compat hs with hcase | hcase | hcase
    · apply h1
      refine ⟨M, hValid, hCols, b, ?_⟩
      have hm0 : (0 : Fin 9) ∈ s := by rw [hcase]; decide
      have hm6 : (6 : Fin 9) ∈ s := by rw [hcase]; decide
      have hm8 : (8 : Fin 9) ∈ s := by rw [hcase]; decide
      exact ⟨(mem_filter.mp hm0).2, (mem_filter.mp hm6).2, (mem_filter.mp hm8).2⟩
    · apply h2
      refine ⟨M, hValid, hCols, b, ?_⟩
      have hm2 : (2 : Fin 9) ∈ s := by rw [hcase]; decide
      have hm5 : (5 : Fin 9) ∈ s := by rw [hcase]; decide
      have hm8 : (8 : Fin 9) ∈ s := by rw [hcase]; decide
      exact ⟨(mem_filter.mp hm2).2, (mem_filter.mp hm5).2, (mem_filter.mp hm8).2⟩
    · apply h2
      have hm4 : (4 : Fin 9) ∈ s := by rw [hcase]; decide
      have hm6 : (6 : Fin 9) ∈ s := by rw [hcase]; decide
      have hm7 : (7 : Fin 9) ∈ s := by rw [hcase]; decide
      exact symmetry_transfer M hValid hCols b
        ⟨(mem_filter.mp hm4).2, (mem_filter.mp hm6).2, (mem_filter.mp hm7).2⟩
end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

