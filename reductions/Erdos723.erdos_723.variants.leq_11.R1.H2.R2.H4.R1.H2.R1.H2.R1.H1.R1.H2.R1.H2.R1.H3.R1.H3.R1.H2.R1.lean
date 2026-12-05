import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-! Quotient the eighteen exterior join configurations of layout six modulo its
singleton gauge group and outer involutive automorphism into three canonical orbits. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

open Finset

lemma count_equiv {α : Type} [Fintype α] (e : α ≃ α)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun a => P (e a)).card = (univ.filter P).card := by
  classical
  simpa only [Fintype.card_subtype] using
    Fintype.card_congr (e.subtypeEquivOfSubtype (p := P))

lemma valid_relabel
    (r : Equiv.Perm (Fin 6)) (c : Equiv.Perm (Fin 19))
    (M : (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) → (Fin 19 ⊕ Fin 92) → Bool)
    (hv :
      (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
      (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
      (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
      (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
      (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
      (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
      (∀ k : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr k)) (.inl p) = true).card = 1) ∧
      (∀ p : Fin 19,
        (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card +
          2 * (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true).card = 9) ∧
      (∀ p : Fin 92,
        (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr p) = true).card +
          2 * (univ.filter fun a : Fin 6 => M (.inl a) (.inr p) = true).card = 4)) :
    let er : (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) ≃ (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) :=
      Equiv.sumCongr r (Equiv.refl _)
    let ec : (Fin 19 ⊕ Fin 92) ≃ (Fin 19 ⊕ Fin 92) :=
      Equiv.sumCongr c (Equiv.refl _)
    let N := fun l p => M (er l) (ec p)
    (∀ l, (univ.filter fun p => N l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => N l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, N l p = true ∧ N m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, N l p = true ∧ N l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => N (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => N (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ k : Fin 68, (univ.filter fun p : Fin 19 => N (.inr (.inr k)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19,
      (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card +
        2 * (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true).card = 9) ∧
    (∀ p : Fin 92,
      (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr p) = true).card +
        2 * (univ.filter fun a : Fin 6 => N (.inl a) (.inr p) = true).card = 4) := by
  intro er ec N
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

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) : Finset (Fin 6) :=
    (([[0,1],[0,2],[1,2],[0,3],[1,3],[0,4],[2,4],[1,5],[2,5],[3,4,5],[0],[1],[2],[3],[3],[4],[4],[5],[5]] :
      List (List (Fin 6)))[p.val]!).toFinset
  let A (M : R → P → Bool) (p : P) := univ.filter fun a : Fin 6 => M (.inl a) p = true
  let B (M : R → P → Bool) (p : P) := univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true
  let V (M : R → P → Bool) : Prop :=
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, (B M (.inl p)).card + 2 * (A M (.inl p)).card = 9) ∧
    (∀ p : Fin 92, (B M (.inr p)).card + 2 * (A M (.inr p)).card = 4)
  let J (M : R → P → Bool) (x y : Fin 92) (p : Fin 19) :=
    ∃ c : Fin 68, M (.inr (.inr c)) (.inr x) = true ∧ M (.inr (.inr c)) (.inr y) = true ∧ M (.inr (.inr c)) (.inl p) = true
  let T (M : R → P → Bool) (p q r : Fin 19) :=
    ∃ b : Fin 37, M (.inr (.inl b)) (.inl p) = true ∧ M (.inr (.inl b)) (.inl q) = true ∧ M (.inr (.inl b)) (.inl r) = true
  ∀ (M : R → P → Bool) (x y z : Fin 92), V M → (∀ p, A M (.inl p) = D p) →
    (A M (.inr x) = {0, 5} ∧ A M (.inr y) = {1, 4} ∧ A M (.inr z) = {2, 3}) →
    (T M 0 9 12 ∧ T M 1 9 11 ∧ T M 2 9 10) → J M x y 13 → J M y z 10 → J M z x 11 → False

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) : Finset (Fin 6) :=
    (([[0,1],[0,2],[1,2],[0,3],[1,3],[0,4],[2,4],[1,5],[2,5],[3,4,5],[0],[1],[2],[3],[3],[4],[4],[5],[5]] :
      List (List (Fin 6)))[p.val]!).toFinset
  let A (M : R → P → Bool) (p : P) := univ.filter fun a : Fin 6 => M (.inl a) p = true
  let B (M : R → P → Bool) (p : P) := univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true
  let V (M : R → P → Bool) : Prop :=
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, (B M (.inl p)).card + 2 * (A M (.inl p)).card = 9) ∧
    (∀ p : Fin 92, (B M (.inr p)).card + 2 * (A M (.inr p)).card = 4)
  let J (M : R → P → Bool) (x y : Fin 92) (p : Fin 19) :=
    ∃ c : Fin 68, M (.inr (.inr c)) (.inr x) = true ∧ M (.inr (.inr c)) (.inr y) = true ∧ M (.inr (.inr c)) (.inl p) = true
  let T (M : R → P → Bool) (p q r : Fin 19) :=
    ∃ b : Fin 37, M (.inr (.inl b)) (.inl p) = true ∧ M (.inr (.inl b)) (.inl q) = true ∧ M (.inr (.inl b)) (.inl r) = true
  ∀ (M : R → P → Bool) (x y z : Fin 92), V M → (∀ p, A M (.inl p) = D p) →
    (A M (.inr x) = {0, 5} ∧ A M (.inr y) = {1, 4} ∧ A M (.inr z) = {2, 3}) →
    (T M 0 9 12 ∧ T M 1 9 11 ∧ T M 2 9 10) → J M x y 13 → J M y z 10 → J M z x 15 → False

def H3 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) : Finset (Fin 6) :=
    (([[0,1],[0,2],[1,2],[0,3],[1,3],[0,4],[2,4],[1,5],[2,5],[3,4,5],[0],[1],[2],[3],[3],[4],[4],[5],[5]] :
      List (List (Fin 6)))[p.val]!).toFinset
  let A (M : R → P → Bool) (p : P) := univ.filter fun a : Fin 6 => M (.inl a) p = true
  let B (M : R → P → Bool) (p : P) := univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true
  let V (M : R → P → Bool) : Prop :=
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, (B M (.inl p)).card + 2 * (A M (.inl p)).card = 9) ∧
    (∀ p : Fin 92, (B M (.inr p)).card + 2 * (A M (.inr p)).card = 4)
  let J (M : R → P → Bool) (x y : Fin 92) (p : Fin 19) :=
    ∃ c : Fin 68, M (.inr (.inr c)) (.inr x) = true ∧ M (.inr (.inr c)) (.inr y) = true ∧ M (.inr (.inr c)) (.inl p) = true
  let T (M : R → P → Bool) (p q r : Fin 19) :=
    ∃ b : Fin 37, M (.inr (.inl b)) (.inl p) = true ∧ M (.inr (.inl b)) (.inl q) = true ∧ M (.inr (.inl b)) (.inl r) = true
  ∀ (M : R → P → Bool) (x y z : Fin 92), V M → (∀ p, A M (.inl p) = D p) →
    (A M (.inr x) = {0, 5} ∧ A M (.inr y) = {1, 4} ∧ A M (.inr z) = {2, 3}) →
    (T M 0 9 12 ∧ T M 1 9 11 ∧ T M 2 9 10) → J M x y 13 → J M y z 17 → J M z x 15 → False

lemma outer_orbit_transfer (h2 : H2)
    (M : (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) → (Fin 19 ⊕ Fin 92) → Bool)
    (x y z : Fin 92)
    (hv :
      (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
      (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
      (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
      (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
      (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
      (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
      (∀ p : Fin 19,
        (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card +
          2 * (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true).card = 9) ∧
      (∀ p : Fin 92,
        (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr p) = true).card +
          2 * (univ.filter fun a : Fin 6 => M (.inl a) (.inr p) = true).card = 4))
    (hc : ∀ p : Fin 19,
      (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) =
        (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 5],
           [3, 4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset)
    (hext :
      (univ.filter fun a : Fin 6 => M (.inl a) (.inr x) = true) = {0, 5} ∧
      (univ.filter fun a : Fin 6 => M (.inl a) (.inr y) = true) = {1, 4} ∧
      (univ.filter fun a : Fin 6 => M (.inl a) (.inr z) = true) = {2, 3})
    (hforced :
      (∃ b : Fin 37, M (.inr (.inl b)) (.inl 0) = true ∧ M (.inr (.inl b)) (.inl 9) = true ∧ M (.inr (.inl b)) (.inl 12) = true) ∧
      (∃ b : Fin 37, M (.inr (.inl b)) (.inl 1) = true ∧ M (.inr (.inl b)) (.inl 9) = true ∧ M (.inr (.inl b)) (.inl 11) = true) ∧
      (∃ b : Fin 37, M (.inr (.inl b)) (.inl 2) = true ∧ M (.inr (.inl b)) (.inl 9) = true ∧ M (.inr (.inl b)) (.inl 10) = true))
    (hjxy : ∃ c : Fin 68, M (.inr (.inr c)) (.inr x) = true ∧ M (.inr (.inr c)) (.inr y) = true ∧ M (.inr (.inr c)) (.inl 13) = true)
    (hjyz : ∃ c : Fin 68, M (.inr (.inr c)) (.inr y) = true ∧ M (.inr (.inr c)) (.inr z) = true ∧ M (.inr (.inr c)) (.inl 17) = true)
    (hjzx : ∃ c : Fin 68, M (.inr (.inr c)) (.inr z) = true ∧ M (.inr (.inr c)) (.inr x) = true ∧ M (.inr (.inr c)) (.inl 11) = true) :
    False := by
  let D : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 5],
       [3, 4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  let r : Equiv.Perm (Fin 6) :=
    { toFun := fun a => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[a.val]!
      invFun := fun a => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[a.val]!
      left_inv := by decide
      right_inv := by decide }
  let c : Equiv.Perm (Fin 19) :=
    { toFun := fun p =>
        ([0, 2, 1, 4, 3, 7, 8, 5, 6, 9, 11, 10, 12, 13, 14, 17, 18, 15, 16] : List (Fin 19))[p.val]!
      invFun := fun p =>
        ([0, 2, 1, 4, 3, 7, 8, 5, 6, 9, 11, 10, 12, 13, 14, 17, 18, 15, 16] : List (Fin 19))[p.val]!
      left_inv := by decide
      right_inv := by decide }
  let er : (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) ≃ (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) :=
    Equiv.sumCongr r (Equiv.refl _)
  let ec : (Fin 19 ⊕ Fin 92) ≃ (Fin 19 ⊕ Fin 92) :=
    Equiv.sumCongr c (Equiv.refl _)
  let N := fun l p => M (er l) (ec p)
  have hsym : ∀ p a, r a ∈ D (c p) ↔ a ∈ D p := by decide
  have hxMap : ∀ a : Fin 6, r a ∈ ({1, 4} : Finset (Fin 6)) ↔ a ∈ ({0, 5} : Finset (Fin 6)) := by decide
  have hyMap : ∀ a : Fin 6, r a ∈ ({0, 5} : Finset (Fin 6)) ↔ a ∈ ({1, 4} : Finset (Fin 6)) := by decide
  have hzMap : ∀ a : Fin 6, r a ∈ ({2, 3} : Finset (Fin 6)) ↔ a ∈ ({2, 3} : Finset (Fin 6)) := by decide
  apply h2 N y x z (valid_relabel r c M hv)
  · intro p
    ext a
    simp only [mem_filter, mem_univ, true_and]
    have hm : M (.inl (r a)) (.inl (c p)) = true ↔ r a ∈ D (c p) := by
      have hh := congrArg (fun s : Finset (Fin 6) => r a ∈ s) (hc (c p))
      simpa only [mem_filter, mem_univ, true_and] using Iff.of_eq hh
    exact hm.trans (hsym p a)
  · refine ⟨?_, ?_, ?_⟩
    · ext a
      simp only [mem_filter, mem_univ, true_and]
      have hm : M (.inl (r a)) (.inr y) = true ↔ r a ∈ ({1, 4} : Finset (Fin 6)) := by
        have hh := congrArg (fun s : Finset (Fin 6) => r a ∈ s) hext.2.1
        simpa only [mem_filter, mem_univ, true_and] using Iff.of_eq hh
      exact hm.trans (hxMap a)
    · ext a
      simp only [mem_filter, mem_univ, true_and]
      have hm : M (.inl (r a)) (.inr x) = true ↔ r a ∈ ({0, 5} : Finset (Fin 6)) := by
        have hh := congrArg (fun s : Finset (Fin 6) => r a ∈ s) hext.1
        simpa only [mem_filter, mem_univ, true_and] using Iff.of_eq hh
      exact hm.trans (hyMap a)
    · ext a
      simp only [mem_filter, mem_univ, true_and]
      have hm : M (.inl (r a)) (.inr z) = true ↔ r a ∈ ({2, 3} : Finset (Fin 6)) := by
        have hh := congrArg (fun s : Finset (Fin 6) => r a ∈ s) hext.2.2
        simpa only [mem_filter, mem_univ, true_and] using Iff.of_eq hh
      exact hm.trans (hzMap a)
  · rcases hforced with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩, ⟨b2, hb2⟩⟩
    refine ⟨⟨b0, ?_⟩, ⟨b2, ?_⟩, ⟨b1, ?_⟩⟩
    · change M (.inr (.inl b0)) (.inl 0) = true ∧ M (.inr (.inl b0)) (.inl 9) = true ∧ M (.inr (.inl b0)) (.inl 12) = true
      exact hb0
    · change M (.inr (.inl b2)) (.inl 2) = true ∧ M (.inr (.inl b2)) (.inl 9) = true ∧ M (.inr (.inl b2)) (.inl 10) = true
      exact hb2
    · change M (.inr (.inl b1)) (.inl 1) = true ∧ M (.inr (.inl b1)) (.inl 9) = true ∧ M (.inr (.inl b1)) (.inl 11) = true
      exact hb1
  · obtain ⟨k, hkx, hky, hk13⟩ := hjxy
    refine ⟨k, ?_⟩
    change M (.inr (.inr k)) (.inr y) = true ∧ M (.inr (.inr k)) (.inr x) = true ∧ M (.inr (.inr k)) (.inl 13) = true
    exact ⟨hky, hkx, hk13⟩
  · obtain ⟨k, hkz, hkx, hk11⟩ := hjzx
    refine ⟨k, ?_⟩
    change M (.inr (.inr k)) (.inr x) = true ∧ M (.inr (.inr k)) (.inr z) = true ∧ M (.inr (.inr k)) (.inl 11) = true
    exact ⟨hkx, hkz, hk11⟩
  · obtain ⟨k, hky, hkz, hk17⟩ := hjyz
    refine ⟨k, ?_⟩
    change M (.inr (.inr k)) (.inr z) = true ∧ M (.inr (.inr k)) (.inr y) = true ∧ M (.inr (.inr k)) (.inl 17) = true
    exact ⟨hkz, hky, hk17⟩

lemma gauge_perm_props (b13 b15 b17 : Bool) :
    let D : Fin 19 → Finset (Fin 6) := fun s =>
      (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 5],
         [3, 4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[s.val]!).toFinset
    let g : Equiv.Perm (Fin 19) :=
      ((if b13 = true then Equiv.swap (13 : Fin 19) 14 else Equiv.refl _).trans
       (if b15 = true then Equiv.swap (15 : Fin 19) 16 else Equiv.refl _)).trans
       (if b17 = true then Equiv.swap (17 : Fin 19) 18 else Equiv.refl _)
    (∀ s : Fin 19, D (g s) = D s) ∧
    (∀ s ∈ ({0, 1, 2, 9, 10, 11, 12} : Finset (Fin 19)), g s = s) ∧
    (g 13 = if b13 = true then 14 else 13) ∧
    (g 15 = if b15 = true then 16 else 15) ∧
    (g 17 = if b17 = true then 18 else 17) := by
  revert b13 b15 b17
  decide

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2
  intro M x y z hv hc hext hforced hothers hxy
  rcases hxy with ⟨p, hpMem, hjxy⟩
  rcases hothers with ⟨⟨q, hqMem, hjyz⟩, ⟨w, hwMem, hjzx⟩⟩
  let D : Fin 19 → Finset (Fin 6) := fun s =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 5],
       [3, 4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[s.val]!).toFinset
  let b13 : Bool := decide (p = 14)
  let b15 : Bool := decide (w = 16)
  let b17 : Bool := decide (q = 18)
  let g : Equiv.Perm (Fin 19) :=
    ((if b13 = true then Equiv.swap (13 : Fin 19) 14 else Equiv.refl _).trans
     (if b15 = true then Equiv.swap (15 : Fin 19) 16 else Equiv.refl _)).trans
     (if b17 = true then Equiv.swap (17 : Fin 19) 18 else Equiv.refl _)
  obtain ⟨hgD, hgFix, hg13eq, hg15eq, hg17eq⟩ := gauge_perm_props b13 b15 b17
  let ec : (Fin 19 ⊕ Fin 92) ≃ (Fin 19 ⊕ Fin 92) := Equiv.sumCongr g (Equiv.refl _)
  let er : (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) ≃ (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) :=
    Equiv.sumCongr (Equiv.refl (Fin 6)) (Equiv.refl _)
  let N := fun l u => M (er l) (ec u)
  have hNv := valid_relabel (Equiv.refl (Fin 6)) g M hv
  have hg13 : g 13 = p := by
    rw [hg13eq]
    have hpCases : p = 13 ∨ p = 14 := by simpa using hpMem
    rcases hpCases with rfl | rfl <;> simp [b13]
  have hNc : ∀ s : Fin 19, (univ.filter fun a : Fin 6 => N (.inl a) (.inl s) = true) = D s := by
    intro s
    change (univ.filter fun a : Fin 6 => M (.inl a) (.inl (g s)) = true) = D s
    exact (hc (g s)).trans (hgD s)
  have hNext :
      (univ.filter fun a : Fin 6 => N (.inl a) (.inr x) = true) = {0, 5} ∧
      (univ.filter fun a : Fin 6 => N (.inl a) (.inr y) = true) = {1, 4} ∧
      (univ.filter fun a : Fin 6 => N (.inl a) (.inr z) = true) = {2, 3} := hext
  have hNforced :
      (∃ b : Fin 37, N (.inr (.inl b)) (.inl 0) = true ∧ N (.inr (.inl b)) (.inl 9) = true ∧ N (.inr (.inl b)) (.inl 12) = true) ∧
      (∃ b : Fin 37, N (.inr (.inl b)) (.inl 1) = true ∧ N (.inr (.inl b)) (.inl 9) = true ∧ N (.inr (.inl b)) (.inl 11) = true) ∧
      (∃ b : Fin 37, N (.inr (.inl b)) (.inl 2) = true ∧ N (.inr (.inl b)) (.inl 9) = true ∧ N (.inr (.inl b)) (.inl 10) = true) := by
    rcases hforced with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩, ⟨b2, hb2⟩⟩
    refine ⟨⟨b0, ?_⟩, ⟨b1, ?_⟩, ⟨b2, ?_⟩⟩
    · change M (.inr (.inl b0)) (.inl (g 0)) = true ∧ M (.inr (.inl b0)) (.inl (g 9)) = true ∧ M (.inr (.inl b0)) (.inl (g 12)) = true
      rw [hgFix 0 (by decide), hgFix 9 (by decide), hgFix 12 (by decide)]
      exact hb0
    · change M (.inr (.inl b1)) (.inl (g 1)) = true ∧ M (.inr (.inl b1)) (.inl (g 9)) = true ∧ M (.inr (.inl b1)) (.inl (g 11)) = true
      rw [hgFix 1 (by decide), hgFix 9 (by decide), hgFix 11 (by decide)]
      exact hb1
    · change M (.inr (.inl b2)) (.inl (g 2)) = true ∧ M (.inr (.inl b2)) (.inl (g 9)) = true ∧ M (.inr (.inl b2)) (.inl (g 10)) = true
      rw [hgFix 2 (by decide), hgFix 9 (by decide), hgFix 10 (by decide)]
      exact hb2
  have hNxy : ∃ k : Fin 68, N (.inr (.inr k)) (.inr x) = true ∧ N (.inr (.inr k)) (.inr y) = true ∧ N (.inr (.inr k)) (.inl 13) = true := by
    obtain ⟨k, hkx, hky, hkp⟩ := hjxy
    refine ⟨k, hkx, hky, ?_⟩
    change M (.inr (.inr k)) (.inl (g 13)) = true
    rwa [hg13]
  have hqCases : q = 10 ∨ (q = 17 ∨ q = 18) := by
    simpa only [mem_insert, mem_singleton] using hqMem
  have hwCases : w = 11 ∨ (w = 15 ∨ w = 16) := by
    simpa only [mem_insert, mem_singleton] using hwMem
  rcases hqCases with hq10 | hq17
  · have hNyz10 : ∃ k : Fin 68, N (.inr (.inr k)) (.inr y) = true ∧ N (.inr (.inr k)) (.inr z) = true ∧ N (.inr (.inr k)) (.inl 10) = true := by
      obtain ⟨k, hky, hkz, hkq⟩ := hjyz
      refine ⟨k, hky, hkz, ?_⟩
      change M (.inr (.inr k)) (.inl (g 10)) = true
      rw [hgFix 10 (by decide), ← hq10]
      exact hkq
    rcases hwCases with hw11 | hw15
    · have hNzx11 : ∃ k : Fin 68, N (.inr (.inr k)) (.inr z) = true ∧ N (.inr (.inr k)) (.inr x) = true ∧ N (.inr (.inr k)) (.inl 11) = true := by
        obtain ⟨k, hkz, hkx, hkw⟩ := hjzx
        refine ⟨k, hkz, hkx, ?_⟩
        change M (.inr (.inr k)) (.inl (g 11)) = true
        rw [hgFix 11 (by decide), ← hw11]
        exact hkw
      exact h1 N x y z hNv hNc hNext hNforced hNxy hNyz10 hNzx11
    · have hg15 : g 15 = w := by
        rw [hg15eq]
        rcases hw15 with rfl | rfl <;> simp [b15]
      have hNzx15 : ∃ k : Fin 68, N (.inr (.inr k)) (.inr z) = true ∧ N (.inr (.inr k)) (.inr x) = true ∧ N (.inr (.inr k)) (.inl 15) = true := by
        obtain ⟨k, hkz, hkx, hkw⟩ := hjzx
        refine ⟨k, hkz, hkx, ?_⟩
        change M (.inr (.inr k)) (.inl (g 15)) = true
        rwa [hg15]
      exact h2 N x y z hNv hNc hNext hNforced hNxy hNyz10 hNzx15
  · have hg17 : g 17 = q := by
      rw [hg17eq]
      rcases hq17 with rfl | rfl <;> simp [b17]
    have hNyz17 : ∃ k : Fin 68, N (.inr (.inr k)) (.inr y) = true ∧ N (.inr (.inr k)) (.inr z) = true ∧ N (.inr (.inr k)) (.inl 17) = true := by
      obtain ⟨k, hky, hkz, hkq⟩ := hjyz
      refine ⟨k, hky, hkz, ?_⟩
      change M (.inr (.inr k)) (.inl (g 17)) = true
      rwa [hg17]
    rcases hwCases with hw11 | hw15
    · have hNzx11 : ∃ k : Fin 68, N (.inr (.inr k)) (.inr z) = true ∧ N (.inr (.inr k)) (.inr x) = true ∧ N (.inr (.inr k)) (.inl 11) = true := by
        obtain ⟨k, hkz, hkx, hkw⟩ := hjzx
        refine ⟨k, hkz, hkx, ?_⟩
        change M (.inr (.inr k)) (.inl (g 11)) = true
        rw [hgFix 11 (by decide), ← hw11]
        exact hkw
      exact outer_orbit_transfer h2 N x y z hNv hNc hNext hNforced hNxy hNyz17 hNzx11
    · have hg15 : g 15 = w := by
        rw [hg15eq]
        rcases hw15 with rfl | rfl <;> simp [b15]
      have hNzx15 : ∃ k : Fin 68, N (.inr (.inr k)) (.inr z) = true ∧ N (.inr (.inr k)) (.inr x) = true ∧ N (.inr (.inr k)) (.inl 15) = true := by
        obtain ⟨k, hkz, hkx, hkw⟩ := hjzx
        refine ⟨k, hkz, hkx, ?_⟩
        change M (.inr (.inr k)) (.inl (g 15)) = true
        rwa [hg15]
      exact h3 N x y z hNv hNc hNext hNforced hNxy hNyz17 hNzx15

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
