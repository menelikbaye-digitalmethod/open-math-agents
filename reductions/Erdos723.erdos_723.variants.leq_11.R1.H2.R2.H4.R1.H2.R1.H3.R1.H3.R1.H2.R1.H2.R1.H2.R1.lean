import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-! Normalize all exterior incidences of the three fixed three-secants through point 1
in the 4+3 weight-19 layout (Case 1), then break symmetry using the 72-element automorphism
group on the 6-cycle of degree-2 interior points `{2..7}` and split on whether any 6-cycle
edge lies on a three-secant through `{8, 9, 10}`. -/
-- Credit: @gmarisi

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) := (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
  ¬ ∃ M : R → P → Bool,
    let T (b : Fin 37) := M (.inr (.inl b))
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T b (.inl p) = true).card = 3) ∧
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => T b (.inl p) = true).card + 2*(D p).card = 9) ∧
    (∀ q : Fin 92, (univ.filter fun b : Fin 37 => T b (.inr q) = true).card = if q.val < 36 then 2 else 4) ∧
    (∀ a p, M (.inl a) (.inl p) = decide (a ∈ D p)) ∧
    (∀ a q, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val)) ∧
    (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
    (∀ p, T 0 (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
    (∀ p, T 1 (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 13)) ∧
    (∀ p, T 2 (.inl p) = decide (p = 1 ∨ p = 12 ∨ p = 15)) ∧
    (∀ p, T 3 (.inl p) = decide (p = 1 ∨ p = 14 ∨ p = 16)) ∧
    (∀ q, T 0 (.inr q) = decide (36 ≤ q.val ∧ q.val < 44)) ∧
    (∀ q, T 1 (.inr q) = decide (q.val = 18 ∨ q.val = 36 ∨ (44 ≤ q.val ∧ q.val < 50))) ∧
    (∀ q, T 2 (.inr q) = decide (q.val = 12 ∨ q.val = 37 ∨ (50 ≤ q.val ∧ q.val < 56))) ∧
    (∀ q, T 3 (.inr q) = decide (q.val = 6 ∨ q.val = 38 ∨ (56 ≤ q.val ∧ q.val < 62))) ∧
    (∀ p, T 4 (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 8)) ∧
    (T 4 (.inr 18) = true ∨ T 4 (.inr 19) = true) ∧
    (T 4 (.inr 36) = true ∨ T 4 (.inr 37) = true ∨ T 4 (.inr 38) = true)

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) := (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
  ¬ ∃ M : R → P → Bool,
    let T (b : Fin 37) := M (.inr (.inl b))
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T b (.inl p) = true).card = 3) ∧
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => T b (.inl p) = true).card + 2*(D p).card = 9) ∧
    (∀ q : Fin 92, (univ.filter fun b : Fin 37 => T b (.inr q) = true).card = if q.val < 36 then 2 else 4) ∧
    (∀ a p, M (.inl a) (.inl p) = decide (a ∈ D p)) ∧
    (∀ a q, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val)) ∧
    (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
    (∀ p, T 0 (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
    (∀ p, T 1 (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 13)) ∧
    (∀ p, T 2 (.inl p) = decide (p = 1 ∨ p = 12 ∨ p = 15)) ∧
    (∀ p, T 3 (.inl p) = decide (p = 1 ∨ p = 14 ∨ p = 16)) ∧
    (∀ q, T 0 (.inr q) = decide (36 ≤ q.val ∧ q.val < 44)) ∧
    (∀ q, T 1 (.inr q) = decide (q.val = 18 ∨ q.val = 36 ∨ (44 ≤ q.val ∧ q.val < 50))) ∧
    (∀ q, T 2 (.inr q) = decide (q.val = 12 ∨ q.val = 37 ∨ (50 ≤ q.val ∧ q.val < 56))) ∧
    (∀ q, T 3 (.inr q) = decide (q.val = 6 ∨ q.val = 38 ∨ (56 ≤ q.val ∧ q.val < 62))) ∧
    (∀ p, T 4 (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 8)) ∧
    (T 4 (.inr 18) = true ∨ T 4 (.inr 19) = true) ∧
    T 4 (.inr 39) = true

def H3 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) := (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
  ¬ ∃ M : R → P → Bool,
    let T (b : Fin 37) := M (.inr (.inl b))
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T b (.inl p) = true).card = 3) ∧
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => T b (.inl p) = true).card + 2*(D p).card = 9) ∧
    (∀ q : Fin 92, (univ.filter fun b : Fin 37 => T b (.inr q) = true).card = if q.val < 36 then 2 else 4) ∧
    (∀ a p, M (.inl a) (.inl p) = decide (a ∈ D p)) ∧
    (∀ a q, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val)) ∧
    (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
    (∀ p, T 0 (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
    (∀ p, T 1 (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 13)) ∧
    (∀ p, T 2 (.inl p) = decide (p = 1 ∨ p = 12 ∨ p = 15)) ∧
    (∀ p, T 3 (.inl p) = decide (p = 1 ∨ p = 14 ∨ p = 16)) ∧
    (∀ q, T 0 (.inr q) = decide (36 ≤ q.val ∧ q.val < 44)) ∧
    (∀ q, T 1 (.inr q) = decide (q.val = 18 ∨ q.val = 36 ∨ (44 ≤ q.val ∧ q.val < 50))) ∧
    (∀ q, T 2 (.inr q) = decide (q.val = 12 ∨ q.val = 37 ∨ (50 ≤ q.val ∧ q.val < 56))) ∧
    (∀ q, T 3 (.inr q) = decide (q.val = 6 ∨ q.val = 38 ∨ (56 ≤ q.val ∧ q.val < 62))) ∧
    (∀ p, T 4 (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 15)) ∧
    T 4 (.inr 0) = true ∧
    (T 4 (.inr 36) = true ∨ T 4 (.inr 38) = true ∨ T 4 (.inr 39) = true) ∧
    (∀ b p u v, 8 ≤ p.val → p.val < 11 → 2 ≤ u.val → u.val < v.val → v.val < 8 →
      T b (.inl p) = true → T b (.inl u) = true → T b (.inl v) = false)

lemma card_filter_relabel {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) [DecidablePred P] :
    (univ.filter fun x => P (e x)).card = (univ.filter P).card := by
  have mapped := Finset.filter_map (s := univ) (p := P) (f := e.toEmbedding)
  rw [Finset.map_univ_equiv] at mapped
  rw [mapped, Finset.card_map]
  rfl

private lemma unique_relabel {X Y : Type} (e : X ≃ Y) (P : Y → Prop)
    (h : ∃! y, P y) : ∃! x, P (e x) := by
  obtain ⟨y, yes, only⟩ := h
  refine ⟨e.symm y, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using yes
  · intro x hx
    apply e.injective
    simpa only [Equiv.apply_symm_apply] using only (e x) hx

private lemma card_filter_sum {X Y : Type} [Fintype X] [Fintype Y]
    (P : X ⊕ Y → Prop) [DecidablePred P] :
    (univ.filter P).card =
      (univ.filter fun x => P (.inl x)).card + (univ.filter fun y => P (.inr y)).card := by
  classical
  have h1 : (univ.filter P) =
      (univ.filter fun x => P (.inl x)).map Function.Embedding.inl ∪
      (univ.filter fun y => P (.inr y)).map Function.Embedding.inr := by
    ext z
    cases z <;> simp
  rw [h1, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_map.mp hz1 with ⟨x, _, rfl⟩
    rcases Finset.mem_map.mp hz2 with ⟨y, _, h⟩
    cases h

private lemma mem_E_iff (a : Fin 6) (q : Fin 92) :
    a ∈ (((List.finRange 6).flatMap fun a => List.replicate 6 [a])[q.val]!).toFinset ↔
      (q.val < 36 ∧ q.val / 6 = a.val) := by
  revert a q
  decide

private lemma card_E_eq (q : Fin 92) :
    (((List.finRange 6).flatMap fun a => List.replicate 6 [a])[q.val]!).toFinset.card =
      if q.val < 36 then 1 else 0 := by
  revert q
  decide

private lemma exists_perm_fiber {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (π : Equiv.Perm β)
    (hcard : ∀ b : β, (univ.filter fun a => f a = π b).card = (univ.filter fun a => f a = b).card) :
    ∃ ρ : Equiv.Perm α, ∀ a, f (ρ a) = π (f a) := by
  classical
  have e : ∀ b : β, {a : α // f a = b} ≃ {a : α // f a = π b} := fun b =>
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype, hcard b])
  refine ⟨⟨fun a => (e (f a) ⟨a, rfl⟩).1,
    fun a => ((e (π.symm (f a))).symm ⟨a, by simp⟩).1, ?_, ?_⟩, ?_⟩
  · intro a
    dsimp only
    have hfa : f (e (f a) ⟨a, rfl⟩).1 = π (f a) := (e (f a) ⟨a, rfl⟩).2
    have hsymm : π.symm (f (e (f a) ⟨a, rfl⟩).1) = f a := by rw [hfa, Equiv.symm_apply_apply]
    have hcast : ∀ (b1 b2 : β) (hb : b1 = b2) (y : {x : α // f x = π b1}),
        ((e b2).symm ⟨y.1, hb ▸ y.2⟩).1 = ((e b1).symm y).1 := by
      rintro b1 _ rfl y; rfl
    rw [hcast (f a) (π.symm (f (e (f a) ⟨a, rfl⟩).1)) hsymm.symm (e (f a) ⟨a, rfl⟩)]
    simp
  · intro a
    dsimp only
    have hfa : f ((e (π.symm (f a))).symm ⟨a, by simp⟩).1 = π.symm (f a) :=
      ((e (π.symm (f a))).symm ⟨a, by simp⟩).2
    have hcast : ∀ (b1 b2 : β) (hb : b1 = b2) (y : {x : α // f x = b1}),
        (e b2 ⟨y.1, hb ▸ y.2⟩).1 = (e b1 y).1 := by
      rintro b1 _ rfl y; rfl
    rw [hcast (π.symm (f a)) (f ((e (π.symm (f a))).symm ⟨a, by simp⟩).1) hfa.symm
      ((e (π.symm (f a))).symm ⟨a, by simp⟩)]
    simp
  · intro a
    exact (e (f a) ⟨a, rfl⟩).2

private lemma exists_perm_three_blocks (S₁ S₂ S₃ : Finset (Fin 92))
    (h1 : S₁.card = 6) (h2 : S₂.card = 6) (h3 : S₃.card = 6)
    (hs1 : ∀ q ∈ S₁, 44 ≤ q.val) (hs2 : ∀ q ∈ S₂, 44 ≤ q.val) (hs3 : ∀ q ∈ S₃, 44 ≤ q.val)
    (hd12 : Disjoint S₁ S₂) (hd13 : Disjoint S₁ S₃) (hd23 : Disjoint S₂ S₃) :
    ∃ ε : Equiv.Perm (Fin 92),
      (∀ q : Fin 92, q.val < 44 → ε q = q) ∧
      (∀ q : Fin 92, ε q ∈ S₁ ↔ (44 ≤ q.val ∧ q.val < 50)) ∧
      (∀ q : Fin 92, ε q ∈ S₂ ↔ (50 ≤ q.val ∧ q.val < 56)) ∧
      (∀ q : Fin 92, ε q ∈ S₃ ↔ (56 ≤ q.val ∧ q.val < 62)) := by
  classical
  let U : Finset (Fin 92) := univ.filter fun q => 44 ≤ q.val
  let T₁ : Finset (Fin 92) := univ.filter fun q => 44 ≤ q.val ∧ q.val < 50
  let T₂ : Finset (Fin 92) := univ.filter fun q => 50 ≤ q.val ∧ q.val < 56
  let T₃ : Finset (Fin 92) := univ.filter fun q => 56 ≤ q.val ∧ q.val < 62
  let T₄ : Finset (Fin 92) := univ.filter fun q => 62 ≤ q.val
  let S₄ : Finset (Fin 92) := U \ (S₁ ∪ S₂ ∪ S₃)
  have hU : U.card = 48 := by decide
  have hT1 : T₁.card = 6 := by decide
  have hT2 : T₂.card = 6 := by decide
  have hT3 : T₃.card = 6 := by decide
  have hT4 : T₄.card = 30 := by decide
  have hsub : S₁ ∪ S₂ ∪ S₃ ⊆ U := by
    intro q hq
    simp only [U, mem_filter, mem_univ, true_and]
    rcases mem_union.mp hq with hq | hq
    · rcases mem_union.mp hq with hq | hq
      · exact hs1 q hq
      · exact hs2 q hq
    · exact hs3 q hq
  have hcard123 : (S₁ ∪ S₂ ∪ S₃).card = 18 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩),
      card_union_of_disjoint hd12, h1, h2, h3]
  have hS4 : S₄.card = 30 := by
    rw [card_sdiff, inter_eq_left.mpr hsub, hU, hcard123]
  let e1 : {q : Fin 92 // q ∈ T₁} ≃ {q : Fin 92 // q ∈ S₁} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hT1, h1])
  let e2 : {q : Fin 92 // q ∈ T₂} ≃ {q : Fin 92 // q ∈ S₂} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hT2, h2])
  let e3 : {q : Fin 92 // q ∈ T₃} ≃ {q : Fin 92 // q ∈ S₃} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hT3, h3])
  let e4 : {q : Fin 92 // q ∈ T₄} ≃ {q : Fin 92 // q ∈ S₄} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hT4, hS4])
  let toF (q : Fin 92) : Fin 92 :=
    if h : q ∈ T₁ then (e1 ⟨q, h⟩).1
    else if h : q ∈ T₂ then (e2 ⟨q, h⟩).1
    else if h : q ∈ T₃ then (e3 ⟨q, h⟩).1
    else if h : q ∈ T₄ then (e4 ⟨q, h⟩).1
    else q
  let invF (q : Fin 92) : Fin 92 :=
    if h : q ∈ S₁ then (e1.symm ⟨q, h⟩).1
    else if h : q ∈ S₂ then (e2.symm ⟨q, h⟩).1
    else if h : q ∈ S₃ then (e3.symm ⟨q, h⟩).1
    else if h : q ∈ S₄ then (e4.symm ⟨q, h⟩).1
    else q
  have hdisjS14 : Disjoint S₁ S₄ := disjoint_sdiff_self_right.mono_left (subset_union_left.trans subset_union_left)
  have hdisjS24 : Disjoint S₂ S₄ := disjoint_sdiff_self_right.mono_left (subset_union_right.trans subset_union_left)
  have hdisjS34 : Disjoint S₃ S₄ := disjoint_sdiff_self_right.mono_left subset_union_right
  have hltS : ∀ q : Fin 92, q.val < 44 → q ∉ S₁ ∧ q ∉ S₂ ∧ q ∉ S₃ ∧ q ∉ S₄ := by
    intro q hq
    refine ⟨fun h => by have := hs1 q h; omega,
      fun h => by have := hs2 q h; omega,
      fun h => by have := hs3 q h; omega,
      fun h => by have := (mem_filter.mp (mem_sdiff.mp h).1).2; omega⟩
  have hleft : Function.LeftInverse invF toF := by
    intro q
    dsimp only [toF, invF]
    by_cases h1' : q ∈ T₁
    · rw [dif_pos h1']
      have hm := (e1 ⟨q, h1'⟩).2
      rw [dif_pos hm]; exact congrArg Subtype.val (e1.symm_apply_apply ⟨q, h1'⟩)
    · rw [dif_neg h1']
      by_cases h2' : q ∈ T₂
      · rw [dif_pos h2']
        have hm := (e2 ⟨q, h2'⟩).2
        have hn1 : (e2 ⟨q, h2'⟩).1 ∉ S₁ := Finset.disjoint_right.mp hd12 hm
        rw [dif_neg hn1, dif_pos hm]; exact congrArg Subtype.val (e2.symm_apply_apply ⟨q, h2'⟩)
      · rw [dif_neg h2']
        by_cases h3' : q ∈ T₃
        · rw [dif_pos h3']
          have hm := (e3 ⟨q, h3'⟩).2
          have hn1 : (e3 ⟨q, h3'⟩).1 ∉ S₁ := Finset.disjoint_right.mp hd13 hm
          have hn2 : (e3 ⟨q, h3'⟩).1 ∉ S₂ := Finset.disjoint_right.mp hd23 hm
          rw [dif_neg hn1, dif_neg hn2, dif_pos hm]; exact congrArg Subtype.val (e3.symm_apply_apply ⟨q, h3'⟩)
        · rw [dif_neg h3']
          by_cases h4' : q ∈ T₄
          · rw [dif_pos h4']
            have hm := (e4 ⟨q, h4'⟩).2
            have hn1 : (e4 ⟨q, h4'⟩).1 ∉ S₁ := Finset.disjoint_right.mp hdisjS14 hm
            have hn2 : (e4 ⟨q, h4'⟩).1 ∉ S₂ := Finset.disjoint_right.mp hdisjS24 hm
            have hn3 : (e4 ⟨q, h4'⟩).1 ∉ S₃ := Finset.disjoint_right.mp hdisjS34 hm
            rw [dif_neg hn1, dif_neg hn2, dif_neg hn3, dif_pos hm]; exact congrArg Subtype.val (e4.symm_apply_apply ⟨q, h4'⟩)
          · rw [dif_neg h4']
            have hq : q.val < 44 := by
              simp only [T₁, T₂, T₃, T₄, mem_filter, mem_univ, true_and] at h1' h2' h3' h4'
              omega
            obtain ⟨hn1, hn2, hn3, hn4⟩ := hltS q hq
            rw [dif_neg hn1, dif_neg hn2, dif_neg hn3, dif_neg hn4]
  have hright : Function.RightInverse invF toF := by
    intro q
    dsimp only [toF, invF]
    by_cases h1' : q ∈ S₁
    · rw [dif_pos h1']
      have hm := (e1.symm ⟨q, h1'⟩).2
      rw [dif_pos hm]; exact congrArg Subtype.val (e1.apply_symm_apply ⟨q, h1'⟩)
    · rw [dif_neg h1']
      by_cases h2' : q ∈ S₂
      · rw [dif_pos h2']
        have hm := (e2.symm ⟨q, h2'⟩).2
        have hn1 : (e2.symm ⟨q, h2'⟩).1 ∉ T₁ := by
          simp only [T₁, T₂, mem_filter, mem_univ, true_and] at hm ⊢; omega
        rw [dif_neg hn1, dif_pos hm]; exact congrArg Subtype.val (e2.apply_symm_apply ⟨q, h2'⟩)
      · rw [dif_neg h2']
        by_cases h3' : q ∈ S₃
        · rw [dif_pos h3']
          have hm := (e3.symm ⟨q, h3'⟩).2
          have hn1 : (e3.symm ⟨q, h3'⟩).1 ∉ T₁ := by
            simp only [T₁, T₃, mem_filter, mem_univ, true_and] at hm ⊢; omega
          have hn2 : (e3.symm ⟨q, h3'⟩).1 ∉ T₂ := by
            simp only [T₂, T₃, mem_filter, mem_univ, true_and] at hm ⊢; omega
          rw [dif_neg hn1, dif_neg hn2, dif_pos hm]; exact congrArg Subtype.val (e3.apply_symm_apply ⟨q, h3'⟩)
        · rw [dif_neg h3']
          by_cases h4' : q ∈ S₄
          · rw [dif_pos h4']
            have hm := (e4.symm ⟨q, h4'⟩).2
            have hn1 : (e4.symm ⟨q, h4'⟩).1 ∉ T₁ := by
              simp only [T₁, T₄, mem_filter, mem_univ, true_and] at hm ⊢; omega
            have hn2 : (e4.symm ⟨q, h4'⟩).1 ∉ T₂ := by
              simp only [T₂, T₄, mem_filter, mem_univ, true_and] at hm ⊢; omega
            have hn3 : (e4.symm ⟨q, h4'⟩).1 ∉ T₃ := by
              simp only [T₃, T₄, mem_filter, mem_univ, true_and] at hm ⊢; omega
            rw [dif_neg hn1, dif_neg hn2, dif_neg hn3, dif_pos hm]; exact congrArg Subtype.val (e4.apply_symm_apply ⟨q, h4'⟩)
          · rw [dif_neg h4']
            have hq : q.val < 44 := by
              by_contra hge
              have hmemU : q ∈ U := by simp only [U, mem_filter, mem_univ, true_and]; omega
              have hmemS4 : q ∈ S₄ := mem_sdiff.mpr ⟨hmemU, by simp [h1', h2', h3']⟩
              exact h4' hmemS4
            have hn1 : q ∉ T₁ := by simp only [T₁, mem_filter, mem_univ, true_and]; omega
            have hn2 : q ∉ T₂ := by simp only [T₂, mem_filter, mem_univ, true_and]; omega
            have hn3 : q ∉ T₃ := by simp only [T₃, mem_filter, mem_univ, true_and]; omega
            have hn4 : q ∉ T₄ := by simp only [T₄, mem_filter, mem_univ, true_and]; omega
            rw [dif_neg hn1, dif_neg hn2, dif_neg hn3, dif_neg hn4]
  let ε : Equiv.Perm (Fin 92) := ⟨toF, invF, hleft, hright⟩
  refine ⟨ε, ?_, ?_, ?_, ?_⟩
  · intro q hq
    show toF q = q
    dsimp only [toF]
    have hn1 : q ∉ T₁ := by simp only [T₁, mem_filter, mem_univ, true_and]; omega
    have hn2 : q ∉ T₂ := by simp only [T₂, mem_filter, mem_univ, true_and]; omega
    have hn3 : q ∉ T₃ := by simp only [T₃, mem_filter, mem_univ, true_and]; omega
    have hn4 : q ∉ T₄ := by simp only [T₄, mem_filter, mem_univ, true_and]; omega
    rw [dif_neg hn1, dif_neg hn2, dif_neg hn3, dif_neg hn4]
  · intro q
    show toF q ∈ S₁ ↔ (44 ≤ q.val ∧ q.val < 50)
    dsimp only [toF]
    split_ifs with h1' h2' h3' h4'
    · exact ⟨fun _ => (mem_filter.mp h1').2, fun _ => (e1 ⟨q, h1'⟩).2⟩
    · constructor
      · intro h; exact (Finset.disjoint_left.mp hd12 h (e2 ⟨q, h2'⟩).2).elim
      · intro h; exact (h1' (mem_filter.mpr ⟨mem_univ _, h⟩)).elim
    · constructor
      · intro h; exact (Finset.disjoint_left.mp hd13 h (e3 ⟨q, h3'⟩).2).elim
      · intro h; exact (h1' (mem_filter.mpr ⟨mem_univ _, h⟩)).elim
    · constructor
      · intro h; exact (Finset.disjoint_left.mp hdisjS14 h (e4 ⟨q, h4'⟩).2).elim
      · intro h; exact (h1' (mem_filter.mpr ⟨mem_univ _, h⟩)).elim
    · constructor
      · intro h
        have := hs1 q h
        simp only [T₁, T₂, T₃, T₄, mem_filter, mem_univ, true_and] at h1' h2' h3' h4'
        omega
      · intro h; exact (h1' (mem_filter.mpr ⟨mem_univ _, h⟩)).elim
  · intro q
    show toF q ∈ S₂ ↔ (50 ≤ q.val ∧ q.val < 56)
    dsimp only [toF]
    split_ifs with h1' h2' h3' h4'
    · constructor
      · intro h; exact (Finset.disjoint_right.mp hd12 h (e1 ⟨q, h1'⟩).2).elim
      · intro h; have := (mem_filter.mp h1').2; omega
    · exact ⟨fun _ => (mem_filter.mp h2').2, fun _ => (e2 ⟨q, h2'⟩).2⟩
    · constructor
      · intro h; exact (Finset.disjoint_left.mp hd23 h (e3 ⟨q, h3'⟩).2).elim
      · intro h; exact (h2' (mem_filter.mpr ⟨mem_univ _, h⟩)).elim
    · constructor
      · intro h; exact (Finset.disjoint_left.mp hdisjS24 h (e4 ⟨q, h4'⟩).2).elim
      · intro h; exact (h2' (mem_filter.mpr ⟨mem_univ _, h⟩)).elim
    · constructor
      · intro h
        have := hs2 q h
        simp only [T₁, T₂, T₃, T₄, mem_filter, mem_univ, true_and] at h1' h2' h3' h4'
        omega
      · intro h; exact (h2' (mem_filter.mpr ⟨mem_univ _, h⟩)).elim
  · intro q
    show toF q ∈ S₃ ↔ (56 ≤ q.val ∧ q.val < 62)
    dsimp only [toF]
    split_ifs with h1' h2' h3' h4'
    · constructor
      · intro h; exact (Finset.disjoint_right.mp hd13 h (e1 ⟨q, h1'⟩).2).elim
      · intro h; have := (mem_filter.mp h1').2; omega
    · constructor
      · intro h; exact (Finset.disjoint_right.mp hd23 h (e2 ⟨q, h2'⟩).2).elim
      · intro h; have := (mem_filter.mp h2').2; omega
    · exact ⟨fun _ => (mem_filter.mp h3').2, fun _ => (e3 ⟨q, h3'⟩).2⟩
    · constructor
      · intro h; exact (Finset.disjoint_left.mp hdisjS34 h (e4 ⟨q, h4'⟩).2).elim
      · intro h; exact (h3' (mem_filter.mpr ⟨mem_univ _, h⟩)).elim
    · constructor
      · intro h
        have := hs3 q h
        simp only [T₁, T₂, T₃, T₄, mem_filter, mem_univ, true_and] at h1' h2' h3' h4'
        omega
      · intro h; exact (h3' (mem_filter.mpr ⟨mem_univ _, h⟩)).elim

private lemma relabel_base
    (M : Fin 6 ⊕ (Fin 37 ⊕ Fin 68) → Fin 19 ⊕ Fin 92 → Bool)
    (α : Equiv.Perm (Fin 6)) (π : Equiv.Perm (Fin 19))
    (σ : Equiv.Perm (Fin 37)) (ε : Equiv.Perm (Fin 92)) (ρ : Equiv.Perm (Fin 68))
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (cols : ∀ p, (univ.filter fun l => M l p = true).card = 11)
    (rowPairs : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (colPairs : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (three : ∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3)
    (inside : ∀ p : Fin 19,
      (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card +
      2 * ((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card = 9)
    (outside : ∀ q : Fin 92,
      (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card = if q.val < 36 then 2 else 4)
    (supD : ∀ a : Fin 6, ∀ p : Fin 19, M (.inl a) (.inl p) =
      decide (a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset))
    (supE : ∀ a : Fin 6, ∀ q : Fin 92, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val))
    (shortG : ∀ c : Fin 68, ∀ p : Fin 19, M (.inr (.inr c)) (.inl p) =
      decide (((List.finRange 19).flatMap fun p => List.replicate (((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card + 2) p)[c.val]! = p))
    (hD : ∀ a : Fin 6, ∀ p : Fin 19,
      (α a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[(π p).val]!).toFinset) ↔
      (a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset))
    (hDcard : ∀ p : Fin 19,
      ((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[(π p).val]!).toFinset).card =
      ((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card)
    (hE : ∀ a : Fin 6, ∀ q : Fin 92,
      ((ε q).val < 36 ∧ (ε q).val / 6 = (α a).val) ↔ (q.val < 36 ∧ q.val / 6 = a.val))
    (hElt : ∀ q : Fin 92, (ε q).val < 36 ↔ q.val < 36)
    (hG : ∀ c : Fin 68,
      ((List.finRange 19).flatMap fun p => List.replicate (((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card + 2) p)[(ρ c).val]! =
      π (((List.finRange 19).flatMap fun p => List.replicate (((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card + 2) p)[c.val]!)) :
    let r := Equiv.sumCongr α (Equiv.sumCongr σ ρ)
    let c := Equiv.sumCongr π ε
    let N := fun l p => M (r l) (c p)
    (∀ l, (univ.filter fun p => N l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => N l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, N l p = true ∧ N m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, N l p = true ∧ N l q = true) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => N (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ p : Fin 19,
      (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card +
      2 * ((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card = 9) ∧
    (∀ q : Fin 92,
      (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr q) = true).card = if q.val < 36 then 2 else 4) ∧
    (∀ a : Fin 6, ∀ p : Fin 19, N (.inl a) (.inl p) =
      decide (a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset)) ∧
    (∀ a : Fin 6, ∀ q : Fin 92, N (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val)) ∧
    (∀ c : Fin 68, ∀ p : Fin 19, N (.inr (.inr c)) (.inl p) =
      decide (((List.finRange 19).flatMap fun p => List.replicate (((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card + 2) p)[c.val]! = p)) := by
  intro r c N
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; exact (card_filter_relabel c (fun p => M (r l) p = true)).trans (rows (r l))
  · intro p; exact (card_filter_relabel r (fun l => M l (c p) = true)).trans (cols (c p))
  · intro l m ne; exact unique_relabel c _ (rowPairs (r l) (r m) (fun eq => ne (r.injective eq)))
  · intro p q ne; exact unique_relabel r _ (colPairs (c p) (c q) (fun eq => ne (c.injective eq)))
  · intro b; exact (card_filter_relabel π (fun p => M (.inr (.inl (σ b))) (.inl p) = true)).trans (three (σ b))
  · intro p
    have hB : (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card =
        (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl (π p)) = true).card :=
      card_filter_relabel σ (fun b => M (.inr (.inl b)) (.inl (π p)) = true)
    rw [hB, ← hDcard p]
    exact inside (π p)
  · intro q
    have hB : (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr q) = true).card =
        (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr (ε q)) = true).card :=
      card_filter_relabel σ (fun b => M (.inr (.inl b)) (.inr (ε q)) = true)
    rw [hB, outside (ε q)]
    simp [hElt q]
  · intro a p
    change M (.inl (α a)) (.inl (π p)) = _
    rw [supD (α a) (π p)]
    exact decide_eq_decide.mpr (hD a p)
  · intro a q
    change M (.inl (α a)) (.inr (ε q)) = _
    rw [supE (α a) (ε q)]
    exact decide_eq_decide.mpr (hE a q)
  · intro k p
    change M (.inr (.inr (ρ k))) (.inl (π p)) = _
    rw [shortG (ρ k) (π p), hG k]
    exact decide_eq_decide.mpr π.injective.eq_iff

private lemma card_fiber_g (p : Fin 19) :
    (univ.filter fun c : Fin 68 =>
      ((List.finRange 19).flatMap fun p => List.replicate (((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card + 2) p)[c.val]! = p).card =
    ((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card + 2 := by
  revert p
  decide

private lemma normalize_ext_123
    (M : Fin 6 ⊕ (Fin 37 ⊕ Fin 68) → Fin 19 ⊕ Fin 92 → Bool)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (rowPairs : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (three : ∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3)
    (supD : ∀ a : Fin 6, ∀ p : Fin 19, M (.inl a) (.inl p) =
      decide (a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset))
    (supE : ∀ a : Fin 6, ∀ q : Fin 92, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val))
    (hT1 : ∀ p : Fin 19, M (.inr (.inl 1)) (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 13))
    (hT2 : ∀ p : Fin 19, M (.inr (.inl 2)) (.inl p) = decide (p = 1 ∨ p = 12 ∨ p = 15))
    (hT3 : ∀ p : Fin 19, M (.inr (.inl 3)) (.inl p) = decide (p = 1 ∨ p = 14 ∨ p = 16))
    (hQ0 : ∀ q : Fin 92, M (.inr (.inl 0)) (.inr q) = decide (36 ≤ q.val ∧ q.val < 44))
    (hQ1 : M (.inr (.inl 1)) (.inr 36) = true)
    (hQ2 : M (.inr (.inl 2)) (.inr 37) = true)
    (hQ3 : M (.inr (.inl 3)) (.inr 38) = true) :
    ∃ ε : Equiv.Perm (Fin 92),
      (∀ q : Fin 92, ∀ a : Fin 6, ((ε q).val < 36 ∧ (ε q).val / 6 = a.val) ↔ (q.val < 36 ∧ q.val / 6 = a.val)) ∧
      (∀ q : Fin 92, (ε q).val < 36 ↔ q.val < 36) ∧
      (∀ q : Fin 92, 36 ≤ q.val → q.val < 44 → ε q = q) ∧
      (∀ q : Fin 92, M (.inr (.inl 1)) (.inr (ε q)) = decide (q.val = 18 ∨ q.val = 36 ∨ (44 ≤ q.val ∧ q.val < 50))) ∧
      (∀ q : Fin 92, M (.inr (.inl 2)) (.inr (ε q)) = decide (q.val = 12 ∨ q.val = 37 ∨ (50 ≤ q.val ∧ q.val < 56))) ∧
      (∀ q : Fin 92, M (.inr (.inl 3)) (.inr (ε q)) = decide (q.val = 6 ∨ q.val = 38 ∨ (56 ≤ q.val ∧ q.val < 62))) := by
  classical
  have hit_ext : ∀ (b : Fin 37) (a : Fin 6),
      (∀ p : Fin 19, M (.inr (.inl b)) (.inl p) = true → M (.inl a) (.inl p) = false) →
      ∃! q : Fin 92, q.val < 36 ∧ q.val / 6 = a.val ∧ M (.inr (.inl b)) (.inr q) = true := by
    intro b a hno
    obtain ⟨x, ⟨hx1, hx2⟩, huniq⟩ := rowPairs (.inl a) (.inr (.inl b)) Sum.inl_ne_inr
    cases x with
    | inl p =>
      have := hno p hx2
      rw [hx1] at this; cases this
    | inr q =>
      rw [supE a q, decide_eq_true_eq] at hx1
      refine ⟨q, ⟨hx1.1, hx1.2, hx2⟩, ?_⟩
      intro q' ⟨h1, h2, h3⟩
      have heq := huniq (.inr q') ⟨by rw [supE a q', decide_eq_true_eq]; exact ⟨h1, h2⟩, h3⟩
      exact Sum.inr.inj heq
  have no_ext : ∀ (b : Fin 37) (a : Fin 6) (p0 : Fin 19),
      M (.inl a) (.inl p0) = true → M (.inr (.inl b)) (.inl p0) = true →
      ∀ q : Fin 92, q.val < 36 → q.val / 6 = a.val → M (.inr (.inl b)) (.inr q) = false := by
    intro b a p0 ha hb q hlt hdiv
    by_contra h
    have ht : M (.inr (.inl b)) (.inr q) = true := Bool.eq_true_of_not_eq_false h
    obtain ⟨_, _, huniq⟩ := rowPairs (.inl a) (.inr (.inl b)) Sum.inl_ne_inr
    have h1 := huniq (.inl p0) ⟨ha, hb⟩
    have h2 := huniq (.inr q) ⟨by rw [supE a q, decide_eq_true_eq]; exact ⟨hlt, hdiv⟩, ht⟩
    have := h1.trans h2.symm
    cases this
  have no_b0 : ∀ (b : Fin 37) (q0 : Fin 92), b ≠ 0 →
      36 ≤ q0.val → q0.val < 44 → M (.inr (.inl b)) (.inr q0) = true →
      ∀ q : Fin 92, 36 ≤ q.val → q.val < 44 → q ≠ q0 → M (.inr (.inl b)) (.inr q) = false := by
    intro b q0 hb h36 h44 hhit q hq36 hq44 hne
    by_contra h
    have ht : M (.inr (.inl b)) (.inr q) = true := Bool.eq_true_of_not_eq_false h
    obtain ⟨_, _, huniq⟩ := rowPairs (.inr (.inl 0)) (.inr (.inl b)) (fun e => hb (Sum.inl.inj (Sum.inr.inj e)).symm)
    have h1 := huniq (.inr q0) ⟨by rw [hQ0 q0, decide_eq_true_eq]; exact ⟨h36, h44⟩, hhit⟩
    have h2 := huniq (.inr q) ⟨by rw [hQ0 q, decide_eq_true_eq]; exact ⟨hq36, hq44⟩, ht⟩
    exact hne (Sum.inr.inj (h2.trans h1.symm))
  -- Row b = 1: misses a = 3, hits q1 in [18,24), 36, and 6 points S1 in [44,92)
  obtain ⟨q1, ⟨hq1_lt, hq1_div, hq1_hit⟩, hq1_uniq⟩ := hit_ext 1 3 (by
    intro p hp
    rw [hT1 p, decide_eq_true_eq] at hp
    rcases hp with rfl | rfl | rfl <;> rw [supD] <;> decide)
  obtain ⟨q2, ⟨hq2_lt, hq2_div, hq2_hit⟩, hq2_uniq⟩ := hit_ext 2 2 (by
    intro p hp
    rw [hT2 p, decide_eq_true_eq] at hp
    rcases hp with rfl | rfl | rfl <;> rw [supD] <;> decide)
  obtain ⟨q3, ⟨hq3_lt, hq3_div, hq3_hit⟩, hq3_uniq⟩ := hit_ext 3 1 (by
    intro p hp
    rw [hT3 p, decide_eq_true_eq] at hp
    rcases hp with rfl | rfl | rfl <;> rw [supD] <;> decide)
  have hrow_ext_card : ∀ b : Fin 37, (univ.filter fun q : Fin 92 => M (.inr (.inl b)) (.inr q) = true).card = 8 := by
    intro b
    have h := rows (.inr (.inl b))
    rw [card_filter_sum, three b] at h
    omega
  have h1_only : ∀ q : Fin 92, M (.inr (.inl 1)) (.inr q) = true → q.val < 44 → q = q1 ∨ q = 36 := by
    intro q hq hlt
    by_cases h36 : q.val < 36
    · have hdiv_cases : q.val / 6 = 0 ∨ q.val / 6 = 1 ∨ q.val / 6 = 2 ∨ q.val / 6 = 3 ∨ q.val / 6 = 4 ∨ q.val / 6 = 5 := by omega
      rcases hdiv_cases with hd | hd | hd | hd | hd | hd
      · exfalso; have := no_ext 1 0 1 (by rw [supD]; decide) (by rw [hT1]; decide) q h36 hd; rw [hq] at this; cases this
      · exfalso; have := no_ext 1 1 11 (by rw [supD]; decide) (by rw [hT1]; decide) q h36 hd; rw [hq] at this; cases this
      · exfalso; have := no_ext 1 2 13 (by rw [supD]; decide) (by rw [hT1]; decide) q h36 hd; rw [hq] at this; cases this
      · exact Or.inl (hq1_uniq q ⟨h36, hd, hq⟩)
      · exfalso; have := no_ext 1 4 1 (by rw [supD]; decide) (by rw [hT1]; decide) q h36 hd; rw [hq] at this; cases this
      · exfalso; have := no_ext 1 5 1 (by rw [supD]; decide) (by rw [hT1]; decide) q h36 hd; rw [hq] at this; cases this
    · by_cases hq36 : q = 36
      · exact Or.inr hq36
      · exfalso
        have := no_b0 1 36 (by decide) (by decide) (by decide) hQ1 q (by omega) hlt hq36
        rw [hq] at this; cases this
  have h2_only : ∀ q : Fin 92, M (.inr (.inl 2)) (.inr q) = true → q.val < 44 → q = q2 ∨ q = 37 := by
    intro q hq hlt
    by_cases h36 : q.val < 36
    · have hdiv_cases : q.val / 6 = 0 ∨ q.val / 6 = 1 ∨ q.val / 6 = 2 ∨ q.val / 6 = 3 ∨ q.val / 6 = 4 ∨ q.val / 6 = 5 := by omega
      rcases hdiv_cases with hd | hd | hd | hd | hd | hd
      · exfalso; have := no_ext 2 0 1 (by rw [supD]; decide) (by rw [hT2]; decide) q h36 hd; rw [hq] at this; cases this
      · exfalso; have := no_ext 2 1 12 (by rw [supD]; decide) (by rw [hT2]; decide) q h36 hd; rw [hq] at this; cases this
      · exact Or.inl (hq2_uniq q ⟨h36, hd, hq⟩)
      · exfalso; have := no_ext 2 3 15 (by rw [supD]; decide) (by rw [hT2]; decide) q h36 hd; rw [hq] at this; cases this
      · exfalso; have := no_ext 2 4 1 (by rw [supD]; decide) (by rw [hT2]; decide) q h36 hd; rw [hq] at this; cases this
      · exfalso; have := no_ext 2 5 1 (by rw [supD]; decide) (by rw [hT2]; decide) q h36 hd; rw [hq] at this; cases this
    · by_cases hq37 : q = 37
      · exact Or.inr hq37
      · exfalso
        have := no_b0 2 37 (by decide) (by decide) (by decide) hQ2 q (by omega) hlt hq37
        rw [hq] at this; cases this
  have h3_only : ∀ q : Fin 92, M (.inr (.inl 3)) (.inr q) = true → q.val < 44 → q = q3 ∨ q = 38 := by
    intro q hq hlt
    by_cases h36 : q.val < 36
    · have hdiv_cases : q.val / 6 = 0 ∨ q.val / 6 = 1 ∨ q.val / 6 = 2 ∨ q.val / 6 = 3 ∨ q.val / 6 = 4 ∨ q.val / 6 = 5 := by omega
      rcases hdiv_cases with hd | hd | hd | hd | hd | hd
      · exfalso; have := no_ext 3 0 1 (by rw [supD]; decide) (by rw [hT3]; decide) q h36 hd; rw [hq] at this; cases this
      · exact Or.inl (hq3_uniq q ⟨h36, hd, hq⟩)
      · exfalso; have := no_ext 3 2 14 (by rw [supD]; decide) (by rw [hT3]; decide) q h36 hd; rw [hq] at this; cases this
      · exfalso; have := no_ext 3 3 16 (by rw [supD]; decide) (by rw [hT3]; decide) q h36 hd; rw [hq] at this; cases this
      · exfalso; have := no_ext 3 4 1 (by rw [supD]; decide) (by rw [hT3]; decide) q h36 hd; rw [hq] at this; cases this
      · exfalso; have := no_ext 3 5 1 (by rw [supD]; decide) (by rw [hT3]; decide) q h36 hd; rw [hq] at this; cases this
    · by_cases hq38 : q = 38
      · exact Or.inr hq38
      · exfalso
        have := no_b0 3 38 (by decide) (by decide) (by decide) hQ3 q (by omega) hlt hq38
        rw [hq] at this; cases this
  let Q1 := univ.filter fun q : Fin 92 => M (.inr (.inl 1)) (.inr q) = true
  let Q2 := univ.filter fun q : Fin 92 => M (.inr (.inl 2)) (.inr q) = true
  let Q3 := univ.filter fun q : Fin 92 => M (.inr (.inl 3)) (.inr q) = true
  let S1 := Q1.filter fun q => 44 ≤ q.val
  let S2 := Q2.filter fun q => 44 ≤ q.val
  let S3 := Q3.filter fun q => 44 ≤ q.val
  have hS1_eq : S1 = (Q1.erase q1).erase 36 := by
    ext q
    simp only [S1, Q1, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · intro ⟨hq, hge⟩
      refine ⟨?_, ?_, hq⟩
      · intro h; subst h; omega
      · intro h; subst h; omega
    · intro ⟨hne36, hneq1, hq⟩
      refine ⟨hq, ?_⟩
      by_contra hlt
      rcases h1_only q hq (by omega) with rfl | rfl
      · exact hneq1 rfl
      · exact hne36 rfl
  have hS2_eq : S2 = (Q2.erase q2).erase 37 := by
    ext q
    simp only [S2, Q2, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · intro ⟨hq, hge⟩
      refine ⟨?_, ?_, hq⟩
      · intro h; subst h; omega
      · intro h; subst h; omega
    · intro ⟨hne37, hneq2, hq⟩
      refine ⟨hq, ?_⟩
      by_contra hlt
      rcases h2_only q hq (by omega) with rfl | rfl
      · exact hneq2 rfl
      · exact hne37 rfl
  have hS3_eq : S3 = (Q3.erase q3).erase 38 := by
    ext q
    simp only [S3, Q3, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · intro ⟨hq, hge⟩
      refine ⟨?_, ?_, hq⟩
      · intro h; subst h; omega
      · intro h; subst h; omega
    · intro ⟨hne38, hneq3, hq⟩
      refine ⟨hq, ?_⟩
      by_contra hlt
      rcases h3_only q hq (by omega) with rfl | rfl
      · exact hneq3 rfl
      · exact hne38 rfl
  have hS1_card : S1.card = 6 := by
    rw [hS1_eq, card_erase_of_mem, card_erase_of_mem, hrow_ext_card 1]
    · exact mem_filter.mpr ⟨mem_univ _, hq1_hit⟩
    · exact mem_erase.mpr ⟨fun h => by rw [← h] at hq1_lt; simp at hq1_lt, mem_filter.mpr ⟨mem_univ _, hQ1⟩⟩
  have hS2_card : S2.card = 6 := by
    rw [hS2_eq, card_erase_of_mem, card_erase_of_mem, hrow_ext_card 2]
    · exact mem_filter.mpr ⟨mem_univ _, hq2_hit⟩
    · exact mem_erase.mpr ⟨fun h => by rw [← h] at hq2_lt; simp at hq2_lt, mem_filter.mpr ⟨mem_univ _, hQ2⟩⟩
  have hS3_card : S3.card = 6 := by
    rw [hS3_eq, card_erase_of_mem, card_erase_of_mem, hrow_ext_card 3]
    · exact mem_filter.mpr ⟨mem_univ _, hq3_hit⟩
    · exact mem_erase.mpr ⟨fun h => by rw [← h] at hq3_lt; simp at hq3_lt, mem_filter.mpr ⟨mem_univ _, hQ3⟩⟩
  have disj_of_p1 : ∀ (b1 b2 : Fin 37), b1 ≠ b2 →
      M (.inr (.inl b1)) (.inl 1) = true → M (.inr (.inl b2)) (.inl 1) = true →
      ∀ q : Fin 92, ¬ (M (.inr (.inl b1)) (.inr q) = true ∧ M (.inr (.inl b2)) (.inr q) = true) := by
    intro b1 b2 hne hb1 hb2 q ⟨hq1, hq2⟩
    obtain ⟨_, _, huniq⟩ := rowPairs (.inr (.inl b1)) (.inr (.inl b2)) (fun e => hne (Sum.inl.inj (Sum.inr.inj e)))
    have h1 := huniq (.inl 1) ⟨hb1, hb2⟩
    have h2 := huniq (.inr q) ⟨hq1, hq2⟩
    have := h1.trans h2.symm
    cases this
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact disj_of_p1 1 2 (by decide) (by rw [hT1]; decide) (by rw [hT2]; decide) q
      ⟨(mem_filter.mp (mem_filter.mp h1).1).2, (mem_filter.mp (mem_filter.mp h2).1).2⟩
  have hd13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]
    intro q h1 h3
    exact disj_of_p1 1 3 (by decide) (by rw [hT1]; decide) (by rw [hT3]; decide) q
      ⟨(mem_filter.mp (mem_filter.mp h1).1).2, (mem_filter.mp (mem_filter.mp h3).1).2⟩
  have hd23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro q h2 h3
    exact disj_of_p1 2 3 (by decide) (by rw [hT2]; decide) (by rw [hT3]; decide) q
      ⟨(mem_filter.mp (mem_filter.mp h2).1).2, (mem_filter.mp (mem_filter.mp h3).1).2⟩
  obtain ⟨ε4, hε4_fix, hε4_1, hε4_2, hε4_3⟩ := exists_perm_three_blocks S1 S2 S3
    hS1_card hS2_card hS3_card
    (fun q h => (mem_filter.mp h).2) (fun q h => (mem_filter.mp h).2) (fun q h => (mem_filter.mp h).2)
    hd12 hd13 hd23
  let sw1 : Equiv.Perm (Fin 92) := Equiv.swap 18 q1
  let sw2 : Equiv.Perm (Fin 92) := Equiv.swap 12 q2
  let sw3 : Equiv.Perm (Fin 92) := Equiv.swap 6 q3
  let ε : Equiv.Perm (Fin 92) := (sw1.trans (sw2.trans sw3)).trans ε4
  have hsw_val : ∀ q : Fin 92,
      (sw1 (sw2 (sw3 q)) = q ∧ (q.val < 6 ∨ 24 ≤ q.val)) ∨
      (6 ≤ q.val ∧ q.val < 12 ∧ sw1 (sw2 (sw3 q)) = sw3 q ∧ 6 ≤ (sw3 q).val ∧ (sw3 q).val < 12) ∨
      (12 ≤ q.val ∧ q.val < 18 ∧ sw1 (sw2 (sw3 q)) = sw2 q ∧ 12 ≤ (sw2 q).val ∧ (sw2 q).val < 18) ∨
      (18 ≤ q.val ∧ q.val < 24 ∧ sw1 (sw2 (sw3 q)) = sw1 q ∧ 18 ≤ (sw1 q).val ∧ (sw1 q).val < 24) := by
    intro q
    by_cases h6 : q.val < 6
    · left
      have hs3 : sw3 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
      have hs2 : sw2 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
      have hs1 : sw1 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
      exact ⟨by rw [hs3, hs2, hs1], Or.inl h6⟩
    · by_cases h12 : q.val < 12
      · right; left
        have hsw3_rng : 6 ≤ (sw3 q).val ∧ (sw3 q).val < 12 := by
          by_cases hq6 : q = 6
          · subst hq6; simp [sw3]; omega
          · by_cases hqq3 : q = q3
            · subst hqq3; simp [sw3]
            · rw [Equiv.swap_apply_of_ne_of_ne hq6 hqq3]; omega
        have hs2 : sw2 (sw3 q) = sw3 q := Equiv.swap_apply_of_ne_of_ne (by intro h; rw [h] at hsw3_rng; omega) (by intro h; rw [h] at hsw3_rng; omega)
        have hs1 : sw1 (sw3 q) = sw3 q := Equiv.swap_apply_of_ne_of_ne (by intro h; rw [h] at hsw3_rng; omega) (by intro h; rw [h] at hsw3_rng; omega)
        exact ⟨by omega, h12, by rw [hs2, hs1], hsw3_rng.1, hsw3_rng.2⟩
      · by_cases h18 : q.val < 18
        · right; right; left
          have hs3 : sw3 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
          have hsw2_rng : 12 ≤ (sw2 q).val ∧ (sw2 q).val < 18 := by
            by_cases hq12 : q = 12
            · subst hq12; simp [sw2]; omega
            · by_cases hqq2 : q = q2
              · subst hqq2; simp [sw2]
              · rw [Equiv.swap_apply_of_ne_of_ne hq12 hqq2]; omega
          have hs1 : sw1 (sw2 q) = sw2 q := Equiv.swap_apply_of_ne_of_ne (by intro h; rw [h] at hsw2_rng; omega) (by intro h; rw [h] at hsw2_rng; omega)
          exact ⟨by omega, h18, by rw [hs3, hs1], hsw2_rng.1, hsw2_rng.2⟩
        · by_cases h24 : q.val < 24
          · right; right; right
            have hs3 : sw3 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
            have hs2 : sw2 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
            have hsw1_rng : 18 ≤ (sw1 q).val ∧ (sw1 q).val < 24 := by
              by_cases hq18 : q = 18
              · subst hq18; simp [sw1]; omega
              · by_cases hqq1 : q = q1
                · subst hqq1; simp [sw1]
                · rw [Equiv.swap_apply_of_ne_of_ne hq18 hqq1]; omega
            exact ⟨by omega, h24, by rw [hs3, hs2], hsw1_rng.1, hsw1_rng.2⟩
          · left
            have hs3 : sw3 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
            have hs2 : sw2 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
            have hs1 : sw1 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
            exact ⟨by rw [hs3, hs2, hs1], Or.inr (by omega)⟩
  have hε_lt44 : ∀ q : Fin 92, q.val < 44 → ε q = sw1 (sw2 (sw3 q)) := by
    intro q hq
    show ε4 (sw3 (sw2 (sw1 q))) = sw1 (sw2 (sw3 q))
    -- Wait: let's define ε in clean order: sw3 (sw2 (sw1 q)) = sw1 (sw2 (sw3 q)) since supports are disjoint!
    have hcomm : sw3 (sw2 (sw1 q)) = sw1 (sw2 (sw3 q)) := by
      rcases hsw_val q with ⟨heq, hlo | hhi⟩ | ⟨h1, h2, heq, h3, h4⟩ | ⟨h1, h2, heq, h3, h4⟩ | ⟨h1, h2, heq, h3, h4⟩
      · have hs1 : sw1 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
        have hs2 : sw2 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
        have hs3 : sw3 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
        rw [heq, hs1, hs2, hs3]
      · have hs1 : sw1 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
        have hs2 : sw2 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
        have hs3 : sw3 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
        rw [heq, hs1, hs2, hs3]
      · have hs1 : sw1 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
        have hs2 : sw2 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
        rw [hs1, hs2, heq]
      · have hs1 : sw1 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
        have hs3 : sw3 (sw2 q) = sw2 q := Equiv.swap_apply_of_ne_of_ne (by intro h; rw [h] at h3; omega) (by intro h; rw [h] at h3; omega)
        rw [hs1, hs3, heq]
      · have hs2 : sw2 (sw1 q) = sw1 q := Equiv.swap_apply_of_ne_of_ne (by intro h; rw [h] at h3; omega) (by intro h; rw [h] at h3; omega)
        have hs3 : sw3 (sw1 q) = sw1 q := Equiv.swap_apply_of_ne_of_ne (by intro h; rw [h] at h3; omega) (by intro h; rw [h] at h3; omega)
        rw [hs2, hs3, heq]
    rw [hcomm]
    apply hε4_fix
    rcases hsw_val q with ⟨heq, _⟩ | ⟨_, _, heq, _, h4⟩ | ⟨_, _, heq, _, h4⟩ | ⟨_, _, heq, _, h4⟩ <;> rw [heq] <;> omega
  have hε_ge44 : ∀ q : Fin 92, 44 ≤ q.val → ε q = ε4 q := by
    intro q hq
    show ε4 (sw3 (sw2 (sw1 q))) = ε4 q
    have hs1 : sw1 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
    have hs2 : sw2 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
    have hs3 : sw3 q = q := Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
    rw [hs1, hs2, hs3]
  have hε_ge44_val : ∀ q : Fin 92, 44 ≤ q.val → 44 ≤ (ε q).val := by
    intro q hq
    rw [hε_ge44 q hq]
    by_contra hlt
    have hfix := hε4_fix (ε4 q) (by omega)
    have hqeq : ε4 q = q := ε4.injective hfix
    omega
  refine ⟨ε, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q a
    by_cases h44 : q.val < 44
    · rw [hε_lt44 q h44]
      rcases hsw_val q with ⟨heq, _⟩ | ⟨h1, h2, heq, h3, h4⟩ | ⟨h1, h2, heq, h3, h4⟩ | ⟨h1, h2, heq, h3, h4⟩ <;>
        rw [heq] <;> omega
    · have hge := hε_ge44_val q (by omega)
      omega
  · intro q
    by_cases h44 : q.val < 44
    · rw [hε_lt44 q h44]
      rcases hsw_val q with ⟨heq, _⟩ | ⟨h1, h2, heq, h3, h4⟩ | ⟨h1, h2, heq, h3, h4⟩ | ⟨h1, h2, heq, h3, h4⟩ <;>
        rw [heq] <;> omega
    · have hge := hε_ge44_val q (by omega)
      omega
  · intro q h36 h44
    rw [hε_lt44 q h44]
    rcases hsw_val q with ⟨heq, _⟩ | ⟨_, h2, _, _, _⟩ | ⟨_, h2, _, _, _⟩ | ⟨_, h2, _, _, _⟩
    · exact heq
    · omega
    · omega
    · omega
  · intro q
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    by_cases h44 : q.val < 44
    · rw [hε_lt44 q h44]
      have hlt' : (sw1 (sw2 (sw3 q))).val < 44 := by
        rcases hsw_val q with ⟨heq, _⟩ | ⟨_, _, heq, _, h4⟩ | ⟨_, _, heq, _, h4⟩ | ⟨_, _, heq, _, h4⟩ <;> rw [heq] <;> omega
      constructor
      · intro hm
        rcases h1_only _ hm hlt' with heq | heq
        · left
          have hq18 : sw1 (sw2 (sw3 q)) = sw1 18 := by simpa [sw1] using heq
          have : q = 18 := by
            rcases hsw_val q with ⟨h, hlo | hhi⟩ | ⟨_, _, h, h3, h4⟩ | ⟨_, _, h, h3, h4⟩ | ⟨_, _, h, _, _⟩
            · rw [h] at heq; omega
            · rw [h] at heq; omega
            · rw [h] at heq; omega
            · rw [h] at heq; omega
            · rw [h] at hq18; exact sw1.injective hq18
          simpa using congrArg Fin.val this
        · right; left
          rcases hsw_val q with ⟨h, _⟩ | ⟨_, _, h, _, h4⟩ | ⟨_, _, h, _, h4⟩ | ⟨_, _, h, _, h4⟩
          · rw [h] at heq; simpa using congrArg Fin.val heq
          · rw [h] at heq; omega
          · rw [h] at heq; omega
          · rw [h] at heq; omega
      · rintro (hq18 | hq36 | ⟨hge, _⟩)
        · have hq : q = 18 := Fin.ext hq18
          subst hq
          rcases hsw_val 18 with ⟨_, hlo | hhi⟩ | ⟨_, h2, _, _, _⟩ | ⟨_, h2, _, _, _⟩ | ⟨_, _, h, _, _⟩
          · simp at hlo
          · simp at hhi
          · simp at h2
          · simp at h2
          · rw [h]; simpa [sw1] using hq1_hit
        · have hq : q = 36 := Fin.ext hq36
          subst hq
          rcases hsw_val 36 with ⟨h, _⟩ | ⟨_, h2, _, _, _⟩ | ⟨_, h2, _, _, _⟩ | ⟨_, h2, _, _, _⟩
          · rw [h]; exact hQ1
          · simp at h2
          · simp at h2
          · simp at h2
        · omega
    · rw [hε_ge44 q (by omega)]
      have hge44 : 44 ≤ (ε4 q).val := by
        have := hε_ge44_val q (by omega)
        rwa [hε_ge44 q (by omega)] at this
      constructor
      · intro hm
        have hmem : ε4 q ∈ S1 := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm⟩, hge44⟩
        exact Or.inr (Or.inr ((hε4_1 q).mp hmem))
      · rintro (h | h | h)
        · omega
        · omega
        · exact (mem_filter.mp (mem_filter.mp ((hε4_1 q).mpr h)).1).2
  · intro q
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    by_cases h44 : q.val < 44
    · rw [hε_lt44 q h44]
      have hlt' : (sw1 (sw2 (sw3 q))).val < 44 := by
        rcases hsw_val q with ⟨heq, _⟩ | ⟨_, _, heq, _, h4⟩ | ⟨_, _, heq, _, h4⟩ | ⟨_, _, heq, _, h4⟩ <;> rw [heq] <;> omega
      constructor
      · intro hm
        rcases h2_only _ hm hlt' with heq | heq
        · left
          have hq12 : sw1 (sw2 (sw3 q)) = sw2 12 := by simpa [sw2] using heq
          have : q = 12 := by
            rcases hsw_val q with ⟨h, hlo | hhi⟩ | ⟨_, _, h, h3, h4⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, h3, h4⟩
            · rw [h] at heq; omega
            · rw [h] at heq; omega
            · rw [h] at heq; omega
            · rw [h] at hq12; exact sw2.injective hq12
            · rw [h] at heq; omega
          simpa using congrArg Fin.val this
        · right; left
          rcases hsw_val q with ⟨h, _⟩ | ⟨_, _, h, _, h4⟩ | ⟨_, _, h, _, h4⟩ | ⟨_, _, h, _, h4⟩
          · rw [h] at heq; simpa using congrArg Fin.val heq
          · rw [h] at heq; omega
          · rw [h] at heq; omega
          · rw [h] at heq; omega
      · rintro (hq12 | hq37 | ⟨hge, _⟩)
        · have hq : q = 12 := Fin.ext hq12
          subst hq
          rcases hsw_val 12 with ⟨_, hlo | hhi⟩ | ⟨_, h2, _, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨h1, _, _, _, _⟩
          · simp at hlo
          · simp at hhi
          · simp at h2
          · rw [h]; simpa [sw2] using hq2_hit
          · simp at h1
        · have hq : q = 37 := Fin.ext hq37
          subst hq
          rcases hsw_val 37 with ⟨h, _⟩ | ⟨_, h2, _, _, _⟩ | ⟨_, h2, _, _, _⟩ | ⟨_, h2, _, _, _⟩
          · rw [h]; exact hQ2
          · simp at h2
          · simp at h2
          · simp at h2
        · omega
    · rw [hε_ge44 q (by omega)]
      have hge44 : 44 ≤ (ε4 q).val := by
        have := hε_ge44_val q (by omega)
        rwa [hε_ge44 q (by omega)] at this
      constructor
      · intro hm
        have hmem : ε4 q ∈ S2 := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm⟩, hge44⟩
        exact Or.inr (Or.inr ((hε4_2 q).mp hmem))
      · rintro (h | h | h)
        · omega
        · omega
        · exact (mem_filter.mp (mem_filter.mp ((hε4_2 q).mpr h)).1).2
  · intro q
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    by_cases h44 : q.val < 44
    · rw [hε_lt44 q h44]
      have hlt' : (sw1 (sw2 (sw3 q))).val < 44 := by
        rcases hsw_val q with ⟨heq, _⟩ | ⟨_, _, heq, _, h4⟩ | ⟨_, _, heq, _, h4⟩ | ⟨_, _, heq, _, h4⟩ <;> rw [heq] <;> omega
      constructor
      · intro hm
        rcases h3_only _ hm hlt' with heq | heq
        · left
          have hq6 : sw1 (sw2 (sw3 q)) = sw3 6 := by simpa [sw3] using heq
          have : q = 6 := by
            rcases hsw_val q with ⟨h, hlo | hhi⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, h3, h4⟩ | ⟨_, _, h, h3, h4⟩
            · rw [h] at heq; omega
            · rw [h] at heq; omega
            · rw [h] at hq6; exact sw3.injective hq6
            · rw [h] at heq; omega
            · rw [h] at heq; omega
          simpa using congrArg Fin.val this
        · right; left
          rcases hsw_val q with ⟨h, _⟩ | ⟨_, _, h, _, h4⟩ | ⟨_, _, h, _, h4⟩ | ⟨_, _, h, _, h4⟩
          · rw [h] at heq; simpa using congrArg Fin.val heq
          · rw [h] at heq; omega
          · rw [h] at heq; omega
          · rw [h] at heq; omega
      · rintro (hq6 | hq38 | ⟨hge, _⟩)
        · have hq : q = 6 := Fin.ext hq6
          subst hq
          rcases hsw_val 6 with ⟨_, hlo | hhi⟩ | ⟨_, _, h, _, _⟩ | ⟨h1, _, _, _, _⟩ | ⟨h1, _, _, _, _⟩
          · simp at hlo
          · simp at hhi
          · rw [h]; simpa [sw3] using hq3_hit
          · simp at h1
          · simp at h1
        · have hq : q = 38 := Fin.ext hq38
          subst hq
          rcases hsw_val 38 with ⟨h, _⟩ | ⟨_, h2, _, _, _⟩ | ⟨_, h2, _, _, _⟩ | ⟨_, h2, _, _, _⟩
          · rw [h]; exact hQ3
          · simp at h2
          · simp at h2
          · simp at h2
        · omega
    · rw [hε_ge44 q (by omega)]
      have hge44 : 44 ≤ (ε4 q).val := by
        have := hε_ge44_val q (by omega)
        rwa [hε_ge44 q (by omega)] at this
      constructor
      · intro hm
        have hmem : ε4 q ∈ S3 := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm⟩, hge44⟩
        exact Or.inr (Or.inr ((hε4_3 q).mp hmem))
      · rintro (h | h | h)
        · omega
        · omega
        · exact (mem_filter.mp (mem_filter.mp ((hε4_3 q).mpr h)).1).2

private lemma triple_eq_of_card3 (f : Fin 19 → Bool) (a b c : Fin 19)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcard : (univ.filter fun p => f p = true).card = 3)
    (ha : f a = true) (hb : f b = true) (hc : f c = true) :
    ∀ p : Fin 19, f p = decide (p = a ∨ p = b ∨ p = c) := by
  have hsub : ({a, b, c} : Finset (Fin 19)) ⊆ univ.filter fun p => f p = true := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    simp only [mem_filter, mem_univ, true_and]
    rcases hp with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, c} : Finset (Fin 19)).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have heq : ({a, b, c} : Finset (Fin 19)) = univ.filter fun p => f p = true :=
    eq_of_subset_of_card_le hsub (by rw [hcard, h3])
  intro p
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  have : p ∈ ({a, b, c} : Finset (Fin 19)) ↔ p ∈ univ.filter fun x => f x = true := by rw [heq]
  simpa using this.symm

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro hH1 hH2 hH3
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2
  dsimp only
  rintro ⟨M0, rows0, cols0, rowPairs0, colPairs0, _, three0, _, inside0, outside0, supD0, supE0, shortG0, hT0_0, hT1_0, hT2_0, hT3_0, hQ0_0, hQ1_0, hQ2_0, hQ3_0⟩
  classical
  -- Simplify supD, supE, outside to our clean canonical form
  have supD0' : ∀ a : Fin 6, ∀ p : Fin 19, M0 (.inl a) (.inl p) =
      decide (a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset) := by
    intro a p
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, ← supD0 p]
    simp
  have supE0' : ∀ a : Fin 6, ∀ q : Fin 92, M0 (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val) := by
    intro a q
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, ← mem_E_iff a q, ← supE0 q]
    simp
  have outside0' : ∀ q : Fin 92,
      (univ.filter fun b : Fin 37 => M0 (.inr (.inl b)) (.inr q) = true).card = if q.val < 36 then 2 else 4 := by
    intro q
    have h := outside0 q
    rw [card_E_eq q] at h
    split_ifs at h ⊢ <;> omega
  -- Helper closure under any valid automorphism (α, π, σ, ε)
  let Good (M : Fin 6 ⊕ (Fin 37 ⊕ Fin 68) → Fin 19 ⊕ Fin 92 → Bool) : Prop :=
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ p : Fin 19,
      (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card +
      2 * ((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card = 9) ∧
    (∀ q : Fin 92,
      (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card = if q.val < 36 then 2 else 4) ∧
    (∀ a : Fin 6, ∀ p : Fin 19, M (.inl a) (.inl p) =
      decide (a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset)) ∧
    (∀ a : Fin 6, ∀ q : Fin 92, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val)) ∧
    (∀ c : Fin 68, ∀ p : Fin 19, M (.inr (.inr c)) (.inl p) =
      decide (((List.finRange 19).flatMap fun p => List.replicate (((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card + 2) p)[c.val]! = p)) ∧
    (∀ p : Fin 19, M (.inr (.inl 0)) (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
    (∀ p : Fin 19, M (.inr (.inl 1)) (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 13)) ∧
    (∀ p : Fin 19, M (.inr (.inl 2)) (.inl p) = decide (p = 1 ∨ p = 12 ∨ p = 15)) ∧
    (∀ p : Fin 19, M (.inr (.inl 3)) (.inl p) = decide (p = 1 ∨ p = 14 ∨ p = 16)) ∧
    (∀ q : Fin 92, M (.inr (.inl 0)) (.inr q) = decide (36 ≤ q.val ∧ q.val < 44)) ∧
    M (.inr (.inl 1)) (.inr 36) = true ∧
    M (.inr (.inl 2)) (.inr 37) = true ∧
    M (.inr (.inl 3)) (.inr 38) = true
  have hGood0 : Good M0 :=
    ⟨rows0, cols0, rowPairs0, colPairs0, three0, inside0, outside0', supD0', supE0', shortG0,
      hT0_0, hT1_0, hT2_0, hT3_0, hQ0_0, hQ1_0, hQ2_0, hQ3_0⟩
  -- Closure under the three involutions swap45, swap12, swap23 and swap8w
  have apply_aut : ∀ (M : Fin 6 ⊕ (Fin 37 ⊕ Fin 68) → Fin 19 ⊕ Fin 92 → Bool), Good M →
      ∀ (α : Equiv.Perm (Fin 6)) (π : Equiv.Perm (Fin 19)) (σ : Equiv.Perm (Fin 37)) (ε : Equiv.Perm (Fin 92)),
      (∀ a p, (α a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[(π p).val]!).toFinset) ↔
              (a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset)) →
      (∀ p, ((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[(π p).val]!).toFinset).card =
            ((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card) →
      (∀ a q, ((ε q).val < 36 ∧ (ε q).val / 6 = (α a).val) ↔ (q.val < 36 ∧ q.val / 6 = a.val)) →
      (∀ q, (ε q).val < 36 ↔ q.val < 36) →
      (∀ p, M (.inr (.inl (σ 0))) (.inl (π p)) = decide (p = 0 ∨ p = 17 ∨ p = 18)) →
      (∀ p, M (.inr (.inl (σ 1))) (.inl (π p)) = decide (p = 1 ∨ p = 11 ∨ p = 13)) →
      (∀ p, M (.inr (.inl (σ 2))) (.inl (π p)) = decide (p = 1 ∨ p = 12 ∨ p = 15)) →
      (∀ p, M (.inr (.inl (σ 3))) (.inl (π p)) = decide (p = 1 ∨ p = 14 ∨ p = 16)) →
      (∀ q, M (.inr (.inl (σ 0))) (.inr (ε q)) = decide (36 ≤ q.val ∧ q.val < 44)) →
      M (.inr (.inl (σ 1))) (.inr (ε 36)) = true →
      M (.inr (.inl (σ 2))) (.inr (ε 37)) = true →
      M (.inr (.inl (σ 3))) (.inr (ε 38)) = true →
      ∃ ρ : Equiv.Perm (Fin 68),
        Good (fun l p => M (Equiv.sumCongr α (Equiv.sumCongr σ ρ) l) (Equiv.sumCongr π ε p)) := by
    intro M hM α π σ ε hD hDcard hE hElt ht0 ht1 ht2 ht3 hq0 hq1 hq2 hq3
    obtain ⟨ρ, hG⟩ := exists_perm_fiber
      (fun c : Fin 68 => ((List.finRange 19).flatMap fun p => List.replicate (((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card + 2) p)[c.val]!)
      π (fun p => by rw [card_fiber_g (π p), card_fiber_g p, hDcard p])
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ :=
      relabel_base M α π σ ε ρ hM.1 hM.2.1 hM.2.2.1 hM.2.2.2.1 hM.2.2.2.2.1 hM.2.2.2.2.2.1
        hM.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.1
        hD hDcard hE hElt hG
    exact ⟨ρ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, ht0, ht1, ht2, ht3, hq0, hq1, hq2, hq3⟩
  let α45 : Equiv.Perm (Fin 6) := Equiv.swap 4 5
  let π45 : Equiv.Perm (Fin 19) := (Equiv.swap 2 3).trans ((Equiv.swap 4 5).trans ((Equiv.swap 6 7).trans (Equiv.swap 17 18)))
  let ε45 : Equiv.Perm (Fin 92) :=
    (Equiv.swap 24 30).trans ((Equiv.swap 25 31).trans ((Equiv.swap 26 32).trans
    ((Equiv.swap 27 33).trans ((Equiv.swap 28 34).trans (Equiv.swap 29 35)))))
  let α12 : Equiv.Perm (Fin 6) := Equiv.swap 1 2
  let π12 : Equiv.Perm (Fin 19) :=
    (Equiv.swap 2 4).trans ((Equiv.swap 3 5).trans ((Equiv.swap 11 13).trans
    ((Equiv.swap 12 14).trans (Equiv.swap 15 16))))
  let σ12 : Equiv.Perm (Fin 37) := Equiv.swap 2 3
  let ε12 : Equiv.Perm (Fin 92) :=
    (Equiv.swap 6 12).trans ((Equiv.swap 7 13).trans ((Equiv.swap 8 14).trans
    ((Equiv.swap 9 15).trans ((Equiv.swap 10 16).trans ((Equiv.swap 11 17).trans (Equiv.swap 37 38))))))
  let α23 : Equiv.Perm (Fin 6) := Equiv.swap 2 3
  let π23 : Equiv.Perm (Fin 19) :=
    (Equiv.swap 4 6).trans ((Equiv.swap 5 7).trans ((Equiv.swap 11 12).trans
    ((Equiv.swap 13 15).trans (Equiv.swap 14 16))))
  let σ23 : Equiv.Perm (Fin 37) := Equiv.swap 1 2
  let ε23 : Equiv.Perm (Fin 92) :=
    (Equiv.swap 12 18).trans ((Equiv.swap 13 19).trans ((Equiv.swap 14 20).trans
    ((Equiv.swap 15 21).trans ((Equiv.swap 16 22).trans ((Equiv.swap 17 23).trans (Equiv.swap 36 37))))))
  have do_swap45 : ∀ M, Good M → ∃ ρ : Equiv.Perm (Fin 68),
      Good (fun l p => M (Equiv.sumCongr α45 (Equiv.sumCongr (Equiv.refl _) ρ) l) (Equiv.sumCongr π45 ε45 p)) := by
    intro M hM
    apply apply_aut M hM α45 π45 (Equiv.refl _) ε45
    · decide
    · decide
    · decide
    · decide
    · intro p; rw [Equiv.refl_apply, hM.2.2.2.2.2.2.2.2.2.2.1]; revert p; decide
    · intro p; rw [Equiv.refl_apply, hM.2.2.2.2.2.2.2.2.2.2.2.1]; revert p; decide
    · intro p; rw [Equiv.refl_apply, hM.2.2.2.2.2.2.2.2.2.2.2.2.1]; revert p; decide
    · intro p; rw [Equiv.refl_apply, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; revert p; decide
    · intro q; rw [Equiv.refl_apply, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; revert q; decide
    · have he : ε45 36 = 36 := by decide
      rw [Equiv.refl_apply, he]; exact hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · have he : ε45 37 = 37 := by decide
      rw [Equiv.refl_apply, he]; exact hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · have he : ε45 38 = 38 := by decide
      rw [Equiv.refl_apply, he]; exact hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have do_swap12 : ∀ M, Good M → ∃ ρ : Equiv.Perm (Fin 68),
      Good (fun l p => M (Equiv.sumCongr α12 (Equiv.sumCongr σ12 ρ) l) (Equiv.sumCongr π12 ε12 p)) := by
    intro M hM
    apply apply_aut M hM α12 π12 σ12 ε12
    · decide
    · decide
    · decide
    · decide
    · intro p
      have h0 : σ12 0 = 0 := by decide
      rw [h0, hM.2.2.2.2.2.2.2.2.2.2.1]; revert p; decide
    · intro p
      have h1 : σ12 1 = 1 := by decide
      rw [h1, hM.2.2.2.2.2.2.2.2.2.2.2.1]; revert p; decide
    · intro p
      have h2 : σ12 2 = 3 := by decide
      rw [h2, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; revert p; decide
    · intro p
      have h3 : σ12 3 = 2 := by decide
      rw [h3, hM.2.2.2.2.2.2.2.2.2.2.2.2.1]; revert p; decide
    · intro q
      have h0 : σ12 0 = 0 := by decide
      rw [h0, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; revert q; decide
    · have h1 : σ12 1 = 1 := by decide
      have he : ε12 36 = 36 := by decide
      rw [h1, he]; exact hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · have h2 : σ12 2 = 3 := by decide
      have he : ε12 37 = 38 := by decide
      rw [h2, he]; exact hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · have h3 : σ12 3 = 2 := by decide
      have he : ε12 38 = 37 := by decide
      rw [h3, he]; exact hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have do_swap23 : ∀ M, Good M → ∃ ρ : Equiv.Perm (Fin 68),
      Good (fun l p => M (Equiv.sumCongr α23 (Equiv.sumCongr σ23 ρ) l) (Equiv.sumCongr π23 ε23 p)) := by
    intro M hM
    apply apply_aut M hM α23 π23 σ23 ε23
    · decide
    · decide
    · decide
    · decide
    · intro p
      have h0 : σ23 0 = 0 := by decide
      rw [h0, hM.2.2.2.2.2.2.2.2.2.2.1]; revert p; decide
    · intro p
      have h1 : σ23 1 = 2 := by decide
      rw [h1, hM.2.2.2.2.2.2.2.2.2.2.2.2.1]; revert p; decide
    · intro p
      have h2 : σ23 2 = 1 := by decide
      rw [h2, hM.2.2.2.2.2.2.2.2.2.2.2.1]; revert p; decide
    · intro p
      have h3 : σ23 3 = 3 := by decide
      rw [h3, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; revert p; decide
    · intro q
      have h0 : σ23 0 = 0 := by decide
      rw [h0, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; revert q; decide
    · have h1 : σ23 1 = 2 := by decide
      have he : ε23 36 = 37 := by decide
      rw [h1, he]; exact hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · have h2 : σ23 2 = 1 := by decide
      have he : ε23 37 = 36 := by decide
      rw [h2, he]; exact hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · have h3 : σ23 3 = 3 := by decide
      have he : ε23 38 = 38 := by decide
      rw [h3, he]; exact hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Case split: does ANY three-secant contain a point in {8,9,10} and two points u < v in {2..7}?
  by_cases hCaseA : ∃ (b : Fin 37) (p u v : Fin 19),
      8 ≤ p.val ∧ p.val < 11 ∧ 2 ≤ u.val ∧ u.val < v.val ∧ v.val < 8 ∧
      M0 (.inr (.inl b)) (.inl p) = true ∧ M0 (.inr (.inl b)) (.inl u) = true ∧ M0 (.inr (.inl b)) (.inl v) = true
  · -- Case A: move {u, v} to {2, 5} and p to 8, put b at row 4, normalize exterior of b=1,2,3 and b=4
    obtain ⟨b0, p0, u0, v0, hp0_lo, hp0_hi, hu0_lo, huv0, hv0_hi, hbp, hbu, hbv⟩ := hCaseA
    -- First show D u0 and D v0 must be disjoint, so (u0, v0) is one of the 6 cycle edges
    have hdisj_uv : ∀ a : Fin 6, ¬ (M0 (.inl a) (.inl u0) = true ∧ M0 (.inl a) (.inl v0) = true) := by
      intro a ⟨hau, hav⟩
      obtain ⟨_, _, huniq⟩ := rowPairs0 (.inl a) (.inr (.inl b0)) Sum.inl_ne_inr
      have h1 := huniq (.inl u0) ⟨hau, hbu⟩
      have h2 := huniq (.inl v0) ⟨hav, hbv⟩
      have hEq : u0 = v0 := Sum.inl.inj (h1.trans h2.symm)
      omega
    have huv_cases : (u0 = 2 ∧ v0 = 5) ∨ (u0 = 3 ∧ v0 = 4) ∨ (u0 = 2 ∧ v0 = 7) ∨
        (u0 = 3 ∧ v0 = 6) ∨ (u0 = 4 ∧ v0 = 7) ∨ (u0 = 5 ∧ v0 = 6) := by
      have hdisjD : ∀ a : Fin 6,
          ¬ (a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[u0.val]!).toFinset ∧
             a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[v0.val]!).toFinset) := by
        intro a ⟨ha1, ha2⟩
        exact hdisj_uv a ⟨by rw [supD0', decide_eq_true_eq]; exact ha1, by rw [supD0', decide_eq_true_eq]; exact ha2⟩
      have hdec : ∀ (u v : Fin 19), 2 ≤ u.val → u.val < v.val → v.val < 8 →
          (∀ a : Fin 6,
            ¬ (a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[u.val]!).toFinset ∧
               a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[v.val]!).toFinset)) →
          (u = 2 ∧ v = 5) ∨ (u = 3 ∧ v = 4) ∨ (u = 2 ∧ v = 7) ∨
          (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 6) := by decide
      exact hdec u0 v0 hu0_lo huv0 hv0_hi hdisjD
    -- Move {u0, v0} to {2, 5} while fixing {8, 9, 10} pointwise
    have hM1 : ∃ M1, Good M1 ∧ ∃ b1 : Fin 37,
        M1 (.inr (.inl b1)) (.inl 2) = true ∧ M1 (.inr (.inl b1)) (.inl 5) = true ∧ M1 (.inr (.inl b1)) (.inl p0) = true := by
      have hp_fix45 : π45 p0 = p0 := (by decide : ∀ p : Fin 19, 8 ≤ p.val → p.val < 11 → π45 p = p) p0 hp0_lo hp0_hi
      have hp_fix12 : π12 p0 = p0 := (by decide : ∀ p : Fin 19, 8 ≤ p.val → p.val < 11 → π12 p = p) p0 hp0_lo hp0_hi
      have hp_fix23 : π23 p0 = p0 := (by decide : ∀ p : Fin 19, 8 ≤ p.val → p.val < 11 → π23 p = p) p0 hp0_lo hp0_hi
      rcases huv_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨M0, hGood0, b0, hbu, hbv, hbp⟩
      · obtain ⟨ρ1, hG1⟩ := do_swap45 M0 hGood0
        refine ⟨_, hG1, b0, ?_, ?_, ?_⟩
        · change M0 (.inr (.inl b0)) (.inl (π45 2)) = true; rw [(by decide : π45 2 = 3)]; exact hbu
        · change M0 (.inr (.inl b0)) (.inl (π45 5)) = true; rw [(by decide : π45 5 = 4)]; exact hbv
        · change M0 (.inr (.inl b0)) (.inl (π45 p0)) = true; rw [hp_fix45]; exact hbp
      · obtain ⟨ρ1, hG1⟩ := do_swap23 M0 hGood0
        refine ⟨_, hG1, σ23.symm b0, ?_, ?_, ?_⟩
        · change M0 (.inr (.inl (σ23 (σ23.symm b0)))) (.inl (π23 2)) = true; rw [Equiv.apply_symm_apply, (by decide : π23 2 = 2)]; exact hbu
        · change M0 (.inr (.inl (σ23 (σ23.symm b0)))) (.inl (π23 5)) = true; rw [Equiv.apply_symm_apply, (by decide : π23 5 = 7)]; exact hbv
        · change M0 (.inr (.inl (σ23 (σ23.symm b0)))) (.inl (π23 p0)) = true; rw [Equiv.apply_symm_apply, hp_fix23]; exact hbp
      · obtain ⟨ρ1, hG1⟩ := do_swap45 M0 hGood0
        obtain ⟨ρ2, hG2⟩ := do_swap23 _ hG1
        refine ⟨_, hG2, σ23.symm b0, ?_, ?_, ?_⟩
        · change M0 (.inr (.inl (σ23 (σ23.symm b0)))) (.inl (π45 (π23 2))) = true; rw [Equiv.apply_symm_apply, (by decide : π45 (π23 2) = 3)]; exact hbu
        · change M0 (.inr (.inl (σ23 (σ23.symm b0)))) (.inl (π45 (π23 5))) = true; rw [Equiv.apply_symm_apply, (by decide : π45 (π23 5) = 6)]; exact hbv
        · change M0 (.inr (.inl (σ23 (σ23.symm b0)))) (.inl (π45 (π23 p0))) = true; rw [Equiv.apply_symm_apply, hp_fix23, hp_fix45]; exact hbp
      · obtain ⟨ρ1, hG1⟩ := do_swap12 M0 hGood0
        obtain ⟨ρ2, hG2⟩ := do_swap23 _ hG1
        refine ⟨_, hG2, σ23.symm (σ12.symm b0), ?_, ?_, ?_⟩
        · change M0 (.inr (.inl (σ12 (σ23 (σ23.symm (σ12.symm b0)))))) (.inl (π12 (π23 2))) = true
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, (by decide : π12 (π23 2) = 4)]; exact hbu
        · change M0 (.inr (.inl (σ12 (σ23 (σ23.symm (σ12.symm b0)))))) (.inl (π12 (π23 5))) = true
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, (by decide : π12 (π23 5) = 7)]; exact hbv
        · change M0 (.inr (.inl (σ12 (σ23 (σ23.symm (σ12.symm b0)))))) (.inl (π12 (π23 p0))) = true
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hp_fix23, hp_fix12]; exact hbp
      · obtain ⟨ρ1, hG1⟩ := do_swap45 M0 hGood0
        obtain ⟨ρ2, hG2⟩ := do_swap12 _ hG1
        obtain ⟨ρ3, hG3⟩ := do_swap23 _ hG2
        refine ⟨_, hG3, σ23.symm (σ12.symm b0), ?_, ?_, ?_⟩
        · change M0 (.inr (.inl (σ12 (σ23 (σ23.symm (σ12.symm b0)))))) (.inl (π45 (π12 (π23 2)))) = true
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, (by decide : π45 (π12 (π23 2)) = 5)]; exact hbu
        · change M0 (.inr (.inl (σ12 (σ23 (σ23.symm (σ12.symm b0)))))) (.inl (π45 (π12 (π23 5)))) = true
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, (by decide : π45 (π12 (π23 5)) = 6)]; exact hbv
        · change M0 (.inr (.inl (σ12 (σ23 (σ23.symm (σ12.symm b0)))))) (.inl (π45 (π12 (π23 p0)))) = true
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hp_fix23, hp_fix12, hp_fix45]; exact hbp
    obtain ⟨M1, hGood1, b1, hb1_2, hb1_5, hb1_p0⟩ := hM1
    -- Swap p0 with 8 on Fin 19, and swap b1 with 4 on Fin 37
    have hb1_ge4 : b1 ≠ 0 ∧ b1 ≠ 1 ∧ b1 ≠ 2 ∧ b1 ≠ 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; subst h; have := hGood1.2.2.2.2.2.2.2.2.2.2.1 2; rw [hb1_2] at this; simp at this
      · intro h; subst h; have := hGood1.2.2.2.2.2.2.2.2.2.2.2.1 2; rw [hb1_2] at this; simp at this
      · intro h; subst h; have := hGood1.2.2.2.2.2.2.2.2.2.2.2.2.1 2; rw [hb1_2] at this; simp at this
      · intro h; subst h; have := hGood1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2; rw [hb1_2] at this; simp at this
    let π8 : Equiv.Perm (Fin 19) := Equiv.swap 8 p0
    let σ4 : Equiv.Perm (Fin 37) := Equiv.swap 4 b1
    have hπ8_fix : ∀ x : Fin 19, (x.val < 8 ∨ 11 ≤ x.val) → π8 x = x := by
      intro x hx
      exact Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
    have hσ4_fix : ∀ k : Fin 37, k.val < 4 → σ4 k = k := by
      intro k hk
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; subst h; omega
      · intro h; subst h
        have hk4 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
        rcases hk4 with h0 | h1 | h2 | h3
        · exact hb1_ge4.1 (Fin.ext h0)
        · exact hb1_ge4.2.1 (Fin.ext h1)
        · exact hb1_ge4.2.2.1 (Fin.ext h2)
        · exact hb1_ge4.2.2.2 (Fin.ext h3)
    obtain ⟨ρ2, hGood2⟩ := apply_aut M1 hGood1 (Equiv.refl _) π8 σ4 (Equiv.refl _)
      (fun a p => (by decide : ∀ q0 : Fin 19, 8 ≤ q0.val → q0.val < 11 → ∀ a : Fin 6, ∀ p : Fin 19,
        (a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[(Equiv.swap 8 q0 p).val]!).toFinset) ↔
        (a ∈ (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset)) p0 hp0_lo hp0_hi a p)
      (fun p => (by decide : ∀ q0 : Fin 19, 8 ≤ q0.val → q0.val < 11 → ∀ p : Fin 19,
        ((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[(Equiv.swap 8 q0 p).val]!).toFinset).card =
        ((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card) p0 hp0_lo hp0_hi p)
      (by intro a q; simp)
      (by intro q; simp)
      (by intro p; rw [hσ4_fix 0 (by decide), hGood1.2.2.2.2.2.2.2.2.2.2.1]; exact (by decide : ∀ q0 : Fin 19, 8 ≤ q0.val → q0.val < 11 → ∀ p : Fin 19, decide (Equiv.swap 8 q0 p = 0 ∨ Equiv.swap 8 q0 p = 17 ∨ Equiv.swap 8 q0 p = 18) = decide (p = 0 ∨ p = 17 ∨ p = 18)) p0 hp0_lo hp0_hi p)
      (by intro p; rw [hσ4_fix 1 (by decide), hGood1.2.2.2.2.2.2.2.2.2.2.2.1]; exact (by decide : ∀ q0 : Fin 19, 8 ≤ q0.val → q0.val < 11 → ∀ p : Fin 19, decide (Equiv.swap 8 q0 p = 1 ∨ Equiv.swap 8 q0 p = 11 ∨ Equiv.swap 8 q0 p = 13) = decide (p = 1 ∨ p = 11 ∨ p = 13)) p0 hp0_lo hp0_hi p)
      (by intro p; rw [hσ4_fix 2 (by decide), hGood1.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact (by decide : ∀ q0 : Fin 19, 8 ≤ q0.val → q0.val < 11 → ∀ p : Fin 19, decide (Equiv.swap 8 q0 p = 1 ∨ Equiv.swap 8 q0 p = 12 ∨ Equiv.swap 8 q0 p = 15) = decide (p = 1 ∨ p = 12 ∨ p = 15)) p0 hp0_lo hp0_hi p)
      (by intro p; rw [hσ4_fix 3 (by decide), hGood1.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact (by decide : ∀ q0 : Fin 19, 8 ≤ q0.val → q0.val < 11 → ∀ p : Fin 19, decide (Equiv.swap 8 q0 p = 1 ∨ Equiv.swap 8 q0 p = 14 ∨ Equiv.swap 8 q0 p = 16) = decide (p = 1 ∨ p = 14 ∨ p = 16)) p0 hp0_lo hp0_hi p)
      (by intro q; rw [hσ4_fix 0 (by decide), Equiv.refl_apply]; exact hGood1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q)
      (by rw [hσ4_fix 1 (by decide), Equiv.refl_apply]; exact hGood1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hσ4_fix 2 (by decide), Equiv.refl_apply]; exact hGood1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hσ4_fix 3 (by decide), Equiv.refl_apply]; exact hGood1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    let M2 := fun l p => M1 (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr σ4 ρ2) l) (Equiv.sumCongr π8 (Equiv.refl _) p)
    have hT4_M2 : ∀ p : Fin 19, M2 (.inr (.inl 4)) (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 8) := by
      apply triple_eq_of_card3 (fun p => M2 (.inr (.inl 4)) (.inl p)) 2 5 8 (by decide) (by decide) (by decide)
        (hGood2.2.2.2.2.1 4)
      · change M1 (.inr (.inl (σ4 4))) (.inl (π8 2)) = true
        rw [Equiv.swap_apply_left, hπ8_fix 2 (by decide)]; exact hb1_2
      · change M1 (.inr (.inl (σ4 4))) (.inl (π8 5)) = true
        rw [Equiv.swap_apply_left, hπ8_fix 5 (by decide)]; exact hb1_5
      · change M1 (.inr (.inl (σ4 4))) (.inl (π8 8)) = true
        rw [Equiv.swap_apply_left, Equiv.swap_apply_left]; exact hb1_p0
    -- Normalize exterior of b = 1, 2, 3
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, gt0, gt1, gt2, gt3, gq0, gq1, gq2, gq3⟩ := hGood2
    obtain ⟨ε123, hεE, hεlt, hε36, hM2_Q1, hM2_Q2, hM2_Q3⟩ := normalize_ext_123 M2
      g1 g3 g5 g8 g9 gt1 gt2 gt3 gq0 gq1 gq2 gq3
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := relabel_base M2 (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) ε123 (Equiv.refl _)
      g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
      (by intro a p; rfl) (by intro p; rfl) (fun a q => hεE q a) hεlt (by intro c; rfl)
    let M3 := fun l p => M2 (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)) l) (Equiv.sumCongr (Equiv.refl _) ε123 p)
    have hM3_Q0 : ∀ q : Fin 92, M3 (.inr (.inl 0)) (.inr q) = decide (36 ≤ q.val ∧ q.val < 44) := by
      intro q
      have h0 : M3 (.inr (.inl 0)) (.inr q) = decide (36 ≤ (ε123 q).val ∧ (ε123 q).val < 44) := gq0 (ε123 q)
      rw [h0]
      apply decide_eq_decide.mpr
      constructor
      · intro ⟨h1, h2⟩
        have hfix := hε36 (ε123 q) h1 h2
        have hqeq : ε123 q = q := ε123.injective hfix
        rw [← hqeq]; exact ⟨h1, h2⟩
      · intro ⟨h1, h2⟩
        rw [hε36 q h1 h2]; exact ⟨h1, h2⟩
    -- Now find unique q3 in [18,24) and q0 in [36,44) on row b = 4 of M3
    have hq3_ex : ∃ q3 : Fin 92, 18 ≤ q3.val ∧ q3.val < 24 ∧ M3 (.inr (.inl 4)) (.inr q3) = true := by
      obtain ⟨x, ⟨hx1, hx2⟩, _⟩ := r3 (.inl 3) (.inr (.inl 4)) (by decide)
      cases x with
      | inl p =>
        have hp : p = 2 ∨ p = 5 ∨ p = 8 := by
          have : M2 (.inr (.inl 4)) (.inl p) = true := hx2
          rw [hT4_M2 p, decide_eq_true_eq] at this; exact this
        rcases hp with rfl | rfl | rfl <;> (rw [r8] at hx1; simp at hx1)
      | inr q =>
        rw [r9 3 q, decide_eq_true_eq] at hx1
        exact ⟨q, by omega, by omega, hx2⟩
    have hq0_ex : ∃ q0 : Fin 92, 36 ≤ q0.val ∧ q0.val < 44 ∧ M3 (.inr (.inl 4)) (.inr q0) = true := by
      obtain ⟨x, ⟨hx1, hx2⟩, _⟩ := r3 (.inr (.inl 0)) (.inr (.inl 4)) (by decide)
      cases x with
      | inl p =>
        have hp1 : p = 0 ∨ p = 17 ∨ p = 18 := by
          have h0 : M2 (.inr (.inl 0)) (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18) := gt0 p
          have h1 : M2 (.inr (.inl 0)) (.inl p) = true := hx1
          rw [h0, decide_eq_true_eq] at h1; exact h1
        have hp2 : p = 2 ∨ p = 5 ∨ p = 8 := by
          have : M2 (.inr (.inl 4)) (.inl p) = true := hx2
          rw [hT4_M2 p, decide_eq_true_eq] at this; exact this
        rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with h | h | h <;> cases h
      | inr q =>
        have hx1' : M3 (.inr (.inl 0)) (.inr q) = true := hx1
        rw [hM3_Q0 q, decide_eq_true_eq] at hx1'
        exact ⟨q, hx1'.1, hx1'.2, hx2⟩
    obtain ⟨q3, hq3_lo, hq3_hi, hq3_hit⟩ := hq3_ex
    obtain ⟨q0, hq0_lo, hq0_hi, hq0_hit⟩ := hq0_ex
    -- Normalize q3 -> 18 or 19 (via swap on [19,24)) and q0 -> 36,37,38 or 39 (via swap on [39,44))
    let swA : Equiv.Perm (Fin 92) := if q3.val = 18 then Equiv.refl _ else Equiv.swap 19 q3
    let swB : Equiv.Perm (Fin 92) := if q0.val < 39 then Equiv.refl _ else Equiv.swap 39 q0
    let εF : Equiv.Perm (Fin 92) := swA.trans swB
    have hswA_fix : ∀ q : Fin 92, (q.val < 19 ∨ 24 ≤ q.val) → swA q = q := by
      intro q hq
      dsimp only [swA]
      split_ifs with h18
      · rfl
      · exact Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
    have hswB_fix : ∀ q : Fin 92, (q.val < 39 ∨ 44 ≤ q.val) → swB q = q := by
      intro q hq
      dsimp only [swB]
      split_ifs with h39
      · rfl
      · exact Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
    have hεF_E : ∀ a : Fin 6, ∀ q : Fin 92, ((εF q).val < 36 ∧ (εF q).val / 6 = a.val) ↔ (q.val < 36 ∧ q.val / 6 = a.val) := by
      intro a q
      show ((swB (swA q)).val < 36 ∧ (swB (swA q)).val / 6 = a.val) ↔ _
      by_cases h19 : 19 ≤ q.val ∧ q.val < 24
      · have hA : 19 ≤ (swA q).val ∧ (swA q).val < 24 := by
          dsimp only [swA]; split_ifs with h18
          · exact h19
          · by_cases hq19 : q = 19
            · subst hq19; simp; omega
            · by_cases hqq3 : q = q3
              · subst hqq3; simp
              · rw [Equiv.swap_apply_of_ne_of_ne hq19 hqq3]; exact h19
        rw [hswB_fix _ (Or.inl (by omega))]; omega
      · rw [hswA_fix q (by omega)]
        by_cases h39 : 39 ≤ q.val ∧ q.val < 44
        · have hB : 39 ≤ (swB q).val ∧ (swB q).val < 44 := by
            dsimp only [swB]; split_ifs with hlt
            · exact h39
            · by_cases hq39 : q = 39
              · subst hq39; simp; omega
              · by_cases hqq0 : q = q0
                · subst hqq0; simp
                · rw [Equiv.swap_apply_of_ne_of_ne hq39 hqq0]; exact h39
          omega
        · rw [hswB_fix q (by omega)]
    have hεF_lt : ∀ q : Fin 92, (εF q).val < 36 ↔ q.val < 36 := by
      intro q
      constructor
      · intro h
        have hdiv : (εF q).val / 6 < 6 := by omega
        exact ((hεF_E ⟨(εF q).val / 6, hdiv⟩ q).mp ⟨h, rfl⟩).1
      · intro h
        have hdiv : q.val / 6 < 6 := by omega
        exact ((hεF_E ⟨q.val / 6, hdiv⟩ q).mpr ⟨h, rfl⟩).1
    have hεF_rng36 : ∀ q : Fin 92, (36 ≤ (εF q).val ∧ (εF q).val < 44) ↔ (36 ≤ q.val ∧ q.val < 44) := by
      intro q
      show (36 ≤ (swB (swA q)).val ∧ (swB (swA q)).val < 44) ↔ _
      by_cases h19 : 19 ≤ q.val ∧ q.val < 24
      · have hA : 19 ≤ (swA q).val ∧ (swA q).val < 24 := by
          dsimp only [swA]; split_ifs with h18
          · exact h19
          · by_cases hq19 : q = 19
            · subst hq19; simp; omega
            · by_cases hqq3 : q = q3
              · subst hqq3; simp
              · rw [Equiv.swap_apply_of_ne_of_ne hq19 hqq3]; exact h19
        rw [hswB_fix _ (Or.inl (by omega))]; omega
      · rw [hswA_fix q (by omega)]
        by_cases h39 : 39 ≤ q.val ∧ q.val < 44
        · have hB : 39 ≤ (swB q).val ∧ (swB q).val < 44 := by
            dsimp only [swB]; split_ifs with hlt
            · exact h39
            · by_cases hq39 : q = 39
              · subst hq39; simp; omega
              · by_cases hqq0 : q = q0
                · subst hqq0; simp
                · rw [Equiv.swap_apply_of_ne_of_ne hq39 hqq0]; exact h39
          omega
        · rw [hswB_fix q (by omega)]
    have hεF_fix_out : ∀ q : Fin 92, (q.val < 19 ∨ (24 ≤ q.val ∧ q.val < 39) ∨ 44 ≤ q.val) → εF q = q := by
      intro q hq
      show swB (swA q) = q
      rw [hswA_fix q (by omega), hswB_fix q (by omega)]
    have hεF_123 : ∀ (q : Fin 92) (P : Fin 92 → Prop),
        (∀ x, P x → x.val < 19 ∨ (24 ≤ x.val ∧ x.val < 39) ∨ 44 ≤ x.val) →
        (P (εF q) ↔ P q) := by
      intro q P hP
      constructor
      · intro h; have := hεF_fix_out (εF q) (hP _ h); have heq : εF q = q := εF.injective this; rwa [← heq]
      · intro h; rwa [hεF_fix_out q (hP q h)]
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := relabel_base M3 (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) εF (Equiv.refl _)
      r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
      (by intro a p; rfl) (by intro p; rfl) hεF_E hεF_lt (by intro c; rfl)
    let M4 := fun l p => M3 (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)) l) (Equiv.sumCongr (Equiv.refl _) εF p)
    have hM4_q1819 : M4 (.inr (.inl 4)) (.inr 18) = true ∨ M4 (.inr (.inl 4)) (.inr 19) = true := by
      by_cases h18 : q3.val = 18
      · left
        change M3 (.inr (.inl 4)) (.inr (εF 18)) = true
        rw [hεF_fix_out 18 (by decide)]
        have : (18 : Fin 92) = q3 := Fin.ext h18.symm
        rwa [this]
      · right
        change M3 (.inr (.inl 4)) (.inr (swB (swA 19))) = true
        have hA : swA 19 = q3 := by simp [swA, h18]
        rw [hA, hswB_fix q3 (Or.inl (by omega))]
        exact hq3_hit
    have hM4_Q0 : ∀ q : Fin 92, M4 (.inr (.inl 0)) (.inr q) = decide (36 ≤ q.val ∧ q.val < 44) := by
      intro q; change M3 (.inr (.inl 0)) (.inr (εF q)) = _; rw [hM3_Q0 (εF q)]; exact decide_eq_decide.mpr (hεF_rng36 q)
    have hM4_Q1 : ∀ q : Fin 92, M4 (.inr (.inl 1)) (.inr q) = decide (q.val = 18 ∨ q.val = 36 ∨ (44 ≤ q.val ∧ q.val < 50)) := by
      intro q; change M2 (.inr (.inl 1)) (.inr (ε123 (εF q))) = _; rw [hM2_Q1 (εF q)]
      exact decide_eq_decide.mpr (hεF_123 q (fun x => x.val = 18 ∨ x.val = 36 ∨ (44 ≤ x.val ∧ x.val < 50)) (by intro x hx; omega))
    have hM4_Q2 : ∀ q : Fin 92, M4 (.inr (.inl 2)) (.inr q) = decide (q.val = 12 ∨ q.val = 37 ∨ (50 ≤ q.val ∧ q.val < 56)) := by
      intro q; change M2 (.inr (.inl 2)) (.inr (ε123 (εF q))) = _; rw [hM2_Q2 (εF q)]
      exact decide_eq_decide.mpr (hεF_123 q (fun x => x.val = 12 ∨ x.val = 37 ∨ (50 ≤ x.val ∧ x.val < 56)) (by intro x hx; omega))
    have hM4_Q3 : ∀ q : Fin 92, M4 (.inr (.inl 3)) (.inr q) = decide (q.val = 6 ∨ q.val = 38 ∨ (56 ≤ q.val ∧ q.val < 62)) := by
      intro q; change M2 (.inr (.inl 3)) (.inr (ε123 (εF q))) = _; rw [hM2_Q3 (εF q)]
      exact decide_eq_decide.mpr (hεF_123 q (fun x => x.val = 6 ∨ x.val = 38 ∨ (56 ≤ x.val ∧ x.val < 62)) (by intro x hx; omega))
    by_cases hq0_39 : q0.val < 39
    · apply hH1
      refine ⟨M4, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10,
        gt0, gt1, gt2, gt3,
        hM4_Q0, hM4_Q1, hM4_Q2, hM4_Q3, hT4_M2, hM4_q1819, ?_⟩
      have hq0_val : q0 = 36 ∨ q0 = 37 ∨ q0 = 38 := by
        have : q0.val = 36 ∨ q0.val = 37 ∨ q0.val = 38 := by omega
        rcases this with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases hq0_val with rfl | rfl | rfl
      · left; change M3 (.inr (.inl 4)) (.inr (εF 36)) = true; rwa [hεF_fix_out 36 (by decide)]
      · right; left; change M3 (.inr (.inl 4)) (.inr (εF 37)) = true; rwa [hεF_fix_out 37 (by decide)]
      · right; right; change M3 (.inr (.inl 4)) (.inr (εF 38)) = true; rwa [hεF_fix_out 38 (by decide)]
    · apply hH2
      refine ⟨M4, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10,
        gt0, gt1, gt2, gt3,
        hM4_Q0, hM4_Q1, hM4_Q2, hM4_Q3, hT4_M2, hM4_q1819, ?_⟩
      change M3 (.inr (.inl 4)) (.inr (swB (swA 39))) = true
      rw [hswA_fix 39 (Or.inr (by decide))]
      have hB : swB 39 = q0 := by simp [swB, hq0_39]
      rwa [hB]
  · -- Case B: NO three-secant contains a point in {8,9,10} and two points u < v in {2..7}
    have hNoA0 : ∀ (b : Fin 37) (p u v : Fin 19), 8 ≤ p.val → p.val < 11 → 2 ≤ u.val → u.val < v.val → v.val < 8 →
        M0 (.inr (.inl b)) (.inl p) = true → M0 (.inr (.inl b)) (.inl u) = true → M0 (.inr (.inl b)) (.inl v) = false := by
      intro b p u v hp1 hp2 hu1 huv hv2 hbp hbu
      by_contra h
      exact hCaseA ⟨b, p, u, v, hp1, hp2, hu1, huv, hv2, hbp, hbu, Bool.eq_true_of_not_eq_false h⟩
    -- Find the unique line through .inl 2 and .inl 5; it must be a three-secant b0
    obtain ⟨l25, ⟨hl2, hl5⟩, _⟩ := colPairs0 (.inl 2) (.inl 5) (by decide)
    have hb25 : ∃ b0 : Fin 37, M0 (.inr (.inl b0)) (.inl 2) = true ∧ M0 (.inr (.inl b0)) (.inl 5) = true := by
      cases l25 with
      | inl a =>
        rw [supD0' a 2, decide_eq_true_eq] at hl2
        rw [supD0' a 5, decide_eq_true_eq] at hl5
        fin_cases a <;> simp at hl2 hl5
      | inr bc =>
        cases bc with
        | inl b => exact ⟨b, hl2, hl5⟩
        | inr c =>
          rw [shortG0 c 2, decide_eq_true_eq] at hl2
          rw [shortG0 c 5, decide_eq_true_eq] at hl5
          rw [hl2] at hl5; cases hl5
    obtain ⟨b0, hb0_2, hb0_5⟩ := hb25
    -- Find its third interior point w0 ∉ {2, 5}
    have hw_ex : ∃ w0 : Fin 19, w0 ≠ 2 ∧ w0 ≠ 5 ∧ M0 (.inr (.inl b0)) (.inl w0) = true := by
      have hcard := three0 b0
      by_contra hall
      push Not at hall
      have hsub : (univ.filter fun p : Fin 19 => M0 (.inr (.inl b0)) (.inl p) = true) ⊆ ({2, 5} : Finset (Fin 19)) := by
        intro p hp
        rw [mem_filter] at hp
        by_contra hnot
        simp only [mem_insert, mem_singleton, not_or] at hnot
        have := hall p hnot.1 hnot.2
        rw [hp.2] at this; exact this rfl
      have hle := card_le_card hsub
      rw [hcard] at hle
      have h2 : ({2, 5} : Finset (Fin 19)).card = 2 := by decide
      omega
    obtain ⟨w0, hw2, hw5, hbw0⟩ := hw_ex
    -- Show w0 = 15 ∨ w0 = 16
    have hw1516 : w0 = 15 ∨ w0 = 16 := by
      have hdisj2 : ∀ a : Fin 6, ¬ (M0 (.inl a) (.inl 2) = true ∧ M0 (.inl a) (.inl w0) = true) := by
        intro a ⟨h1, h2⟩
        obtain ⟨_, _, huniq⟩ := rowPairs0 (.inl a) (.inr (.inl b0)) Sum.inl_ne_inr
        exact hw2 (Sum.inl.inj ((huniq (.inl w0) ⟨h2, hbw0⟩).trans (huniq (.inl 2) ⟨h1, hb0_2⟩).symm))
      have hdisj5 : ∀ a : Fin 6, ¬ (M0 (.inl a) (.inl 5) = true ∧ M0 (.inl a) (.inl w0) = true) := by
        intro a ⟨h1, h2⟩
        obtain ⟨_, _, huniq⟩ := rowPairs0 (.inl a) (.inr (.inl b0)) Sum.inl_ne_inr
        exact hw5 (Sum.inl.inj ((huniq (.inl w0) ⟨h2, hbw0⟩).trans (huniq (.inl 5) ⟨h1, hb0_5⟩).symm))
      have hw_in : w0 = 8 ∨ w0 = 9 ∨ w0 = 10 ∨ w0 = 15 ∨ w0 = 16 := by
        fin_cases w0
        all_goals
          first
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr (Or.inl rfl))
          | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          | exact (hdisj2 1 ⟨by rw [supD0']; decide, by rw [supD0']; decide⟩).elim
          | exact (hdisj2 4 ⟨by rw [supD0']; decide, by rw [supD0']; decide⟩).elim
          | exact (hdisj5 2 ⟨by rw [supD0']; decide, by rw [supD0']; decide⟩).elim
          | exact (hdisj5 5 ⟨by rw [supD0']; decide, by rw [supD0']; decide⟩).elim
      rcases hw_in with rfl | rfl | rfl | rfl | rfl
      · exfalso; have := hNoA0 b0 8 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) hbw0 hb0_2; rw [hb0_5] at this; cases this
      · exfalso; have := hNoA0 b0 9 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) hbw0 hb0_2; rw [hb0_5] at this; cases this
      · exfalso; have := hNoA0 b0 10 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) hbw0 hb0_2; rw [hb0_5] at this; cases this
      · exact Or.inl rfl
      · exact Or.inr rfl
    -- If w0 = 16, apply swap12 then swap45 to move {2, 5, 16} -> {2, 5, 15} while preserving hNoA
    have hM1 : ∃ M1, Good M1 ∧
        (∃ b1 : Fin 37, M1 (.inr (.inl b1)) (.inl 2) = true ∧ M1 (.inr (.inl b1)) (.inl 5) = true ∧ M1 (.inr (.inl b1)) (.inl 15) = true) ∧
        (∀ (b : Fin 37) (p u v : Fin 19), 8 ≤ p.val → p.val < 11 → 2 ≤ u.val → u.val < v.val → v.val < 8 →
          M1 (.inr (.inl b)) (.inl p) = true → M1 (.inr (.inl b)) (.inl u) = true → M1 (.inr (.inl b)) (.inl v) = false) := by
      rcases hw1516 with rfl | rfl
      · exact ⟨M0, hGood0, ⟨b0, hb0_2, hb0_5, hbw0⟩, hNoA0⟩
      · obtain ⟨ρ1, hG1⟩ := do_swap12 M0 hGood0
        obtain ⟨ρ2, hG2⟩ := do_swap45 _ hG1
        refine ⟨_, hG2, ⟨σ12.symm b0, ?_, ?_, ?_⟩, ?_⟩
        · change M0 (.inr (.inl (σ12 (σ12.symm b0)))) (.inl (π12 (π45 2))) = true
          rw [Equiv.apply_symm_apply, (by decide : π12 (π45 2) = 5)]; exact hb0_5
        · change M0 (.inr (.inl (σ12 (σ12.symm b0)))) (.inl (π12 (π45 5))) = true
          rw [Equiv.apply_symm_apply, (by decide : π12 (π45 5) = 2)]; exact hb0_2
        · change M0 (.inr (.inl (σ12 (σ12.symm b0)))) (.inl (π12 (π45 15))) = true
          rw [Equiv.apply_symm_apply, (by decide : π12 (π45 15) = 16)]; exact hbw0
        · intro b p u v hp1 hp2 hu1 huv hv2 hbp hbu
          change M0 (.inr (.inl (σ12 b))) (.inl (π12 (π45 v))) = false
          have hp' : π12 (π45 p) = p := (by decide : ∀ x : Fin 19, 8 ≤ x.val → x.val < 11 → π12 (π45 x) = x) p hp1 hp2
          have hu_rng : 2 ≤ (π12 (π45 u)).val ∧ (π12 (π45 u)).val < 8 :=
            (by decide : ∀ x : Fin 19, 2 ≤ x.val → x.val < 8 → 2 ≤ (π12 (π45 x)).val ∧ (π12 (π45 x)).val < 8) u hu1 (by omega)
          have hv_rng : 2 ≤ (π12 (π45 v)).val ∧ (π12 (π45 v)).val < 8 :=
            (by decide : ∀ x : Fin 19, 2 ≤ x.val → x.val < 8 → 2 ≤ (π12 (π45 x)).val ∧ (π12 (π45 x)).val < 8) v (by omega) hv2
          have hne_uv : π12 (π45 u) ≠ π12 (π45 v) := fun e => by
            have := π45.injective (π12.injective e); omega
          have hbp' : M0 (.inr (.inl (σ12 b))) (.inl p) = true := by simpa [hp'] using hbp
          by_cases hlt : (π12 (π45 u)).val < (π12 (π45 v)).val
          · exact hNoA0 (σ12 b) p (π12 (π45 u)) (π12 (π45 v)) hp1 hp2 hu_rng.1 hlt hv_rng.2 hbp' hbu
          · by_contra hf
            have hvt : M0 (.inr (.inl (σ12 b))) (.inl (π12 (π45 v))) = true := Bool.eq_true_of_not_eq_false hf
            have hlt' : (π12 (π45 v)).val < (π12 (π45 u)).val := by
              have : (π12 (π45 u)).val ≠ (π12 (π45 v)).val := fun e => hne_uv (Fin.ext e)
              omega
            have := hNoA0 (σ12 b) p (π12 (π45 v)) (π12 (π45 u)) hp1 hp2 hv_rng.1 hlt' hu_rng.2 hbp' hvt
            have hbu' : M0 (.inr (.inl (σ12 b))) (.inl (π12 (π45 u))) = true := hbu
            rw [hbu'] at this; cases this
    obtain ⟨M1, hGood1, ⟨b1, hb1_2, hb1_5, hb1_15⟩, hNoA1⟩ := hM1
    -- Put b1 at row 4 via swap 4 b1
    have hb1_ge4 : b1 ≠ 0 ∧ b1 ≠ 1 ∧ b1 ≠ 2 ∧ b1 ≠ 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; subst h; have := hGood1.2.2.2.2.2.2.2.2.2.2.1 2; rw [hb1_2] at this; simp at this
      · intro h; subst h; have := hGood1.2.2.2.2.2.2.2.2.2.2.2.1 2; rw [hb1_2] at this; simp at this
      · intro h; subst h; have := hGood1.2.2.2.2.2.2.2.2.2.2.2.2.1 2; rw [hb1_2] at this; simp at this
      · intro h; subst h; have := hGood1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2; rw [hb1_2] at this; simp at this
    let σ4 : Equiv.Perm (Fin 37) := Equiv.swap 4 b1
    have hσ4_fix : ∀ k : Fin 37, k.val < 4 → σ4 k = k := by
      intro k hk
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; subst h; omega
      · intro h; subst h
        have hk4 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
        rcases hk4 with h0 | h1 | h2 | h3
        · exact hb1_ge4.1 (Fin.ext h0)
        · exact hb1_ge4.2.1 (Fin.ext h1)
        · exact hb1_ge4.2.2.1 (Fin.ext h2)
        · exact hb1_ge4.2.2.2 (Fin.ext h3)
    obtain ⟨ρ2, hGood2⟩ := apply_aut M1 hGood1 (Equiv.refl _) (Equiv.refl _) σ4 (Equiv.refl _)
      (by intro a p; rfl) (by intro p; rfl) (by intro a q; rfl) (by intro q; rfl)
      (by intro p; rw [hσ4_fix 0 (by decide), Equiv.refl_apply]; exact hGood1.2.2.2.2.2.2.2.2.2.2.1 p)
      (by intro p; rw [hσ4_fix 1 (by decide), Equiv.refl_apply]; exact hGood1.2.2.2.2.2.2.2.2.2.2.2.1 p)
      (by intro p; rw [hσ4_fix 2 (by decide), Equiv.refl_apply]; exact hGood1.2.2.2.2.2.2.2.2.2.2.2.2.1 p)
      (by intro p; rw [hσ4_fix 3 (by decide), Equiv.refl_apply]; exact hGood1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p)
      (by intro q; rw [hσ4_fix 0 (by decide), Equiv.refl_apply]; exact hGood1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q)
      (by rw [hσ4_fix 1 (by decide), Equiv.refl_apply]; exact hGood1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hσ4_fix 2 (by decide), Equiv.refl_apply]; exact hGood1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hσ4_fix 3 (by decide), Equiv.refl_apply]; exact hGood1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    let M2 := fun l p => M1 (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr σ4 ρ2) l) (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _) p)
    have hT4_M2 : ∀ p : Fin 19, M2 (.inr (.inl 4)) (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 15) := by
      apply triple_eq_of_card3 (fun p => M2 (.inr (.inl 4)) (.inl p)) 2 5 15 (by decide) (by decide) (by decide)
        (hGood2.2.2.2.2.1 4)
      · change M1 (.inr (.inl (σ4 4))) (.inl 2) = true; rw [Equiv.swap_apply_left]; exact hb1_2
      · change M1 (.inr (.inl (σ4 4))) (.inl 5) = true; rw [Equiv.swap_apply_left]; exact hb1_5
      · change M1 (.inr (.inl (σ4 4))) (.inl 15) = true; rw [Equiv.swap_apply_left]; exact hb1_15
    have hNoA2 : ∀ (b : Fin 37) (p u v : Fin 19), 8 ≤ p.val → p.val < 11 → 2 ≤ u.val → u.val < v.val → v.val < 8 →
        M2 (.inr (.inl b)) (.inl p) = true → M2 (.inr (.inl b)) (.inl u) = true → M2 (.inr (.inl b)) (.inl v) = false :=
      fun b p u v => hNoA1 (σ4 b) p u v
    -- Normalize exterior of b = 1, 2, 3
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, gt0, gt1, gt2, gt3, gq0, gq1, gq2, gq3⟩ := hGood2
    obtain ⟨ε123, hεE, hεlt, hε36, hM2_Q1, hM2_Q2, hM2_Q3⟩ := normalize_ext_123 M2
      g1 g3 g5 g8 g9 gt1 gt2 gt3 gq0 gq1 gq2 gq3
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := relabel_base M2 (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) ε123 (Equiv.refl _)
      g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
      (by intro a p; rfl) (by intro p; rfl) (fun a q => hεE q a) hεlt (by intro c; rfl)
    let M3 := fun l p => M2 (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)) l) (Equiv.sumCongr (Equiv.refl _) ε123 p)
    have hM3_Q0 : ∀ q : Fin 92, M3 (.inr (.inl 0)) (.inr q) = decide (36 ≤ q.val ∧ q.val < 44) := by
      intro q
      have h0 : M3 (.inr (.inl 0)) (.inr q) = decide (36 ≤ (ε123 q).val ∧ (ε123 q).val < 44) := gq0 (ε123 q)
      rw [h0]
      apply decide_eq_decide.mpr
      constructor
      · intro ⟨h1, h2⟩
        have hfix := hε36 (ε123 q) h1 h2
        have hqeq : ε123 q = q := ε123.injective hfix
        rw [← hqeq]; exact ⟨h1, h2⟩
      · intro ⟨h1, h2⟩
        rw [hε36 q h1 h2]; exact ⟨h1, h2⟩
    -- Find unique qa in [0, 6) and q0 in [36, 44) on row b = 4 of M3
    have hqa_ex : ∃ qa : Fin 92, qa.val < 6 ∧ M3 (.inr (.inl 4)) (.inr qa) = true := by
      obtain ⟨x, ⟨hx1, hx2⟩, _⟩ := r3 (.inl 0) (.inr (.inl 4)) (by decide)
      cases x with
      | inl p =>
        have hp : p = 2 ∨ p = 5 ∨ p = 15 := by
          have : M2 (.inr (.inl 4)) (.inl p) = true := hx2
          rw [hT4_M2 p, decide_eq_true_eq] at this; exact this
        rcases hp with rfl | rfl | rfl <;> (rw [r8] at hx1; simp at hx1)
      | inr q =>
        rw [r9 0 q, decide_eq_true_eq] at hx1
        exact ⟨q, by omega, hx2⟩
    have hq0_ex : ∃ q0 : Fin 92, 36 ≤ q0.val ∧ q0.val < 44 ∧ q0 ≠ 37 ∧ M3 (.inr (.inl 4)) (.inr q0) = true := by
      obtain ⟨x, ⟨hx1, hx2⟩, _⟩ := r3 (.inr (.inl 0)) (.inr (.inl 4)) (by decide)
      cases x with
      | inl p =>
        have hp1 : p = 0 ∨ p = 17 ∨ p = 18 := by
          have h0 : M2 (.inr (.inl 0)) (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18) := gt0 p
          have h1 : M2 (.inr (.inl 0)) (.inl p) = true := hx1
          rw [h0, decide_eq_true_eq] at h1; exact h1
        have hp2 : p = 2 ∨ p = 5 ∨ p = 15 := by
          have : M2 (.inr (.inl 4)) (.inl p) = true := hx2
          rw [hT4_M2 p, decide_eq_true_eq] at this; exact this
        rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with h | h | h <;> cases h
      | inr q =>
        have hx1' : M3 (.inr (.inl 0)) (.inr q) = true := hx1
        rw [hM3_Q0 q, decide_eq_true_eq] at hx1'
        have hne37 : q ≠ 37 := by
          intro h; subst h
          obtain ⟨_, _, huniq⟩ := r3 (.inr (.inl 2)) (.inr (.inl 4)) (by decide)
          have h1 := huniq (.inl 15) ⟨by have h2 : M2 (.inr (.inl 2)) (.inl 15) = decide ((15 : Fin 19) = 1 ∨ (15 : Fin 19) = 12 ∨ (15 : Fin 19) = 15) := gt2 15; change M2 (.inr (.inl 2)) (.inl 15) = true; rw [h2]; decide,
            by change M2 (.inr (.inl 4)) (.inl 15) = true; rw [hT4_M2]; decide⟩
          have h2 := huniq (.inr 37) ⟨by change M2 (.inr (.inl 2)) (.inr (ε123 37)) = true; rw [hM2_Q2]; decide, hx2⟩
          have := h1.trans h2.symm
          cases this
        exact ⟨q, hx1'.1, hx1'.2, hne37, hx2⟩
    obtain ⟨qa, hqa_lt, hqa_hit⟩ := hqa_ex
    obtain ⟨q0, hq0_lo, hq0_hi, hq0_ne37, hq0_hit⟩ := hq0_ex
    -- Normalize qa -> 0 (via swap on [0,6)) and q0 -> 36, 38, or 39 (via swap on [39,44))
    let swA : Equiv.Perm (Fin 92) := Equiv.swap 0 qa
    let swB : Equiv.Perm (Fin 92) := if q0.val < 39 then Equiv.refl _ else Equiv.swap 39 q0
    let εF : Equiv.Perm (Fin 92) := swA.trans swB
    have hswA_fix : ∀ q : Fin 92, 6 ≤ q.val → swA q = q := by
      intro q hq
      exact Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
    have hswB_fix : ∀ q : Fin 92, (q.val < 39 ∨ 44 ≤ q.val) → swB q = q := by
      intro q hq
      dsimp only [swB]
      split_ifs with h39
      · rfl
      · exact Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)
    have hεF_E : ∀ a : Fin 6, ∀ q : Fin 92, ((εF q).val < 36 ∧ (εF q).val / 6 = a.val) ↔ (q.val < 36 ∧ q.val / 6 = a.val) := by
      intro a q
      show ((swB (swA q)).val < 36 ∧ (swB (swA q)).val / 6 = a.val) ↔ _
      by_cases h6 : q.val < 6
      · have hA : (swA q).val < 6 := by
          by_cases hq0' : q = 0
          · subst hq0'; simp [swA]; omega
          · by_cases hqqa : q = qa
            · subst hqqa; simp [swA]
            · rw [Equiv.swap_apply_of_ne_of_ne hq0' hqqa]; exact h6
        rw [hswB_fix _ (Or.inl (by omega))]; omega
      · rw [hswA_fix q (by omega)]
        by_cases h39 : 39 ≤ q.val ∧ q.val < 44
        · have hB : 39 ≤ (swB q).val ∧ (swB q).val < 44 := by
            dsimp only [swB]; split_ifs with hlt
            · exact h39
            · by_cases hq39 : q = 39
              · subst hq39; simp; omega
              · by_cases hqq0 : q = q0
                · subst hqq0; simp
                · rw [Equiv.swap_apply_of_ne_of_ne hq39 hqq0]; exact h39
          omega
        · rw [hswB_fix q (by omega)]
    have hεF_lt : ∀ q : Fin 92, (εF q).val < 36 ↔ q.val < 36 := by
      intro q
      constructor
      · intro h
        have hdiv : (εF q).val / 6 < 6 := by omega
        exact ((hεF_E ⟨(εF q).val / 6, hdiv⟩ q).mp ⟨h, rfl⟩).1
      · intro h
        have hdiv : q.val / 6 < 6 := by omega
        exact ((hεF_E ⟨q.val / 6, hdiv⟩ q).mpr ⟨h, rfl⟩).1
    have hεF_rng36 : ∀ q : Fin 92, (36 ≤ (εF q).val ∧ (εF q).val < 44) ↔ (36 ≤ q.val ∧ q.val < 44) := by
      intro q
      show (36 ≤ (swB (swA q)).val ∧ (swB (swA q)).val < 44) ↔ _
      by_cases h6 : q.val < 6
      · have hA : (swA q).val < 6 := by
          by_cases hq0' : q = 0
          · subst hq0'; simp [swA]; omega
          · by_cases hqqa : q = qa
            · subst hqqa; simp [swA]
            · rw [Equiv.swap_apply_of_ne_of_ne hq0' hqqa]; exact h6
        rw [hswB_fix _ (Or.inl (by omega))]; omega
      · rw [hswA_fix q (by omega)]
        by_cases h39 : 39 ≤ q.val ∧ q.val < 44
        · have hB : 39 ≤ (swB q).val ∧ (swB q).val < 44 := by
            dsimp only [swB]; split_ifs with hlt
            · exact h39
            · by_cases hq39 : q = 39
              · subst hq39; simp; omega
              · by_cases hqq0 : q = q0
                · subst hqq0; simp
                · rw [Equiv.swap_apply_of_ne_of_ne hq39 hqq0]; exact h39
          omega
        · rw [hswB_fix q (by omega)]
    have hεF_fix_out : ∀ q : Fin 92, ((6 ≤ q.val ∧ q.val < 39) ∨ 44 ≤ q.val) → εF q = q := by
      intro q hq
      show swB (swA q) = q
      rw [hswA_fix q (by omega), hswB_fix q (by omega)]
    have hεF_123 : ∀ (q : Fin 92) (P : Fin 92 → Prop),
        (∀ x, P x → (6 ≤ x.val ∧ x.val < 39) ∨ 44 ≤ x.val) →
        (P (εF q) ↔ P q) := by
      intro q P hP
      constructor
      · intro h; have := hεF_fix_out (εF q) (hP _ h); have heq : εF q = q := εF.injective this; rwa [← heq]
      · intro h; rwa [hεF_fix_out q (hP q h)]
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := relabel_base M3 (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) εF (Equiv.refl _)
      r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
      (by intro a p; rfl) (by intro p; rfl) hεF_E hεF_lt (by intro c; rfl)
    let M4 := fun l p => M3 (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)) l) (Equiv.sumCongr (Equiv.refl _) εF p)
    apply hH3
    refine ⟨M4, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10,
      gt0, gt1, gt2, gt3,
      ?_, ?_, ?_, ?_, hT4_M2, ?_, ?_, hNoA2⟩
    · intro q; change M3 (.inr (.inl 0)) (.inr (εF q)) = _; rw [hM3_Q0 (εF q)]; exact decide_eq_decide.mpr (hεF_rng36 q)
    · intro q; change M2 (.inr (.inl 1)) (.inr (ε123 (εF q))) = _; rw [hM2_Q1 (εF q)]
      exact decide_eq_decide.mpr (hεF_123 q (fun x => x.val = 18 ∨ x.val = 36 ∨ (44 ≤ x.val ∧ x.val < 50)) (by intro x hx; omega))
    · intro q; change M2 (.inr (.inl 2)) (.inr (ε123 (εF q))) = _; rw [hM2_Q2 (εF q)]
      exact decide_eq_decide.mpr (hεF_123 q (fun x => x.val = 12 ∨ x.val = 37 ∨ (50 ≤ x.val ∧ x.val < 56)) (by intro x hx; omega))
    · intro q; change M2 (.inr (.inl 3)) (.inr (ε123 (εF q))) = _; rw [hM2_Q3 (εF q)]
      exact decide_eq_decide.mpr (hεF_123 q (fun x => x.val = 6 ∨ x.val = 38 ∨ (56 ≤ x.val ∧ x.val < 62)) (by intro x hx; omega))
    · change M3 (.inr (.inl 4)) (.inr (swB (swA 0))) = true
      have hA : swA 0 = qa := by simp [swA]
      rw [hA, hswB_fix qa (Or.inl (by omega))]
      exact hqa_hit
    · by_cases hq0_39 : q0.val < 39
      · have hq0_val : q0 = 36 ∨ q0 = 38 := by
          have : q0.val = 36 ∨ q0.val = 37 ∨ q0.val = 38 := by omega
          rcases this with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact (hq0_ne37 (Fin.ext h)).elim
          · exact Or.inr (Fin.ext h)
        rcases hq0_val with rfl | rfl
        · left; change M3 (.inr (.inl 4)) (.inr (εF 36)) = true; rwa [hεF_fix_out 36 (by decide)]
        · right; left; change M3 (.inr (.inl 4)) (.inr (εF 38)) = true; rwa [hεF_fix_out 38 (by decide)]
      · right; right
        change M3 (.inr (.inl 4)) (.inr (swB (swA 39))) = true
        rw [hswA_fix 39 (by decide)]
        have hB : swB 39 = q0 := by simp [swB, hq0_39]
        rwa [hB]

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
