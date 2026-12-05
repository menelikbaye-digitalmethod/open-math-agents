import OMAStatements.S_oeis_a259780
import Mathlib

-- The general transfer proof below is by harryxo (open-math-agents PR #127108).
-- We specialize it to width seven and certify the Hankel lower bound over F₃.

-- The transpose orbit count also appears in Theorem 5.2 of
-- https://arxiv.org/html/2609.23224v1.
noncomputable section

namespace OMA.P_oeis_a259776

open Finset
open Classical

-- Slot zero is the newest exposed vertex and slot k is the oldest.
-- The two sets have equal size because each edge matches one row and one column.
abbrev Slot (k : ℕ) := Fin (k + 1)

abbrev Frontier (k : ℕ) :=
  {s : Finset (Slot k) × Finset (Slot k) // s.1.card = s.2.card}

def transpose {k : ℕ} (s : Frontier k) : Frontier k :=
  ⟨s.val.swap, s.prop.symm⟩

theorem transpose_transpose {k : ℕ} (s : Frontier k) : transpose (transpose s) = s := by
  rfl

def empty (k : ℕ) : Frontier k := ⟨(∅, ∅), rfl⟩

def appendIf {α : Type*} [DecidableEq α] (s : Finset α) (x : α) (use : Bool) :
    Finset α :=
  if use then insert x s else s

theorem mem_appendIf {α : Type*} [DecidableEq α] {s : Finset α} {x y : α} {b : Bool} :
    x ∈ appendIf s y b ↔ x ∈ s ∨ (x = y ∧ b = true) := by
  cases b <;> simp [appendIf, or_comm]

-- The oldest exposed vertex must match the new vertex on the opposite side.
-- All surviving slots age by one. The new vertex is exposed when that match
-- was unnecessary.
def compulsoryPart {k : ℕ} (s t : Finset (Slot k)) : Finset (Slot k) :=
  appendIf ((s.erase (Fin.last k)).map (finRotate _).toEmbedding) 0
    (decide (Fin.last k ∉ t))

def undoPart {k : ℕ} (s t : Finset (Slot k)) : Finset (Slot k) :=
  appendIf ((s.erase 0).map (finRotate _).symm.toEmbedding) (Fin.last k)
    (decide ((0 : Slot k) ∉ t))

theorem mem_compulsoryPart {k : ℕ} (s t : Finset (Slot k)) (i : Slot k) :
    i ∈ compulsoryPart s t ↔
      (i ≠ 0 ∧ (finRotate _).symm i ∈ s) ∨ (i = 0 ∧ Fin.last k ∉ t) := by
  rw [compulsoryPart, mem_appendIf]
  have hlast : (finRotate (k+1)).symm (0 : Slot k) = Fin.last k :=
    (finRotate (k+1)).symm_apply_eq.mpr (finRotate_last).symm
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_erase, decide_eq_true_eq]
  have haux : (∃ a, (a ≠ Fin.last k ∧ a ∈ s) ∧ finRotate (k+1) a = i) ↔
      i ≠ 0 ∧ (finRotate (k+1)).symm i ∈ s := by
    constructor
    · rintro ⟨a, ⟨ha, hs⟩, rfl⟩
      refine ⟨?_, by simpa using hs⟩
      intro h
      apply ha
      exact (finRotate (k+1)).injective (h.trans finRotate_last.symm)
    · rintro ⟨hi, hs⟩
      refine ⟨_, ⟨?_, hs⟩, (finRotate (k+1)).apply_symm_apply i⟩
      intro h
      exact hi (by rw [← (finRotate (k+1)).apply_symm_apply i, h, finRotate_last])
  rw [haux]

theorem mem_undoPart {k : ℕ} (s t : Finset (Slot k)) (i : Slot k) :
    i ∈ undoPart s t ↔
      (i ≠ Fin.last k ∧ finRotate _ i ∈ s) ∨ (i = Fin.last k ∧ (0 : Slot k) ∉ t) := by
  rw [undoPart, mem_appendIf]
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_erase, decide_eq_true_eq]
  have haux : (∃ a, (a ≠ 0 ∧ a ∈ s) ∧ (finRotate (k+1)).symm a = i) ↔
      i ≠ Fin.last k ∧ finRotate (k+1) i ∈ s := by
    constructor
    · rintro ⟨a, ⟨ha, hs⟩, rfl⟩
      constructor
      · intro h
        apply ha
        rw [← (finRotate (k+1)).apply_symm_apply a, h, finRotate_last]
      · simpa using hs
    · rintro ⟨hi, hs⟩
      refine ⟨_, ⟨?_, hs⟩, (finRotate (k+1)).symm_apply_apply i⟩
      intro h
      exact hi ((finRotate (k+1)).injective (h.trans finRotate_last.symm))
  rw [haux]

theorem card_compulsoryPart {k : ℕ} (s t : Finset (Slot k)) :
    (compulsoryPart s t).card =
      s.card + (if Fin.last k ∈ t then 0 else 1) - (if Fin.last k ∈ s then 1 else 0) := by
  have hz : (0 : Slot k) ∉ (s.erase (Fin.last k)).map (finRotate _).toEmbedding := by
    simp only [mem_map, Equiv.toEmbedding_apply, mem_erase]
    rintro ⟨i, ⟨hi, _⟩, h⟩
    exact hi ((finRotate (k+1)).injective (h.trans finRotate_last.symm))
  rw [compulsoryPart]
  by_cases ht : Fin.last k ∈ t
  · simp only [ht, not_true_eq_false, decide_false, appendIf, Bool.false_eq_true, ↓reduceIte,
      if_true, add_zero, card_map]
    by_cases hs : Fin.last k ∈ s <;> simp [hs, card_erase_of_mem, erase_eq_of_notMem]
  · simp only [ht, not_false_eq_true, decide_true, appendIf, ↓reduceIte, if_false]
    rw [card_insert_of_notMem hz, card_map]
    by_cases hs : Fin.last k ∈ s
    · have hc := card_pos.mpr ⟨_, hs⟩
      rw [card_erase_of_mem hs, if_pos hs]
      omega
    · rw [erase_eq_of_notMem hs, if_neg hs, Nat.sub_zero]

theorem card_undoPart {k : ℕ} (s t : Finset (Slot k)) :
    (undoPart s t).card =
      s.card + (if (0 : Slot k) ∈ t then 0 else 1) - (if (0 : Slot k) ∈ s then 1 else 0) := by
  have hz : Fin.last k ∉ (s.erase 0).map (finRotate _).symm.toEmbedding := by
    simp only [mem_map, Equiv.toEmbedding_apply, mem_erase]
    rintro ⟨i, ⟨hi, _⟩, h⟩
    apply hi
    rw [← (finRotate (k+1)).apply_symm_apply i, h, finRotate_last]
  rw [undoPart]
  by_cases ht : (0 : Slot k) ∈ t
  · simp only [ht, not_true_eq_false, decide_false, appendIf, Bool.false_eq_true, ↓reduceIte,
      if_true, add_zero, card_map]
    by_cases hs : (0 : Slot k) ∈ s <;> simp [hs, card_erase_of_mem, erase_eq_of_notMem]
  · simp only [ht, not_false_eq_true, decide_true, appendIf, ↓reduceIte, if_false]
    rw [card_insert_of_notMem hz, card_map]
    by_cases hs : (0 : Slot k) ∈ s
    · have hc := card_pos.mpr ⟨_, hs⟩
      rw [card_erase_of_mem hs, if_pos hs]
      omega
    · rw [erase_eq_of_notMem hs, if_neg hs, Nat.sub_zero]

def compulsory {k : ℕ} (s : Frontier k) : Frontier k :=
  ⟨(compulsoryPart s.val.1 s.val.2, compulsoryPart s.val.2 s.val.1), by
    rw [card_compulsoryPart, card_compulsoryPart]
    have hs := s.prop
    split_ifs <;> omega⟩

def undo {k : ℕ} (s : Frontier k) : Frontier k :=
  ⟨(undoPart s.val.1 s.val.2, undoPart s.val.2 s.val.1), by
    rw [card_undoPart, card_undoPart]
    have hs := s.prop
    split_ifs <;> omega⟩

theorem undo_compulsoryPart {k : ℕ} (s t : Finset (Slot k)) :
    undoPart (compulsoryPart s t) (compulsoryPart t s) = s := by
  ext i
  rw [mem_undoPart, mem_compulsoryPart, mem_compulsoryPart]
  have hi : finRotate (k+1) i = 0 ↔ i = Fin.last k := by
    rw [← finRotate_last (n := k)]
    exact (finRotate (k+1)).injective.eq_iff
  by_cases hh : i = Fin.last k
  · subst i
    simp only [finRotate_last]
    tauto
  · have hzero : finRotate (k+1) i ≠ 0 := fun h => hh (hi.mp h)
    simp only [Equiv.symm_apply_apply]
    tauto

theorem compulsory_undoPart {k : ℕ} (s t : Finset (Slot k)) :
    compulsoryPart (undoPart s t) (undoPart t s) = s := by
  ext i
  rw [mem_compulsoryPart, mem_undoPart, mem_undoPart]
  have hi : (finRotate (k+1)).symm i = Fin.last k ↔ i = 0 := by
    rw [Equiv.symm_apply_eq, finRotate_last]
  by_cases hh : i = 0
  · have he := hi.mpr hh
    subst i
    simp only [he, finRotate_last]
    tauto
  · have hlast : (finRotate (k+1)).symm i ≠ Fin.last k := fun h => hh (hi.mp h)
    simp only [Equiv.apply_symm_apply]
    tauto

def compulsoryEquiv (k : ℕ) : Equiv.Perm (Frontier k) where
  toFun := compulsory
  invFun := undo
  left_inv s := Subtype.ext (Prod.ext (undo_compulsoryPart _ _) (undo_compulsoryPart _ _))
  right_inv s := Subtype.ext (Prod.ext (compulsory_undoPart _ _) (compulsory_undoPart _ _))

theorem transpose_compulsory {k : ℕ} (s : Frontier k) :
    transpose (compulsory s) = compulsory (transpose s) := by
  rfl

def validPart {k : ℕ} (s t : Finset (Slot k)) : Option (Slot k) → Prop
  | none => True
  | some i => i ≠ 0 ∧ i ∈ s ∧ (0 : Slot k) ∈ t

def eraseChosen {k : ℕ} (s : Finset (Slot k)) : Option (Slot k) → Finset (Slot k)
  | none => s
  | some i => s.erase i

def consume {k : ℕ} (s : Finset (Slot k)) (r c : Option (Slot k)) : Finset (Slot k) :=
  eraseChosen (eraseChosen s r) (c.map fun _ => 0)

theorem card_consume {k : ℕ} {s t : Finset (Slot k)} {r c : Option (Slot k)}
    (hr : validPart s t r) (hc : validPart t s c) :
    (consume s r c).card =
      s.card - ((if r.isSome then 1 else 0) + (if c.isSome then 1 else 0)) := by
  cases r <;> cases c <;> simp [consume, eraseChosen, validPart] at *
  · rw [card_erase_of_mem hc.2.2]
  · rw [card_erase_of_mem hr.2.1]
  · rename_i i j
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hr.1, hc.2.2⟩),
      card_erase_of_mem hr.2.1]
    omega

abbrev Moves {k : ℕ} (s : Frontier k) :=
  {rc : Option (Slot k) × Option (Slot k) //
    validPart s.val.1 s.val.2 rc.1 ∧ validPart s.val.2 s.val.1 rc.2}

def applyMove {k : ℕ} (s : Frontier k) (m : Moves s) : Frontier k :=
  ⟨(consume s.val.1 m.val.1 m.val.2, consume s.val.2 m.val.2 m.val.1), by
    rw [card_consume m.prop.1 m.prop.2, card_consume m.prop.2 m.prop.1, s.prop, add_comm]⟩

def noMove {k : ℕ} (s : Frontier k) : Moves s := ⟨(none, none), trivial, trivial⟩

theorem apply_noMove {k : ℕ} (s : Frontier k) : applyMove s (noMove s) = s := rfl

theorem move_decreases {k : ℕ} {s : Frontier k} {m : Moves s} (hm : m ≠ noMove s) :
    (applyMove s m).val.1.card < s.val.1.card := by
  change (consume s.val.1 m.val.1 m.val.2).card < s.val.1.card
  rw [card_consume m.prop.1 m.prop.2]
  obtain ⟨⟨r, c⟩, hr, hc⟩ := m
  cases r with
  | none =>
    cases c with
    | none => exact (hm rfl).elim
    | some j =>
      have hp : 0 < s.val.1.card := card_pos.mpr ⟨0, hc.2.2⟩
      change s.val.1.card - 1 < s.val.1.card
      omega
  | some i =>
    have hp : 0 < s.val.1.card := card_pos.mpr ⟨i, hr.2.1⟩
    cases c
    · change s.val.1.card - 1 < s.val.1.card
      omega
    · change s.val.1.card - 2 < s.val.1.card
      omega

def transposeMove {k : ℕ} {s : Frontier k} (m : Moves s) : Moves (transpose s) :=
  ⟨m.val.swap, m.prop.2, m.prop.1⟩

theorem transpose_applyMove {k : ℕ} {s : Frontier k} (m : Moves s) :
    transpose (applyMove s m) = applyMove (transpose s) (transposeMove m) := rfl


noncomputable def code {k : ℕ} (s : Finset (Slot k)) : ℕ :=
  (Fintype.equivFin (Finset (Slot k)) s).val

theorem code_injective (k : ℕ) : Function.Injective (code (k := k)) := by
  intro s t h
  apply (Fintype.equivFin (Finset (Slot k))).injective
  exact Fin.ext h

abbrev Symmetric (k : ℕ) :=
  {s : Frontier k // code s.val.1 ≤ code s.val.2}

noncomputable def canonical {k : ℕ} (s : Frontier k) : Symmetric k :=
  if h : code s.val.1 ≤ code s.val.2 then ⟨s, h⟩
  else ⟨transpose s, Nat.le_of_lt (Nat.lt_of_not_ge h)⟩

theorem canonical_val {k : ℕ} (s : Frontier k) :
    (canonical s).val = s ∨ (canonical s).val = transpose s := by
  unfold canonical
  split <;> simp

theorem canonical_self {k : ℕ} (s : Symmetric k) : canonical s.val = s := by
  simp [canonical, s.prop]

theorem canonical_transpose {k : ℕ} (s : Frontier k) :
    canonical (transpose s) = canonical s := by
  by_cases h₁ : code s.val.1 < code s.val.2
  · simp [canonical, transpose, h₁.le, not_le_of_gt h₁]
  · by_cases h₂ : code s.val.2 < code s.val.1
    · simp [canonical, transpose, h₂.le, not_le_of_gt h₂]
    · have he : s.val.1 = s.val.2 := code_injective k (by omega)
      congr 1
      apply Subtype.ext
      exact Prod.ext he.symm he

theorem canonical_compulsory {k : ℕ} (s : Frontier k) :
    canonical (compulsory (canonical s).val) = canonical (compulsory s) := by
  rcases canonical_val s with h | h
  · rw [h]
  · rw [h, ← transpose_compulsory, canonical_transpose]

theorem canonical_undo {k : ℕ} (s : Frontier k) :
    canonical (undo (canonical s).val) = canonical (undo s) := by
  rcases canonical_val s with h | h
  · rw [h]
  · rw [h]
    have he : undo (transpose s) = transpose (undo s) := rfl
    rw [he, canonical_transpose]

noncomputable def compulsorySym (k : ℕ) : Equiv.Perm (Symmetric k) where
  toFun s := canonical (compulsory s.val)
  invFun s := canonical (undo s.val)
  left_inv s := by
    change canonical (undo (canonical (compulsory s.val)).val) = s
    rw [canonical_undo]
    change canonical ((compulsoryEquiv k).symm ((compulsoryEquiv k) s.val)) = s
    rw [Equiv.symm_apply_apply, canonical_self]
  right_inv s := by
    change canonical (compulsory (canonical (undo s.val)).val) = s
    rw [canonical_compulsory]
    change canonical ((compulsoryEquiv k) ((compulsoryEquiv k).symm s.val)) = s
    rw [Equiv.apply_symm_apply, canonical_self]

noncomputable def moveMatrix (k : ℕ) : Matrix (Symmetric k) (Symmetric k) ℤ :=
  fun s t => ((univ.filter fun m : Moves s.val => canonical (applyMove s.val m) = t).card : ℤ)

theorem moveMatrix_diag (k : ℕ) (s : Symmetric k) : moveMatrix k s s = 1 := by
  have he : (univ.filter fun m : Moves s.val => canonical (applyMove s.val m) = s) =
      {noMove s.val} := by
    ext m
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      by_contra hne
      have hlt := move_decreases hne
      rcases canonical_val (applyMove s.val m) with hv | hv
      · rw [h] at hv
        rw [← hv] at hlt
        exact Nat.lt_irrefl _ hlt
      · rw [h] at hv
        have hc : s.val.val.1.card = (applyMove s.val m).val.2.card :=
          congrArg (fun x : Frontier k => x.val.1.card) hv
        rw [(applyMove s.val m).prop, ← hc] at hlt
        exact Nat.lt_irrefl _ hlt
    · rintro rfl
      rw [apply_noMove, canonical_self]
  simp [moveMatrix, he]

theorem moveMatrix_zero_of_not_lt (k : ℕ) (s t : Symmetric k) (hne : s ≠ t)
    (hsize : ¬ t.val.val.1.card < s.val.val.1.card) : moveMatrix k s t = 0 := by
  unfold moveMatrix
  have he : (univ.filter fun m : Moves s.val => canonical (applyMove s.val m) = t) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    have heq := (mem_filter.mp hm).2
    have hnm : m ≠ noMove s.val := by
      rintro rfl
      simp [apply_noMove, canonical_self] at heq
      exact hne heq
    have hlt := move_decreases hnm
    rcases canonical_val (applyMove s.val m) with hv | hv
    · rw [heq] at hv
      rw [← hv] at hlt
      exact hsize hlt
    · rw [heq] at hv
      have hc : t.val.val.1.card = (applyMove s.val m).val.2.card :=
        congrArg (fun x : Frontier k => x.val.1.card) hv
      rw [(applyMove s.val m).prop, ← hc] at hlt
      exact hsize hlt
  rw [he]
  simp

-- Compulsory matches permute the states. Every extra match removes a vertex
-- from each exposed set, so the matrix for the remaining choices has determinant one.
noncomputable def transition (k : ℕ) : Matrix (Symmetric k) (Symmetric k) ℤ :=
  (moveMatrix k).submatrix (compulsorySym k) id

theorem det_of_decreasing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (size : ι → ℕ) (hd : ∀ i, M i i = 1)
    (hz : ∀ i j, i ≠ j → ¬ size j < size i → M i j = 0) : M.det = 1 := by
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [hd]
  · intro p _ hp
    suffices hprod : (∏ i, M (p i) i) = 0 by rw [hprod, mul_zero]
    by_contra hprod
    have hstep (i : ι) : size i ≤ size (p i) := by
      by_cases h : p i = i
      · simp [h]
      · by_contra hn
        exact hprod (Finset.prod_eq_zero (mem_univ i) (hz _ _ h (by omega)))
    have heq : (∑ i, size (p i)) = ∑ i, size i := by
      exact Fintype.sum_equiv p _ _ (fun _ => rfl)
    have hfix (i : ι) : p i = i := by
      by_contra h
      have hlt : size i < size (p i) := by
        by_contra hn
        exact hprod (Finset.prod_eq_zero (mem_univ i) (hz _ _ h hn))
      have hs := Finset.sum_lt_sum (fun j (_ : j ∈ (univ : Finset ι)) => hstep j)
        ⟨i, mem_univ _, hlt⟩
      omega
    exact hp (Equiv.ext hfix)
  · simp

theorem transition_det_ne_zero (k : ℕ) : (transition k).det ≠ 0 := by
  have h := det_of_decreasing (moveMatrix k) (fun s => s.val.val.1.card)
    (moveMatrix_diag k) (moveMatrix_zero_of_not_lt k)
  rw [transition, Matrix.det_permute, h, mul_one]
  exact Units.ne_zero _

theorem matrix_sequence_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) (u v : ι) :
    ∃ c : Fin (Fintype.card ι) → ℤ,
      (∃ hd : 0 < Fintype.card ι, c ⟨0, hd⟩ ≠ 0) ∧
      ∀ n : ℕ, (M ^ (n + Fintype.card ι)) u v =
        ∑ j : Fin (Fintype.card ι), c j * (M ^ (n + j.1)) u v := by
  classical
  let d := Fintype.card ι
  let P := M.charpoly
  have hp : P.natDegree = d := Matrix.charpoly_natDegree_eq_dim M
  have hl : P.coeff d = 1 := by rw [← hp, M.charpoly_monic.coeff_natDegree]
  have hc₀ : P.coeff 0 ≠ 0 := by
    intro h
    apply hM
    rw [Matrix.det_eq_sign_charpoly_coeff, show M.charpoly.coeff 0 = 0 from h, mul_zero]
  refine ⟨fun j => -P.coeff j.val, ⟨Fintype.card_pos_iff.mpr ⟨u⟩, neg_ne_zero.mpr hc₀⟩, ?_⟩
  intro n
  have h := Matrix.aeval_self_charpoly M
  change Polynomial.aeval M P = 0 at h
  rw [Polynomial.aeval_eq_sum_range, hp, Finset.sum_range_succ, hl, one_smul] at h
  have hm := congrArg (fun A : Matrix ι ι ℤ => (M ^ n * A) u v) h
  simp only [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, ← pow_add, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_zero, Matrix.zero_apply] at hm
  change (M ^ (n+d)) u v = ∑ j : Fin d, -P.coeff j.val * (M ^ (n+j.val)) u v
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => -P.coeff j * (M ^ (n+j)) u v)]
  simp only [neg_mul, Finset.sum_neg_distrib]
  omega


def frontierEquiv (k : ℕ) :
    Frontier k ≃ {s : Finset (Slot k ⊕ Slot k) // s.card = k+1} where
  toFun s := ⟨s.val.1.disjSum s.val.2ᶜ, by
    rw [card_disjSum, card_compl, Fintype.card_fin, s.prop]
    have h := card_le_univ (s := s.val.2)
    simp only [Fintype.card_fin] at h
    omega⟩
  invFun s := ⟨(s.val.toLeft, s.val.toRightᶜ), by
    have h : s.val.toLeft.card + s.val.toRight.card = k+1 := s.val.card_toLeft_add_card_toRight.trans s.prop
    simp only [card_compl, Fintype.card_fin]
    omega⟩
  left_inv s := by
    apply Subtype.ext
    exact Prod.ext (by simp) (by simp)
  right_inv s := by
    apply Subtype.ext
    simp [toLeft_disjSum_toRight]

theorem card_frontier (k : ℕ) : Fintype.card (Frontier k) = (2*(k+1)).choose (k+1) := by
  rw [Fintype.card_congr (frontierEquiv k)]
  let SS := (univ : Finset (Slot k ⊕ Slot k)).powersetCard (k+1)
  have he : ∀ s : Finset (Slot k ⊕ Slot k), s ∈ SS ↔ s.card = k+1 := by simp [SS]
  rw [Fintype.card_of_subtype SS he]
  simp [SS, card_powersetCard, Fintype.card_sum, two_mul]

abbrev StrictFrontier (k : ℕ) := {s : Frontier k // code s.val.1 < code s.val.2}
abbrev EqualFrontier (k : ℕ) := {s : Frontier k // code s.val.1 = code s.val.2}
abbrev ReverseFrontier (k : ℕ) := {s : Frontier k // ¬ code s.val.1 ≤ code s.val.2}

def reverseEquiv (k : ℕ) : ReverseFrontier k ≃ StrictFrontier k where
  toFun s := ⟨transpose s.val, Nat.lt_of_not_ge s.prop⟩
  invFun s := ⟨transpose s.val, not_le_of_gt s.prop⟩
  left_inv s := Subtype.ext (transpose_transpose s.val)
  right_inv s := Subtype.ext (transpose_transpose s.val)

def equalEquiv (k : ℕ) : EqualFrontier k ≃ Finset (Slot k) where
  toFun s := s.val.val.1
  invFun s := ⟨⟨(s,s),rfl⟩,rfl⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (code_injective k s.prop)
  right_inv _ := rfl

noncomputable def splitSymmetric (k : ℕ) : Symmetric k ≃ StrictFrontier k ⊕ EqualFrontier k where
  toFun s := if h : code s.val.val.1 < code s.val.val.2 then .inl ⟨s.val, h⟩
    else .inr ⟨s.val, Nat.le_antisymm s.prop (Nat.le_of_not_gt h)⟩
  invFun s := s.elim (fun t => ⟨t.val, t.prop.le⟩) (fun t => ⟨t.val, t.prop.le⟩)
  left_inv s := by
    dsimp only
    split <;> rfl
  right_inv s := by
    cases s with
    | inl s => simp [s.prop]
    | inr s => simp [s.prop]

-- Transposition fixes the states with equal row and column subsets.
theorem card_symmetric (k : ℕ) :
    Fintype.card (Symmetric k) = ((2*(k+1)).choose (k+1) + 2^(k+1))/2 := by
  have htotal : Fintype.card (StrictFrontier k) + Fintype.card (Symmetric k) =
      (2*(k+1)).choose (k+1) := by
    rw [← Fintype.card_congr (reverseEquiv k), add_comm,
      ← Fintype.card_sum]
    rw [Fintype.card_congr (Equiv.sumCompl (fun s : Frontier k => code s.val.1 ≤ code s.val.2))]
    exact card_frontier k
  have hparts : Fintype.card (Symmetric k) = Fintype.card (StrictFrontier k) + 2^(k+1) := by
    rw [Fintype.card_congr (splitSymmetric k), Fintype.card_sum, Fintype.card_congr (equalEquiv k)]
    simp [Fintype.card_finset]
  omega


def selectedOK {k : ℕ} (s : Finset (Slot k)) (m : Option (Slot k)) : Prop :=
  (∀ i, m = some i → i ∈ s) ∧ (Fin.last k ∈ s → m = some (Fin.last k))

def dropMandatory {k : ℕ} : Option (Slot k) → Option (Slot k)
  | none => none
  | some i => if i = Fin.last k then none else some (finRotate (k+1) i)

def restoreMandatory {k : ℕ} (s : Finset (Slot k)) (m : Option (Slot k)) : Option (Slot k) :=
  if Fin.last k ∈ s then some (Fin.last k) else m.map (finRotate (k+1)).symm

theorem zero_mem_compulsory {k : ℕ} (s t : Finset (Slot k)) :
    0 ∈ compulsoryPart s t ↔ Fin.last k ∉ t := by
  rw [mem_compulsoryPart]
  tauto

theorem last_of_rot_zero {k : ℕ} (i : Slot k) :
    finRotate (k+1) i = 0 ↔ i = Fin.last k := by
  rw [← finRotate_last (n := k)]
  exact (finRotate (k+1)).injective.eq_iff

def selectedEquiv {k : ℕ} (s t : Finset (Slot k)) :
    {m // selectedOK s m} ≃ {m // validPart (compulsoryPart s t) (compulsoryPart t s) m} where
  toFun m := ⟨dropMandatory m.val, by
    by_cases h : Fin.last k ∈ s
    · rw [m.prop.2 h]
      simp [dropMandatory, validPart]
    · obtain ⟨m, hm⟩ := m
      cases m with
      | none => trivial
      | some i =>
        have hi := hm.1 i rfl
        have hne : i ≠ Fin.last k := by rintro rfl; contradiction
        have hx : finRotate (k+1) i ≠ 0 := (last_of_rot_zero i).not.mpr hne
        have he : dropMandatory (some i) = some (finRotate (k+1) i) := by
          simp [dropMandatory, hne]
        rw [he, validPart]
        exact ⟨hx, (mem_compulsoryPart _ _ _).mpr
          (Or.inl ⟨hx, by simpa only [Equiv.symm_apply_apply] using hi⟩),
          (zero_mem_compulsory _ _).mpr h⟩⟩
  invFun m := ⟨restoreMandatory s m.val, by
    by_cases h : Fin.last k ∈ s
    · simp [restoreMandatory, selectedOK, h]
    · obtain ⟨m, hm⟩ := m
      cases m with
      | none => simp [restoreMandatory, selectedOK, h]
      | some i =>
        have hi := (mem_compulsoryPart _ _ _).mp hm.2.1
        have hzero : i ≠ 0 := hm.1
        have hs : (finRotate (k+1)).symm i ∈ s := by tauto
        simpa [restoreMandatory, selectedOK, h] using hs⟩
  left_inv m := by
    apply Subtype.ext
    change restoreMandatory s (dropMandatory m.val) = m.val
    by_cases h : Fin.last k ∈ s
    · simp [restoreMandatory, h, m.prop.2 h]
    · obtain ⟨m, hm⟩ := m
      cases m with
      | none => simp [restoreMandatory, dropMandatory, h]
      | some i =>
        have hi := hm.1 i rfl
        have hne : i ≠ Fin.last k := by rintro rfl; contradiction
        simp [restoreMandatory, dropMandatory, h, hne, Equiv.symm_apply_apply]
  right_inv m := by
    apply Subtype.ext
    change dropMandatory (restoreMandatory s m.val) = m.val
    obtain ⟨m, hm⟩ := m
    cases m with
    | none =>
      by_cases h : Fin.last k ∈ s <;> simp [restoreMandatory, dropMandatory, h]
    | some i =>
      have hn : Fin.last k ∉ s := (zero_mem_compulsory _ _).mp hm.2.2
      have hne : (finRotate (k+1)).symm i ≠ Fin.last k := by
        intro he
        have hi : i = 0 := by rw [← (finRotate (k+1)).apply_symm_apply i, he, finRotate_last]
        exact hm.1 hi
      rw [restoreMandatory, if_neg hn]
      change (if (finRotate (k+1)).symm i = Fin.last k then none
        else some (finRotate (k+1) ((finRotate (k+1)).symm i))) = some i
      rw [if_neg hne, Equiv.apply_symm_apply]

abbrev Picks {k : ℕ} (s : Frontier k) :=
  {m : Option (Slot k) // selectedOK s.val.1 m} ×
  {m : Option (Slot k) // selectedOK s.val.2 m}

def picksEquiv {k : ℕ} (s : Frontier k) : Picks s ≃ Moves (compulsory s) :=
  ((selectedEquiv s.val.1 s.val.2).prodCongr (selectedEquiv s.val.2 s.val.1)).trans
    { toFun := fun m => ⟨(m.1.val,m.2.val),m.1.prop,m.2.prop⟩
      invFun := fun m => (⟨m.val.1,m.prop.1⟩,⟨m.val.2,m.prop.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

abbrev SquareEdge := ℤ × ℤ

def oldCoordinate {k : ℕ} (i : Slot k) : ℤ := -(i.val : ℤ) - 1

def oldEmbedding (k : ℕ) : Slot k ↪ ℤ :=
  ⟨oldCoordinate, fun i j h => Fin.ext (by unfold oldCoordinate at h; omega)⟩

-- Negative coordinates label the exposed vertices already passed by the cut.
-- Nonnegative coordinates label the vertices still to be processed.
def vertices {k : ℕ} (s : Finset (Slot k)) (n : ℕ) : Finset ℤ :=
  s.map (oldEmbedding k) ∪ Ico 0 (n : ℤ)

theorem mem_vertices {k : ℕ} (s : Finset (Slot k)) (n : ℕ) (i : ℤ) :
    i ∈ vertices s n ↔ (∃ j ∈ s, oldCoordinate j = i) ∨ 0 ≤ i ∧ i < n := by
  simp [vertices, oldEmbedding]
  rfl

def edgeAllowed (k : ℕ) (e : SquareEdge) : Prop :=
  e.1 ≠ e.2 ∧ e.1 ≤ e.2 + k + 1 ∧ e.2 ≤ e.1 + k + 1 ∧ (0 ≤ e.1 ∨ 0 ≤ e.2)

def Matching (L R : Finset ℤ) (ok : SquareEdge → Prop) (E : Finset SquareEdge) : Prop :=
  E.image Prod.fst = L ∧ E.image Prod.snd = R ∧
    (E : Set SquareEdge).InjOn Prod.fst ∧ (E : Set SquareEdge).InjOn Prod.snd ∧
    ∀ e ∈ E, ok e

abbrev Completion {k : ℕ} (s : Frontier k) (n : ℕ) :=
  {E : Finset SquareEdge // Matching (vertices s.val.1 n) (vertices s.val.2 n) (edgeAllowed k) E}

noncomputable instance {k : ℕ} (s : Frontier k) (n : ℕ) : Fintype (Completion s n) :=
  Fintype.ofInjective
    (fun (E : Completion s n) =>
      (⟨E.val, mem_powerset.mpr (by
        intro e he
        have hL := mem_image_of_mem Prod.fst he
        have hR := mem_image_of_mem Prod.snd he
        rw [E.prop.1] at hL
        rw [E.prop.2.1] at hR
        exact mem_product.mpr ⟨hL,hR⟩)⟩ :
        ((vertices s.val.1 n ×ˢ vertices s.val.2 n).powerset : Finset (Finset SquareEdge))))
    (fun _ _ h => Subtype.ext (congrArg
      (fun T : ((vertices s.val.1 n ×ˢ vertices s.val.2 n).powerset : Finset (Finset SquareEdge)) =>
        T.val) h))

def leftEdge {k : ℕ} (i : Slot k) : SquareEdge := (oldCoordinate i, 0)

def rightEdge {k : ℕ} (i : Slot k) : SquareEdge := (0, oldCoordinate i)

def pickedEdges {k : ℕ} {s : Frontier k} (m : Picks s) : Finset SquareEdge :=
  ((m.1.val.map leftEdge).toFinset) ∪ ((m.2.val.map rightEdge).toFinset)

def recent (e : SquareEdge) : Prop := e.1 ≤ 0 ∧ e.2 ≤ 0

theorem mem_pickedEdges {k : ℕ} {s : Frontier k} (m : Picks s) (e : SquareEdge) :
    e ∈ pickedEdges m ↔
      (∃ i, m.1.val = some i ∧ e = leftEdge i) ∨
      (∃ j, m.2.val = some j ∧ e = rightEdge j) := by
  unfold pickedEdges
  cases hr : m.1.val <;> cases hc : m.2.val <;> simp [hr,hc]

theorem pickedEdges_good {k : ℕ} {s : Frontier k} (m : Picks s) (n : ℕ) :
    Matching ((pickedEdges m).image Prod.fst) ((pickedEdges m).image Prod.snd)
      (fun e => edgeAllowed k e ∧ recent e ∧
        e.1 ∈ vertices s.val.1 (n+1) ∧ e.2 ∈ vertices s.val.2 (n+1)) (pickedEdges m) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro a ha b hb h
    obtain ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ := (mem_pickedEdges m a).mp ha <;>
      obtain ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ := (mem_pickedEdges m b).mp hb
    · exact Prod.ext h rfl
    · unfold leftEdge rightEdge oldCoordinate at h
      simp only [Prod.fst] at h
      omega
    · unfold leftEdge rightEdge oldCoordinate at h
      simp only [Prod.fst] at h
      omega
    · have : i = j := Option.some.inj (hi.symm.trans hj)
      subst j
      rfl
  · intro a ha b hb h
    obtain ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ := (mem_pickedEdges m a).mp ha <;>
      obtain ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ := (mem_pickedEdges m b).mp hb
    · have : i = j := Option.some.inj (hi.symm.trans hj)
      subst j
      rfl
    · unfold leftEdge rightEdge oldCoordinate at h
      simp only [Prod.snd] at h
      omega
    · unfold leftEdge rightEdge oldCoordinate at h
      simp only [Prod.snd] at h
      omega
    · exact Prod.ext rfl h
  · intro e he
    rw [mem_pickedEdges] at he
    obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := he
    · refine ⟨?_,?_, (mem_vertices _ _ _).mpr (Or.inl ⟨i,m.1.prop.1 i hi,rfl⟩),
        (mem_vertices _ _ (0 : ℤ)).mpr (Or.inr ⟨by omega, by omega⟩)⟩ <;>
        simp [edgeAllowed, recent, leftEdge, oldCoordinate] <;> omega
    · refine ⟨?_,?_, (mem_vertices _ _ (0 : ℤ)).mpr (Or.inr ⟨by omega, by omega⟩),
        (mem_vertices _ _ _).mpr (Or.inl ⟨i,m.2.prop.1 i hi,rfl⟩)⟩ <;>
        simp [edgeAllowed, recent, rightEdge, oldCoordinate] <;> omega


theorem recent_cases {k n : ℕ} {s : Frontier k} (E : Completion s (n+1))
    {e : SquareEdge} (he : e ∈ E.val) (hr : recent e) :
    (∃ i ∈ s.val.1, e = leftEdge i) ∨ (∃ i ∈ s.val.2, e = rightEdge i) := by
  have hL := mem_image_of_mem Prod.fst he
  have hR := mem_image_of_mem Prod.snd he
  rw [E.prop.1, mem_vertices] at hL
  rw [E.prop.2.1, mem_vertices] at hR
  rcases E.prop.2.2.2.2 e he with ⟨hne, _, _, hsgn⟩
  have hcoord : ∀ i : Slot k, oldCoordinate i < 0 := fun i => by unfold oldCoordinate; omega
  unfold recent at hr
  rcases hL with ⟨i,hi,hei⟩|⟨hi,_⟩ <;> rcases hR with ⟨j,hj,hej⟩|⟨hj,_⟩
  · have h1 := hcoord i
    have h2 := hcoord j
    omega
  · exact Or.inl ⟨i, hi, Prod.ext hei.symm (by omega : e.2 = 0)⟩
  · exact Or.inr ⟨j, hj, Prod.ext (by omega : e.1 = 0) hej.symm⟩
  · apply False.elim
    exact hne (by omega)

theorem last_left_picked {k n : ℕ} {s : Frontier k} (E : Completion s (n+1))
    (h : Fin.last k ∈ s.val.1) : leftEdge (Fin.last k) ∈ E.val := by
  have hmem : oldCoordinate (Fin.last k) ∈ vertices s.val.1 (n+1) :=
    (mem_vertices _ _ _).mpr (Or.inl ⟨_, h, rfl⟩)
  rw [← E.prop.1] at hmem
  obtain ⟨e, he, hcoord⟩ := mem_image.mp hmem
  obtain ⟨_, _, hdist, hsign⟩ := E.prop.2.2.2.2 e he
  have hr : e.2 = 0 := by
    unfold oldCoordinate at hcoord
    simp only [Fin.val_last] at hcoord
    omega
  have heq : e = leftEdge (Fin.last k) := Prod.ext hcoord hr
  exact heq ▸ he

theorem last_right_picked {k n : ℕ} {s : Frontier k} (E : Completion s (n+1))
    (h : Fin.last k ∈ s.val.2) : rightEdge (Fin.last k) ∈ E.val := by
  have hmem : oldCoordinate (Fin.last k) ∈ vertices s.val.2 (n+1) :=
    (mem_vertices _ _ _).mpr (Or.inl ⟨_, h, rfl⟩)
  rw [← E.prop.2.1] at hmem
  obtain ⟨e, he, hcoord⟩ := mem_image.mp hmem
  obtain ⟨_, hdist, _, hsign⟩ := E.prop.2.2.2.2 e he
  have hr : e.1 = 0 := by
    unfold oldCoordinate at hcoord
    simp only [Fin.val_last] at hcoord
    omega
  have heq : e = rightEdge (Fin.last k) := Prod.ext hr hcoord
  exact heq ▸ he

noncomputable def chooseOption {α : Type*} (P : α → Prop) : Option α :=
  if h : ∃ x, P x then some h.choose else none

theorem chooseOption_iff {α : Type*} (P : α → Prop) (huniq : ∀ x y, P x → P y → x = y)
    (x : α) : chooseOption P = some x ↔ P x := by
  unfold chooseOption
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hx => huniq _ _ h.choose_spec hx⟩
  · rename_i h
    exact ⟨by simp, fun hx => (h ⟨x,hx⟩).elim⟩

noncomputable def readPicks {k n : ℕ} {s : Frontier k} (E : Completion s (n+1)) : Picks s := by
  have hl (i j : Slot k) (hi : leftEdge i ∈ E.val) (hj : leftEdge j ∈ E.val) : i = j :=
    (oldEmbedding k).injective
      (congrArg Prod.fst (E.prop.2.2.2.1 hi hj rfl))
  have hr (i j : Slot k) (hi : rightEdge i ∈ E.val) (hj : rightEdge j ∈ E.val) : i = j :=
    (oldEmbedding k).injective
      (congrArg Prod.snd (E.prop.2.2.1 hi hj rfl))
  refine (⟨chooseOption (fun i => leftEdge i ∈ E.val),?_,?_⟩,
          ⟨chooseOption (fun i => rightEdge i ∈ E.val),?_,?_⟩)
  · intro i hi
    have he := (chooseOption_iff _ hl _).mp hi
    have hrow := mem_image_of_mem Prod.fst he
    rw [E.prop.1, mem_vertices] at hrow
    rcases hrow with ⟨j,hj,hji⟩|⟨h,_⟩
    · exact (show j = i from (oldEmbedding k).injective hji) ▸ hj
    · unfold leftEdge oldCoordinate at h
      simp only [Prod.fst] at h
      omega
  · intro h
    exact (chooseOption_iff _ hl _).mpr (last_left_picked E h)
  · intro i hi
    have he := (chooseOption_iff _ hr _).mp hi
    have hcol := mem_image_of_mem Prod.snd he
    rw [E.prop.2.1, mem_vertices] at hcol
    rcases hcol with ⟨j,hj,hji⟩|⟨h,_⟩
    · exact (show j = i from (oldEmbedding k).injective hji) ▸ hj
    · unfold rightEdge oldCoordinate at h
      simp only [Prod.snd] at h
      omega
  · intro h
    exact (chooseOption_iff _ hr _).mpr (last_right_picked E h)

theorem readPicks_edges {k n : ℕ} {s : Frontier k} (E : Completion s (n+1)) :
    pickedEdges (readPicks E) = E.val.filter recent := by
  have hl (i j : Slot k) (hi : leftEdge i ∈ E.val) (hj : leftEdge j ∈ E.val) : i = j :=
    (oldEmbedding k).injective
      (congrArg Prod.fst (E.prop.2.2.2.1 hi hj rfl))
  have hr (i j : Slot k) (hi : rightEdge i ∈ E.val) (hj : rightEdge j ∈ E.val) : i = j :=
    (oldEmbedding k).injective
      (congrArg Prod.snd (E.prop.2.2.1 hi hj rfl))
  ext e
  rw [mem_pickedEdges, mem_filter]
  change ((∃ i, chooseOption (fun j => leftEdge j ∈ E.val) = some i ∧ e = leftEdge i) ∨
    (∃ i, chooseOption (fun j => rightEdge j ∈ E.val) = some i ∧ e = rightEdge i)) ↔ _
  simp only [chooseOption_iff _ hl, chooseOption_iff _ hr]
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩) <;>
      exact ⟨hi, by simp [recent, leftEdge, rightEdge, oldCoordinate]⟩
  · rintro ⟨he,hrec⟩
    rcases recent_cases E he hrec with ⟨i,_,rfl⟩|⟨i,_,rfl⟩
    · exact Or.inl ⟨i,he,rfl⟩
    · exact Or.inr ⟨i,he,rfl⟩

theorem pickedEdges_inj {k : ℕ} {s : Frontier k} : Function.Injective (@pickedEdges k s) := by
  intro m m' h
  apply Prod.ext <;> apply Subtype.ext
  · cases hm : m.1.val <;> cases hn : m'.1.val
    · rfl
    · rename_i j
      have hj := (mem_pickedEdges m' (leftEdge j)).mpr (Or.inl ⟨j,hn,rfl⟩)
      rw [← h, mem_pickedEdges, hm] at hj
      rcases hj with ⟨i,hi,_⟩|⟨i,_,he⟩
      · cases hi
      · have hz := congrArg Prod.fst he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.fst] at hz
        omega
    · rename_i j
      have hj := (mem_pickedEdges m (leftEdge j)).mpr (Or.inl ⟨j,hm,rfl⟩)
      rw [h, mem_pickedEdges, hn] at hj
      rcases hj with ⟨i,hi,_⟩|⟨i,_,he⟩
      · cases hi
      · have hz := congrArg Prod.fst he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.fst] at hz
        omega
    · rename_i i j
      have hi := (mem_pickedEdges m (leftEdge i)).mpr (Or.inl ⟨i,hm,rfl⟩)
      rw [h, mem_pickedEdges, hn] at hi
      rcases hi with ⟨l,hl,he⟩|⟨l,_,he⟩
      · cases hl
        have hz := (oldEmbedding k).injective (congrArg Prod.fst he)
        simp [hz]
      · have hz := congrArg Prod.fst he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.fst] at hz
        omega
  · cases hm : m.2.val <;> cases hn : m'.2.val
    · rfl
    · rename_i j
      have hj := (mem_pickedEdges m' (rightEdge j)).mpr (Or.inr ⟨j,hn,rfl⟩)
      rw [← h, mem_pickedEdges, hm] at hj
      rcases hj with ⟨i,_,he⟩|⟨i,hi,_⟩
      · have hz := congrArg Prod.snd he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.snd] at hz
        omega
      · cases hi
    · rename_i j
      have hj := (mem_pickedEdges m (rightEdge j)).mpr (Or.inr ⟨j,hm,rfl⟩)
      rw [h, mem_pickedEdges, hn] at hj
      rcases hj with ⟨i,_,he⟩|⟨i,hi,_⟩
      · have hz := congrArg Prod.snd he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.snd] at hz
        omega
      · cases hi
    · rename_i i j
      have hi := (mem_pickedEdges m (rightEdge i)).mpr (Or.inr ⟨i,hm,rfl⟩)
      rw [h, mem_pickedEdges, hn] at hi
      rcases hi with ⟨l,_,he⟩|⟨l,hl,he⟩
      · have hz := congrArg Prod.snd he
        unfold leftEdge rightEdge oldCoordinate at hz
        simp only [Prod.snd] at hz
        omega
      · cases hl
        have hz := (oldEmbedding k).injective (congrArg Prod.snd he)
        simp [hz]


def shiftCoordinate : ℤ ≃ ℤ where
  toFun x := x-1
  invFun x := x+1
  left_inv x := by dsimp; omega
  right_inv x := by dsimp; omega

def shiftEdge : SquareEdge ≃ SquareEdge := shiftCoordinate.prodCongr shiftCoordinate

theorem mem_consume {k : ℕ} (S : Finset (Slot k)) (r c : Option (Slot k)) (i : Slot k) :
    i ∈ consume S r c ↔ i ∈ S ∧ r ≠ some i ∧ (i ≠ 0 ∨ c = none) := by
  cases r <;> cases c <;> simp [consume, eraseChosen, and_left_comm, and_comm, and_assoc, ne_comm]

theorem drop_some_eq {k : ℕ} (r : Option (Slot k)) {i : Slot k} (hi : i ≠ Fin.last k) :
    dropMandatory r = some (finRotate (k+1) i) ↔ r = some i := by
  cases r with
  | none => simp [dropMandatory]
  | some j =>
    by_cases hj : j = Fin.last k
    · subst j
      simp [dropMandatory, hi.symm]
    · have hh : dropMandatory (some j) = some (finRotate (k+1) j) := by
        simp [dropMandatory,hj]
      rw [hh, Option.some.injEq, Option.some.injEq]
      exact (finRotate (k+1)).injective.eq_iff

theorem zero_kept {k : ℕ} (S T : Finset (Slot k)) (r c : Option (Slot k))
    (hc : selectedOK T c) :
    (0 : Slot k) ∈ consume (compulsoryPart S T) (dropMandatory r) (dropMandatory c) ↔
      c = none := by
  rw [mem_consume, zero_mem_compulsory]
  have hz : dropMandatory r ≠ some (0 : Slot k) := by
    cases r with
    | none => simp [dropMandatory]
    | some i =>
      by_cases hi : i = Fin.last k
      · simp [dropMandatory, hi]
      · rw [show dropMandatory (some i) = some (finRotate (k+1) i) by simp [dropMandatory,hi]]
        simpa only [ne_eq, Option.some.injEq, last_of_rot_zero] using hi
  cases c with
  | none =>
    have ht : Fin.last k ∉ T := fun h => by
      have he := hc.2 h
      cases he
    exact ⟨fun _ => rfl, fun _ => ⟨ht,hz,Or.inr rfl⟩⟩
  | some j =>
    by_cases hj : j = Fin.last k
    · subst j
      have ht := hc.1 _ rfl
      simp [ht]
    · have he : dropMandatory (some j) ≠ (none : Option (Slot k)) := by simp [dropMandatory,hj]
      simp only [hz, true_and, ne_eq, not_true_eq_false, false_or, he, and_false,
        reduceCtorEq]

theorem shifted_kept {k : ℕ} (S T : Finset (Slot k)) (r c : Option (Slot k))
    (i : Slot k) (hi : i ≠ Fin.last k) :
    finRotate (k+1) i ∈ consume (compulsoryPart S T) (dropMandatory r) (dropMandatory c) ↔
      i ∈ S ∧ r ≠ some i := by
  have hz : finRotate (k+1) i ≠ 0 := (last_of_rot_zero i).not.mpr hi
  rw [mem_consume, mem_compulsoryPart]
  simp only [ne_eq, hz, Equiv.symm_apply_apply, not_false_eq_true, not_true_eq_false, false_and, or_false, true_and, true_or, and_true]
  exact and_congr_right fun _ => (drop_some_eq r hi).not

theorem old_shift {k : ℕ} (i : Slot k) (hi : i ≠ Fin.last k) :
    oldCoordinate (finRotate (k+1) i) = shiftCoordinate (oldCoordinate i) := by
  have hh := coe_finRotate_of_ne_last hi
  change -((finRotate (k+1) i).val : ℤ)-1 = -(i.val : ℤ)-1-1
  omega

def cutVertices {k : ℕ} (S : Finset (Slot k)) (r c : Option (Slot k)) (n : ℕ) : Finset ℤ :=
  vertices S (n+1) \ ((r.map oldCoordinate).toFinset ∪ (c.map (fun _ => (0 : ℤ))).toFinset)

theorem mem_cutVertices {k : ℕ} (S : Finset (Slot k)) (r c : Option (Slot k))
    (n : ℕ) (x : ℤ) :
    x ∈ cutVertices S r c n ↔
      ((∃ i ∈ S, oldCoordinate i = x ∧ r ≠ some i) ∨
        (0 ≤ x ∧ x < n+1 ∧ (x ≠ 0 ∨ c = none))) := by
  have ho (i : Slot k) : oldCoordinate i < 0 := by unfold oldCoordinate; omega
  have hr : x ∈ (r.map oldCoordinate).toFinset ↔ ∃ i, r = some i ∧ oldCoordinate i = x := by
    cases r <;> simp [eq_comm]
  have hc : x ∈ (c.map (fun _ => (0 : ℤ))).toFinset ↔ x = 0 ∧ c ≠ none := by
    cases c <;> simp
  rw [cutVertices, mem_sdiff, mem_vertices, mem_union, hr, hc]
  push_cast
  constructor
  · rintro ⟨⟨i,hi,rfl⟩|⟨h₀,hn⟩, h⟩
    · exact Or.inl ⟨i,hi,rfl,fun he => h (Or.inl ⟨i,he,rfl⟩)⟩
    · exact Or.inr ⟨h₀,hn,by tauto⟩
  · rintro (⟨i,hi,rfl,hfree⟩|⟨h₀,hn,hfree⟩)
    · refine ⟨Or.inl ⟨i,hi,rfl⟩,?_⟩
      rintro (⟨j,hj,heq⟩|⟨heq,_⟩)
      · have hij := (oldEmbedding k).injective heq
        exact hfree (hij ▸ hj)
      · have hlt := ho i
        omega
    · refine ⟨Or.inr ⟨h₀,hn⟩,?_⟩
      rintro (⟨j,_,heq⟩|⟨heq,hne⟩)
      · have hlt := ho j
        omega
      · exact hne (hfree.resolve_left (fun h => h heq))

theorem cut_shift {k : ℕ} (S T : Finset (Slot k)) (r c : Option (Slot k))
    (hr : selectedOK S r) (hc : selectedOK T c) (n : ℕ) :
    (cutVertices S r c n).map shiftCoordinate.toEmbedding =
      vertices (consume (compulsoryPart S T) (dropMandatory r) (dropMandatory c)) n := by
  ext x
  simp only [mem_map, Equiv.toEmbedding_apply, mem_cutVertices, mem_vertices]
  constructor
  · rintro ⟨y, (⟨i,hi,rfl,hfree⟩|⟨h₀,hn,hy⟩), rfl⟩
    · have hne : i ≠ Fin.last k := by rintro rfl; exact hfree (hr.2 hi)
      exact Or.inl ⟨_,(shifted_kept S T r c i hne).mpr ⟨hi,hfree⟩,old_shift i hne⟩
    · by_cases h : y = 0
      · subst y
        exact Or.inl ⟨0,(zero_kept S T r c hc).mpr (hy.resolve_left (by simp)),rfl⟩
      · exact Or.inr ⟨by change 0 ≤ y-1; omega,by change y-1 < (n : ℤ); omega⟩
  · rintro (⟨i,hi,rfl⟩|⟨h₀,hn⟩)
    · by_cases hz : i = 0
      · subst i
        exact ⟨0,Or.inr ⟨by omega,by omega,Or.inr ((zero_kept S T r c hc).mp hi)⟩,rfl⟩
      · let j := (finRotate (k+1)).symm i
        have hj : finRotate (k+1) j = i := (finRotate (k+1)).apply_symm_apply i
        have hne : j ≠ Fin.last k := fun h => hz (hj.symm.trans ((last_of_rot_zero j).mpr h))
        rw [← hj] at hi ⊢
        have hh := (shifted_kept S T r c j hne).mp hi
        exact ⟨_,Or.inl ⟨j,hh.1,rfl,hh.2⟩,(old_shift j hne).symm⟩
    · exact ⟨x+1,Or.inr ⟨by omega,by omega,Or.inl (by omega)⟩,by change x+1-1=x; omega⟩

theorem left_cut {k n : ℕ} {s : Frontier k} (m : Picks s) :
    vertices s.val.1 (n+1) \ (pickedEdges m).image Prod.fst =
      cutVertices s.val.1 m.1.val m.2.val n := by
  unfold cutVertices pickedEdges
  cases hr : m.1.val <;> cases hc : m.2.val <;> simp [hr,hc,leftEdge,rightEdge,image_union]

theorem right_cut {k n : ℕ} {s : Frontier k} (m : Picks s) :
    vertices s.val.2 (n+1) \ (pickedEdges m).image Prod.snd =
      cutVertices s.val.2 m.2.val m.1.val n := by
  unfold cutVertices pickedEdges
  cases hr : m.1.val <;> cases hc : m.2.val <;>
    simp [hr,hc,leftEdge,rightEdge,image_union,union_comm]


theorem image_filter_not {α β : Type*} [DecidableEq β] (E : Finset α) (P : α → Prop)
    [DecidablePred P] (f : α → β) (h : (E : Set α).InjOn f) :
    (E.filter fun e => ¬P e).image f = E.image f \ (E.filter P).image f := by
  ext x
  simp only [mem_image, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨e,⟨he,hn⟩,rfl⟩
    refine ⟨⟨e,he,rfl⟩,?_⟩
    rintro ⟨j,⟨hj,hP⟩,heq⟩
    exact hn ((h hj he heq) ▸ hP)
  · rintro ⟨⟨e,he,rfl⟩,hn⟩
    exact ⟨e,⟨he,fun hP => hn ⟨e,⟨he,hP⟩,rfl⟩⟩,rfl⟩

theorem matching_filter {L R : Finset ℤ} {P : SquareEdge → Prop} {E : Finset SquareEdge}
    (h : Matching L R P E) :
    Matching (L \ (E.filter recent).image Prod.fst) (R \ (E.filter recent).image Prod.snd)
      (fun e => P e ∧ ¬ recent e) (E.filter fun e => ¬recent e) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [image_filter_not E recent Prod.fst h.2.2.1, h.1]
  · rw [image_filter_not E recent Prod.snd h.2.2.2.1, h.2.1]
  · intro a ha b hb hab
    exact h.2.2.1 (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab
  · intro a ha b hb hab
    exact h.2.2.2.1 (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab
  · intro e he
    obtain ⟨hm,hn⟩ := mem_filter.mp he
    exact ⟨h.2.2.2.2 e hm, hn⟩

theorem matching_join {L R : Finset ℤ} {P : SquareEdge → Prop} {S T : Finset SquareEdge}
    (hS : Matching (S.image Prod.fst) (S.image Prod.snd)
      (fun e => P e ∧ recent e ∧ e.1 ∈ L ∧ e.2 ∈ R) S)
    (hT : Matching (L \ S.image Prod.fst) (R \ S.image Prod.snd)
      (fun e => P e ∧ ¬recent e) T) :
    Matching L R P (S ∪ T) := by
  have hL : S.image Prod.fst ⊆ L := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (hS.2.2.2.2 e he).2.2.1
  have hR : S.image Prod.snd ⊆ R := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (hS.2.2.2.2 e he).2.2.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [image_union, hT.1, union_sdiff_of_subset hL]
  · rw [image_union, hT.2.1, union_sdiff_of_subset hR]
  · intro a ha b hb he
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hS.2.2.1 ha hb he
    · have h := mem_image_of_mem Prod.fst hb
      rw [hT.1] at h
      exact ((mem_sdiff.mp h).2 (he ▸ mem_image_of_mem _ ha)).elim
    · have h := mem_image_of_mem Prod.fst ha
      rw [hT.1] at h
      exact ((mem_sdiff.mp h).2 (he.symm ▸ mem_image_of_mem _ hb)).elim
    · exact hT.2.2.1 ha hb he
  · intro a ha b hb he
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hS.2.2.2.1 ha hb he
    · have h := mem_image_of_mem Prod.snd hb
      rw [hT.2.1] at h
      exact ((mem_sdiff.mp h).2 (he ▸ mem_image_of_mem _ ha)).elim
    · have h := mem_image_of_mem Prod.snd ha
      rw [hT.2.1] at h
      exact ((mem_sdiff.mp h).2 (he.symm ▸ mem_image_of_mem _ hb)).elim
    · exact hT.2.2.2.1 ha hb he
  · intro e he
    exact (mem_union.mp he).elim (fun h => (hS.2.2.2.2 e h).1)
      (fun h => (hT.2.2.2.2 e h).1)

def transferBoundary {k : ℕ} (s : Frontier k) (m : Picks s) : Frontier k :=
  applyMove (compulsory s) (picksEquiv s m)

theorem left_cut_shift {k n : ℕ} {s : Frontier k} (m : Picks s) :
    ((vertices s.val.1 (n+1) \ (pickedEdges m).image Prod.fst).map shiftCoordinate.toEmbedding) =
      vertices (transferBoundary s m).val.1 n := by
  rw [left_cut]
  exact cut_shift _ _ _ _ m.1.prop m.2.prop n

theorem right_cut_shift {k n : ℕ} {s : Frontier k} (m : Picks s) :
    ((vertices s.val.2 (n+1) \ (pickedEdges m).image Prod.snd).map shiftCoordinate.toEmbedding) =
      vertices (transferBoundary s m).val.2 n := by
  rw [right_cut]
  exact cut_shift _ _ _ _ m.2.prop m.1.prop n

theorem matching_map {L R : Finset ℤ} {P : SquareEdge → Prop} {E : Finset SquareEdge}
    (f : ℤ ≃ ℤ) (h : Matching L R P E) :
    Matching (L.map f.toEmbedding) (R.map f.toEmbedding)
      (fun e => P ((f.symm.prodCongr f.symm) e)) (E.map (f.prodCongr f).toEmbedding) := by
  have hL : (E.map (f.prodCongr f).toEmbedding).image Prod.fst =
      (E.image Prod.fst).map f.toEmbedding := by
    simp only [map_eq_image, image_image, Function.comp_def]
    rfl
  have hR : (E.map (f.prodCongr f).toEmbedding).image Prod.snd =
      (E.image Prod.snd).map f.toEmbedding := by
    simp only [map_eq_image, image_image, Function.comp_def]
    rfl
  refine ⟨hL.trans (congrArg _ h.1),hR.trans (congrArg _ h.2.1),?_,?_,?_⟩
  · intro a ha b hb he
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    have heq : i = j := h.2.2.1 hi hj (f.injective he)
    rw [heq]
  · intro a ha b hb he
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    have heq : i = j := h.2.2.2.1 hi hj (f.injective he)
    rw [heq]
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_map.mp he
    rcases i with ⟨x,y⟩
    simpa [Equiv.prodCongr_apply] using h.2.2.2.2 (x,y) hi

theorem edge_shift_iff (k : ℕ) (e : SquareEdge) :
    edgeAllowed k (shiftEdge e) ↔ edgeAllowed k e ∧ ¬recent e := by
  change ((e.1-1 ≠ e.2-1) ∧ e.1-1 ≤ e.2-1+k+1 ∧ e.2-1 ≤ e.1-1+k+1 ∧
    (0 ≤ e.1-1 ∨ 0 ≤ e.2-1)) ↔ _
  unfold edgeAllowed recent
  omega

noncomputable def decompose {k n : ℕ} (s : Frontier k) (E : Completion s (n+1)) :
    Σ m : Picks s, Completion (transferBoundary s m) n := by
  let m := readPicks E
  refine ⟨m, ⟨(E.val.filter fun e => ¬recent e).map shiftEdge.toEmbedding,?_⟩⟩
  have h := matching_filter E.prop
  rw [← readPicks_edges E] at h
  have hh := matching_map shiftCoordinate h
  rw [left_cut_shift m, right_cut_shift m] at hh
  refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_⟩
  intro e he
  have hgood := hh.2.2.2.2 e he
  apply (edge_shift_iff k (shiftEdge.symm e)).mpr at hgood
  rwa [Equiv.apply_symm_apply] at hgood

theorem map_shift_inv (s : Finset ℤ) :
    (s.map shiftCoordinate.toEmbedding).map shiftCoordinate.symm.toEmbedding = s := by
  ext x
  simp [mem_map, Equiv.symm_apply_eq]

theorem map_shiftEdge_inv (s : Finset SquareEdge) :
    (s.map shiftEdge.toEmbedding).map shiftEdge.symm.toEmbedding = s := by
  ext x
  simp [mem_map, Equiv.symm_apply_eq]

theorem map_shiftEdge_inv' (s : Finset SquareEdge) :
    (s.map shiftEdge.symm.toEmbedding).map shiftEdge.toEmbedding = s := by
  ext x
  simp [mem_map, Equiv.apply_eq_iff_eq_symm_apply]

noncomputable def assemble {k n : ℕ} (s : Frontier k)
    (z : Σ m : Picks s, Completion (transferBoundary s m) n) :
    Completion s (n+1) := by
  obtain ⟨m,F⟩ := z
  refine ⟨pickedEdges m ∪ F.val.map shiftEdge.symm.toEmbedding,?_⟩
  let E : Finset SquareEdge := F.val
  have hF : Matching (vertices (transferBoundary s m).val.1 n)
      (vertices (transferBoundary s m).val.2 n) (edgeAllowed k) E := F.prop
  have hh := matching_map shiftCoordinate.symm hF
  rw [← left_cut_shift (n := n) m, ← right_cut_shift (n := n) m, map_shift_inv, map_shift_inv] at hh
  have ht : Matching (vertices s.val.1 (n+1) \ (pickedEdges m).image Prod.fst)
      (vertices s.val.2 (n+1) \ (pickedEdges m).image Prod.snd)
      (fun e => edgeAllowed k e ∧ ¬recent e) (F.val.map shiftEdge.symm.toEmbedding) := by
    refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_⟩
    intro e he
    exact (edge_shift_iff k e).mp (hh.2.2.2.2 e he)
  exact matching_join (pickedEdges_good m n) ht


theorem assemble_near {k n : ℕ} {s : Frontier k} (m : Picks s)
    (F : Completion (transferBoundary s m) n) :
    (assemble s ⟨m,F⟩).val.filter recent = pickedEdges m := by
  ext e
  change e ∈ (pickedEdges m ∪ F.val.map shiftEdge.symm.toEmbedding).filter recent ↔ _
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨he,hr⟩
    rcases he with he|he
    · exact he
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp he
      have h := (edge_shift_iff k (shiftEdge.symm j)).mp
        (by rw [Equiv.apply_symm_apply]; exact F.prop.2.2.2.2 j hj)
      exact (h.2 hr).elim
  · intro he
    exact ⟨Or.inl he,(pickedEdges_good m n).2.2.2.2 e he |>.2.1⟩

theorem assemble_far {k n : ℕ} {s : Frontier k} (m : Picks s)
    (F : Completion (transferBoundary s m) n) :
    ((assemble s ⟨m,F⟩).val.filter (fun e => ¬recent e)).map shiftEdge.toEmbedding = F.val := by
  have h : (assemble s ⟨m,F⟩).val.filter (fun e => ¬recent e) =
      F.val.map shiftEdge.symm.toEmbedding := by
    ext e
    change e ∈ (pickedEdges m ∪ F.val.map shiftEdge.symm.toEmbedding).filter (fun e => ¬recent e) ↔ _
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨he, hr⟩
      exact he.resolve_left (fun h => hr ((pickedEdges_good m n).2.2.2.2 e h).2.1)
    · intro he
      refine ⟨Or.inr he,?_⟩
      obtain ⟨j,hj,rfl⟩ := mem_map.mp he
      exact ((edge_shift_iff k (shiftEdge.symm j)).mp
        (by rw [Equiv.apply_symm_apply]; exact F.prop.2.2.2.2 j hj)).2
  rw [h,map_shiftEdge_inv']

-- Splitting the matching at the next row and column records their matches to
-- exposed vertices. Translating the remaining coordinates gives a smaller completion.
noncomputable def completionEquiv {k n : ℕ} (s : Frontier k) :
    Completion s (n+1) ≃ Σ m : Picks s, Completion (transferBoundary s m) n where
  toFun := decompose s
  invFun := assemble s
  left_inv E := by
    apply Subtype.ext
    change pickedEdges (readPicks E) ∪
      (((E.val.filter fun e => ¬recent e).map shiftEdge.toEmbedding).map shiftEdge.symm.toEmbedding) = E.val
    rw [readPicks_edges, map_shiftEdge_inv]
    ext e
    simp only [mem_union, mem_filter]
    tauto
  right_inv z := by
    obtain ⟨m,F⟩ := z
    have h : readPicks (assemble s ⟨m,F⟩) = m :=
      pickedEdges_inj ((readPicks_edges _).trans (assemble_near m F))
    apply Sigma.ext h
    apply (Subtype.heq_iff_coe_eq (by
      intro x
      change Matching (vertices (transferBoundary s (readPicks (assemble s ⟨m,F⟩))).val.1 n)
          (vertices (transferBoundary s (readPicks (assemble s ⟨m,F⟩))).val.2 n) (edgeAllowed k) x ↔
        Matching (vertices (transferBoundary s m).val.1 n) (vertices (transferBoundary s m).val.2 n)
          (edgeAllowed k) x
      rw [h])).mpr
    exact assemble_far m F

theorem completion_zero_empty {k : ℕ} {s : Frontier k} (E : Completion s 0) :
    E.val = ∅ ∧ s = empty k := by
  have he : E.val = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have hL := mem_image_of_mem Prod.fst he
    have hR := mem_image_of_mem Prod.snd he
    rw [E.prop.1,mem_vertices] at hL
    rw [E.prop.2.1,mem_vertices] at hR
    have hsign := (E.prop.2.2.2.2 e he).2.2.2
    rcases hL with ⟨i,hi,hei⟩|⟨hx,hx'⟩
    · rcases hR with ⟨j,hj,hej⟩|⟨hy,hy'⟩
      · unfold oldCoordinate at hei hej
        omega
      · omega
    · omega
  have hrow : s.val.1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hm := (mem_vertices s.val.1 0 (oldCoordinate i)).mpr (Or.inl ⟨i,hi,rfl⟩)
    rw [← E.prop.1,he,image_empty] at hm
    exact notMem_empty _ hm
  have hcol : s.val.2 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hm := (mem_vertices s.val.2 0 (oldCoordinate i)).mpr (Or.inl ⟨i,hi,rfl⟩)
    rw [← E.prop.2.1,he,image_empty] at hm
    exact notMem_empty _ hm
  exact ⟨he,Subtype.ext (Prod.ext hrow hcol)⟩

theorem completion_zero {k : ℕ} (s : Frontier k) :
    Fintype.card (Completion s 0) = if s = empty k then 1 else 0 := by
  by_cases h : s = empty k
  · subst s
    haveI : Unique (Completion (empty k) 0) := {
      default := ⟨∅, by simp [Matching,vertices,empty]⟩
      uniq := fun E => Subtype.ext (completion_zero_empty E).1 }
    simp
  · haveI : IsEmpty (Completion s 0) := ⟨fun E => h (completion_zero_empty E).2⟩
    simp [h]

theorem canonical_eq_empty {k : ℕ} (s : Frontier k) :
    canonical s = canonical (empty k) ↔ s = empty k := by
  have he : (canonical (empty k)).val = empty k := by
    rcases canonical_val (empty k) with h|h <;> exact h
  constructor
  · intro h
    have hval : (canonical s).val = empty k := (congrArg Subtype.val h).trans he
    rcases canonical_val s with h₁|h₂
    · exact h₁.symm.trans hval
    · have h3 := congrArg transpose (h₂.symm.trans hval)
      simpa only [transpose_transpose, show transpose (empty k) = empty k by rfl] using h3
  · rintro rfl
    rfl

def transposeMovesEquiv {k : ℕ} (s : Frontier k) :
    Moves s ≃ Moves (transpose s) where
  toFun := transposeMove
  invFun := transposeMove
  left_inv _ := rfl
  right_inv _ := rfl

theorem canon_move_sum {k : ℕ} (s : Frontier k) (f : Symmetric k → ℤ) :
    (∑ m : Moves s, f (canonical (applyMove s m))) =
      ∑ m : Moves (canonical s).val, f (canonical (applyMove (canonical s).val m)) := by
  let G := fun x : Frontier k => ∑ m : Moves x, f (canonical (applyMove x m))
  change G s = G (canonical s).val
  rcases canonical_val s with h|h
  · rw [h]
  · rw [h]
    unfold G
    apply Fintype.sum_equiv (transposeMovesEquiv s)
    intro m
    change f (canonical (applyMove s m)) = f (canonical (applyMove (transpose s) (transposeMove m)))
    rw [← transpose_applyMove,canonical_transpose]

theorem move_matrix_sum {k : ℕ} (s : Symmetric k) (f : Symmetric k → ℤ) :
    (∑ m : Moves s.val, f (canonical (applyMove s.val m))) =
      ∑ t : Symmetric k, moveMatrix k s t * f t := by
  let g (m : Moves s.val) := canonical (applyMove s.val m)
  change ∑ m : Moves s.val, f (g m) = _
  rw [← Finset.sum_fiberwise' (univ : Finset (Moves s.val)) g f]
  apply sum_congr rfl
  intro t _
  simp only [sum_const, nsmul_eq_mul]
  rfl

theorem count_completion {k : ℕ} (s : Frontier k) (n : ℕ) :
    (Fintype.card (Completion s n) : ℤ) =
      (transition k ^ n) (canonical s) (canonical (empty k)) := by
  induction n generalizing s with
  | zero =>
    rw [completion_zero, pow_zero, Matrix.one_apply]
    simp [canonical_eq_empty]
  | succ n ih =>
    rw [Fintype.card_congr (completionEquiv s),Fintype.card_sigma,Nat.cast_sum]
    simp_rw [ih]
    let f : Symmetric k → ℤ := fun t => (transition k ^ n) t (canonical (empty k))
    change ∑ m : Picks s, f (canonical (transferBoundary s m)) = _
    calc
      _ = ∑ m : Moves (compulsory s), f (canonical (applyMove (compulsory s) m)) :=
        Fintype.sum_equiv (picksEquiv s) _ _ (fun _ => rfl)
      _ = ∑ t : Symmetric k, moveMatrix k (canonical (compulsory s)) t * f t :=
        (canon_move_sum (compulsory s) f).trans (move_matrix_sum _ _)
      _ = (transition k ^ (n+1)) (canonical s) (canonical (empty k)) := by
        rw [pow_succ',Matrix.mul_apply]
        congr 2
        ext t
        change moveMatrix k (canonical (compulsory s)) t * f t =
          moveMatrix k (canonical (compulsory (canonical s).val)) t * f t
        rw [canonical_compulsory]


def BandOK (k n : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, 1 ≤ Int.natAbs ((p i : ℤ) - (i : ℤ)) ∧
    Int.natAbs ((p i : ℤ) - (i : ℤ)) ≤ k+1

theorem empty_vertices {k n : ℕ} (j : ℤ) :
    j ∈ vertices (empty k).val.1 n ↔ 0 ≤ j ∧ j < n := by
  rw [mem_vertices]
  simp [empty]

def permGraph {k n : ℕ} (p : {p // BandOK k n p}) : Completion (empty k) n := by
  let G := (univ : Finset (Fin n)).image fun i : Fin n => ((i : ℤ),(p.val i : ℤ))
  have hg (e : SquareEdge) : e ∈ G ↔ ∃ i : Fin n, e = ((i : ℤ),(p.val i : ℤ)) := by
    simp [G, eq_comm]
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [empty_vertices]
    constructor
    · rintro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨i,rfl⟩ := (hg e).mp he
      have := i.isLt
      omega
    · rintro ⟨hx,hn⟩
      let i : Fin n := ⟨x.toNat,by omega⟩
      exact mem_image.mpr ⟨_,(hg _).mpr ⟨i,rfl⟩,by change (i.val : ℤ) = x; dsimp [i]; omega⟩
  · ext x
    change x ∈ G.image Prod.snd ↔ x ∈ vertices (empty k).val.1 n
    rw [empty_vertices]
    constructor
    · rintro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨i,rfl⟩ := (hg e).mp he
      have := (p.val i).isLt
      omega
    · rintro ⟨hx,hn⟩
      let j : Fin n := ⟨x.toNat,by omega⟩
      let i := p.val.symm j
      refine mem_image.mpr ⟨_,(hg _).mpr ⟨i,rfl⟩,?_⟩
      change (p.val (p.val.symm j) : ℤ) = x
      rw [Equiv.apply_symm_apply]
      change (x.toNat : ℤ) = x
      omega
  · intro a ha b hb hab
    obtain ⟨i,rfl⟩ := (hg _).mp ha
    obtain ⟨j,rfl⟩ := (hg _).mp hb
    have h : i = j := Fin.ext (by change (i.val : ℤ) = j.val at hab; omega)
    rw [h]
  · intro a ha b hb hab
    obtain ⟨i,rfl⟩ := (hg _).mp ha
    obtain ⟨j,rfl⟩ := (hg _).mp hb
    have h : i = j := p.val.injective (Fin.ext (by
      change ((p.val i).val : ℤ) = (p.val j).val at hab
      omega))
    rw [h]
  · intro e he
    obtain ⟨i,rfl⟩ := (hg _).mp he
    have h := p.prop i
    unfold edgeAllowed
    simp only [Prod.fst, Prod.snd]
    omega

theorem permGraph_injective (k n : ℕ) : Function.Injective (@permGraph k n) := by
  intro p q h
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have ep : ((i : ℤ),(p.val i : ℤ)) ∈ (permGraph p).val :=
    mem_image_of_mem (fun j : Fin n => ((j : ℤ),(p.val j : ℤ))) (mem_univ i)
  rw [h] at ep
  change ((i : ℤ),(p.val i : ℤ)) ∈
    (univ : Finset (Fin n)).image (fun j : Fin n => ((j : ℤ),(q.val j : ℤ))) at ep
  obtain ⟨j,_,he⟩ := mem_image.mp ep
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  have heq : j = i := Fin.ext (by change (j.val : ℤ) = i.val at he₁; omega)
  subst j
  exact Fin.ext (by change ((q.val i).val : ℤ) = (p.val i).val at he₂; omega)

theorem permGraph_surjective (k n : ℕ) : Function.Surjective (@permGraph k n) := by
  classical
  intro E
  have row (i : Fin n) : ∃ y : ℤ, ((i : ℤ),y) ∈ E.val := by
    have h : (i : ℤ) ∈ vertices (empty k).val.1 n := (empty_vertices _).mpr
      ⟨by omega,by have := i.isLt; omega⟩
    rw [← E.prop.1] at h
    obtain ⟨⟨x,y⟩,he,hi⟩ := mem_image.mp h
    change x = (i : ℤ) at hi
    subst x
    exact ⟨y,he⟩
  have hc (i : Fin n) : 0 ≤ (row i).choose ∧ (row i).choose < n := by
    have h := mem_image_of_mem Prod.snd (row i).choose_spec
    rw [E.prop.2.1] at h
    exact (empty_vertices _).mp h
  let f (i : Fin n) : Fin n := ⟨(row i).choose.toNat,by have := hc i; omega⟩
  have hf (i : Fin n) : (f i : ℤ) = (row i).choose := by
    have := (hc i).1
    change ((row i).choose.toNat : ℤ) = (row i).choose
    omega
  have hfe (i : Fin n) : ((i : ℤ),(f i : ℤ)) ∈ E.val := by rw [hf]; exact (row i).choose_spec
  have hinj : Function.Injective f := by
    intro i j h
    have he : (f i : ℤ) = (f j : ℤ) := congrArg (fun x : Fin n => (x : ℤ)) h
    have hi := congrArg Prod.fst (E.prop.2.2.2.1 (hfe i) (hfe j) he)
    exact Fin.ext (by change (i.val : ℤ) = j.val at hi; omega)
  let p := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hband : BandOK k n p := by
    intro i
    change 1 ≤ Int.natAbs ((f i : ℤ)-(i : ℤ)) ∧ Int.natAbs ((f i : ℤ)-(i : ℤ)) ≤ k+1
    have h := E.prop.2.2.2.2 _ (hfe i)
    unfold edgeAllowed at h
    simp only [Prod.fst, Prod.snd] at h
    omega
  refine ⟨⟨p,hband⟩, Subtype.ext ?_⟩
  ext e
  change e ∈ (univ : Finset (Fin n)).image (fun i : Fin n => ((i : ℤ),(f i : ℤ))) ↔ e ∈ E.val
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hfe i
  · intro h
    have hx := mem_image_of_mem Prod.fst h
    rw [E.prop.1,empty_vertices] at hx
    let i : Fin n := ⟨e.1.toNat,by omega⟩
    have hi : (i : ℤ) = e.1 := by change (e.1.toNat : ℤ) = e.1; omega
    exact mem_image.mpr ⟨i,mem_univ _,E.prop.2.2.1 (hfe i) h hi⟩

theorem completion_perm_card (k n : ℕ) :
    Fintype.card (Completion (empty k) n) = Fintype.card {p // BandOK k n p} :=
  (Fintype.card_congr (Equiv.ofBijective _ ⟨permGraph_injective k n, permGraph_surjective k n⟩)).symm

end OMA.P_oeis_a259776


namespace A259780Upper

open OMA.P_oeis_a259776

open OMA.S_oeis_a259780 (sequence)

theorem distance (a b : Nat) : Int.natAbs ((a : ℤ)-b) = Nat.dist a b := by
  rcases le_total a b with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h,Nat.dist_eq_sub_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h,Nat.dist_eq_sub_of_le_right h]

theorem band_iff (n : Nat) (p : Equiv.Perm (Fin n)) :
    BandOK 6 n p ↔ ∀ i : Fin n, p i ≠ i ∧ Nat.dist (p i).val i.val ≤ 7 := by
  unfold BandOK
  simp only [distance]
  constructor
  · intro h i
    obtain ⟨h₀,h₁⟩ := h i
    refine ⟨?_, h₁⟩
    intro he
    rw [he, Nat.dist_eq_zero rfl] at h₀
    omega
  · intro h i
    obtain ⟨h₀,h₁⟩ := h i
    refine ⟨?_,h₁⟩
    by_contra hh
    apply h₀
    apply Fin.ext
    exact Nat.eq_of_dist_eq_zero (by omega)

noncomputable def start : Symmetric 6 := canonical (empty 6)

theorem count_transfer (n : Nat) :
    (sequence n : ℤ) = (transition 6 ^ n) start start := by
  classical
  rw [start,← count_completion,completion_perm_card]
  congr 1
  unfold OMA.S_oeis_a259780.sequence
  exact (Fintype.card_of_subtype _ (by intro p; simp [band_iff])).symm

theorem upper_integer : ∃ c : Fin 1780 → ℤ, c 0 ≠ 0 ∧
    ∀ n : Nat, (sequence (n+1780) : ℤ) =
      ∑ j : Fin 1780, c j * (sequence (n+j.val) : ℤ) := by
  have hd : Fintype.card (Symmetric 6) = 1780 := by rw [card_symmetric]; decide
  have h := matrix_sequence_recurrence (transition 6) (transition_det_ne_zero 6) start start
  rw [hd] at h
  obtain ⟨c,⟨_,hc⟩,hrec⟩ := h
  refine ⟨c,hc,?_⟩
  intro n
  simpa only [←count_transfer] using hrec n

end A259780Upper


namespace A259780Rank

open Polynomial
open scoped BigOperators

def hankel {K : Type*} (d : Nat) (s : Nat → K) : Matrix (Fin d) (Fin d) K :=
  fun i j => s (i.val + j.val)

noncomputable def tabulate {K : Type*} [Semiring K] (d : Nat) (a : Fin d → K) : K[X] :=
  ∑ i : Fin d, monomial i.val (a i)

theorem coeff_tabulate {K : Type*} [Semiring K] {d : Nat} (a : Fin d → K) (n : Nat) :
    (tabulate d a).coeff n = if h : n < d then a ⟨n,h⟩ else 0 := by
  classical
  unfold tabulate
  rw [finsetSum_coeff]
  split
  · rename_i h
    rw [Finset.sum_eq_single (⟨n,h⟩ : Fin d)]
    · simp
    · intro i _ hne
      rw [coeff_monomial, if_neg]
      intro he
      exact hne (Fin.ext (by simpa [eq_comm] using he))
    · simp
  · rename_i h
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_monomial, if_neg]
    intro he
    have := i.isLt
    omega

theorem degree_tabulate {K : Type*} [Semiring K] {d : Nat} (a : Fin d → K) :
    (tabulate d a).natDegree ≤ d-1 := by
  unfold tabulate
  apply natDegree_sum_le_of_forall_le
  intro i _
  have hi := i.isLt
  exact (natDegree_monomial_le _).trans (by omega)

private theorem mul_rev_coeff {K : Type*} [Field K] {d : Nat}
    (s : K[X]) (v : Fin d → K) (i : Fin d) :
    (s * tabulate d (fun j => v j.rev)).coeff (i.val + (d - 1)) =
      ∑ j : Fin d, s.coeff (i.val + j.val) * v j := by
  unfold tabulate
  rw [Finset.mul_sum, finsetSum_coeff]
  calc
    _ = ∑ j : Fin d, s.coeff (i.val + j.rev.val) * v j.rev := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show i.val + (d - 1) = i.val + j.rev.val + j.val by
            have hj := j.isLt
            simp only [Fin.val_rev]
            omega, coeff_mul_monomial]
    _ = _ := Equiv.sum_comp Fin.revPerm (fun j : Fin d => s.coeff (i.val+j.val) * v j)

theorem hankel_det_ne_zero {K : Type*} [Field K] {d : Nat}
    (hd : 2 ≤ d) (s q u a b : K[X])
    (hq : q.natDegree = d) (hu : u.natDegree < d)
    (htrunc : X ^ (2*d-1) ∣ s*q-u) (hbezout : a*q + b*u = 1) :
    (hankel d s.coeff).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let c := tabulate d (fun j => v j.rev)
  let p := tabulate (d-1) (fun j => (s*c).coeff j.val)
  have hsc : X ^ (2*d-1) ∣ s*c-p := by
    rw [X_pow_dvd_iff]
    intro n hn
    rw [coeff_sub]
    dsimp only [p]
    rw [coeff_tabulate]
    split
    · simp
    · rename_i hn'
      let i : Fin d := ⟨n-(d-1),by omega⟩
      rw [sub_zero, show n = i.val + (d-1) by dsimp [i]; omega]
      rw [mul_rev_coeff]
      exact congrFun hker i
  have hqp : q*p = u*c := by
    have hdiv : X ^ (2*d-1) ∣ q*p-u*c := by
      have hsub := dvd_sub (dvd_mul_of_dvd_left htrunc c) (dvd_mul_of_dvd_left hsc q)
      convert hsub using 1 <;> ring
    by_contra hne
    have hl := natDegree_le_of_dvd hdiv (sub_ne_zero.mpr hne)
    rw [natDegree_X_pow] at hl
    have hc : c.natDegree ≤ d-1 := degree_tabulate _
    have hp : p.natDegree ≤ d-2 := by
      have hh := degree_tabulate (d := d-1) (fun j => (s*c).coeff j.val)
      dsimp only [p]
      omega
    have hqp_deg : (q*p).natDegree ≤ 2*d-2 :=
      (natDegree_mul_le_of_le hq.le hp).trans (by omega)
    have hu' : u.natDegree ≤ d-1 := by omega
    have huc_deg : (u*c).natDegree ≤ 2*d-2 :=
      (natDegree_mul_le_of_le hu' hc).trans (by omega)
    have hdeg := natDegree_sub_le_of_le hqp_deg huc_deg
    omega
  have hdc : q ∣ c := by
    refine ⟨a*c+b*p, ?_⟩
    calc
      c = (a*q+b*u)*c := by rw [hbezout,one_mul]
      _ = a*(q*c)+b*(u*c) := by ring
      _ = q*(a*c+b*p) := by rw [← hqp]; ring
  have hc : c = 0 := by
    by_contra hne
    have hl := natDegree_le_of_dvd hdc hne
    rw [hq] at hl
    have hh : c.natDegree ≤ d-1 := degree_tabulate _
    omega
  apply hv
  funext j
  have hzero : c.coeff j.rev.val = 0 := by
    rw [hc, coeff_zero]
  dsimp only [c] at hzero
  rw [coeff_tabulate, dif_pos j.rev.isLt] at hzero
  change v j.rev.rev = 0 at hzero
  simpa only [Fin.rev_rev, Pi.zero_apply] using hzero

end A259780Rank


namespace A259780Minimal

open scoped BigOperators
open Matrix

def hankel {K : Type*} (d : Nat) (a : Nat → K) : Matrix (Fin d) (Fin d) K :=
  fun i j => a (i.val+j.val)

theorem global_of_eventual {K : Type*} [Field K] (a : Nat → K)
    {d : Nat} (hd : 0 < d) (c : Fin d → K) (hc : c ⟨0,hd⟩ ≠ 0)
    (hupper : ∀ n, a (n+d) = ∑ j : Fin d, c j * a (n+j.val))
    {r N : Nat} (b : Fin r → K)
    (hevent : ∀ n, N ≤ n → a (n+r) = ∑ j : Fin r, b j * a (n+j.val)) :
    ∀ n, a (n+r) = ∑ j : Fin r, b j * a (n+j.val) := by
  let w := fun n => a (n+r) - ∑ j : Fin r, b j * a (n+j.val)
  have hrec (n : Nat) : w (n+d) = ∑ i : Fin d, c i * w (n+i.val) := by
    change a (n+d+r) - ∑ j : Fin r, b j * a (n+d+j.val) =
      ∑ i : Fin d, c i * (a (n+i.val+r) - ∑ j : Fin r, b j * a (n+i.val+j.val))
    rw [show n+d+r = (n+r)+d by omega,hupper (n+r)]
    have heq (j : Fin r) :
        a (n+d+j.val) = ∑ i : Fin d, c i * a (n+j.val+i.val) := by
      rw [show n+d+j.val = (n+j.val)+d by omega,hupper (n+j.val)]
    simp only [heq, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [show n+r+i.val = n+i.val+r by omega]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show n+j.val+i.val = n+i.val+j.val by omega]
      ring
  have hzero (t : Nat) : ∀ n, N ≤ n+t → w n = 0 := by
    induction t with
    | zero =>
        intro n h
        exact sub_eq_zero.mpr (hevent n (by simpa using h))
    | succ t ih =>
        intro n hn
        have hout := ih (n+d) (by omega)
        apply (mul_eq_zero.mp ?_).resolve_left hc
        have hs : (∑ i : Fin d, c i * w (n+i.val)) = c ⟨0,hd⟩ * w n := by
          classical
          rw [Finset.sum_eq_single (⟨0,hd⟩ : Fin d)]
          · simp
          · intro i _ hi
            have hpos : 0 < i.val :=
              Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
            rw [ih (n+i.val) (by omega),mul_zero]
          · simp
        rw [hrec,hs] at hout
        exact hout
  intro n
  exact sub_eq_zero.mp (hzero N n (by omega))

theorem order_ge_of_hankel {K : Type*} [Field K] (a : Nat → K) {d r : Nat}
    (hdet : (hankel d a).det ≠ 0)
    (b : Fin r → K) (hrec : ∀ n, a (n+r) = ∑ j : Fin r, b j * a (n+j.val)) :
    d ≤ r := by
  classical
  by_contra h
  have hr : r < d := by omega
  let z : Fin d := ⟨r,hr⟩
  let castIndex (i : Fin r) : Fin d := ⟨i.val, i.isLt.trans hr⟩
  let v : Fin d → K :=
    (Pi.single z 1 : Fin d → K) - ∑ j : Fin r, (Pi.single (castIndex j) (b j) : Fin d → K)
  have hv : v z = 1 := by
    have hs : (∑ j : Fin r, (Pi.single (castIndex j) (b j) : Fin d → K) z) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      apply Pi.single_eq_of_ne
      intro he
      have hval := congrArg Fin.val he
      change r = j.val at hval
      have := j.isLt
      omega
    simp [v, Finset.sum_apply, hs]
  have hk : (hankel d a) *ᵥ v = 0 := by
    dsimp only [v]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_single]
    funext i
    simpa only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, hankel, z, castIndex,
      sub_eq_zero, Pi.smul_apply, op_smul_eq_mul, Matrix.col, Matrix.transpose_apply,
      mul_one, mul_comm] using hrec i.val
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hk
  rw [hz,Pi.zero_apply] at hv
  exact zero_ne_one hv

theorem det_hankel_rat_of_mod_three (a : Nat → Int) {d : Nat}
    (h : (hankel d (fun n => (a n : ZMod 3))).det ≠ 0) :
    (hankel d (fun n => (a n : ℚ))).det ≠ 0 := by
  intro hq
  have hz : (hankel d a).det = 0 := by
    have hm := RingHom.map_det (Int.castRingHom ℚ) (hankel d a)
    have he : (Int.castRingHom ℚ).mapMatrix (hankel d a) =
        hankel d (fun n => (a n : ℚ)) := rfl
    rw [he, hq] at hm
    change ((hankel d a).det : ℚ) = 0 at hm
    exact_mod_cast hm
  apply h
  have hm := RingHom.map_det (Int.castRingHom (ZMod 3)) (hankel d a)
  have he : (Int.castRingHom (ZMod 3)).mapMatrix (hankel d a) =
      hankel d (fun n => (a n : ZMod 3)) := rfl
  rw [he,hz,map_zero] at hm
  exact hm.symm

end A259780Minimal


namespace A259780Numeric
open Polynomial

-- Decode two-bit digits as coefficients. Evaluation at 65536 computes their
-- convolution without carries throughout the part of each product we need.
noncomputable def decode : Nat → Nat → ℕ[X]
  | 0, _ => 0
  | n+1, w => decode n (w/4) * X + C (w%4)

def spread : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => spread n (w/4) * 65536 + w%4

theorem eval_decode (n w : Nat) : (decode n w).eval 65536 = spread n w := by
  induction n generalizing w with
  | zero => simp [decode, spread]
  | succ n ih => simp [decode, spread, ih]

def digit (base w i : Nat) := w / base ^ i % base

theorem digit_succ (b w i : Nat) : digit b w (i+1) = digit b (w/b) i := by
  simp [digit, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]

theorem coeff_decode (n w i : Nat) :
    (decode n w).coeff i = if i < n then digit 4 w i else 0 := by
  induction n generalizing w i with
  | zero => simp [decode]
  | succ n ih =>
    cases i with
    | zero => simp [decode, digit]
    | succ i => simp [decode, coeff_mul_X, ih, digit_succ]

theorem small (n w i : Nat) : (decode n w).coeff i ≤ 3 := by
  rw [coeff_decode]
  split
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 4))
  · decide

theorem mul_small (n w m v i : Nat) :
    (decode n w * decode m v).coeff i ≤ (i+1)*9 := by
  rw [coeff_mul]
  calc
    _ ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal i, 9 := by
      apply Finset.sum_le_sum
      intro x _
      exact Nat.mul_le_mul (small _ _ _) (small _ _ _)
    _ = _ := by simp

theorem eval_digit (p : ℕ[X]) (i : Nat) (h : ∀ j ≤ i, p.coeff j < 65536) :
    digit 65536 (p.eval 65536) i = p.coeff i := by
  induction i generalizing p
  all_goals
    have h0 := h 0 (Nat.zero_le _)
    have e : p.eval 65536 = p.divX.eval 65536 * 65536 + p.coeff 0 := by
      conv_lhs => rw [← X_mul_divX_add p]
      simp [Nat.mul_comm]
  case zero => simp [e, digit, Nat.mod_eq_of_lt h0]
  case succ i ih =>
    rw [digit_succ, e, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
        Nat.div_eq_of_lt h0, Nat.zero_add]
    rw [ih p.divX (fun j hj => by rw [coeff_divX]; exact h (j+1) (by omega)), coeff_divX]

def agrees : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, a, b =>
    a%65536%3 == b%65536%3 && agrees n (a/65536) (b/65536)

theorem agrees_spec {n a b : Nat} (h : agrees n a b = true) (i : Nat) (hi : i < n) :
    digit 65536 a i % 3 = digit 65536 b i % 3 := by
  induction n generalizing a b i with
  | zero => omega
  | succ n ih =>
    simp only [agrees, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => simpa [digit] using h.1
    | succ i => simpa [digit_succ] using ih h.2 i (by omega)


noncomputable def modPoly (p : ℕ[X]) : (ZMod 3)[X] := p.map (Nat.castRingHom _)

theorem mod_coeff {n : Nat} (p q : ℕ[X])
    (hp : ∀ i < n, p.coeff i < 65536) (hq : ∀ i < n, q.coeff i < 65536)
    (ha : agrees n (p.eval 65536) (q.eval 65536) = true) (i : Nat) (hi : i < n) :
    (modPoly p).coeff i = (modPoly q).coeff i := by
  simp only [modPoly, coeff_map]
  apply (ZMod.natCast_eq_natCast_iff' (p.coeff i) (q.coeff i) 3).2
  have h := agrees_spec ha i hi
  rwa [eval_digit p i (fun j hj => hp j (by omega)),
    eval_digit q i (fun j hj => hq j (by omega))] at h

theorem decode_degree (n w : Nat) : (decode n w).natDegree ≤ n-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_decode, if_neg (by omega)]

end A259780Numeric

def momentCode : Nat := 0x85462a016685191222954221555242089a2665a019a9610a15a8a1046254405a069452a9a216685590a0994961281aa094a9a19aa408960402862a5aa82a56529011082240200265a12014a299a022a444190a4590a9a8868a1a4aa81810616a802a480946211454156109022942986890185601a549285a6064a8200649912622aa29461405860815a44590480546240690a22649440145658989990a5911441898054a481110045456945526250266aa2a15aaa052a9200411440545854a0518129a956196a958a84495a89288a298281520188a6840685261168090805a55208a004506050868268084959906804912825221a256606402a566a60869a4892881165a01211661540809426959454620001a24191182019a951686684a8500098800011119589686946984892096511a058a0aa064101481518980586506852801448622aa0582a0a289129540a5820a162654169029944a010405a051a04a2088405189aa12254811059698181589112a25a8414a68915884815aa0a159145299129560858252a2a20896a9892a0611406a099050544595524a2411191a444205105a021242a0594121125150522668412a04084a21569960921881009844899aa48444611212165a052a1922058882a9005496680108a6906181a2516aaa908448542555644645591a489662aa1aa450018696849a58918a89261456056896100aa8645a82616561626848454a8964296264516a1821061a6a6814181a486095588285a000208aa041502252214aa166a00950682511655140a56081168aa600a55949a582184001596451a66695009811924699525961a108a0480a585461a69a5549625440a962a594842255896a29988a40aa64a186a5919128666a1aa904a05058aa2a162980929150440099461211199512806aa8916254894951046661181169a0a1aa1840a98414118201202059851468a2652916a09509a9616a4015646019612a664401001485188a11696a654a002646882a6262042590494a01542192252088a09018605221214182a252a19198568556596496809548215411058290015a8426800166888091208aa15196262a59a062aa69aa2a56a6509152065251145555591265119810a449622202a6aa849002689188a091621681260959551115a66446a062481821595165159598a188a265006412594924a86a14a958601504a4a05046a4458a2651266400568410165680511891
def denominatorCode : Nat := 0x119214a4850641509912289a8a905a028286496048895028811aa062a01189a22a1aa42a2a2099a1a0a581141988008420699550200491109081941aaa41486a14090958406198a961194411509a40a9142812a115289968524a4114060220a502a10029a1208525259808054288a191a214488aa0a44808864188916159aa420805250546545661951965a9161688a55091a8915655a40858a59925258506a1086064020a295541196a66501518184186aa0a6089220608994a6611a2501a9056a0a958162049246624950408898102960aa5505a65a2596846418655a0085826068689225604a6462411a411624992865582800096510a866001a4642aa608466a09616282098040a961980a25a66822aa826905886652a29a666a554511a5256689464490a46a0620596080465685a5864002109168a6250686a522969588610816182a98289091a889124a489888296815a906091504805419061899086a55660111a901a1a90142459094aa01851528889466a106a9689882888816465a0988200900aa862918665862805592800051594208a682a5585a919a6146994285a1115559964199aa190600200918501106a6a28958a80856a4a884a91
def numeratorCode : Nat := 0x2118610a566610204a9028aa0a489060184a12a9546456a06451004021586849020a2812864598965a942a12865656296620482002a50a24854642a20880aa06a9aaa2586a862589481a52422564862192090109a04a045188088049429010a516a255581a2a5a49a456892a466929685996055614500465495561615aa2821689912929a240aa5641669958281840a2a6464210990a56aa499689254a6a0560249a99168a05860554216100955091a5a4988a69820968541064aa9981a0408409505a46a5540a211aa658886014a861182168268689845150a856965955a626a966a48448a58692805104291a1165561242165820a015aa4524682954a9029428685995a92022656811042a515896a04685a45206850459a858268890589918a0258108a041258a69252856968126051a01a48906516162488014181022122846a0402564008aa0a965126895484a886218541649929a21250556a0601a81414255a946a2982a4a2a992085865892981a606198a22911289645aa05042a22462550064665a2006999264104851192010a09554921a14a1242a822a84485aa48aaaaa0a115858a9258a0408a48a490885aa1294006a266111861
def bezoutDenominatorCode : Nat := 0x95806a52168a8221008190866a6690411014aa10114a509166858421045154991261006809924926960419811a8141828812a8200a206058a9a0560154508684569651118a5994a94596166689996a61a11160698284a88a019066a12040911025562aa0a0aaa14a49a25066449158a494a0622a5a25a964508009a4519828a049066a6928841625915046965195421482148011a815a9a22a96652084805a1a590245258959aa058990625242848119129a219aa685441a565aa169855654519208aaaa208100429818192a22949169692a16150116a6622218a65984a56042464520a6802460554554280554448281065095066294aa24a81a1546640525020105805852aa1455280668a6a4662685a8225a28a551a9114508956952095669a1a690a4a4162160962a560a2a00091456aa825919516a84290546922a1a4048a909aaa918248195256828289065419202a02a0955aaa1861458026069a0aaa5068a4646564909a551a560a4a62a664410a904aa2600a659581961589218a546205411185a24a88208a46a60886660055810552852209851251528294106614a581045194924aa8aa56a90904606828a89502594a18462a88
def bezoutNumeratorCode : Nat := 0x999054818955068aa0482aa65a196445149a54216082a0442a950010211958400a80a09a0818102608a194586a814608165482988a5a9141180a4829595168258a08418a241166165206044255252a044850544691a404a95a450269a8541410a6400656561548014820948051985a805622225a06a48a8041a419214012a441002144a159896a294686069964592a495a41901190212054810a854099968a085089802806218612086a26286692a252684a4411a950594926266820901654515658012a9101900158a96299860180511260061900958541a44a9a08942125aa281196a8651a9468a48881a100142a198400009922805a5022444a15442082140a16a9924825225059041aa0a66a846589955a51a89219a912248044a149a69a0a25a6a4110184a262040595a4a61296480049158460950600884562a60a98419a59a2510625858215188528a4961568869a0181995028a11015255864189214a9256a106a0520581aa0820944494881a0092a061888896a995620968900a82a40609652428540a2194011a5220926599616a644a144190200a21164851a59885921a21948544849a28419549a04868a642a4821486a22a4a2219095

namespace A259780Numeric
open Polynomial

set_option maxRecDepth 16384 in
theorem concrete_agrees :
    agrees 3559 (spread 3560 momentCode * spread 1781 denominatorCode) (spread 1767 numeratorCode) = true ∧
    agrees 3560 (spread 1762 bezoutDenominatorCode * spread 1781 denominatorCode +
      spread 1776 bezoutNumeratorCode * spread 1767 numeratorCode) 1 = true := by decide +kernel



private theorem conv_bound (p q : ℕ[X]) (hp : ∀ i, p.coeff i ≤ 3) (hq : ∀ i, q.coeff i ≤ 3)
    (i : Nat) : (p*q).coeff i ≤ (i+1)*9 := by
  rw [coeff_mul]
  calc
    _ ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal i, 9 := by
      exact Finset.sum_le_sum fun x _ => Nat.mul_le_mul (hp x.1) (hq x.2)
    _ = _ := by simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rank_of_polys (d : Nat) (hd : 2 ≤ d) (cap : 2*d ≤ 3560) (S Q U A B : ℕ[X])
    (hs : ∀ i, S.coeff i ≤ 3) (hq : ∀ i, Q.coeff i ≤ 3) (hu : ∀ i, U.coeff i ≤ 3)
    (ha : ∀ i, A.coeff i ≤ 3) (hb : ∀ i, B.coeff i ≤ 3)
    (degQ : Q.natDegree ≤ d) (top : Q.coeff d = 1)
    (degU : U.natDegree < d) (leftDeg : A.natDegree + Q.natDegree < 2*d) (rightDeg : B.natDegree + U.natDegree < 2*d)
    (pade : agrees (2*d-1) ((S*Q).eval 65536) (U.eval 65536) = true)
    (bez : agrees (2*d) ((A*Q+B*U).eval 65536) 1 = true) :
    (A259780Rank.hankel d (modPoly S).coeff).det ≠ 0 := by
  refine A259780Rank.hankel_det_ne_zero (K:=ZMod 3) (d:=d) hd (modPoly S) (modPoly Q)
    (modPoly U) (modPoly A) (modPoly B) ?_ ?_ ?_ ?_
  · apply Nat.le_antisymm (natDegree_map_le.trans degQ)
    apply le_natDegree_of_ne_zero
    change ((Q.map (Nat.castRingHom (ZMod 3))).coeff d) ≠ 0
    rw [coeff_map, top, map_one]
    exact one_ne_zero
  · exact natDegree_map_le.trans_lt degU
  · rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub, sub_eq_zero]
    have hp (j : Nat) (hj : j < 2*d-1) : (S*Q).coeff j < 65536 :=
      (conv_bound S Q hs hq j).trans_lt (by omega)
    have eqn := mod_coeff (S*Q) U hp (fun j _ => (hu j).trans_lt (by decide)) pade i hi
    simpa only [modPoly, Polynomial.map_mul] using eqn
  · let L := A*Q+B*U
    have bound (j : Nat) (hj : j < 2*d) : L.coeff j < 65536 := by
      dsimp only [L]
      rw [coeff_add]
      have h := Nat.add_le_add (conv_bound A Q ha hq j) (conv_bound B U hb hu j)
      omega
    have deg : L.natDegree < 2*d :=
      (natDegree_add_le _ _).trans_lt (max_lt
        (natDegree_mul_le.trans_lt leftDeg)
        (natDegree_mul_le.trans_lt rightDeg))
    have hL : modPoly L = modPoly 1 := by
      ext i
      by_cases hi : i < 2*d
      · apply mod_coeff (n:=2*d) L 1 bound _ _ i hi
        · intro j _
          rw [coeff_one]
          split <;> decide
        · rw [eval_one]
          exact bez
      · simp only [modPoly, coeff_map, coeff_eq_zero_of_natDegree_lt (deg.trans_le (Nat.le_of_not_gt hi)),
          coeff_one, if_neg (show i ≠ 0 by omega), map_zero]
    simpa only [L,modPoly,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one] using hL

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rank_of_words (s q u a b : Nat) (top : digit 4 q 1780 = 1)
    (pade : agrees 3559 (spread 3560 s * spread 1781 q) (spread 1767 u) = true)
    (bez : agrees 3560 (spread 1762 a * spread 1781 q + spread 1776 b * spread 1767 u) 1 = true) :
    (A259780Rank.hankel 1780 (modPoly (decode 3560 s)).coeff).det ≠ 0 := by
  refine rank_of_polys 1780 (by decide) (by decide) (decode 3560 s) (decode 1781 q) (decode 1767 u) (decode 1762 a) (decode 1776 b)
    (small _ _) (small _ _) (small _ _) (small _ _) (small _ _) (decode_degree _ _) ?_
    ((decode_degree _ _).trans_lt (by decide))
    ((Nat.add_le_add (decode_degree 1762 a) (decode_degree 1781 q)).trans_lt (by decide))
    ((Nat.add_le_add (decode_degree 1776 b) (decode_degree 1767 u)).trans_lt (by decide)) ?_ ?_
  · rw [coeff_decode, if_pos (by decide), top]
  · rw [eval_mul, eval_decode, eval_decode, eval_decode]
    exact pade
  · rw [eval_add, eval_mul, eval_mul, eval_decode, eval_decode, eval_decode, eval_decode]
    exact bez

set_option maxRecDepth 16384 in
theorem certified_rank :
    (A259780Rank.hankel 1780 (modPoly (decode 3560 momentCode)).coeff).det ≠ 0 :=
  rank_of_words momentCode denominatorCode numeratorCode bezoutDenominatorCode bezoutNumeratorCode
    (by decide +kernel) concrete_agrees.1 concrete_agrees.2

end A259780Numeric

namespace A259780Finish
open A259780Numeric Polynomial
open OMA.S_oeis_a259780 (sequence)

theorem from_moments
    (hdata : ∀ i < 3560, ((digit 4 momentCode i : Nat) : ZMod 3) = (sequence i : ZMod 3)) :
    OMA.S_oeis_a259780.HasRecurrence 1780 0 ∧
    ∀ r N, OMA.S_oeis_a259780.HasRecurrence r N → 1780 ≤ r := by
  have hdet : (A259780Minimal.hankel 1780 (fun i => (sequence i : ZMod 3))).det ≠ 0 := by
    have he : A259780Minimal.hankel 1780 (fun i => (sequence i : ZMod 3)) =
        A259780Rank.hankel 1780 (modPoly (decode 3560 momentCode)).coeff := by
      ext i j
      change (sequence (i.val+j.val) : ZMod 3) = _
      have hij : i.val+j.val < 3560 := by have := i.isLt; have := j.isLt; omega
      rw [←hdata _ hij]
      simp only [A259780Rank.hankel, modPoly, coeff_map, coeff_decode, if_pos hij]
      rfl
    rw [he]
    exact certified_rank
  have hrat := A259780Minimal.det_hankel_rat_of_mod_three (fun i => (sequence i : ℤ))
    (d:=1780) (by simpa using hdet)
  obtain ⟨c,hc,recInt⟩ := A259780Upper.upper_integer
  let coeff : Fin 1780 → ℚ := fun j => c j
  have hcq : coeff 0 ≠ 0 := by dsimp only [coeff]; exact_mod_cast hc
  have recQ (n : Nat) : (sequence (n+1780) : ℚ) = ∑ j, coeff j * (sequence (n+j.val) : ℚ) := by
    dsimp only [coeff]
    exact_mod_cast recInt n
  constructor
  · exact ⟨coeff, fun n _ => recQ n⟩
  · intro r N h
    obtain ⟨b,hb⟩ := h
    have hglobal := A259780Minimal.global_of_eventual (fun n => (sequence n : ℚ))
      (d:=1780) (by decide) coeff hcq recQ b hb
    exact A259780Minimal.order_ge_of_hankel _ (by simpa using hrat) b hglobal

end A259780Finish


namespace A259780Packed

-- Three bits per state coefficient. Valid coefficients are 0, 1 and 2.
def laneMask (count : Nat) : Nat := (1 <<< (3 * count)) - 1

/-- Repeat a word in adjacent blocks of a fixed length. -/
def repeatBlock (word period : Nat) : Nat → Nat
  | 0 => word
  | levels+1 =>
    let half := repeatBlock word period levels
    half ||| (half <<< (3 * (period <<< levels)))

def fullMask (width : Nat) : Nat := laneMask (1 <<< (2 * width))

def addressMask (width bit : Nat) : Nat :=
  let span := 1 <<< bit
  repeatBlock ((laneMask span) <<< (3 * span)) (2 * span) (2 * width - (bit+1))

abbrev SwapEntry := Nat × Nat × Nat × Nat
abbrev FlipEntry := Nat × Nat × Nat
abbrev MoveEntry := Nat × Nat

structure Layout where
  ones : Nat
  swaps : List SwapEntry
  flips : List FlipEntry
  moves : List MoveEntry

def layout (width : Nat) : Layout :=
  let full := fullMask width
  let address := addressMask width
  let swaps := ((List.range (2 * width - 1)).reverse).map fun i =>
    let low := address i
    let high := address (i+1)
    (full ^^^ (low ^^^ high), low &&& (full ^^^ high),
      high &&& (full ^^^ low), 1 <<< i)
  let flips := [0,width].map fun i => (full ^^^ address i, address i, 1 <<< i)
  let move := fun i j => (address i &&& address j, (1 <<< i) + (1 <<< j))
  let moves := (List.range (width-1)).map (fun i => move (i+1) width) ++
    (List.range (width-1)).map (fun i => move (width+i+1) 0)
  ⟨repeatBlock 1 1 (2*width), swaps, flips, moves⟩

def madd (ones a b : Nat) : Nat :=
  let summed := a + b
  let large := ((summed + ones) &&& (ones <<< 2)) >>> 2
  summed - 3 * large

def applySwap (ones word : Nat) (entry : SwapEntry) : Nat :=
  let (same, low, high, shift) := entry
  madd ones (word &&& same)
    (madd ones ((word &&& low) <<< (3*shift)) ((word &&& high) >>> (3*shift)))

def applyFlip (ones word : Nat) (entry : FlipEntry) : Nat :=
  let (low, high, shift) := entry
  madd ones ((word &&& low) <<< (3*shift)) ((word &&& high) >>> (3*shift))

def applyMove (ones word : Nat) (entry : MoveEntry) : Nat :=
  let (mask, shift) := entry
  madd ones word ((word &&& mask) >>> (3*shift))

def step (pre : Layout) (word : Nat) : Nat :=
  let rotated := pre.swaps.foldl (applySwap pre.ones) word
  let compelled := pre.flips.foldl (applyFlip pre.ones) rotated
  pre.moves.foldl (applyMove pre.ones) compelled

def lane (word state : Nat) : Nat := (word >>> (3 * state)) % 8

def loop (pre : Layout) : Nat → Nat → Nat → Nat → Nat
  | 0, _, packed, _ => packed
  | count+1, word, packed, place =>
    loop pre count (step pre word) (packed + (lane word 0) * place) (place <<< 2)

def moments (width count : Nat) : Nat := loop (layout width) count 1 0 1

end A259780Packed

namespace A259780Packed

theorem lane_digit (word i : Nat) : lane word i = (word / 8^i) % 8 := by
  simp only [lane,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem lane_zero (word : Nat) : lane word 0 = word % 8 := by simp [lane_digit]

theorem lane_next (word i : Nat) : lane word (i+1) = lane (word/8) i := by
  rw [lane_digit,lane_digit,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm (8^i) 8]

theorem lane_lt_eight (word i : Nat) : lane word i < 8 := Nat.mod_lt _ (by decide)

theorem lane_shr (word i j : Nat) : lane (word >>> (3*j)) i = lane word (i+j) := by
  simp only [lane,Nat.mul_add,Nat.shiftRight_add]
  rw [show (word >>> (3*j)) >>> (3*i) = (word >>> (3*i)) >>> (3*j) by
        rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.add_comm (3*j)]]

theorem lane_shl (word i j : Nat) :
    lane (word <<< (3*j)) i = if j ≤ i then lane word (i-j) else 0 := by
  split
  · rename_i h
    have he := lane_shr (word <<< (3*j)) (i-j) j
    rw [Nat.shiftLeft_shiftRight, Nat.sub_add_cancel h] at he
    exact he.symm
  · rename_i h
    have hh : 3*j = 3*(i+1)+3*(j-(i+1)) := by omega
    have hw : word <<< (3*j) = (word <<< (3*(j-(i+1)))) <<< (3*(i+1)) := by
      rw [← Nat.shiftLeft_add]
      congr 1
      omega
    rw [hw, lane_digit, Nat.shiftLeft_eq, pow_mul]
    change ((word <<< (3*(j-(i+1)))) * 8^(i+1) / 8^i) % 8 = 0
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm,
      Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    simp

theorem lane_and (a b i : Nat) : lane (a &&& b) i = lane a i &&& lane b i := by
  simp only [lane, Nat.shiftRight_and_distrib]
  exact Nat.and_mod_two_pow (n := 3)

theorem lane_or (a b i : Nat) : lane (a ||| b) i = lane a i ||| lane b i := by
  simp only [lane, Nat.shiftRight_or_distrib]
  exact Nat.bitwise_mod_two_pow (n := 3)

theorem lane_add (a b : Nat) (h : ∀ i, lane a i + lane b i < 8) (i : Nat) :
    lane (a+b) i = lane a i + lane b i := by
  induction i generalizing a b with
  | zero =>
      have h0 := h 0
      simp only [lane_zero] at *
      rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
      have h0 : a%8+b%8 < 8 := by simpa only [lane_zero] using h 0
      rw [lane_next,lane_next,lane_next,Nat.add_div_eq_of_add_mod_lt h0]
      exact ih (a/8) (b/8) (fun j => by simpa only [← lane_next] using h (j+1))

theorem lane_dominance (bound a b : Nat) (hab : a+b=bound)
    (h : ∀ i, lane b i ≤ lane a i) : b ≤ a := by
  induction bound using Nat.strong_induction_on generalizing a b with
  | _ bound ih =>
    by_cases h0 : bound=0
    · omega
    have hq : a/8+b/8 < bound := by omega
    have hbq := ih (a/8+b/8) hq (a/8) (b/8) rfl (fun j => by
      simpa only [← lane_next] using h (j+1))
    have hr : b%8 ≤ a%8 := by simpa only [lane_zero] using h 0
    omega

theorem lane_sub (a b : Nat) (h : ∀ i, lane b i ≤ lane a i) (i : Nat) :
    lane (a-b) i = lane a i - lane b i := by
  have decomp (x y : Nat) (hh : ∀ j, lane y j ≤ lane x j) :
      x-y = (x%8-y%8) + 8*(x/8-y/8) := by
    have hxy := lane_dominance (x+y) x y rfl hh
    have hr : y%8 ≤ x%8 := by simpa only [lane_zero] using hh 0
    omega
  induction i generalizing a b with
  | zero =>
      simp only [lane_zero]
      rw [decomp a b h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
      rw [lane_next,lane_next,lane_next,decomp a b h,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by omega : a%8-b%8 < 8),zero_add]
      exact ih (a/8) (b/8) (fun j => by simpa only [← lane_next] using h (j+1))

theorem lane_three (a : Nat) (h : ∀ i, lane a i ≤ 1) (i : Nat) :
    lane (3*a) i = 3*lane a i := by
  have hpair (j : Nat) : lane a j + lane a j < 8 := by have := h j; omega
  have hlast (j : Nat) : lane (a+a) j + lane a j < 8 := by
    have hh := h j
    rw [lane_add a a hpair j]
    omega
  rw [show 3*a = (a+a)+a by omega,lane_add (a+a) a hlast,lane_add a a hpair]
  omega

theorem lane_four (a : Nat) (h : ∀ i, lane a i ≤ 1) (i : Nat) :
    lane (a <<< 2) i = 4*lane a i := by
  have hpair (j : Nat) : lane a j + lane a j < 8 := by have := h j; omega
  have hlast (j : Nat) : lane (a+a) j + lane (a+a) j < 8 := by
    have hh := h j
    rw [lane_add a a hpair j]
    omega
  rw [Nat.shiftLeft_eq,show a*2^2 = (a+a)+(a+a) by omega,
    lane_add (a+a) (a+a) hlast,lane_add a a hpair]
  omega

theorem lane_shr_two (a : Nat) (h : ∀ j, 4 ∣ lane a j) (i : Nat) :
    lane (a >>> 2) i = lane a i / 4 := by
  have hnext := h (i+1)
  rw [lane_digit,pow_succ,← Nat.div_div_eq_div_mul] at hnext
  have hrs : (a / 8^i / 8) % 4 = 0 := by
    have := Nat.dvd_iff_mod_eq_zero.mp hnext
    omega
  rw [lane_digit,lane_digit,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    Nat.mul_comm 4 (8^i),← Nat.div_div_eq_div_mul]
  generalize a / 8^i = z at *
  omega

private theorem thresholdFacts :
    ∀ x : Fin 5, ∀ one : Fin 2,
      let marked := (x.val+one.val) &&& (4*one.val)
      4 ∣ marked ∧ marked / 4 ≤ 1 ∧
        ((one.val=0 → x.val=0) →
          3*(marked / 4) ≤ x.val ∧ x.val-3*(marked / 4) = x.val%3) := by decide

theorem lane_mod_add (ones a b : Nat)
    (hon : ∀ j, lane ones j ≤ 1)
    (ha : ∀ j, lane a j < 3) (hb : ∀ j, lane b j < 3)
    (hc : ∀ j, lane ones j = 0 → lane a j + lane b j = 0) (i : Nat) :
    lane (let summed := a+b
          let large := ((summed+ones) &&& (ones <<< 2)) >>> 2
          summed-3*large) i = (lane a i + lane b i)%3 := by
  let summed := a+b
  let marked := (summed+ones) &&& (ones <<< 2)
  let large := marked >>> 2
  have hs (j : Nat) : lane summed j = lane a j+lane b j :=
    lane_add a b (fun k => by have := ha k; have := hb k; omega) j
  have hm (j : Nat) :
      lane marked j = (lane summed j+lane ones j) &&& (4*lane ones j) := by
    dsimp only [marked]
    rw [lane_and, lane_four ones hon]
    rw [lane_add]
    intro k
    have := ha k
    have := hb k
    have := hon k
    rw [hs]
    omega
  have hbound (j : Nat) : lane summed j < 5 := by
    rw [hs]
    have := ha j
    have := hb j
    omega
  have ht (j : Nat) :
      4 ∣ lane marked j ∧ lane marked j/4 ≤ 1 ∧
        (3*(lane marked j/4) ≤ lane summed j ∧
          lane summed j-3*(lane marked j/4) = lane summed j%3) := by
    rw [hm]
    obtain ⟨hd,hf,hp⟩ := thresholdFacts ⟨lane summed j,hbound j⟩
      ⟨lane ones j,by have := hon j; omega⟩
    exact ⟨hd,hf,hp (fun h => (hs j).trans (hc j h))⟩
  have hl (j : Nat) : lane large j = lane marked j/4 :=
    lane_shr_two marked (fun j => (ht j).1) j
  have hlarge (j : Nat) : lane large j ≤ 1 := by rw [hl]; exact (ht j).2.1
  change lane (summed-3*large) i = (lane a i+lane b i)%3
  rw [lane_sub, lane_three large hlarge, hl, ← hs]
  · exact (ht i).2.2.2
  · intro j
    rw [lane_three large hlarge, hl]
    exact (ht j).2.2.1

end A259780Packed

namespace A259780Packed

theorem lane_xor (a b i : Nat) : lane (a ^^^ b) i = lane a i ^^^ lane b i := by
  simp only [lane, Nat.shiftRight_xor_distrib]
  exact Nat.bitwise_mod_two_pow (n := 3)

theorem lane_mask (n i : Nat) : lane (laneMask n) i = if i < n then 7 else 0 := by
  unfold lane laneMask
  rw [Nat.one_shiftLeft, show 8 = 2^3 by decide]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · rw [if_pos hi, show (7 : Nat) = 2^3-1 by decide, Nat.testBit_two_pow_sub_one]
    by_cases hj : j < 3
    · simp [hj, show 3*i+j < 3*n by omega]
    · simp [hj]
  · rw [if_neg hi]
    simp [show ¬ 3*i+j < 3*n by omega]

def Sliced (x : Nat) : Prop := ∀ i, lane x i = 0 ∨ lane x i = 7

theorem Sliced.and {a b : Nat} (ha : Sliced a) (hb : Sliced b) : Sliced (a &&& b) := by
  intro i
  rw [lane_and]
  rcases ha i with h|h <;> rcases hb i with k|k <;> simp [h,k]

theorem Sliced.or {a b : Nat} (ha : Sliced a) (hb : Sliced b) : Sliced (a ||| b) := by
  intro i
  rw [lane_or]
  rcases ha i with h|h <;> rcases hb i with k|k <;> simp [h,k]

theorem Sliced.xor {a b : Nat} (ha : Sliced a) (hb : Sliced b) : Sliced (a ^^^ b) := by
  intro i
  rw [lane_xor]
  rcases ha i with h|h <;> rcases hb i with k|k <;> simp [h,k]

theorem Sliced.shl {a : Nat} (ha : Sliced a) (j : Nat) : Sliced (a <<< (3*j)) := by
  intro i
  rw [lane_shl]
  split
  · exact ha _
  · exact Or.inl rfl

theorem Sliced.repeat {a : Nat} (ha : Sliced a) (period levels : Nat) :
    Sliced (repeatBlock a period levels) := by
  induction levels with
  | zero => exact ha
  | succ n ih => exact ih.or (ih.shl _)

theorem sliced_laneMask (n : Nat) : Sliced (laneMask n) := by
  intro i
  rw [lane_mask]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem sliced_addressMask (width bit : Nat) : Sliced (addressMask width bit) :=
  ((sliced_laneMask _).shl _).repeat _ _

theorem lane_repeat_one (levels i : Nat) :
    lane (repeatBlock 1 1 levels) i = if i < (1 <<< levels) then 1 else 0 := by
  induction levels generalizing i with
  | zero =>
      simp only [repeatBlock, Nat.shiftLeft_zero]
      by_cases h : i < 1
      · have hi : i=0 := by omega
        simp [hi,lane]
      · rw [if_neg h, lane_digit]
        have he : 1 < 8^i := by
          exact Nat.one_lt_pow (by omega) (by decide)
        simp [Nat.div_eq_of_lt he]
  | succ k ih =>
      let half := 1 <<< k
      have he : 1 <<< (k+1) = half+half := by
        rw [Nat.shiftLeft_add]
        simp [half,Nat.shiftLeft_eq,Nat.mul_two]
      rw [repeatBlock, he, lane_or, lane_shl]
      change (lane (repeatBlock 1 1 k) i |||
        (if half ≤ i then lane (repeatBlock 1 1 k) (i-half) else 0)) = _
      by_cases h : i < half
      · rw [if_neg (not_le.mpr h), ih, if_pos h, Nat.or_zero,
          if_pos (by omega : i < half+half)]
      · have hh : half ≤ i := by omega
        rw [if_pos hh, ih, if_neg h, Nat.zero_or, ih]
        by_cases h' : i < half+half
        · rw [if_pos h', if_pos (by omega : i-half < half)]
        · rw [if_neg h', if_neg (by omega : ¬ i-half < half)]

theorem lane_layout_ones (width i : Nat) :
    lane (layout width).ones i = if i < (1 <<< (2*width)) then 1 else 0 :=
  lane_repeat_one _ _

end A259780Packed

namespace A259780Packed

abbrev Field3 := ZMod 3
abbrev Vector := Nat → Field3
abbrev Operator := Vector →ₗ[Field3] Vector

def decodeWord (w : Nat) : Vector := fun i => (lane w i : Field3)

def Outside (n w : Nat) : Prop := ∀ i, n ≤ i → lane w i = 0

def Valid (n w : Nat) : Prop := Outside n w ∧ ∀ i, lane w i < 3

theorem outside_of_lt (n w : Nat) (h : w < 8^n) : Outside n w := by
  intro i hi
  rw [lane_digit, Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hi))]

theorem Sliced.and_lane {mask : Nat} (hm : Sliced mask) (word j i : Nat) :
    (lane word j &&& lane mask i) = if lane mask i = 7 then lane word j else 0 := by
  rcases hm i with h|h
  · simp [h]
  · simp only [h, if_pos]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 3) (lane_lt_eight word j)

def pick (mask : Nat) (source : Nat → Nat) : Operator where
  toFun f i := if lane mask i = 7 then f (source i) else 0
  map_add' f g := by funext i; simp; split <;> simp_all
  map_smul' c f := by funext i; simp

def Implements (n : Nat) (run : Nat → Nat) (T : Operator) : Prop :=
  ∀ w, Valid n w → Valid n (run w) ∧ decodeWord (run w) = T (decodeWord w)

theorem implements_masked {n mask : Nat} {run : Nat → Nat} {source : Nat → Nat}
    (hs : Sliced mask) (ho : Outside n mask)
    (hr : ∀ word i, lane (run word) i = (lane word (source i) &&& lane mask i)) :
    Implements n run (pick mask source) := by
  intro w hw
  have he (i : Nat) : lane (run w) i = if lane mask i = 7 then lane w (source i) else 0 :=
    (hr w i).trans (hs.and_lane w (source i) i)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hn
    simp [he,ho i hn]
  · intro i
    rw [he]
    split
    · exact hw.2 _
    · decide
  · funext i
    change (lane (run w) i : Field3) = if lane mask i = 7 then (lane w (source i) : Field3) else 0
    rw [he]
    split <;> simp

def cutWord (mask word : Nat) : Nat := word &&& mask
def leftWord (mask s word : Nat) : Nat := (word &&& mask) <<< (3*s)
def rightWord (mask s word : Nat) : Nat := (word &&& mask) >>> (3*s)

def cutLin (mask : Nat) : Operator := pick mask id
def leftLin (mask s : Nat) : Operator := pick (mask <<< (3*s)) (·-s)
def rightLin (mask s : Nat) : Operator := pick (mask >>> (3*s)) (·+s)

theorem Sliced.shr {mask : Nat} (hm : Sliced mask) (s : Nat) :
    Sliced (mask >>> (3*s)) := fun i => (lane_shr mask i s).symm ▸ hm (i+s)

theorem implements_cut {n mask : Nat} (hs : Sliced mask) (ho : Outside n mask) :
    Implements n (cutWord mask) (cutLin mask) :=
  implements_masked hs ho (fun w i => lane_and w mask i)

theorem implements_left {n mask s : Nat} (hs : Sliced mask)
    (ho : Outside n (mask <<< (3*s))) :
    Implements n (leftWord mask s) (leftLin mask s) := by
  apply implements_masked (hs.shl s) ho
  intro w i
  unfold leftWord
  rw [lane_shl, lane_shl]
  split <;> simp_all [lane_and]

theorem implements_right {n mask s : Nat} (hs : Sliced mask)
    (ho : Outside n (mask >>> (3*s))) :
    Implements n (rightWord mask s) (rightLin mask s) := by
  apply implements_masked (hs.shr s) ho
  intro w i
  simp only [rightWord, lane_shr, lane_and]

theorem madd_valid_decode {n ones a b : Nat}
    (hon : ∀ i, lane ones i = if i < n then 1 else 0)
    (ha : Valid n a) (hb : Valid n b) :
    Valid n (madd ones a b) ∧ decodeWord (madd ones a b) = decodeWord a + decodeWord b := by
  obtain ⟨hfo,hfv⟩ := ha
  obtain ⟨hgo,hgv⟩ := hb
  have hov (i : Nat) : lane ones i ≤ 1 := by rw [hon]; split <;> decide
  have hc (i : Nat) (hi : lane ones i = 0) : lane a i + lane b i = 0 := by
    have hi' : n ≤ i := by
      by_contra h
      rw [hon, if_pos (by omega : i < n)] at hi
      contradiction
    rw [hfo i hi',hgo i hi']
  have he (i : Nat) : lane (madd ones a b) i = (lane a i + lane b i)%3 :=
    lane_mod_add ones a b hov hfv hgv hc i
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    simp [he,hfo i hi,hgo i hi]
  · intro i
    rw [he]
    exact Nat.mod_lt _ (by decide)
  · funext i
    change (lane (madd ones a b) i : Field3) = (lane a i : Field3) + (lane b i : Field3)
    rw [he, ZMod.natCast_mod, Nat.cast_add]

theorem Implements.add {n ones : Nat} {f g : Nat → Nat} {F G : Operator}
    (hon : ∀ i, lane ones i = if i < n then 1 else 0)
    (hf : Implements n f F) (hg : Implements n g G) :
    Implements n (fun w => madd ones (f w) (g w)) (F + G) := by
  intro w hw
  obtain ⟨hfv,hfe⟩ := hf w hw
  obtain ⟨hgv,hge⟩ := hg w hw
  obtain ⟨hv,he⟩ := madd_valid_decode hon hfv hgv
  refine ⟨hv,?_⟩
  rw [he,hfe,hge]
  rfl

theorem Implements.comp {n : Nat} {f g : Nat → Nat} {F G : Operator}
    (hf : Implements n f F) (hg : Implements n g G) :
    Implements n (f ∘ g) (F.comp G) := by
  intro w hw
  obtain ⟨hv,he⟩ := hg w hw
  obtain ⟨hv',he'⟩ := hf (g w) hv
  exact ⟨hv',by simpa only [Function.comp_apply, LinearMap.comp_apply, he] using he'⟩

theorem implements_id (n : Nat) : Implements n id LinearMap.id := by
  intro w hw
  exact ⟨hw,rfl⟩

def foldLin {α : Type*} (map : α → Operator) (xs : List α) : Operator :=
  xs.foldl (fun T e => (map e).comp T) LinearMap.id

theorem implements_fold {α : Type*} {n : Nat} {run : Nat → α → Nat}
    {map : α → Operator} (xs : List α)
    (h : ∀ e ∈ xs, Implements n (run · e) (map e)) :
    Implements n (fun w => xs.foldl run w) (foldLin map xs) := by
  intro w hw
  unfold foldLin
  suffices aux : ∀ (ys : List α) (T : Operator) (u : Nat),
      (∀ e ∈ ys, Implements n (run · e) (map e)) →
      Valid n u → decodeWord u = T (decodeWord w) →
      Valid n (ys.foldl run u) ∧
        decodeWord (ys.foldl run u) = (ys.foldl (fun S e => (map e).comp S) T) (decodeWord w) by
    exact aux xs LinearMap.id w h hw rfl
  intro ys
  induction ys with
  | nil => intro T u _ hu he; exact ⟨hu,he⟩
  | cons a as ih =>
      intro T u h' hu he
      obtain ⟨hv',he'⟩ := h' a (by simp) u hu
      exact ih ((map a).comp T) (run u a) (fun e hm => h' e (by simp [hm])) hv'
        (by simpa only [he, LinearMap.comp_apply] using he')

end A259780Packed

namespace A259780Packed

def swapLin (e : SwapEntry) : Operator :=
  let (same, low, high, shift) := e
  cutLin same + (leftLin low shift + rightLin high shift)

def flipLin (e : FlipEntry) : Operator :=
  let (low, high, shift) := e
  leftLin low shift + rightLin high shift

def moveLin (e : MoveEntry) : Operator :=
  let (mask, shift) := e
  LinearMap.id + rightLin mask shift

def stepLin (pre : Layout) : Operator :=
  (foldLin moveLin pre.moves).comp
    ((foldLin flipLin pre.flips).comp (foldLin swapLin pre.swaps))

def swapMasksOK (n : Nat) : SwapEntry → Bool
  | (same, low, high, shift) =>
    decide (same < 8^n ∧ (low <<< (3*shift)) < 8^n ∧ (high >>> (3*shift)) < 8^n)

def flipMasksOK (n : Nat) : FlipEntry → Bool
  | (low, high, shift) => decide ((low <<< (3*shift)) < 8^n ∧ (high >>> (3*shift)) < 8^n)

def moveMasksOK (n : Nat) : MoveEntry → Bool
  | (mask, shift) => decide ((mask >>> (3*shift)) < 8^n)

theorem layout_slice_swap (width : Nat)
    {e : SwapEntry} (he : e ∈ (layout width).swaps) :
    Sliced e.1 ∧ Sliced e.2.1 ∧ Sliced e.2.2.1 := by
  have hs : Sliced (fullMask width) := sliced_laneMask _
  change e ∈ ((List.range (2*width-1)).reverse).map _ at he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
  exact ⟨hs.xor ((sliced_addressMask width j).xor (sliced_addressMask width (j+1))),
    (sliced_addressMask width j).and (hs.xor (sliced_addressMask width (j+1))),
    (sliced_addressMask width (j+1)).and (hs.xor (sliced_addressMask width j))⟩

theorem layout_slice_flip (width : Nat)
    {e : FlipEntry} (he : e ∈ (layout width).flips) :
    Sliced e.1 ∧ Sliced e.2.1 := by
  have hs : Sliced (fullMask width) := sliced_laneMask _
  simp only [layout] at he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
  exact ⟨hs.xor (sliced_addressMask width j), sliced_addressMask width j⟩

theorem layout_slice_move (width : Nat)
    {e : MoveEntry} (he : e ∈ (layout width).moves) : Sliced e.1 := by
  change e ∈ (List.range (width-1)).map _ ++ (List.range (width-1)).map _ at he
  rcases List.mem_append.mp he with h|h <;> obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
  · exact (sliced_addressMask width (j+1)).and (sliced_addressMask width width)
  · exact (sliced_addressMask width (width+j+1)).and (sliced_addressMask width 0)

theorem implements_swap {n ones : Nat}
    (hon : ∀ i, lane ones i = if i < n then 1 else 0)
    (e : SwapEntry) (hs : Sliced e.1 ∧ Sliced e.2.1 ∧ Sliced e.2.2.1)
    (ho : swapMasksOK n e = true) :
    Implements n (applySwap ones · e) (swapLin e) := by
  rcases e with ⟨same,low,high,shift⟩
  have hlt : same < 8^n ∧ (low <<< (3*shift)) < 8^n ∧ (high >>> (3*shift)) < 8^n :=
    of_decide_eq_true ho
  have hcut := implements_cut hs.1 (outside_of_lt _ _ hlt.1)
  have hleft := implements_left hs.2.1 (outside_of_lt _ _ hlt.2.1)
  have hright := implements_right hs.2.2 (outside_of_lt _ _ hlt.2.2)
  exact Implements.add hon hcut (Implements.add hon hleft hright)

theorem implements_flip {n ones : Nat}
    (hon : ∀ i, lane ones i = if i < n then 1 else 0)
    (e : FlipEntry) (hs : Sliced e.1 ∧ Sliced e.2.1)
    (ho : flipMasksOK n e = true) :
    Implements n (applyFlip ones · e) (flipLin e) := by
  rcases e with ⟨low,high,shift⟩
  have hlt : (low <<< (3*shift)) < 8^n ∧ (high >>> (3*shift)) < 8^n := of_decide_eq_true ho
  exact Implements.add hon (implements_left hs.1 (outside_of_lt _ _ hlt.1))
    (implements_right hs.2 (outside_of_lt _ _ hlt.2))

theorem implements_move {n ones : Nat}
    (hon : ∀ i, lane ones i = if i < n then 1 else 0)
    (e : MoveEntry) (hs : Sliced e.1) (ho : moveMasksOK n e = true) :
    Implements n (applyMove ones · e) (moveLin e) := by
  rcases e with ⟨mask,shift⟩
  have hlt : (mask >>> (3*shift)) < 8^n := of_decide_eq_true ho
  exact Implements.add hon (implements_id n) (implements_right hs (outside_of_lt _ _ hlt))

def layoutOK (n : Nat) (pre : Layout) : Bool :=
  pre.swaps.all (swapMasksOK n) && pre.flips.all (flipMasksOK n) &&
    pre.moves.all (moveMasksOK n)

set_option maxHeartbeats 0 in
theorem layout7_ok : layoutOK 16384 (layout 7) = true := by decide +kernel

theorem implements_layout (width : Nat)
    (h : layoutOK (1 <<< (2*width)) (layout width) = true) :
    Implements (1 <<< (2*width)) (step (layout width)) (stepLin (layout width)) := by
  have hon := lane_layout_ones width
  simp only [layoutOK, Bool.and_eq_true, List.all_eq_true] at h
  have hsw := implements_fold (layout width).swaps (fun e he =>
    implements_swap hon e (layout_slice_swap width he) (h.1.1 e he))
  have hfl := implements_fold (layout width).flips (fun e he =>
    implements_flip hon e (layout_slice_flip width he) (h.1.2 e he))
  have hmv := implements_fold (layout width).moves (fun e he =>
    implements_move hon e (layout_slice_move width he) (h.2 e he))
  exact hmv.comp (hfl.comp hsw)

theorem implements_step7 : Implements 16384 (step (layout 7)) (stepLin (layout 7)) :=
  implements_layout 7 layout7_ok

end A259780Packed

namespace A259780Packed

open OMA.P_oeis_a259776

def slots (mask : Nat) : Finset (Slot 6) :=
  Finset.univ.filter (fun i => mask.testBit i.val)

def slotCode (s : Finset (Slot 6)) : Nat :=
  s.fold (· ||| ·) 0 (fun j => 1 <<< j.val)

theorem testBit_slotCode (s : Finset (Slot 6)) (i : Nat) :
    (slotCode s).testBit i = decide (∃ j ∈ s, j.val = i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [slotCode]
  | insert x s hx ih =>
      rw [slotCode,Finset.fold_insert hx,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
      change (decide (x.val=i) || (slotCode s).testBit i) = _
      rw [ih]
      simp only [Finset.mem_insert]
      by_cases h : x.val=i
      · simp [h]
      · simp only [h,decide_false,Bool.false_or,decide_eq_decide,or_and_right,exists_or]
        simp [h]

theorem slotCode_lt (s : Finset (Slot 6)) : slotCode s < 128 := by
  apply Nat.lt_pow_two_of_testBit (n := 7)
  intro i hi
  rw [testBit_slotCode]
  apply decide_eq_false
  rintro ⟨j,_,rfl⟩
  exact Nat.not_le_of_gt j.isLt hi

theorem slots_slotCode (s : Finset (Slot 6)) : slots (slotCode s) = s := by
  ext i
  simp only [slots,Finset.mem_filter,Finset.mem_univ,true_and,testBit_slotCode,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,hij⟩
    exact (Fin.ext (show j.val=i.val from hij) : j=i) ▸ hj
  · intro h
    exact ⟨i,h,rfl⟩

def frontierCode (s : Frontier 6) : Nat := slotCode s.val.1 + 128 * slotCode s.val.2

def frontierOfCode (i : Nat) : Option (Frontier 6) :=
  let a := slots (i%128)
  let b := slots (i/128)
  if h : a.card = b.card then some ⟨(a,b),h⟩ else none

theorem frontierCode_lt (s : Frontier 6) : frontierCode s < 16384 := by
  have ha := slotCode_lt s.val.1
  have hb := slotCode_lt s.val.2
  unfold frontierCode
  omega

theorem frontier_roundtrip (s : Frontier 6) : frontierOfCode (frontierCode s) = some s := by
  have ha := slotCode_lt s.val.1
  have hm : frontierCode s % 128 = slotCode s.val.1 := by
    rw [frontierCode,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  have hd : frontierCode s / 128 = slotCode s.val.2 := by
    rw [frontierCode,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,zero_add]
  simp [frontierOfCode,hm,hd,slots_slotCode,s.prop]

theorem frontierCode_inj : Function.Injective frontierCode := by
  intro s t h
  have he := congrArg frontierOfCode h
  simpa only [frontier_roundtrip, Option.some.injEq] using he

theorem frontierCode_empty : frontierCode (empty 6) = 0 := rfl

def checkPart (s t : Finset (Slot 6)) : Option (Slot 6) → Bool
  | none => true
  | some i => decide (i ≠ 0 ∧ i ∈ s ∧ (0 : Slot 6) ∈ t)

theorem checkPart_iff (s t : Finset (Slot 6)) (r : Option (Slot 6)) :
    checkPart s t r = true ↔ validPart s t r := by
  cases r <;> simp [checkPart,validPart]

def bothChoices (s : Frontier 6) (r : Option (Slot 6) × Option (Slot 6)) : Bool :=
  checkPart s.val.1 s.val.2 r.1 && checkPart s.val.2 s.val.1 r.2

theorem bothChoices_iff (s : Frontier 6) (r : Option (Slot 6) × Option (Slot 6)) :
    bothChoices s r = true ↔
      validPart s.val.1 s.val.2 r.1 ∧ validPart s.val.2 s.val.1 r.2 := by
  simp [bothChoices, checkPart_iff]

def allOptions : List (Option (Slot 6)) := none :: (List.finRange 7).map some

theorem allOptions_mem (x : Option (Slot 6)) : x ∈ allOptions := by
  cases x <;> simp [allOptions,List.mem_finRange]

theorem allOptions_nodup : allOptions.Nodup := by
  simp only [allOptions,List.nodup_cons]
  constructor
  · simp
  · exact (List.nodup_finRange _).map (fun _ _ h => Option.some.inj h)

def tryMove (s : Frontier 6) (q : Option (Slot 6) × Option (Slot 6)) : Option (Moves s) :=
  if h : bothChoices s q = true then some ⟨q,(bothChoices_iff s q).mp h⟩ else none

theorem tryMove_eq (s : Frontier 6) (q : Option (Slot 6) × Option (Slot 6)) (m : Moves s) :
    tryMove s q = some m ↔ q = m.val := by
  constructor
  · intro h
    unfold tryMove at h
    split at h
    · exact congrArg Subtype.val (Option.some.inj h)
    · cases h
  · intro h
    subst q
    simp [tryMove, (bothChoices_iff _ _).mpr m.prop]

def movesList (s : Frontier 6) : List (Moves s) :=
  (allOptions.product allOptions).filterMap (tryMove s)

theorem movesList_mem (s : Frontier 6) (m : Moves s) : m ∈ movesList s := by
  rw [movesList,List.mem_filterMap]
  exact ⟨m.val, List.mem_product.mpr ⟨allOptions_mem _,allOptions_mem _⟩,
    (tryMove_eq _ _ _).mpr rfl⟩

theorem movesList_nodup (s : Frontier 6) : (movesList s).Nodup := by
  unfold movesList
  apply List.Nodup.filterMap _ (allOptions_nodup.product allOptions_nodup)
  intro a b m ha hb
  have ha' := (tryMove_eq s a m).mp (Option.mem_def.mp ha)
  have hb' := (tryMove_eq s b m).mp (Option.mem_def.mp hb)
  exact ha'.trans hb'.symm

open Classical in
theorem movesList_sum {α : Type*} [AddCommMonoid α] (s : Frontier 6) (f : Moves s → α) :
    ((movesList s).map f).sum = ∑ m : Moves s, f m := by
  classical
  have he : (movesList s).toFinset = Finset.univ := by
    ext m
    simp [movesList_mem]
  rw [← he]
  exact (List.sum_toFinset f (movesList_nodup s)).symm

end A259780Packed

namespace A259780Packed

open OMA.P_oeis_a259776


def single (i : Nat) : Vector := fun j => if j=i then 1 else 0

def singleWord (i : Nat) : Nat := 1 <<< (3*i)

theorem lane_single (i j : Nat) : lane (singleWord i) j = if j=i then 1 else 0 := by
  rw [singleWord,lane_shl]
  have h (a : Nat) : lane 1 a = if a < 1 then 1 else 0 := lane_repeat_one 0 a
  rw [h]
  by_cases hij : j=i
  · subst j
    simp
  · rw [if_neg hij]
    split
    · rw [if_neg (by omega : ¬ j-i < 1)]
    · rfl

theorem valid_single (i : Nat) (hi : i < 16384) : Valid 16384 (singleWord i) := by
  refine ⟨?_,?_⟩
  · intro j hj
    rw [lane_single,if_neg (by omega : j≠i)]
  · intro j
    rw [lane_single]
    split <;> decide

theorem decode_single (i : Nat) : decodeWord (singleWord i) = single i := by
  funext j
  simp only [decodeWord,lane_single,single]
  split <;> simp

theorem valid_zero (limit : Nat) : Valid limit 0 := by
  constructor
  · intro i _
    simp [lane_digit]
  · intro i
    simp [lane_digit]

theorem decode_zero : decodeWord 0 = 0 := by
  funext i
  simp [decodeWord,lane_digit]

def rowWord (ones : Nat) (s : Frontier 6) : Nat :=
  let t := compulsory s
  (movesList t).foldl
    (fun acc m => madd ones acc (singleWord (frontierCode (OMA.P_oeis_a259776.applyMove t m)))) 0

open Classical in
theorem rowSum_decode (ones : Nat) (hon : ∀ i, lane ones i = if i < 16384 then 1 else 0)
    (s : Frontier 6) :
    decodeWord (rowWord ones s) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)) := by
  let t := compulsory s
  let place : Moves t → Nat := fun m => frontierCode (OMA.P_oeis_a259776.applyMove t m)
  have aux (l : List (Moves t)) (seed : Nat) (hs : Valid 16384 seed) :
      Valid 16384 (l.foldl (fun w m => madd ones w (singleWord (place m))) seed) ∧
      decodeWord (l.foldl (fun w m => madd ones w (singleWord (place m))) seed) =
        decodeWord seed + (l.map (fun m => single (place m))).sum := by
    induction l generalizing seed with
    | nil => simpa using hs
    | cons m ms ih =>
        have hm := valid_single (place m) (frontierCode_lt _)
        obtain ⟨hv,hd⟩ := madd_valid_decode hon hs hm
        obtain ⟨hv',hd'⟩ := ih _ hv
        refine ⟨hv',?_⟩
        simp only [List.foldl_cons,List.map_cons,List.sum_cons] at ⊢
        rw [hd',hd,decode_single,add_assoc]
  have he := (aux (movesList t) 0 (valid_zero _)).2
  simpa only [rowWord,t,place,decode_zero,zero_add,movesList_sum] using he

def basisCheck (pre : Layout) (i : Nat) : Bool :=
  match frontierOfCode i with
  | none => true
  | some s => step pre (singleWord i) == rowWord pre.ones s

def basisRange (first count : Nat) : Bool :=
  let pre := layout 7
  (List.range count).all (fun k => basisCheck pre (first+k))

open Classical in
theorem stepLin_basis_of_checked (s : Frontier 6)
    (h : basisCheck (layout 7) (frontierCode s) = true) :
    stepLin (layout 7) (single (frontierCode s)) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)) := by
  simp only [basisCheck,frontier_roundtrip,beq_iff_eq] at h
  have he := (implements_step7 _ (valid_single _ (frontierCode_lt s))).2
  rw [decode_single,h,rowSum_decode _ (lane_layout_ones 7)] at he
  exact he.symm

theorem basisCheck_of_basisRange {first count i : Nat} (h : basisRange first count = true)
    (hl : first ≤ i) (hr : i < first+count) :
    basisCheck (layout 7) i = true := by
  have hk : i-first ∈ List.range count := List.mem_range.mpr (by omega)
  have hi := List.all_eq_true.mp h (i-first) hk
  simpa only [Nat.add_sub_of_le hl] using hi

end A259780Packed

namespace A259780Packed

open OMA.P_oeis_a259776
open Classical


def powerWord (pre : Layout) : Nat → Nat → Nat
  | 0, w => w
  | n+1, w => powerWord pre n (step pre w)

def momentsWord (pre : Layout) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => lane w 0 + 4 * momentsWord pre n (step pre w)

def radixMoment (word i : Nat) : Nat := (word >>> (2*i)) % 4

theorem radix_digit (word i : Nat) : radixMoment word i = (word / 4^i) % 4 := by
  simp only [radixMoment,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem radix_next (word i : Nat) : radixMoment word (i+1) = radixMoment (word/4) i := by
  rw [radix_digit,radix_digit,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm (4^i) 4]

theorem loop_spec (pre : Layout) (n w out place : Nat) :
    loop pre n w out place = out + place * momentsWord pre n w := by
  induction n generalizing w out place with
  | zero => simp [loop,momentsWord]
  | succ n ih =>
      rw [loop,ih,momentsWord,Nat.shiftLeft_eq]
      ring

theorem read_momentsWord (n i w : Nat) (hi : i < n) (hw : Valid 16384 w) :
    radixMoment (momentsWord (layout 7) n w) i =
      lane (powerWord (layout 7) i w) 0 := by
  induction i generalizing n w with
  | zero =>
      cases n with
      | zero => omega
      | succ n =>
          rw [powerWord,momentsWord,radix_digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt ((hw.2 0).trans (by decide))
  | succ i ih =>
      cases n with
      | zero => omega
      | succ n =>
          rw [powerWord,momentsWord,radix_next,Nat.add_mul_div_left _ _ (by decide),
            Nat.div_eq_of_lt ((hw.2 0).trans (by decide)),zero_add]
          exact ih n _ (by omega) (implements_step7 w hw).1

theorem powerWord_decode (i w : Nat) (hw : Valid 16384 w) :
    decodeWord (powerWord (layout 7) i w) = ((stepLin (layout 7)) ^ i) (decodeWord w) := by
  induction i generalizing w with
  | zero => simp [powerWord]
  | succ i ih =>
      obtain ⟨hv,he⟩ := implements_step7 w hw
      rw [powerWord,ih _ hv,he,pow_succ]
      rfl

theorem completion_step (s : Frontier 6) (n : Nat) :
    Fintype.card (Completion s (n+1)) =
      ∑ m : Moves (compulsory s), Fintype.card (Completion (OMA.P_oeis_a259776.applyMove _ m) n) := by
  rw [Fintype.card_congr (completionEquiv s), Fintype.card_sigma]
  exact Fintype.sum_equiv (picksEquiv s) _ _ (fun _ => rfl)

theorem powerWord_counts
    (h : ∀ s : Frontier 6, stepLin (layout 7) (single (frontierCode s)) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)))
    (n : Nat) (s : Frontier 6) :
    ((stepLin (layout 7)) ^ n) (single (frontierCode s)) 0 =
      (Fintype.card (Completion s n) : Field3) := by
  induction n generalizing s with
  | zero =>
      rw [completion_zero,pow_zero]
      by_cases hs : s=empty 6
      · simp [hs,single,frontierCode_empty]
      · have hh : frontierCode s ≠ 0 :=
          fun he => hs (frontierCode_inj (he.trans frontierCode_empty.symm))
        simp [hs,single,Ne.symm hh]
  | succ n ih =>
      rw [pow_succ,completion_step]
      change ((stepLin (layout 7)) ^ n) (stepLin (layout 7) (single (frontierCode s))) 0 = _
      rw [h s,map_sum,Nat.cast_sum]
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl (fun m _ => ih _)

theorem numerical_moments_count
    (h : ∀ s : Frontier 6, stepLin (layout 7) (single (frontierCode s)) =
      ∑ m : Moves (compulsory s), single (frontierCode (OMA.P_oeis_a259776.applyMove _ m)))
    (n i : Nat) (hi : i < n) :
    (radixMoment (moments 7 n) i : Field3) =
      (Fintype.card (Completion (empty 6) i) : Field3) := by
  have hw : Valid 16384 1 := valid_single 0 (by decide)
  have hc : decodeWord 1 = single (frontierCode (empty 6)) := by
    rw [frontierCode_empty]
    exact decode_single 0
  change (radixMoment (loop (layout 7) n 1 0 1) i : Field3) = _
  rw [loop_spec,one_mul,zero_add,read_momentsWord n i 1 hi hw]
  change decodeWord (powerWord (layout 7) i 1) 0 = _
  rw [powerWord_decode i 1 hw,hc,powerWord_counts h]

theorem card_completion_eq_sequence (n : Nat) :
    Fintype.card (Completion (empty 6) n) = OMA.S_oeis_a259780.sequence n := by
  have he := (count_completion (empty 6) n).trans (A259780Upper.count_transfer n).symm
  exact_mod_cast he

end A259780Packed

namespace A259780Packed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis0 : basisRange 0 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis1 : basisRange 512 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis2 : basisRange 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis3 : basisRange 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis4 : basisRange 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis5 : basisRange 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis6 : basisRange 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis7 : basisRange 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis8 : basisRange 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis9 : basisRange 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis10 : basisRange 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis11 : basisRange 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis12 : basisRange 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis13 : basisRange 6656 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis14 : basisRange 7168 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis15 : basisRange 7680 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis16 : basisRange 8192 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis17 : basisRange 8704 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis18 : basisRange 9216 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis19 : basisRange 9728 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis20 : basisRange 10240 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis21 : basisRange 10752 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis22 : basisRange 11264 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis23 : basisRange 11776 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis24 : basisRange 12288 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis25 : basisRange 12800 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis26 : basisRange 13312 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis27 : basisRange 13824 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis28 : basisRange 14336 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis29 : basisRange 14848 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis30 : basisRange 15360 512 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBasis31 : basisRange 15872 512 = true := by
  decide +kernel

private theorem checkedBasisChunk (k : Fin 32) : basisRange (k.val*512) 512 = true := by
  fin_cases k
  · exact checkedBasis0
  · exact checkedBasis1
  · exact checkedBasis2
  · exact checkedBasis3
  · exact checkedBasis4
  · exact checkedBasis5
  · exact checkedBasis6
  · exact checkedBasis7
  · exact checkedBasis8
  · exact checkedBasis9
  · exact checkedBasis10
  · exact checkedBasis11
  · exact checkedBasis12
  · exact checkedBasis13
  · exact checkedBasis14
  · exact checkedBasis15
  · exact checkedBasis16
  · exact checkedBasis17
  · exact checkedBasis18
  · exact checkedBasis19
  · exact checkedBasis20
  · exact checkedBasis21
  · exact checkedBasis22
  · exact checkedBasis23
  · exact checkedBasis24
  · exact checkedBasis25
  · exact checkedBasis26
  · exact checkedBasis27
  · exact checkedBasis28
  · exact checkedBasis29
  · exact checkedBasis30
  · exact checkedBasis31

theorem checkedBasis {i : Nat} (hi : i < 16384) : basisCheck (layout 7) i = true := by
  let k : Fin 32 := ⟨i/512,by omega⟩
  apply basisCheck_of_basisRange (checkedBasisChunk k) <;>
    dsimp only [k] <;> omega

end A259780Packed

namespace A259780Packed

open OMA.P_oeis_a259776
open Classical

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem packedExact : moments 7 3560 = momentCode := by decide +kernel

theorem moment_eq (i : Nat) (hi : i < 3560) :
    ((radixMoment momentCode i : Nat) : ZMod 3) = (OMA.S_oeis_a259780.sequence i : ZMod 3) := by
  rw [← packedExact, numerical_moments_count _ _ _ hi, card_completion_eq_sequence]
  intro s
  exact stepLin_basis_of_checked s (checkedBasis (frontierCode_lt s))

end A259780Packed

theorem OMA.solution : type_of% @OMA.S_oeis_a259780.main :=
  A259780Finish.from_moments fun i hi => by
    change (((momentCode / 4^i) % 4 : Nat) : ZMod 3) = _
    rw [← A259780Packed.radix_digit]
    exact A259780Packed.moment_eq i hi
